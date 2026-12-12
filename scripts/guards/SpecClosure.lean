import Lean

/-!
# What the trusted specification reaches

Run from the repository root, after `lake build`:

    lake env lean --run scripts/guards/SpecClosure.lean [--strict] [--root NAME]… [--module M]…

The trusted specification (`Tamalean/Spec/`) is what a reader checks by hand to trust a theorem.
This script checks that it is closed: that what a lemma's statement means depends on nothing
outside it.  From what the statements read (`roots`) it walks to every constant their meaning
depends on:

* the constants in the type of every constant it reaches;
* those in the value of every definition, but a proof's or a `Decidable` instance's (a proof
  cannot change what a proposition means, and any two decisions of one proposition agree);
* the constructors of every inductive type, those of a proposition too.

It prints the constants of `Tamalean` it reaches outside `Tamalean/Spec/`, by module, and their
number.  Lean's and Mathlib's constants are not listed: the specification may use them.

**The roots.**  A lemma will be stated over a model against the textbook attacker (a `DYModel`),
as `model.Holds φ` (`φ` holds on every trace of the model) or `model.Sat ψ` (`ψ` holds on some
trace).  A trace of the model is a trace of the textbook attacker's rules and the protocol's
rules modulo the model's equations (`QDetailedTraces`), on which every fresh name is made once
(`QDetailedTrace.FreshUniqueE`) and every restriction holds.  A formula is evaluated on a trace
by `TraceFormula.evalE`, from the valuations `TraceFormula.dummyTV` and `TraceFormula.dummyIV`.
`Model` and `DYModel` are not in the library yet, so the roots are what their statements read
that the library has: these five, the textbook attacker's rules (`TextbookAttacker.rules`), rule
validity, patterns and their instantiation, the formulas, and the equations of the theories.
When the model lands, its statements become the roots.  (A lemma stated today, over the textbook
attacker's registry, reaches more: `--root` shows what.)

**The engine's names.**  The engine's split attacker is not part of the specification, and the
model's statements do not read it.  Three of its names stay in the engine: `GRuleRegistry` (a
registry of rules), `GRuleRegistry.textbook` (the textbook attacker's registry) and `ModuloTheory`
(the equations a registry's statements are about).  The script fails, in both modes, when a module
of `Tamalean/Spec/` declares one of them or a name below them (a private one too), and names it.
It reads what each module of the folder declares from its `.olean` files, so it checks a module
that nothing imports too.

Otherwise it reports and exits 0, while the definitions are still moving into `Tamalean/Spec/`.
With `--strict` it fails (exit code 1) when it reaches a constant of `Tamalean` outside
`Tamalean/Spec/`, or when a root is missing; once the moves are done, CI runs it so.
`--root NAME` adds a root, and `--module M` a module to import: a lemma's statement and its
model's module, say, to see what the lemma reaches.

Auxiliary constants (`f.match_1`, `f._proof_1`, `f.eq_def`, a structure's `casesOn`, a
field's `_autoParam`, …) are listed under the declaration they belong to.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean Meta System

namespace TamaleanGuards.SpecClosure

/-- The modules imported: the specification, and the libraries that hold what has not moved
into it yet. -/
def modules : Array Name := #[`Tamalean.Spec, `Tamalean.Core, `Tamalean.Theories]

/-- What the statements read, as the module doc says. -/
def roots : Array Name := #[
  -- the traces of a model, and the evaluation of a formula on a trace
  `Tamalean.Core.QDetailedTraces, `Tamalean.Core.QDetailedTrace.FreshUniqueE,
  `Tamalean.Core.TraceFormula.evalE, `Tamalean.Core.TraceFormula.dummyTV,
  `Tamalean.Core.TraceFormula.dummyIV,
  -- the textbook attacker's rules
  `Tamalean.Core.TextbookAttacker.rules,
  -- rules, patterns and formulas
  `Tamalean.Core.GProtocolRule.valid, `Tamalean.Core.GLawfulProtocolRule,
  `Tamalean.Core.GTermPattern.subst, `Tamalean.Core.GFactPattern.subst,
  `Tamalean.Core.GActionPattern.subst, `Tamalean.Core.GTermCondition.subst,
  `Tamalean.Core.TraceFormula, `Tamalean.Core.VarSort,
  -- the equations of the theories
  `Tamalean.Core.AC.ACSpec.equations, `Tamalean.Core.AC.acSpec₁,
  `Tamalean.Theories.Xor.xorEqs, `Tamalean.Theories.DHGroup.eqs,
  `Tamalean.Theories.DHMonoid.eqs, `Tamalean.Theories.DHRing.eqs,
  `Tamalean.Theories.DHModule.eqs, `Tamalean.Theories.ExpRing.eqs]

/-- The names of the engine's split attacker that no module of the specification declares, nor
a name below them. -/
def engineOnly : Array Name :=
  #[`Tamalean.Core.GRuleRegistry, `Tamalean.Core.GRuleRegistry.textbook,
    `Tamalean.Core.ModuloTheory]

/-- The type of `ty`'s values is `Decidable p`, under binders. -/
def isDecidableType (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ b => return (← whnfR b).isAppOf ``Decidable

/-- The constants a constant's meaning depends on, as the module doc says. -/
def edges (n : Name) : MetaM (Array Name) := do
  let some ci := (← getEnv).find? n | return #[]
  let isType := ci matches .inductInfo _ || ci matches .ctorInfo _
  let proof ← if ci matches .thmInfo _ then pure true
    else if isType then pure false
    else (try isProp ci.type catch _ => pure false)
  let mut out := ci.type.getUsedConstants
  if proof then return out
  unless ← (try isDecidableType ci.type catch _ => pure false) do
    if let some v := ci.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  if let .inductInfo ii := ci then out := out ++ ii.ctors.toArray
  return out

/-- Every constant reachable from `roots` along `edges`. -/
def closure (roots : Array Name) : MetaM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      for m in ← edges n do
        unless seen.contains m do todo := m :: todo
  return seen

/-- The declaration an auxiliary constant belongs to: `f` for `f.match_1`, `f.eq_def`,
`f._unsafe_rec` (and every other part that starts with `_`), `T` for `T.casesOn`,
`T.noConfusion`, …; private names by their user name. -/
partial def owner (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  match n with
  | .str p s =>
    let aux := ["eq_def", "brecOn", "below", "ibelow", "binductionOn", "rec", "recOn", "casesOn",
      "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "sizeOf_spec", "inj", "injEq",
      "go"]
    let auxPrefix := ["_", "match_", "proof_", "eq_", "below_", "rec_", "brecOn_"]
    if aux.contains s || auxPrefix.any (s.startsWith ·) then owner p
    else n
  | _ => n

def moduleOf (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?

def specFolder : Name := `Tamalean.Spec

/-- The module of every Lean file under `Tamalean/Spec/`, and `Tamalean.Spec`. -/
def specModules : IO (Array Name) := do
  let mut mods := #[specFolder]
  let dir : FilePath := "Tamalean" / "Spec"
  if ← dir.isDir then
    for f in ← dir.walkDir do
      if f.extension == some "lean" then
        let parts := (f.withExtension "").components.filter (· != ".")
        mods := mods.push (parts.foldl (fun n c => .str n c) .anonymous)
  return mods.qsort Name.lt

/-- The constants a module declares, private ones too, from its `.olean` files.  A module that
starts with `module` keeps its private constants in a part of its own (`.olean.private`), which
is read after the two before it. -/
def declaredIn (m : Name) : IO (Array Name) := do
  let f ← findOLean m
  unless ← f.pathExists do
    throw <| IO.userError s!"no .olean for {m} ({f}): run `lake build` first"
  let (main, _) ← readModuleData f
  unless main.isModule do return main.constNames
  let parts ← readModuleDataParts
    #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  match parts.back? with
  | some (priv, _) => return priv.constNames
  | none => return main.constNames

/-- The engine's names that a module of the specification declares, by module, as the module
doc says. -/
def engineNamesInSpec : IO (Array (Name × Array Name)) := do
  let mut out := #[]
  for m in ← specModules do
    let mut found : NameSet := {}
    for n in ← declaredIn m do
      let u := (privateToUserName? n).getD n
      if engineOnly.any (·.isPrefixOf u) then found := found.insert (owner n)
    unless found.isEmpty do out := out.push (m, found.toArray.qsort Name.lt)
  return out

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let strict := args.contains "--strict"
  let rec option (flag : String) : List String → List Name
    | f :: n :: rest => if f == flag then n.toName :: option flag rest else option flag (n :: rest)
    | _ => []
  initSearchPath (← findSysroot)
  -- the engine's names declared in the specification: a failure in both modes
  let engineNames ← engineNamesInSpec
  for (m, ns) in engineNames do
    IO.println s!"spec closure: {m} declares names of the engine, which stay outside the \
      specification: {", ".intercalate (ns.toList.map toString)}"
  let nEngine := engineNames.foldl (· + ·.2.size) 0
  let env ← importModules ((modules ++ (option "--module" args).toArray).map ({ module := · })) {}
  let wanted := roots ++ (option "--root" args).toArray
  let missing := wanted.filter (!env.contains ·)
  let start' := wanted.filter env.contains
  let (reached, _) ← (closure start').run' {} {} |>.toIO
    { fileName := "<SpecClosure>", fileMap := default, maxHeartbeats := 0 } { env }
  -- the constants of `Tamalean` reached outside the specification, by module
  let mut byModule : Std.HashMap Name NameSet := {}
  let mut ours := 0
  let mut inSpec := 0
  for n in reached do
    let some m := moduleOf env n | continue
    unless m.getRoot == `Tamalean do continue
    ours := ours + 1
    if specFolder.isPrefixOf m then inSpec := inSpec + 1; continue
    byModule := byModule.insert m ((byModule.getD m {}).insert (owner n))
  let outside := byModule.fold (fun k _ s => k + s.size) 0
  let mods := byModule.toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (m, ns) in mods do
    let names := ns.toArray.qsort Name.lt
    IO.println s!"{m} ({names.size}): {", ".intercalate (names.toList.map toString)}"
  for n in missing do
    IO.println s!"spec closure: the root {n} is missing"
  let ms := (← IO.monoMsNow) - start
  IO.println s!"spec closure: from {start'.size} roots, {ours} constants of Tamalean, \
    {inSpec} in Tamalean/Spec/; outside it, {outside} declarations in {mods.size} modules; \
    {nEngine} names of the engine declared in Tamalean/Spec/ \
    ({ms / 1000}.{(ms % 1000) / 100} s){if strict then "" else "; report only"}"
  return if nEngine > 0 || (strict && (outside > 0 || !missing.isEmpty)) then 1 else 0

end TamaleanGuards.SpecClosure

def main (args : List String) : IO UInt32 := TamaleanGuards.SpecClosure.main args
