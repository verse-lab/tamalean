import Lean

/-!
# What the trusted specification reaches

Run from the repository root, after `lake build`:

    lake env lean --run scripts/guards/SpecClosure.lean [--strict] [--root NAME]… [--module M]…
    lake env lean --run scripts/guards/SpecClosure.lean --lemmas --module M…

The trusted specification (`Tamalean/Spec/`) is what a reader checks by hand to trust a theorem.
This script checks that it is closed: that what a lemma's statement means depends on nothing
outside it.  From what the statements read (`roots`) it walks to every constant their meaning
depends on:

* the constants in the type of every constant it reaches;
* those in the value of every definition, but a proof's or a `Decidable` instance's (a proof
  cannot change what a proposition means, and any two decisions of one proposition agree), and
  but those in an argument of type `Decidable …` inside a value, for the same reason (a model's
  signature takes its symbols' decidable equality);
* the constructors of every inductive type, those of a proposition too.

It prints the constants of `Tamalean` it reaches outside `Tamalean/Spec/`, by module, and their
number.  Lean's and Mathlib's constants are not listed: the specification may use them.

**The roots.**  A lemma is stated over a model against the textbook attacker (a `DYModel`),
as `model.Holds φ` (`φ` holds on every trace of the model) or `model.Sat ψ` (`ψ` holds on some
trace).  These three are the roots.  A trace of the model is a trace of the textbook attacker's
rules and the protocol's rules modulo the model's equations (`QTraces`), on which every fresh
name is made once (`QTrace.FreshUniqueE`) and every restriction holds.  A formula is evaluated
on a trace by `TraceFormula.evalE`, at a value of each of its variables.  A model holds its
theories (`Model.theories`), so the three reach no theory; the theories of the
specification's builtins (`Theories.DHGroup.theory`, the other three equational ones,
the five subterm-convergent ones and pairing's) are roots too.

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

**A lemma's closure.**  With `--lemmas`, the script checks the lemmas of the modules `--module`
names instead: every statement a module declares in a namespace `….Lemmas` as a definition of
`model.Holds φ` or `model.Sat ψ` (each lemma `NAME.Lemmas.l` the `.spthy` reader states against
the textbook attacker).  Each lemma is a root on its own, and its closure may reach the
specification, the module that declares it, where its model is, and the modules that define a
constant of type `Tamalean.Spec.Theory _` it reaches and import, directly or not, nothing of
`Tamalean` but the specification (the value of a theory the model supplies, `with_theories`),
and nothing else of `Tamalean`.  The script prints each lemma that reaches further, with what it
reaches and the constants it leaves through, and fails (exit code 1) if there is one or if a
module has no such lemma (unless `--allow-empty`).
`scripts/guards/spec-closure-lemmas` runs it over the examples' `.spthy` theories.

Auxiliary constants (`f.match_1`, `f._proof_1`, `f.eq_def`, a structure's `casesOn`, a
field's `_autoParam`, …) are listed under the declaration they belong to.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean Meta System

namespace TamaleanGuards.SpecClosure

/-- The modules imported: the specification, and the libraries that hold what has not moved
into it yet. -/
def modules : Array Name := #[`Tamalean.Spec, `Tamalean.Metatheory]

/-- What the statements read, as the module doc says. -/
def roots : Array Name := #[
  `Tamalean.Spec.Model.Holds, `Tamalean.Spec.Model.Sat,
  `Tamalean.Spec.DYModel,
  `Tamalean.Spec.Theories.DHGroup.theory, `Tamalean.Spec.Theories.DHModule.theory,
  `Tamalean.Spec.Theories.Xor.theory, `Tamalean.Spec.Theories.Multiset.theory,
  `Tamalean.Spec.Theories.Hashing.theory,
  `Tamalean.Spec.Theories.SymmetricEncryption.theory,
  `Tamalean.Spec.Theories.AsymmetricEncryption.theory,
  `Tamalean.Spec.Theories.Signing.theory,
  `Tamalean.Spec.Theories.RevealingSigning.theory,
  `Tamalean.Spec.Theories.Pairing.theory]

/-- The names of the engine's split attacker that no module of the specification declares, nor
a name below them. -/
def engineOnly : Array Name :=
  #[`Tamalean.Engine.GRuleRegistry, `Tamalean.Engine.GRuleRegistry.textbook,
    `Tamalean.Engine.ModuloTheory]

/-- The type of `ty`'s values is `Decidable p`, under binders. -/
def isDecidableType (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ b => return (← whnfR b).isAppOf ``Decidable

/-- `e` with every argument of type `Decidable …` (or `DecidableEq α`, …) replaced by `()`: what
the value means without its decision procedures. -/
def eraseDecidable (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    unless e.isApp do return .continue
    let f := e.getAppFn
    let args := e.getAppArgs
    let some fty ← (try some <$> inferType f catch _ => pure none) | return .continue
    let mut ty := fty
    let mut args' := args
    let mut changed := false
    for i in [0:args.size] do
      let .forallE _ d b _ ← (try whnf ty catch _ => pure (mkConst ``Unit)) | break
      if ← (try isDecidableType d catch _ => pure false) then
        args' := args'.set! i (mkConst ``Unit.unit)
        changed := true
      ty := b.instantiate1 args[i]!
    return .continue (if changed then some (mkAppN f args') else none))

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
    if let some v := ci.value? (allowOpaque := true) then
      out := out ++ (← (try eraseDecidable v catch _ => pure v)).getUsedConstants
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

/-- Whether every module of `Tamalean` that `m` imports, directly or not, is the
specification's or imports only such modules itself. -/
partial def importsSpecOnly (env : Environment) (m : Name) : Bool := Id.run do
  let some idx := env.getModuleIdx? m | return false
  env.header.moduleData[idx.toNat]!.imports.all fun i =>
    i.module.getRoot != `Tamalean || specFolder.isPrefixOf i.module || importsSpecOnly env i.module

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

/-- The lemmas `m` declares, as `--lemmas` reads them: a definition in a namespace `….Lemmas`
whose value is `model.Holds φ` or `model.Sat ψ`. -/
def lemmasOf (env : Environment) (m : Name) : Array Name := Id.run do
  let some idx := env.getModuleIdx? m | return #[]
  let mut out := #[]
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let some (.defnInfo d) := env.find? n | continue
    unless (match n.getPrefix with | .str _ "Lemmas" => true | _ => false) do continue
    let v := d.value.consumeMData
    if v.isAppOf `Tamalean.Spec.Model.Holds || v.isAppOf `Tamalean.Spec.Model.Sat then
      out := out.push n
  return out.qsort Name.lt

/-- `--lemmas`: each lemma of each module of `mods`, checked on its own, as the module doc
says. -/
def lemmasMain (mods : Array Name) (allowEmpty : Bool) : IO UInt32 := do
  let start ← IO.monoMsNow
  let env ← importModules ((#[specFolder] ++ mods).map ({ module := · })) {}
  let mut bad := 0
  let mut total := 0
  let mut empty := 0
  for m in mods do
    let ls := lemmasOf env m
    if ls.isEmpty then
      IO.println s!"spec closure: {m} declares no lemma of a model"
      empty := empty + 1
    for l in ls do
      total := total + 1
      let (reached, _) ← (closure #[l]).run' {} {} |>.toIO
        { fileName := "<SpecClosure>", fileMap := default, maxHeartbeats := 0 } { env }
      -- the modules of the theories' values the lemma reads, each importing only the specification
      let mut theories : NameSet := {}
      for n in reached do
        if let (some ci, some mn) := (env.find? n, moduleOf env n) then
          if ci.type.getForallBody.isAppOf `Tamalean.Spec.Theory && importsSpecOnly env mn then
            theories := theories.insert mn
      let inside := fun (mn : Name) => specFolder.isPrefixOf mn || mn == m || theories.contains mn
      let mut outside : NameSet := {}
      for n in reached do
        let some mn := moduleOf env n | continue
        unless mn.getRoot == `Tamalean do continue
        if inside mn then continue
        outside := outside.insert (owner n)
      unless outside.isEmpty do
        bad := bad + 1
        let names := outside.toArray.qsort Name.lt
        -- where the closure leaves: a reached constant of the specification or the module that
        -- names one outside them
        let isOut := fun (n : Name) => match moduleOf env n with
          | some mn => mn.getRoot == `Tamalean && !inside mn
          | none => false
        let mut via : NameSet := {}
        for n in reached do
          if isOut n then continue
          let (es, _) ← (edges n).run' {} {} |>.toIO
            { fileName := "<SpecClosure>", fileMap := default, maxHeartbeats := 0 } { env }
          if es.any isOut then via := via.insert (owner n)
        IO.println s!"{l} ({m}) reaches {names.size} declarations outside Tamalean/Spec/, its \
          module and its theories': {", ".intercalate (names.toList.map toString)}; through \
          {", ".intercalate ((via.toArray.qsort Name.lt).toList.map toString)}"
  let ms := (← IO.monoMsNow) - start
  IO.println s!"spec closure: {total} lemmas of models in {mods.size} modules, {bad} reaching \
    outside Tamalean/Spec/, their module and their theories'; {empty} modules without a lemma \
    ({ms / 1000}.{(ms % 1000) / 100} s)"
  return if bad > 0 || (empty > 0 && !allowEmpty) || mods.isEmpty then 1 else 0

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let strict := args.contains "--strict"
  let rec option (flag : String) : List String → List Name
    | f :: n :: rest => if f == flag then n.toName :: option flag rest else option flag (n :: rest)
    | _ => []
  initSearchPath (← findSysroot)
  if args.contains "--lemmas" then
    return ← lemmasMain (option "--module" args).toArray (args.contains "--allow-empty")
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
