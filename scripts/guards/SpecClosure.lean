import Lean

/-!
# What the trusted specification reaches

Run from the repository root, after `lake build`:

    lake env lean --run scripts/guards/SpecClosure.lean [--strict] [--root NAME]… [--module M]…

The trusted specification (`Tamalean/Spec/`) is what a reader checks by hand to trust a theorem.
This script checks that it is closed: that what a lemma's statement means depends on nothing
outside it.  From the statements (`roots`: `ModuloTheory.Holds` and the other statements, the
textbook attacker's registry and its equations, rule validity, the formulas, the theories'
equations) it walks to every constant their meaning depends on:

* the constants in the type of every constant it reaches;
* those in the value of every definition, but a proof's or a `Decidable` instance's (a proof
  cannot change what a proposition means, and any two decisions of one proposition agree);
* the constructors of every inductive type, those of a proposition too.

It prints the constants of `Tamalean` it reaches outside `Tamalean/Spec/`, by module, and their
number.  Lean's and Mathlib's constants are not listed: the specification may use them.

It reports and exits 0, while the definitions are still moving into `Tamalean/Spec/`.  With
`--strict` it fails (exit code 1) when it reaches a constant of `Tamalean` outside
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

/-- The statements, and what they are about.  The textbook attacker's `ModuloTheory` instance is
found by its type, not by its name. -/
def roots : Array Name := #[
  `Tamalean.Core.ModuloTheory, `Tamalean.Core.ModuloTheory.Holds,
  `Tamalean.Core.ModuloTheory.Sat, `Tamalean.Core.ModuloTheory.HoldsUnder,
  `Tamalean.Core.ModuloTheory.SatUnder, `Tamalean.Core.GRuleRegistry.textbook,
  `Tamalean.Core.GProtocolRule.valid, `Tamalean.Core.GLawfulProtocolRule,
  `Tamalean.Core.GTermPattern.subst, `Tamalean.Core.GFactPattern.subst,
  `Tamalean.Core.GActionPattern.subst, `Tamalean.Core.GTermCondition.subst,
  `Tamalean.Core.TraceFormula, `Tamalean.Core.VarSort,
  `Tamalean.Core.AC.ACSpec.equations, `Tamalean.Core.AC.acSpec₁,
  `Tamalean.Theories.Xor.xorEqs, `Tamalean.Theories.DHGroup.eqs,
  `Tamalean.Theories.DHMonoid.eqs, `Tamalean.Theories.DHRing.eqs,
  `Tamalean.Theories.DHModule.eqs, `Tamalean.Theories.ExpRing.eqs]

/-- The instances of `ModuloTheory` for `GRuleRegistry.textbook`: the textbook attacker's
equations, whatever the instance's name. -/
def textbookInstances (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    let t := ci.type.getForallBody
    if t.isAppOf `Tamalean.Core.ModuloTheory &&
        t.getAppArgs.any (·.isAppOf `Tamalean.Core.GRuleRegistry.textbook) then
      out := out.push n
  return out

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
`f._unsafe_rec`, `T` for `T.casesOn`, `T.noConfusion`, …; private names by their user name. -/
partial def owner (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  match n with
  | .str p s =>
    let aux := ["_sunfold", "_unsafe_rec", "eq_def", "brecOn", "below", "ibelow", "binductionOn",
      "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx",
      "sizeOf_spec", "inj", "injEq", "_default", "_autoParam", "_f", "go"]
    let auxPrefix := ["match_", "proof_", "_proof_", "eq_", "_cstage", "_sparseCasesOn_",
      "below_", "rec_", "brecOn_"]
    if aux.contains s || auxPrefix.any (s.startsWith ·) then owner p
    else n
  | _ => n

def moduleOf (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?

def specFolder : Name := `Tamalean.Spec

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let strict := args.contains "--strict"
  let rec option (flag : String) : List String → List Name
    | f :: n :: rest => if f == flag then n.toName :: option flag rest else option flag (n :: rest)
    | _ => []
  initSearchPath (← findSysroot)
  let env ← importModules ((modules ++ (option "--module" args).toArray).map ({ module := · })) {}
  let wanted := roots ++ (option "--root" args).toArray
  let missing := wanted.filter (!env.contains ·)
  let instances := textbookInstances env
  let start' := wanted.filter env.contains ++ instances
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
    {inSpec} in Tamalean/Spec/; outside it, {outside} declarations in {mods.size} modules \
    ({ms / 1000}.{(ms % 1000) / 100} s){if strict then "" else "; report only"}"
  return if strict && (outside > 0 || !missing.isEmpty) then 1 else 0

end TamaleanGuards.SpecClosure

def main (args : List String) : IO UInt32 := TamaleanGuards.SpecClosure.main args
