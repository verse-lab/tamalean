import Tamalean.Core.Search.Completeness
import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The completeness statements and their gaps

`Tamalean/Core/Search/Completeness.lean` states that a solved leaf of the search yields an attack
(`SearchReachable.attack_of_solved`) and that every other leaf the search leaves open has a move
(`SearchReachable.move_of_unsolved`), each proved from a structure of hypotheses, one for each
known gap (`SolvedGaps`, `ProgressGaps`).  This file checks

* that the statements use the standard axioms only: the gaps are hypotheses, and nothing else is
  assumed;
* that the fragment they are stated for is not empty: MinimalPSK
  (`Tamalean/Examples/Minimal/MinimalPSK.lean`), with the data of its criteria, is in it
  (`SolvedCheckFragment.of_builtin`), its default sources record their attacker steps, the
  requirement `SearchReachable.attack_of_solved` takes (`StepRecordingSources`), they are
  exact, a requirement `SearchReachable.move_of_unsolved` takes (`ExactSources`), only
  `isend` concludes `In` and only `fr` concludes `Fr` in its registry, two others
  (`inOnlyFromSendB`, `frFromFreshB`), and the data of its criteria has no source table, whose
  leaves would have to record no step loosely but a construction (`TableLooseSteps`);
* that the leaves of a search that starts without a destructor apply none
  (`SearchReachable.noDestructor`), with the standard axioms, for MinimalPSK's default sources,
  which keep a context without destructors (`DestructorFreeSources`), and its empty source table
  (`TableNoDestructor`);
* that a lemma that applies a destructor is outside the fragment: the context its search starts
  from fails the check the statements ask of it (`Ctx.constructorOnlyB`), while the model's
  registry passes its own (`constructorOnlyB`, `sidesConstructorOnlyB`), and so does the seed of
  a lemma without a destructor over the same model;
* how many gaps each structure has, and that every one is marked: its docstring starts with
  `TODO (completeness gap):`.  `LIMITATIONS.md` lists them (§6.1), with the same counts; a gap
  that is proved and removed changes the count here.
-/

namespace Tamalean.Test.Search.Completeness

open Lean Tamalean.Core.Refutation.Search

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.attack_of_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.attack_of_solved

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.not_holds_of_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.not_holds_of_solved

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.move_of_unsolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.move_of_unsolved

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.noDestructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.noDestructor

/-- **MinimalPSK is in the fragment**: a model without an equational builtin, with the four
built-in criteria. -/
example : SolvedCheckFragment Tamalean.Examples.Minimal.MinimalPSK.registry
    (Tamalean.Core.HasRedundancyCriteria.criteria
      (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).checkerData
    [Tamalean.Examples.Minimal.MinimalPSK.registryPairingHead]
    (some Tamalean.Examples.Minimal.MinimalPSK.registryFreshNames)
    (some Tamalean.Examples.Minimal.MinimalPSK.registryDeconstructionFirst) :=
  SolvedCheckFragment.of_builtin Tamalean.Examples.Minimal.MinimalPSK.registry_mergeFacts _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp)

/-- **MinimalPSK's registry has only `isend` conclude `In`, and only `fr` conclude `Fr`**, the
evidence `SearchReachable.move_of_unsolved` takes. -/
example : Tamalean.Examples.Minimal.MinimalPSK.registry.inOnlyFromSendB = true ∧
    Tamalean.Examples.Minimal.MinimalPSK.registry.frFromFreshB = true := by
  decide +kernel

open Tamalean.Examples.Minimal.MinimalPSK in
/-- **MinimalPSK's default sources record their attacker steps**: the instance the frontend
registers for the sources it derives. -/
example : Tamalean.Core.StepRecordingSources
    (Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural registry axioms
      [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
      ([Fun.senc] : List Fun) rfl registry_sourcesCheck) :=
  inferInstance

open Tamalean.Examples.Minimal.MinimalPSK in
/-- **MinimalPSK's default sources are exact**: the instance the frontend registers for the
sources it derives. -/
example : Tamalean.Core.ExactSources
    (Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural registry axioms
      [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
      ([Fun.senc] : List Fun) rfl registry_sourcesCheck) :=
  inferInstance

open Tamalean.Examples.Minimal.MinimalPSK in
/-- **MinimalPSK's default sources keep a context without destructors**: the instance the
frontend registers for the sources it derives, which the invariant that the leaves of a search
apply no destructor takes (`SearchReachable.noDestructor`). -/
example : Tamalean.Core.DestructorFreeSources
    (Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural registry axioms
      [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
      ([Fun.senc] : List Fun) rfl registry_sourcesCheck) :=
  inferInstance

/-- An empty source table has no leaf, so none that applies a destructor
(`TableNoDestructor`). -/
example : TableNoDestructor (Tamalean.Core.HasRedundancyCriteria.criteria
    (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).checkerData.table :=
  fun _ h => nomatch h

/-- **MinimalPSK's criteria data has no source table**: its leaves record no step loosely but a
construction (`TableLooseSteps`), the requirement `SearchReachable.move_of_unsolved` takes of a
table. -/
example : TableLooseSteps (Tamalean.Core.HasRedundancyCriteria.criteria
    (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).checkerData.table :=
  fun _ h => nomatch h

/-! ## A lemma that applies a destructor is outside the fragment -/

open Tamalean.Core Tamalean.Core.Frontend

/-! One rule, whose two actions log the message it receives. -/
tamarin_theory FstLemma

rule R:
  [ In(z) ] --[ A(z), B(z) ]-> [ ]

end

open Lean Meta Elab Tactic Tamalean.Core.Refutation.Interactive
  Tamalean.Core.Refutation.Checker in
/-- `seed_in_scope` reports, as an error, whether the context of the current refutation goal
applies no destructor (`Ctx.constructorOnlyB`), the check the completeness statements ask of the
context their search starts from. -/
elab "seed_in_scope" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (_, _, _, ctx) ← parseInteractiveGoal g
    throwError m!"Ctx.constructorOnlyB: {← kernelWhnf (← mkAppM ``Ctx.constructorOnlyB #[ctx])}"

/-- The model's registry is in the fragment: no rule applies a destructor. -/
example : FstLemma.registry.constructorOnlyB = true ∧
    FstLemma.registry.sidesConstructorOnlyB = true := by
  decide +kernel

/-! **A lemma that applies `fst` is outside the fragment**: its seed puts `fst(x)` into an
observation, which a later definition makes `fst(⟨?1, ?2⟩)`, a term that is no normal form, and on
which `certify` gets stuck. -/

/-- error: Ctx.constructorOnlyB: false -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = ⟨a, b⟩ ==> not (a = a)) := by
  refute_enter
  seed_in_scope

/-! The same lemma without the pair, its first element written as itself, is in the fragment. -/

/-- error: Ctx.constructorOnlyB: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i & B(a) @ #i ==> not (a = a)) := by
  refute_enter
  seed_in_scope

/-- The fields of the structure `n`, and how many of them are marked as a gap: their docstring
starts with `TODO (completeness gap):`. -/
def markedFields (n : Name) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let fields := getStructureFields env n
  let marked ← fields.filterM fun f => do
    return ((← findDocString? env (n ++ f)).getD "").startsWith "TODO (completeness gap):"
  return (fields.size, marked.size)

/-- info: (6, 6) -/
#guard_msgs in
#eval markedFields ``SolvedGaps

/-- info: (25, 25) -/
#guard_msgs in
#eval markedFields ``ProgressGaps

end Tamalean.Test.Search.Completeness
