import Tamalean.Core.Search.Completeness
import Tamalean.Examples.Minimal.Properties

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

/-- **MinimalPSK is in the fragment**: a model without an equational builtin, with the four
built-in criteria. -/
example : SolvedCheckFragment Tamalean.Examples.Minimal.MinimalPSK.registry
    (Tamalean.Core.HasRedundancyCriteria.criteria
      (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).checkerData
    [Tamalean.Examples.Minimal.MinimalPSK.registryPairingHead]
    (some Tamalean.Examples.Minimal.MinimalPSK.registryFreshNames)
    (some Tamalean.Examples.Minimal.MinimalPSK.registryDeconstructionFirst) :=
  SolvedCheckFragment.of_builtin Tamalean.Examples.Minimal.MinimalPSK.registry_mergeFacts _ _
    (by decide +kernel) (by simp)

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

/-- **MinimalPSK's criteria data has no source table**: its leaves record no step loosely but a
construction (`TableLooseSteps`), the requirement `SearchReachable.move_of_unsolved` takes of a
table. -/
example : TableLooseSteps (Tamalean.Core.HasRedundancyCriteria.criteria
    (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).checkerData.table :=
  fun _ h => nomatch h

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
