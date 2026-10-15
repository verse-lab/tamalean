import Tamalean.Core.Search.Completeness
import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The completeness statements and their gaps

`Tamalean/Core/Search/Completeness.lean` states that a solved leaf of the search yields an attack
(`SearchReachable.attack_of_solved`) and that every other leaf the search leaves open has a move
(`SearchReachable.move_of_unsolved`), on a model and a seed of the scope (`Scope`), each proved
from structures of hypotheses, one for each known gap.  This file checks

* that the statements, and the reachability they rest on, use the standard axioms only: the gaps
  are hypotheses, and nothing else is assumed;
* that the scope is not empty: MinimalPSK (`Tamalean/Examples/Minimal/MinimalPSK.lean`), with the
  data of its criteria and its default sources, meets the model's part (`ModelScope`), but for
  the requirement that its sources keep a context without destructors
  (`DestructorFreeSources`), whose instance for the derived sources is not proved yet; and the
  seed of one of its lemmas meets the seed's part (`SeedScope`);
* that a lemma that applies a destructor, or mentions `KU`, is outside the scope: its seed fails
  the check the scope asks of it, while a lemma without either, over the same model, passes;
* how many gaps each structure has, and that every one is marked: its docstring starts with
  `TODO (completeness gap):`.  `LIMITATIONS.md` lists them (§6.1), with the same counts; a gap
  that is proved and removed changes the count here.
-/

namespace Tamalean.Test.Search.Completeness

open Lean Tamalean.Core Tamalean.Core.Refutation.Search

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
info: 'Tamalean.Core.Refutation.Search.SearchReachable.reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.reached

/--
info: 'Tamalean.Core.Refutation.Search.checkLeafPlan_reached' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_reached

/-! ## MinimalPSK is in the scope -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- MinimalPSK's default sources, as the frontend derives them. -/
private abbrev refs := RegistrySources.derivedDefaultSourcesStructural registry axioms
  [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
  ([Fun.senc] : List Fun) rfl registry_sourcesCheck

/-- The data of MinimalPSK's criteria: the four built-in ones. -/
private abbrev D := (HasRedundancyCriteria.criteria (registry := registry)).checkerData

/-- **MinimalPSK's model is in the scope**, given that its default sources keep a context
without destructors: a structural carrier without tables of variants or groups, rules without
destructors, the attacker's rules, the four built-in criteria with their forbidden patterns,
exact sources, and no source table. -/
example (h : DestructorFreeSources refs) :
    ModelScope registry refs D [registryPairingHead] (some registryFreshNames)
      (some registryDeconstructionFirst) where
  theory := by decide +kernel
  rules := by decide +kernel
  attacker := by decide +kernel
  inFromSend := by decide +kernel
  frFromFresh := by decide +kernel
  criteria := CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)
  sources := ⟨inferInstance, h⟩
  table := ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩

end MinimalPSK

/-! ## The seed's part of the scope, decided on a lemma's seed -/

open Lean Meta Elab Tactic Tamalean.Core.Refutation.Interactive
  Tamalean.Core.Refutation.Checker in
/-- `seed_in_scope` reports, as an error, the checks the scope asks of the context of the
current refutation goal (`SeedScope`): it records every step as a node (`Ctx.noRuleB`), applies
no destructor (`Ctx.constructorOnlyB`), and its universals are guarded by actions other than
`KU` and `Fresh` (`Ctx.guardedUniversalsB`). -/
elab "seed_in_scope" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (_, _, _, ctx) ← parseInteractiveGoal g
    let noRule ← kernelWhnf (← mkAppM ``Ctx.noRuleB #[ctx])
    let noDestructor ← kernelWhnf (← mkAppM ``Ctx.constructorOnlyB #[ctx])
    let guarded ← kernelWhnf (← mkAppM ``Ctx.guardedUniversalsB #[ctx])
    throwError m!"noRule: {noRule}, noDestructor: {noDestructor}, guarded: {guarded}"

/-- error: noRule: true, noDestructor: true, guarded: true -/
#guard_msgs in
example : Tamalean.Examples.Minimal.Properties.nonceSecrecyProperty := by
  refute_enter
  seed_in_scope

/-! ## Lemmas outside the scope -/

open Tamalean.Core.Frontend

/-! One rule, whose two actions log the message it receives. -/
tamarin_theory FstLemma

rule R:
  [ In(z) ] --[ A(z), B(z) ]-> [ ]

end

/-- The model's registry has no rule that applies a destructor. -/
example : FstLemma.registry.constructorOnlyB = true ∧
    FstLemma.registry.sidesConstructorOnlyB = true := by
  decide +kernel

/-! **A lemma that applies `fst` is outside the scope**: its seed puts `fst(x)` into an
observation, which a later definition makes `fst(⟨?1, ?2⟩)`, a term that is no normal form, and on
which `certify` gets stuck. -/

/-- error: noRule: true, noDestructor: false, guarded: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = ⟨a, b⟩ ==> not (a = a)) := by
  refute_enter
  seed_in_scope

/-! The same lemma without the pair, its first element written as itself, is in the scope. -/

/-- error: noRule: true, noDestructor: true, guarded: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i & B(a) @ #i ==> not (a = a)) := by
  refute_enter
  seed_in_scope

/-! **A lemma whose negation has a universal guarded by `KU` is outside the scope**: the check
does not decide such a universal. -/

/-- error: noRule: true, noDestructor: true, guarded: false -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i ==> Ex #j. KU(a) @ #j) := by
  refute_enter
  seed_in_scope

/-! ## The gaps -/

/-- The fields of the structure `n`, and how many of them are marked as a gap: their docstring
starts with `TODO (completeness gap):`. -/
def markedFields (n : Name) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let fields := getStructureFields env n
  let marked ← fields.filterM fun f => do
    return ((← findDocString? env (n ++ f)).getD "").startsWith "TODO (completeness gap):"
  return (fields.size, marked.size)

/-- info: (8, 8) -/
#guard_msgs in
#eval markedFields ``OpenConjuncts

/-- info: (7, 7) -/
#guard_msgs in
#eval markedFields ``ConstructionGaps

/-- info: (1, 1) -/
#guard_msgs in
#eval markedFields ``EvaluatorGap

/-- info: (4, 4) -/
#guard_msgs in
#eval markedFields ``EquationMoves

/-- info: (4, 4) -/
#guard_msgs in
#eval markedFields ``GraphMoves

/-- info: (14, 14) -/
#guard_msgs in
#eval markedFields ``GoalMoves

/-- info: (4, 4) -/
#guard_msgs in
#eval markedFields ``NormalFormMoves

/-- info: (1, 1) -/
#guard_msgs in
#eval markedFields ``AssemblyMoves

end Tamalean.Test.Search.Completeness
