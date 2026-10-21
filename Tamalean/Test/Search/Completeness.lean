import Tamalean.Core.Search.Completeness
import Tamalean.Examples.Minimal.Properties
import Tamalean.Examples.DH.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The completeness statements and their gaps

`Tamalean/Core/Search/Completeness.lean` states that a solved leaf of the search yields an attack
(`SearchReachable.attack_of_solved`, and whatever the criteria,
`SearchReachable.attack_of_solved_anyCriteria`), that every other leaf the search leaves open
has a move (`SearchReachable.move_of_unsolved`), and so that the search is never stuck
(`synthPlanE_never_stuck`), and that `certify`'s answer is a plan, a trace the kernel's check
accepts, or a failure only where the fuel ran out (`certifyData_never_stuck`), on a model and a
seed of the scope (`Scope`), each proved from structures of hypotheses, one for each known gap.  This file checks

* that the statements, the reachability they rest on, the conjuncts of the invariant proved over
  it, and the search's steps as its model's (`synthPlanE_leaves`, `synthPlanE_more_fuel`), use the
  standard axioms only: the gaps are hypotheses, and nothing else is assumed;
* that the scope is not empty: MinimalPSK (`Tamalean/Examples/Minimal/MinimalPSK.lean`), with the
  data of its criteria and its default sources, meets the model's part (`ModelScope`): its
  sources are exact, record their attacker steps, keep a context without destructors, its names
  without a prime and its concrete terms names (`ExactSources`, `StepRecordingSources`,
  `DestructorFreeSources`, `PrimeFreeSources`, `NamesOnlySources`, the instances the frontend
  registers); its criteria meet the criteria's part (`CriteriaScope`), and the same data with
  the search's substitution off, for measurements, do not; and the seed of one of its lemmas
  meets the seed's part (`SeedScope`);
* that a lemma that applies a destructor, mentions `KU`, has an existential without a guard
  the witness evaluator reads, or a name with a prime, is outside the scope: its seed fails the
  check the scope asks of it, while a lemma without any of these, over the same model, passes;
  and so is a seed, written by hand, that writes a compound term as one concrete term;
* that the Diffie–Hellman example (`Tamalean/Examples/DH`), outside the scope by its carrier, has
  no name with a prime and only names as concrete terms in its rules and in the seed of one of its
  lemmas;
* that a true lemma whose negation has `⊥` among its parts, which is in the scope, is proved:
  the search closes `⊥` by its instance with no binding;
* that MinimalPSK's nonce secrecy is a lemma of the scope of the statement about the lemma
  (`LemmaScope`, `certify_never_stuck`), which asks of the lemma checks the kernel decides;
* that a closed lemma whose time point has no guard has a seed with a negated action at a slot
  that nothing guards, which the lemma's scope excludes, and that the lemma's scope still admits a
  negated action at a slot that only a disjunction guards (`GoalMoves.negatedLogged`);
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
info: 'Tamalean.Core.Refutation.Search.SearchReachable.attack_of_solved_anyCriteria' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.attack_of_solved_anyCriteria

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.not_holds_of_solved_anyCriteria' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.not_holds_of_solved_anyCriteria

/--
info: 'Tamalean.Core.Witness.not_holdsNonRedundant_of_check_of_bridgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Witness.not_holdsNonRedundant_of_check_of_bridgeable

/--
info: 'Tamalean.Core.Witness.satNonRedundant_of_check_of_bridgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Witness.satNonRedundant_of_check_of_bridgeable

/--
info: 'Tamalean.Core.Witness.eliminate_of_check_of_bridgeable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.eliminate_of_check_of_bridgeable

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.move_of_unsolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.move_of_unsolved

/--
info: 'Tamalean.Core.Refutation.Search.synthPlanE_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_never_stuck

/--
info: 'Tamalean.Core.Refutation.Search.synthPlanE_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_leaves

/--
info: 'Tamalean.Core.Refutation.Search.synthPlanE_fuel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_fuel_le

/--
info: 'Tamalean.Core.Refutation.Search.synthPlanE_more_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_more_fuel

/--
info: 'Tamalean.Core.Refutation.Search.certifyData_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certifyData_never_stuck

/--
info: 'Tamalean.Core.Refutation.Search.certify_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certify_never_stuck

/--
info: 'Tamalean.Core.Refutation.Search.EvaluatorGap.of_certifySeed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EvaluatorGap.of_certifySeed

/--
info: 'Tamalean.Core.Refutation.Seed.seedOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.Seed.seedOf_spec

/--
info: 'Tamalean.Core.Refutation.Search.synthPlanE_leafPlanData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_leafPlanData

/--
info: 'Tamalean.Core.Refutation.Search.certifyData_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certifyData_trace

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.certificate

/--
info: 'Tamalean.Core.Refutation.SolvedForm.certificateOf_derivation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.certificateOf_derivation

/--
info: 'Tamalean.Core.Refutation.Search.leafFailure_ne_inexact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafFailure_ne_inexact

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_eager

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_notBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_notBefore

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_actionWithoutStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_actionWithoutStep

/--
info: 'Tamalean.Core.Refutation.Search.accept_solveAction_table' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms accept_solveAction_table

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_unsplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_unsplit

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_unmerged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_unmerged

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_unordered

/--
info: 'Tamalean.Core.Refutation.Search.leafCloses_of_kuBeforeKD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafCloses_of_kuBeforeKD

/--
info: 'Tamalean.Core.Refutation.Search.cyclicOrder_of_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyclicOrder_of_cycle

/--
info: 'Tamalean.Core.Refutation.Search.sort_of_firstFailure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sort_of_firstFailure

/--
info: 'Tamalean.Core.Refutation.Search.leafCloses_of_sort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafCloses_of_sort

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_freshTwice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_freshTwice

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_freshGenerated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_freshGenerated

/--
info: 'Tamalean.Core.Refutation.Search.freshTwice_takesOrGenerates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms freshTwice_takesOrGenerates

/--
info: 'Tamalean.Core.Refutation.Search.not_equation_of_noMove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_equation_of_noMove

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_foreignAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_foreignAction

/--
info: 'Tamalean.Core.Refutation.Search.hasMove_of_twoRules' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_twoRules

/--
info: 'Tamalean.Core.Refutation.Checker.resolveN_ctxDefs_resolveN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.Checker.resolveN_ctxDefs_resolveN

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.reached

/--
info: 'Tamalean.Core.Refutation.Search.checkLeafPlan_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_reached

/--
info: 'Tamalean.Core.Refutation.Search.Reached.noRule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.noRule

/--
info: 'Tamalean.Core.Refutation.Search.Reached.noDestructor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.noDestructor

/--
info: 'Tamalean.Core.Refutation.Search.Reached.noNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.noNormalForm

/--
info: 'Tamalean.Core.Refutation.Search.Reached.nodesOfRegistry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.nodesOfRegistry

/--
info: 'Tamalean.Core.Refutation.Search.Reached.sidesRecorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.sidesRecorded

/--
info: 'Tamalean.Core.Refutation.Search.Reached.guardedUniversals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.guardedUniversals

/--
info: 'Tamalean.Core.Refutation.Search.leafFailure_ne_reducible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafFailure_ne_reducible

/--
info: 'Tamalean.Core.Refutation.Search.leafFailure_ne_unrecordedGuard' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms leafFailure_ne_unrecordedGuard

/--
info: 'Tamalean.Core.Refutation.Search.FormulaMoves.acceptedMoves_ne_nil_of_saturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.acceptedMoves_ne_nil_of_saturation

/--
info: 'Tamalean.Core.Refutation.Search.FormulaMoves.saturationMove?_isSome_of_uninstantiated' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.saturationMove?_isSome_of_uninstantiated

/--
info: 'Tamalean.Core.Refutation.Search.FormulaMoves.acceptedMoves_ne_nil_of_unopened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.acceptedMoves_ne_nil_of_unopened

/--
info: 'Tamalean.Core.Refutation.Search.FormulaMoves.acceptedMoves_ne_nil_of_falsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.acceptedMoves_ne_nil_of_falsum

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_unopened_msg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_unopened_msg

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_not_openedIn_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_not_openedIn_any

/--
info: 'Tamalean.Core.Refutation.Search.not_unrestatedFresh_of_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_unrestatedFresh_of_eager

/--
info: 'Tamalean.Core.Refutation.Search.substitutionMove?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms substitutionMove?_isSome

/--
info: 'Tamalean.Core.Refutation.Search.substitute_placed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms substitute_placed

/--
info: 'Tamalean.Core.Refutation.Search.normalize_placed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms normalize_placed

/--
info: 'Tamalean.Core.Refutation.SolvedForm.evalT_exM_of_term_instance' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.evalT_exM_of_term_instance

/--
info: 'Tamalean.Core.Refutation.Search.Reached.bindersOccur' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.bindersOccur

/--
info: 'Tamalean.Core.Refutation.Search.Reached.bindersIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.bindersIn

/--
info: 'Tamalean.Core.Refutation.Search.Reached.edgesUnified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.edgesUnified

/--
info: 'Tamalean.Core.Refutation.Search.Reached.actionsUnified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.actionsUnified

/--
info: 'Tamalean.Core.Refutation.Search.Reached.chainStarts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.chainStarts

/--
info: 'Tamalean.Core.Refutation.Search.Reached.chainsAtKD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.chainsAtKD

/--
info: 'Tamalean.Core.Refutation.Search.chainAtKD_of_leafCloses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chainAtKD_of_leafCloses

/--
info: 'Tamalean.Core.Refutation.Search.Reached.consumptionsTied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.consumptionsTied

/--
info: 'Tamalean.Core.Refutation.Search.Reached.namesUnprimed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.namesUnprimed

/--
info: 'Tamalean.Core.Refutation.Search.SearchNames.dun_of_mem_acceptedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchNames.dun_of_mem_acceptedMoves

/--
info: 'Tamalean.Core.Refutation.Search.SearchNamesUnprimed.of_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchNamesUnprimed.of_scope

/--
info: 'Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_primeFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RegistrySources.derivedDefaultSourcesStructural_primeFree

/--
info: 'Tamalean.Core.Refutation.Search.Reached.namesOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.namesOnly

/--
info: 'Tamalean.Core.Refutation.Search.Reached.takersCover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.takersCover

/--
info: 'Tamalean.Core.Refutation.Search.SearchNames.dno_of_mem_acceptedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchNames.dno_of_mem_acceptedMoves

/--
info: 'Tamalean.Core.Refutation.Search.SearchNamesOnly.of_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SearchNamesOnly.of_scope

/--
info: 'Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_namesOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RegistrySources.derivedDefaultSourcesStructural_namesOnly

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.factsPlaced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.factsPlaced

/--
info: 'Tamalean.Core.Refutation.Search.QuietWalk.instanceOK_of_mem_rankedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuietWalk.instanceOK_of_mem_rankedMoves

/--
info: 'Tamalean.Core.Refutation.Search.notOfStepLeft_of_leafFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms notOfStepLeft_of_leafFailure

/--
info: 'Tamalean.Core.Refutation.Search.kd_mem_coerce_premises' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms kd_mem_coerce_premises

/--
info: 'Tamalean.Core.Refutation.Search.SentSlot.mono' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms SentSlot.mono

/--
info: 'Tamalean.Core.Refutation.Search.Reached.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.invariant

/--
info: 'Tamalean.Core.Refutation.Search.Reached.decidedFormulas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.decidedFormulas

/--
info: 'Tamalean.Core.Refutation.Search.Reached.holds_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.holds_seed

/--
info: 'Tamalean.Core.Refutation.Search.TableScope.reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TableScope.reached

/--
info: 'Tamalean.Core.Refutation.Search.eval_resolveN_of_unifies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms eval_resolveN_of_unifies

/--
info: 'Tamalean.Core.Refutation.SolvedForm.edgesJoin_of_edgesUnified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.edgesJoin_of_edgesUnified

/--
info: 'Tamalean.Core.Refutation.SolvedForm.actionsObserved_of_actionsUnified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.actionsObserved_of_actionsUnified

/--
info: 'Tamalean.Core.Refutation.SolvedForm.sound_of_buildRealized' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.sound_of_buildRealized

/--
info: 'Tamalean.Core.Refutation.SolvedForm.nonRedundantB_of_buildRealized' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.nonRedundantB_of_buildRealized

/--
info: 'Tamalean.Core.Refutation.SolvedForm.instanceEquations_eq_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.instanceEquations_eq_nil

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.solvedBuilt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.solvedBuilt

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.placed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.placed

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.timed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.timed

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.states' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.states

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.edge_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.edge_lt

/--
info: 'Tamalean.Core.Refutation.Search.OpenReachable.layoutOrder_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OpenReachable.layoutOrder_lt

/--
info: 'Tamalean.Core.Refutation.Search.OpenReachable.layoutOrder_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OpenReachable.layoutOrder_edge

/--
info: 'Tamalean.Core.Refutation.SolvedForm.constructPlaced_of_placedInOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.constructPlaced_of_placedInOrder

/--
info: 'Tamalean.Core.Refutation.SolvedForm.leafFailure_ne_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.leafFailure_ne_assembly

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.providers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.providers

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.holdsB_chain_of_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_chain_of_edge

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.deconKdAt?_of_unfolding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.deconKdAt?_of_unfolding

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.holdsB_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_chain

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.holdsB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.edge_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.edge_facts

/--
info: 'Tamalean.Core.Refutation.SolvedForm.acceptedMoves_ne_nil_of_twoInstances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.acceptedMoves_ne_nil_of_twoInstances

/--
info: 'Tamalean.Core.Refutation.SolvedForm.leafFailure_ne_disequation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.leafFailure_ne_disequation

/--
info: 'Tamalean.Core.Refutation.SolvedForm.mem_of_notOfStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.mem_of_notOfStep

/--
info: 'Tamalean.Core.Refutation.SolvedForm.leafFailure_ne_notOfStep_of_ofNodeAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.leafFailure_ne_notOfStep_of_ofNodeAt

/--
info: 'Tamalean.Core.Refutation.SolvedForm.notOfStepUnanswered_of_leafFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.notOfStepUnanswered_of_leafFailure

/--
info: 'Tamalean.Core.Refutation.SolvedForm.openContra_of_negatedLogged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.openContra_of_negatedLogged

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_eq_rankedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_eq_rankedMoves

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_openChainAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_openChainAt

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_unsupplied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_unsupplied

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_supplyMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_supplyMoves

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.headPosition_of_leafCloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.headPosition_of_leafCloses

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_actionMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_actionMoves

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_explainMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_explainMoves

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_unexplainedKD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_unexplainedKD

/--
info: 'Tamalean.Core.Refutation.Search.kdPlaced_of_leafFailure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms kdPlaced_of_leafFailure

/--
info: 'Tamalean.Core.Refutation.Search.SearchReachable.certificate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.certificate_eq

/--
info: 'Tamalean.Core.Refutation.Search.sourcesAddSlots_of_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sourcesAddSlots_of_scope

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.chasedLast_of_stepConcluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.chasedLast_of_stepConcluded

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_unexplained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_unexplained

/--
info: 'Tamalean.Core.Refutation.Search.kuPlaced_of_leafFailure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kuPlaced_of_leafFailure

/--
info: 'Tamalean.Core.Refutation.Search.chainWaitsAt?_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chainWaitsAt?_eq_none

/--
info: 'Tamalean.Core.Refutation.SolvedForm.providersB_providersD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.providersB_providersD

/--
info: 'Tamalean.Core.Refutation.SolvedForm.providersD_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.providersD_sound

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.providersB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.providersB

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.formulas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.formulas

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.holdsB_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_equation

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_formulas

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_universal

/--
info: 'Tamalean.Core.Refutation.SolvedForm.evalT_guarded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.evalT_guarded

/--
info: 'Tamalean.Core.Refutation.SolvedForm.usefulInstance_eq_false' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.usefulInstance_eq_false

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.matchRead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.matchRead

/--
info: 'Tamalean.Core.Refutation.SolvedForm.matchRead_of_guardsLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.matchRead_of_guardsLeft

/--
info: 'Tamalean.Core.Refutation.SolvedForm.eq_of_eval_openNames' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.eq_of_eval_openNames

/--
info: 'Tamalean.Core.Refutation.SolvedForm.matchTermPat_of_eval' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.matchTermPat_of_eval

/--
info: 'Tamalean.Core.Refutation.SolvedForm.realRun_of_observed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.realRun_of_observed

/--
info: 'Tamalean.Core.Refutation.SolvedForm.mem_matchEqGuards_of_guardedOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.mem_matchEqGuards_of_guardedOf

/--
info: 'Tamalean.Core.Refutation.SolvedForm.mem_matchEqGuards_of_bind' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.mem_matchEqGuards_of_bind

/--
info: 'Tamalean.Core.Refutation.SolvedForm.eqsBind_of_guardedOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.eqsBind_of_guardedOf

/--
info: 'Tamalean.Core.Refutation.SolvedForm.binders_of_guardedOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.binders_of_guardedOf

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.adjacent

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.ne_of_notTEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.ne_of_notTEq

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_disequation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_disequation

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_notAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_notAction

/--
info: 'Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_notAction_stepless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.SolvedBuilt.evalT_notAction_stepless

/--
info: 'Tamalean.Core.Refutation.SolvedForm.openNamesFaithful_of_unprimedNamesB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.openNamesFaithful_of_unprimedNamesB

/--
info: 'Tamalean.Core.Refutation.SolvedForm.publicName_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.publicName_injective

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.validTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.validTrace

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.evalT_formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.evalT_formulas

/--
info: 'Tamalean.Core.Refutation.Search.BuiltFromSolved.violates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.violates

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_backstop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_backstop

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance

/-! ## MinimalPSK is in the scope -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- MinimalPSK's default sources, as the frontend derives them. -/
private abbrev refs := RegistrySources.derivedDefaultSourcesStructural registry axioms
  [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
  ([Fun.senc] : List Fun) rfl registry_sourcesCheck

/-- The data of MinimalPSK's criteria: the four built-in ones. -/
private abbrev D := (HasRedundancyCriteria.criteria (registry := registry)).checkerData

/-- **MinimalPSK's model is in the scope**: a structural carrier without tables of variants or
groups, argument-wise at every constructor, rules without destructors whose side conditions are on
variables, the attacker's rules and the construction rule of every constructor, exact sources that
record the attacker steps of their derivations, keep a context without destructors, its names
without a prime and its concrete terms names (the instances the frontend registers), whose
last-resort schemas are of `KU`, no source table, symbol tables with every fact and action symbol,
no public name with a prime, and only names as concrete terms. -/
theorem modelScope : ModelScope registry refs D where
  theory := by decide +kernel
  rules := by decide +kernel
  attacker := by decide +kernel
  inFromSend := by decide +kernel
  kuConcluded := by decide +kernel
  frFromFresh := by decide +kernel
  sources := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  sides := by decide +kernel
  argwise := fun f => by cases f <;> decide +kernel
  lastResort := by decide +kernel
  table := TableScope.nil
  tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
  names := by decide +kernel
  namesOnly := by decide +kernel
  actionsAlone := by decide +kernel

/-- **MinimalPSK's criteria are in the scope**: the four built-in criteria, with their forbidden
patterns, and a search that substitutes definitions as soon as it has them. -/
theorem criteriaScope :
    CriteriaScope registry D [registryPairingHead] (some registryFreshNames)
      (some registryDeconstructionFirst) :=
  CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)

/-- The same data with the search's substitution of definitions off
(`tamalean.certifySubstitution false`, for measurements) are outside the criteria's part of the
scope (`CriteriaScope.eagerSubstitution`), a condition on the tool's configuration, not on the
model. -/
example : ¬CriteriaScope registry D.withoutEagerSubstitution [registryPairingHead]
    (some registryFreshNames) (some registryDeconstructionFirst) :=
  fun h => Bool.false_ne_true h.eagerSubstitution

/-- MinimalPSK's nonce secrecy (`Properties.nonceSecrecyProperty`), as a formula. -/
private def nonceSecrecy : TraceFormula protocolSig :=
  tamarinFormula
    All A B s #i.
    Secret(A, B, s) @ #i
      ==> not (Ex #j. K(s) @ #j)
        | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)

/-- **MinimalPSK's nonce secrecy is a lemma of the scope** of the statement about the lemma
(`LemmaScope`), with no reused lemma: the model's and the criteria's parts above, and the
lemma's, which the kernel decides: it is closed, its seed passes the checks of the seed's part of
the scope, and the witness evaluator decides its negation. -/
example : LemmaScope registry refs D nonceSecrecy [] [registryPairingHead]
    (some registryFreshNames) (some registryDeconstructionFirst) where
  model := modelScope
  criteria := criteriaScope
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel

end MinimalPSK

/-! ## The seed's part of the scope, decided on a lemma's seed -/

open Lean Meta Elab Tactic Tamalean.Core.Refutation.Interactive
  Tamalean.Core.Refutation.Checker in
/-- `seed_in_scope` reports, as an error, the checks the scope asks of the context of the
current refutation goal (`SeedScope`): it records every step as a node (`Ctx.noRuleB`), has no
constraint but formulas (`Ctx.formulasOnlyB`), applies no destructor (`Ctx.constructorOnlyB`),
its universals are guarded by actions other than `KU` and `Fresh` (`Ctx.guardedUniversalsB`),
its existentials are guarded as the witness evaluator decides them, with the registry's theory
(`Ctx.guardedExistentialsB`), and so are its universals (`Ctx.decidedUniversalsB`); every binder
of its formulas occurs in its body (`Ctx.bindersOccurB`); none of its public names has a prime
(`Ctx.unprimedNamesB`); and it writes names only as concrete terms (`Ctx.namesOnlyB`). -/
elab "seed_in_scope" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    let noRule ← kernelWhnf (← mkAppM ``Ctx.noRuleB #[ctx])
    let formulas ← kernelWhnf (← mkAppM ``Ctx.formulasOnlyB #[ctx])
    let noDestructor ← kernelWhnf (← mkAppM ``Ctx.constructorOnlyB #[ctx])
    let guarded ← kernelWhnf (← mkAppM ``Ctx.guardedUniversalsB #[ctx])
    let theory ← mkAppM ``GRuleRegistry.theory #[registry]
    let existentials ← kernelWhnf (← mkAppM ``Ctx.guardedExistentialsB #[theory, ctx])
    let universals ← kernelWhnf (← mkAppM ``Ctx.decidedUniversalsB #[theory, ctx])
    let binders ← kernelWhnf (← mkAppM ``Ctx.bindersOccurB #[ctx])
    let names ← kernelWhnf (← mkAppM ``Ctx.unprimedNamesB #[ctx])
    let namesOnly ← kernelWhnf (← mkAppM ``Ctx.namesOnlyB #[ctx])
    throwError m!"noRule: {noRule}, formulas: {formulas}, noDestructor: {noDestructor}, \
      guarded: {guarded}, existentials: {existentials}, universals: {universals}, \
      binders: {binders}, names: {names}, namesOnly: {namesOnly}"

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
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

/-- error: noRule: true, formulas: true, noDestructor: false, guarded: true, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = ⟨a, b⟩ ==> not (a = a)) := by
  refute_enter
  seed_in_scope

/-! The same lemma without the pair, its first element written as itself, is in the scope. -/

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i & B(a) @ #i ==> not (a = a)) := by
  refute_enter
  seed_in_scope

/-! **A lemma with a name that has a prime is outside the scope**: the construction gives the
public variables a leaf leaves open the names `A'`, `B'`, …, and the name `A'` of the lemma could
be one of them.  No quoted name of Tamarin has a prime; the frontend takes a Lean string for a
name too, and a Lean string can have one. -/

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: false, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i & B(a) @ #i ==> not (a = "A'")) := by
  refute_enter
  seed_in_scope

/-- The model's rules have no name with a prime. -/
example : FstLemma.registry.unprimedNamesB = true := by decide +kernel

/-- The model's rules write names only as concrete terms. -/
example : FstLemma.registry.namesOnlyB = true := by decide +kernel

/-! **A lemma that writes a compound term as one concrete term is outside the scope**: the
checker compares a concrete term as a whole, so that it neither splits nor closes the equation of
`.concrete ⟨'a', 'b'⟩` with `⟨?x, ?y⟩`.  The frontend writes only names as concrete terms, so the
seed is written by hand: that of `All x #i. A(x) @ #i ==> not (x = ⟨'a', 'b'⟩)`, with the pair one
concrete term, fails the check, and the same seed with the pair written from its names passes. -/

open Tamalean.Core.Refutation.Checker in
/-- The seed of `All x #i. A(x) @ #i ==> not (x = t)`. -/
private def pairSeed (t : FstLemma.protocolSig.GTermPattern) : Ctx FstLemma.protocolSig :=
  [.observed (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩,
    .formula (.atom true (.mEq (.metaVar ⟨0⟩) t))]

open Tamalean.Core.Refutation.Checker in
#guard !(pairSeed (.concrete (.func .pair [.const "a", .const "b"]))).namesOnlyB &&
  (pairSeed (.func .pair [.concrete (.const "a"), .concrete (.const "b")])).namesOnlyB

/-! The equation of `.concrete ⟨'a', 'b'⟩` with `⟨?0, ?1⟩` is one the search has no move for: the
checker does not decompose it (`checkDecomposeTermEqReduction`), and its heads do not clash as
`sortedClash` reads them (`HeadsClash`).  `EquationMoves.equation` no longer asks for a move for
it: a context the checker reaches from a seed of the scope writes names only (`Reached.namesOnly`),
and this one does not. -/

open Tamalean.Core.Refutation.Checker in
#guard
  let p : FstLemma.protocolSig.GTermPattern := .concrete (.func .pair [.const "a", .const "b"])
  let q : FstLemma.protocolSig.GTermPattern := .func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]
  let ctx : Ctx FstLemma.protocolSig := [.formula (.atom true (.mEq p q))]
  (checkDecomposeTermEqReduction FstLemma.registry (Supply.ofCtx ctx) ctx p q).isNone &&
    !HeadsClash FstLemma.registry ctx p q && !ctx.namesOnlyB

/-- The model's rules that log a `KU` or a `K`, the attacker's, log nothing else. -/
example : FstLemma.registry.attackerActionsAloneB = true := by decide +kernel

/-! **A lemma whose negation has a universal guarded by `KU` is outside the scope**: the check
does not decide such a universal. -/

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: false, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i ==> Ex #j. KU(a) @ #j) := by
  refute_enter
  seed_in_scope

/-! Two rules, each with a fresh name and an action of its own (the model `TimeEq` of
`Tamalean/Test/Semantics/GuardedEqualities.lean`). -/
tamarin_theory TimeEq
rule RA:
  [ Fr(~a) ]
  --[ Act(~a) ]->
  [ ]
rule RB:
  [ Fr(~b) ]
  --[ Other(~b) ]->
  [ ]
end

/-! **A lemma whose negation has an existential without a guard is outside the scope**: the seed
has `∃y. ¬ Other(y) @ #i`, which no action and no equation guards, so the witness evaluator does
not decide it; `certify` ends at a solved leaf whose trace is no attack. -/

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: false, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant TimeEq.registry
    (tamarinFormula All a #i. Act(a) @ #i ==> not (Ex y. not (Other(y) @ #i))) := by
  refute_enter
  seed_in_scope

/-! An existential that only an equality guards is in the scope: `∃x` of the negation is guarded
by `x = y`, through `y`, which `Act` guards, and `certify` refutes the lemma with an attack. -/

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant TimeEq.registry
    (tamarinFormula All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  refute_enter
  seed_in_scope

/-! So is a time point that only an equality with one bound further out guards. -/

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant TimeEq.registry
    (tamarinFormula All a #i #j. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  refute_enter
  seed_in_scope

/-! ## The Diffie–Hellman example's names

The Diffie–Hellman example is outside the scope by its carrier, which has an equational builtin.
Its rules and the seed of its lemma `ni_agreement_init`, whose names `'I'` and `'R'` the frontend
reads from Lean strings, have no name with a prime, and write names only as concrete terms. -/

example : Tamalean.Examples.DH.DH.registry.unprimedNamesB = true := by decide +kernel

/-- The Diffie–Hellman example's rules write names only as concrete terms. -/
example : Tamalean.Examples.DH.DH.registry.namesOnlyB = true := by decide +kernel

/-- No rule of the Diffie–Hellman example logs a `KU` or a `K` together with another action. -/
example : Tamalean.Examples.DH.DH.registry.attackerActionsAloneB = true := by decide +kernel

/-- error: noRule: true, formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, namesOnly: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant Tamalean.Examples.DH.DH.registry
    Tamalean.Examples.DH.Properties.niAgreementInitFormula := by
  refute_enter
  seed_in_scope

/-! ## A lemma whose negation has `⊥` among its parts

The true lemma `All a #i. A(a) @ #i ==> T`, over `FstLemma`, has the negation
`∃a #i. A(a) @ #i ∧ ⊥`, which is in the scope.  The search opens it, and closes the leaf with `⊥`
by the instance of `⊥` with no binding, which the checker accepts with no case
(`FormulaMoves.acceptedMoves_ne_nil_of_falsum`). -/

open Tamalean.Core.Refutation.Checker

/-- The seed of `All a #i. A(a) @ #i ==> T`. -/
private def falsumSeed : Ctx FstLemma.protocolSig :=
  [.formula (.exM .msg ⟨0⟩ (.exT ⟨0⟩
    (.and (.atom true (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)) .ff)))]

#guard falsumSeed.noRuleB && falsumSeed.formulasOnlyB && falsumSeed.constructorOnlyB &&
  falsumSeed.guardedUniversalsB && falsumSeed.guardedExistentialsB FstLemma.registry.theory &&
  falsumSeed.bindersOccurB && falsumSeed.unprimedNamesB && falsumSeed.namesOnlyB

/-- The search's state after its first `n` steps from a context, down the first case of each. -/
private def walk : Nat → Supply → Ctx FstLemma.protocolSig → Memo FstLemma.protocolSig →
    Option (Supply × Ctx FstLemma.protocolSig × Memo FstLemma.protocolSig)
  | 0, next, ctx, memo => some (next, ctx, memo)
  | n + 1, next, ctx, memo =>
      match searchStep FstLemma.registry [] {} next ctx memo with
      | .move r ((next', ctx') :: _) =>
          walk n next' ctx' (Memo.step FstLemma.registry [] ctx memo r next)
      | _ => none

/-! The search opens the two existentials and the conjunction; at the leaf with `⊥` its first
move is the instance of `⊥`, which has no case. -/

#guard match walk 3 (Supply.ofCtx falsumSeed) falsumSeed {} with
  | some (next, ctx, memo) =>
      ctx.contains (.formula .ff) &&
        (searchStep FstLemma.registry [] {} next ctx memo matches .move (.instantiate .ff [] []) [])
  | none => false

#guard (checkReduction FstLemma.registry [] [.formula .ff] (.instantiate .ff [] [])) == some []

set_option tamalean.certifyStats true in
/--
info: certify: plan of 1 nodes, no leaf, 0 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
/-- **`certify` proves `All a #i. A(a) @ #i ==> T`**: it enters the goal with the negation's
existentials and conjunction opened, so that its plan is the instance of `⊥` alone. -/
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩) .tt))) := by
  certify

/-! ## A negated action at a slot without an observed action

`GoalMoves.negatedLogged` is left at a leaf that has opened all its formulas and has a negated
action at a slot whose class has neither a node nor an observed action: the seed
`[¬Finish()@#0]` of MinimalPSK reaches it at the root.  The seed of a closed lemma can reach that
shape too, where the lemma's time point has no guard: the seed of
`All #i #j. A()@#i & not (B()@#j) ==> F` (written by hand: the property DSL refuses the unguarded
`#j`) passes every check of the seed's part of the scope, and has `¬B()@#1` at a slot that nothing
guards.  The statement about the lemma excludes it: the witness evaluator does not decide its
negation (`LemmaScope.negationDecided`).  That condition does not exclude a negated action at a
slot without an observed action either: the seed of `All #i. A()@#i | B()@#i ==> C()@#i` has
`¬C()@#0`, whose slot only the disjunction guards, until the search splits it. -/

tamarin_theory NegSlot
rule R1:
  [ ] --[ A(), B(), C() ]-> [ ]
end

section NegSlot

open Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Seed NegSlot

/-- `All #i #j. A()@#i & not (B()@#j) ==> F`. -/
private def unguarded : TraceFormula protocolSig :=
  .allT ⟨0⟩ (.allT ⟨1⟩ (.imp (.and (.action (.ProtoAction .A []) ⟨0⟩)
    (.neg (.action (.ProtoAction .B []) ⟨1⟩))) .ff))

#guard seedOf unguarded == ([Constraint.observed (.ProtoAction .A []) ⟨0⟩,
  .formula (.atom false (.action (.ProtoAction .B []) ⟨1⟩)), .formula .tt] : Ctx protocolSig)

#guard (unguarded.toNNF true).closed && (seedOf unguarded).seedScopeB registry.theory &&
  !TraceEval.decidesB registry.theory (unguarded.toNNF false)

/-- `All #i. A()@#i | B()@#i ==> C()@#i`. -/
private def disjunctive : TraceFormula protocolSig :=
  .allT ⟨0⟩ (.imp (.or (.action (.ProtoAction .A []) ⟨0⟩) (.action (.ProtoAction .B []) ⟨0⟩))
    (.action (.ProtoAction .C []) ⟨0⟩))

#guard seedOf disjunctive == ([.formula (.or (.atom true (.action (.ProtoAction .A []) ⟨0⟩))
    (.atom true (.action (.ProtoAction .B []) ⟨0⟩))),
  .formula (.atom false (.action (.ProtoAction .C []) ⟨0⟩))] : Ctx protocolSig)

#guard (disjunctive.toNNF true).closed && (seedOf disjunctive).seedScopeB registry.theory &&
  TraceEval.decidesB registry.theory (disjunctive.toNNF false)

end NegSlot

/-! ## The gaps -/

/-- The fields of the structure `n`, and how many of them are marked as a gap: their docstring
starts with `TODO (completeness gap):`. -/
def markedFields (n : Name) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let fields := getStructureFields env n
  let marked ← fields.filterM fun f => do
    return ((← findDocString? env (n ++ f)).getD "").startsWith "TODO (completeness gap):"
  return (fields.size, marked.size)

/-- info: (3, 3) -/
#guard_msgs in
#eval markedFields ``ConstructionGaps

/-! `EvaluatorGap` is a hypothesis of the statements from a seed only: the statement about the
lemma closes it (`EvaluatorGap.of_certifySeed`), so its field is no gap. -/

/-- info: (1, 0) -/
#guard_msgs in
#eval markedFields ``EvaluatorGap

/-- info: (1, 1) -/
#guard_msgs in
#eval markedFields ``EquationMoves

/-- info: (1, 1) -/
#guard_msgs in
#eval markedFields ``GraphMoves

/-- info: (3, 3) -/
#guard_msgs in
#eval markedFields ``GoalMoves

/-- info: (1, 1) -/
#guard_msgs in
#eval markedFields ``NormalFormMoves

/-- info: (1, 1) -/
#guard_msgs in
#eval markedFields ``AssemblyMoves

end Tamalean.Test.Search.Completeness
