module

public import Tamalean.Metatheory.Search.Completeness
public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Search.Completeness
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Engine.Tactics.RefutationInteractive
import all Tamalean.Metatheory
import all Tamalean.Metatheory.EngineNames
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Inclusion
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Instance
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Origin
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Registry
import all Tamalean.Metatheory.Textbook.RenamingInvarianceSound
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Simulation
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Swap
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Union
import all Tamalean.Metatheory.ModuloE.EquationsSound
import all Tamalean.Metatheory.ModuloE.QuotientSemantics
import all Tamalean.Metatheory.NonRedundant.DeconstructionFirst
import all Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
import all Tamalean.Metatheory.NonRedundant.Known
import all Tamalean.Metatheory.NonRedundant.Merges
import all Tamalean.Metatheory.NonRedundant.Redundancy
import all Tamalean.Metatheory.NonRedundant.TraceSurgery
import all Tamalean.Metatheory.Normalized.ConstraintEvalSound
import all Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import all Tamalean.Metatheory.Normalized.Constructible
import all Tamalean.Metatheory.Normalized.ConstructorLaws
import all Tamalean.Metatheory.Normalized.DeconChain
import all Tamalean.Metatheory.Normalized.DestructorFreeSound
import all Tamalean.Metatheory.Normalized.FormulaInstSound
import all Tamalean.Metatheory.Normalized.FreshnessSound
import all Tamalean.Metatheory.Normalized.LinearitySound
import all Tamalean.Metatheory.Normalized.ModuloTheorySound
import all Tamalean.Metatheory.Normalized.NodeSound
import all Tamalean.Metatheory.Normalized.Origination
import all Tamalean.Metatheory.Normalized.Providers
import all Tamalean.Metatheory.Normalized.ProvidersReplay
import all Tamalean.Metatheory.Normalized.QuotientTransfer
import all Tamalean.Metatheory.Normalized.RegistrySound
import all Tamalean.Metatheory.Normalized.Semantics
import all Tamalean.Metatheory.Normalized.StandardRegistrySound
import all Tamalean.Metatheory.Normalized.TraceEvalDecided
import all Tamalean.Metatheory.Normalized.TraceEvalSound
import all Tamalean.Metatheory.Normalized.TraceFormula
import all Tamalean.Metatheory.Normalized.TraceReplay
import all Tamalean.Metatheory.Normalized.UnionDeconstruction
import all Tamalean.Metatheory.Normalized.WellFormed
import all Tamalean.Metatheory.Normalized.WitnessSound
import all Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import all Tamalean.Metatheory.Proof.Checker.EdgesSound
import all Tamalean.Metatheory.Proof.Checker.ExploitSound
import all Tamalean.Metatheory.Proof.Checker.InstantiateSound
import all Tamalean.Metatheory.Proof.Checker.KdChainsSound
import all Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
import all Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
import all Tamalean.Metatheory.Proof.Checker.NodeBindingSound
import all Tamalean.Metatheory.Proof.Checker.NodeEqSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
import all Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyCommutativeSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeduction
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeductionCriteria
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeductionSimulation
import all Tamalean.Metatheory.Proof.Checker.RedundancyFreshSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyNormal
import all Tamalean.Metatheory.Proof.Checker.RedundancyPairingSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyPatternsSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyUnion
import all Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import all Tamalean.Metatheory.Proof.Checker.RenameSound
import all Tamalean.Metatheory.Proof.Checker.SolveForSound
import all Tamalean.Metatheory.Proof.Checker.SubstituteSound
import all Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import all Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound
import all Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
import all Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import all Tamalean.Metatheory.Proof.Constraints.ExpandSound
import all Tamalean.Metatheory.Proof.Constraints.Extending
import all Tamalean.Metatheory.Proof.Constraints.FreshTwiceSound
import all Tamalean.Metatheory.Proof.Constraints.HeadsSound
import all Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import all Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import all Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
import all Tamalean.Metatheory.Proof.Constraints.SortedClashSound
import all Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import all Tamalean.Metatheory.Proof.Invariants.ACLayerAtoms
import all Tamalean.Metatheory.Proof.Invariants.ExposureCoverSound
import all Tamalean.Metatheory.Proof.Invariants.ExposureGraphSound
import all Tamalean.Metatheory.Proof.Invariants.FreshOrigin
import all Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound
import all Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
import all Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import all Tamalean.Metatheory.Proof.Invariants.TheoryExposureSound
import all Tamalean.Metatheory.Proof.Leaves.ACOp
import all Tamalean.Metatheory.Proof.Leaves.Attr
import all Tamalean.Metatheory.Proof.Leaves.Lemmas
import all Tamalean.Metatheory.Proof.Leaves.Realize
import all Tamalean.Metatheory.Proof.Leaves.Theory
import all Tamalean.Metatheory.Proof.Matching.CertCheckSound
import all Tamalean.Metatheory.Proof.Matching.Determinacy
import all Tamalean.Metatheory.Proof.Matching.MatchDom
import all Tamalean.Metatheory.Proof.Matching.UnifySound
import all Tamalean.Metatheory.Proof.Matching.ValuationsBridge
import all Tamalean.Metatheory.Proof.Sources.AtomicSourcesSound
import all Tamalean.Metatheory.Proof.Sources.ConsumeBridgeSound
import all Tamalean.Metatheory.Proof.Sources.Deduction
import all Tamalean.Metatheory.Proof.Sources.FreshSafeOnConstructorsSound
import all Tamalean.Metatheory.Proof.Sources.GraphSourceCasesSound
import all Tamalean.Metatheory.Proof.Sources.GraphSourcesSound
import all Tamalean.Metatheory.Proof.Sources.SourceCasesSound
import all Tamalean.Metatheory.Proof.Sources.TraceFacts
import all Tamalean.Metatheory.Proof.Uniqueness.Lineage
import all Tamalean.Metatheory.Proof.Uniqueness.LineageCheckSound
import all Tamalean.Metatheory.Proof.Uniqueness.LinearCollisionSound
import all Tamalean.Metatheory.Search.AttackerMoves
import all Tamalean.Metatheory.Search.CaseSupply
import all Tamalean.Metatheory.Search.CertifyData
import all Tamalean.Metatheory.Search.Completeness
import all Tamalean.Metatheory.Search.CoveredSlots
import all Tamalean.Metatheory.Search.Driver
import all Tamalean.Metatheory.Search.EagerMoves
import all Tamalean.Metatheory.Search.EdgeMoves
import all Tamalean.Metatheory.Search.EquationMoves
import all Tamalean.Metatheory.Search.FormulaMoves
import all Tamalean.Metatheory.Search.FormulasHold
import all Tamalean.Metatheory.Search.FreshMoves
import all Tamalean.Metatheory.Search.GoalReader
import all Tamalean.Metatheory.Search.GraphProgress
import all Tamalean.Metatheory.Search.GuardedSeed
import all Tamalean.Metatheory.Search.GuardsMatch
import all Tamalean.Metatheory.Search.GuardsObserved
import all Tamalean.Metatheory.Search.Invariant.BindersOccur
import all Tamalean.Metatheory.Search.Invariant.ChainStarts
import all Tamalean.Metatheory.Search.Invariant.ChainsAtKD
import all Tamalean.Metatheory.Search.Invariant.DecidedFormulas
import all Tamalean.Metatheory.Search.Invariant.Decompositions
import all Tamalean.Metatheory.Search.Invariant.EvalGuardSim
import all Tamalean.Metatheory.Search.Invariant.Followed
import all Tamalean.Metatheory.Search.Invariant.GuardSim
import all Tamalean.Metatheory.Search.Invariant.GuardedUniversals
import all Tamalean.Metatheory.Search.Invariant.InstanceSim
import all Tamalean.Metatheory.Search.Invariant.KULogged
import all Tamalean.Metatheory.Search.Invariant.NormalConditions
import all Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
import all Tamalean.Metatheory.Search.Invariant.Pieces
import all Tamalean.Metatheory.Search.Invariant.RenameSim
import all Tamalean.Metatheory.Search.Invariant.SeedRealized
import all Tamalean.Metatheory.Search.Invariant.Shape
import all Tamalean.Metatheory.Search.Invariant.SidesRecorded
import all Tamalean.Metatheory.Search.Invariant.TakersCover
import all Tamalean.Metatheory.Search.Invariant.Unified
import all Tamalean.Metatheory.Search.Invariant.Unifiers
import all Tamalean.Metatheory.Search.Invariants
import all Tamalean.Metatheory.Search.LaidCriteria
import all Tamalean.Metatheory.Search.LaidFresh
import all Tamalean.Metatheory.Search.LaidKD
import all Tamalean.Metatheory.Search.LaidReplay
import all Tamalean.Metatheory.Search.LaidRules
import all Tamalean.Metatheory.Search.LayoutSound
import all Tamalean.Metatheory.Search.OpeningMoves
import all Tamalean.Metatheory.Search.OrderMoves
import all Tamalean.Metatheory.Search.ProgressMoves
import all Tamalean.Metatheory.Search.ProvenanceMoves
import all Tamalean.Metatheory.Search.ReachedSound
import all Tamalean.Metatheory.Search.RealizationSound
import all Tamalean.Metatheory.Search.Resolution
import all Tamalean.Metatheory.Search.SearchConcrete
import all Tamalean.Metatheory.Search.SearchInstances
import all Tamalean.Metatheory.Search.SeedSound
import all Tamalean.Metatheory.Search.SolvedFormSound
import all Tamalean.Metatheory.Search.SteplessSupplied
import all Tamalean.Metatheory.Search.UnifiedFacts
import all Tamalean.Metatheory.Search.UniversalsHold
import all Tamalean.Metatheory.Search.VariableWalk
import all Tamalean.Metatheory.Theory.ACComposable
import all Tamalean.Metatheory.Theory.ACNormalizeSpec
import all Tamalean.Metatheory.Theory.BagCountSound
import all Tamalean.Metatheory.Theory.Canon
import all Tamalean.Metatheory.Theory.ClashGatedSound
import all Tamalean.Metatheory.Theory.ClashSound
import all Tamalean.Metatheory.Theory.DestructorAlienHead
import all Tamalean.Metatheory.Theory.DestructorConservativeSound
import all Tamalean.Metatheory.Theory.DestructorLayerSound
import all Tamalean.Metatheory.Theory.DestructorMatchSound
import all Tamalean.Metatheory.Theory.FreshSubstSound
import all Tamalean.Metatheory.Theory.FreshSubtermSound
import all Tamalean.Metatheory.Theory.GroupsSound
import all Tamalean.Metatheory.Theory.LayerAtomsSound
import all Tamalean.Metatheory.Theory.NormalizationSpecSound
import all Tamalean.Metatheory.Theory.RTheoryFreshSound
import all Tamalean.Metatheory.Theory.RTheorySound
import all Tamalean.Metatheory.Theory.RootHeads
import all Tamalean.Metatheory.Theory.SortedInsertSound
import all Tamalean.Metatheory.Theory.SpineSpec
import all Tamalean.Metatheory.Theory.SpineSubterm
import all Tamalean.Metatheory.Theory.TermOrderSound
import all Tamalean.Metatheory.Theory.TheorySound
import all Tamalean.Metatheory.Theory.UnionNormalForm
import all Tamalean.Metatheory.Theory.VariantsSound
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Metatheory.Theories.ACU
import all Tamalean.Metatheory.Theories.DHGroup
import all Tamalean.Metatheory.Theories.DHGroup.Chains
import all Tamalean.Metatheory.Theories.DHGroup.Composable
import all Tamalean.Metatheory.Theories.DHGroup.Conservative
import all Tamalean.Metatheory.Theories.DHGroup.Deduction
import all Tamalean.Metatheory.Theories.DHGroup.DeductionClosure
import all Tamalean.Metatheory.Theories.DHGroup.DeductionOrder
import all Tamalean.Metatheory.Theories.DHGroup.DeductionPatterns
import all Tamalean.Metatheory.Theories.DHGroup.FactorInvariant
import all Tamalean.Metatheory.Theories.DHGroup.Factors
import all Tamalean.Metatheory.Theories.DHGroup.FreshNames
import all Tamalean.Metatheory.Theories.DHGroup.FreshSubterm
import all Tamalean.Metatheory.Theories.DHGroup.Heads
import all Tamalean.Metatheory.Theories.DHGroup.LeafAttr
import all Tamalean.Metatheory.Theories.DHGroup.Leaves
import all Tamalean.Metatheory.Theories.DHGroup.MultRestricted
import all Tamalean.Metatheory.Theories.DHGroup.NormalDeduction
import all Tamalean.Engine.Theory.DHGroupNormalize
import all Tamalean.Metatheory.Theories.DHGroup.NormalizeSpec
import all Tamalean.Metatheory.Theories.DHGroup.Signed
import all Tamalean.Metatheory.Theories.DHGroup.Theory
import all Tamalean.Engine.Theory.DHMonoidNormalize
import all Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import all Tamalean.Metatheory.Theories.DHMonoid.Theory
import all Tamalean.Engine.Theory.XorNormalize

/-!
# The completeness statements and their gaps

`Tamalean/Metatheory/Search/Completeness.lean` states that a solved leaf of the search yields an attack
(`SearchReachable.attack_of_solved`, and whatever the criteria,
`SearchReachable.attack_of_solved_anyCriteria`), that every other leaf the search leaves open
has a move (`SearchReachable.move_of_unsolved`), and so that the search is never stuck
(`synthPlanE_never_stuck`), and that `certify`'s answer is a plan the kernel's plan checker accepts
with no obligation, a trace the kernel's check accepts, or a failure only where the fuel ran out
(`certifyData_never_stuck`), on a model and a seed of the scope (`Scope`), so that `certify`
proves the lemma, reports an attack, or runs out of fuel (`certify_proves`), and, for a
`.spthy` lemma on the data `certify` builds for a model, that it proves the lemma as the `.spthy`
file states it (`certify_proves_lemma`), each proved from
structures of hypotheses, one for each known gap.  This file checks

* that the statements, the reachability they rest on, the conjuncts of the invariant proved over
  it, the decomposition of every reduction into pieces and the preservation it gives
  (`checkReductionFromG_decomposition`, `Reached.holds`), the search's steps as its model's
  (`synthPlanE_leaves`, `synthPlanE_more_fuel`), the search `certify` runs, which stops at the
  first leaf whose trace is accepted, as the plan search where it stops nowhere
  (`synthPlanUntil_eq`), the search `certify_all_traces` runs, which stops at the first leaf with
  no move and loses no plan (`synthPlanUntil_firstLeafStop`, `allTracesData_of_plan`), and the
  plan checker's acceptance of the
  converted plan with no leaf in Lean's context (`checkLeafPlan_leafPlanOf`,
  `leafPlanOf_leanLeaves_nil`), use the standard axioms only: the gaps are hypotheses, and
  nothing else is assumed;
* that the scope is not empty: MinimalPSK (`Tamalean/Examples/Minimal/MinimalPSK.lean`), with the
  data of its criteria and its source table, meets the model's part (`ModelScope`); its criteria
  meet the criteria's part (`CriteriaScope`), and the same data with the search's substitution off, for measurements,
  do not; and the seed of one of its lemmas meets the seed's part (`SeedScope`);
* that a lemma that applies a destructor, mentions `KU`, has an existential without a guard
  the witness evaluator reads, or a name with a prime, is outside the scope: its seed fails the
  check the scope asks of it, while a lemma without any of these, over the same model, passes;
* that the Diffie–Hellman example (`Tamalean/Examples/DH`), outside the scope by its carrier, has
  no name with a prime in its rules and in the seed of one of its lemmas;
* that a true lemma whose negation has `⊥` among its parts, which is in the scope, is proved:
  the search closes `⊥` by its instance with no binding;
* that MinimalPSK's nonce secrecy is a lemma of the scope of the statement about the lemma
  (`LemmaScope`, `certify_never_stuck`), which asks of the lemma checks the kernel decides,
  Tamarin's guardedness among them (`TraceFormula.guardedB`), and that the statement that `certify`
  proves it, reports an attack, or runs out of fuel applies to it, with the data `certify` runs with
  and the certificate of the model's table as graph sources (`certify_proves`), and so does the
  statement about the lemma as the `.spthy` file states it, against the textbook attacker, with
  every hypothesis decided by the kernel or one of the model's declarations
  (`certify_proves_lemma`);
* that a closed lemma whose time point has no guard has a seed with a negated action at a slot
  that nothing guards, which the seed does not cover and the lemma's scope excludes, as Tamarin
  does; that a seed with a negated action at a slot that only a disjunction guards covers it, while
  Tamarin, and the lemma's scope, refuse its lemma; and that the seed of a guarded lemma covers its
  slots, through a time equation of its antecedent too (`SlotsCovered`,
  `SlotsCovered.of_certifySeed`), which the statements no longer need;
* that a false lemma of the scope, whose leaf observes a `KU` at a slot without a rule, of the
  class of a step that does not log it, has a move there: the origin of the `KU`, which the
  search's last tier proposes where the criteria merge two loggings of one `KU`, and whose cases
  close;
* which gaps are left: the fields of the carrier's certificate marked as gaps (their docstrings
  start with `TODO (completeness gap):`, `CarrierGaps`), which a structural carrier gets from the
  proofs (`CarrierCertificate.of_structural`), and no other hypothesis of the statements;
  `LIMITATIONS.md` (§6.1) lists them;
* how many invariants the central list has (`Invariant`, one field per invariant the search
  maintains), and that each field is documented.  `LIMITATIONS.md` lists them (§6.1), one row
  each; an invariant added or removed changes the count here;
* how many facts the statements take of the carrier (`CarrierCertificate`, `CarrierGaps`) and
  the proofs of the certificate read of a structural carrier (`CarrierFacts`, and the structures
  of its fields: `TableLaws`, `SearchFacts`, `TermFacts`), and
  that each is documented.  `LIMITATIONS.md` lists them (§6.1), one row each; a fact added or removed changes
  the count here.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.Completeness

open Lean Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Search
  Tamalean.Engine.Refutation.Search

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.attack_of_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.attack_of_solved

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.not_holds_of_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.not_holds_of_solved

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.attack_of_solved_anyCriteria' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.attack_of_solved_anyCriteria

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.not_holds_of_solved_anyCriteria' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.not_holds_of_solved_anyCriteria

/--
info: 'Tamalean.Metatheory.Witness.not_holdsNonRedundant_of_check_of_bridgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Witness.not_holdsNonRedundant_of_check_of_bridgeable

/--
info: 'Tamalean.Metatheory.Witness.satNonRedundant_of_check_of_bridgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Witness.satNonRedundant_of_check_of_bridgeable

/--
info: 'Tamalean.Metatheory.Witness.eliminate_of_check_of_bridgeable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Witness.eliminate_of_check_of_bridgeable

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.move_of_unsolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.move_of_unsolved

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanE_never_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_never_stuck

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanE_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_leaves

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanE_fuel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_fuel_le

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanE_more_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_more_fuel

/--
info: 'Tamalean.Metatheory.Refutation.Search.certifyData_never_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certifyData_never_stuck

/--
info: 'Tamalean.Metatheory.Refutation.Search.certify_never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certify_never_stuck

/--
info: 'Tamalean.Metatheory.Refutation.Search.certify_proves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certify_proves

/--
info: 'Tamalean.Metatheory.Refutation.Search.certify_proves_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certify_proves_lemma

/--
info: 'Tamalean.Metatheory.Refutation.Search.certifyData_plan_refutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certifyData_plan_refutes

/--
info: 'Tamalean.Metatheory.Refutation.Search.allTracesData_plan_refutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allTracesData_plan_refutes

/--
info: 'Tamalean.Metatheory.Refutation.Search.EvaluatorGap.of_certifySeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms EvaluatorGap.of_certifySeed

/--
info: 'Tamalean.Metatheory.Refutation.Seed.seedOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Seed.seedOf_spec

/--
info: 'Tamalean.Metatheory.Refutation.Search.SlotsCovered.of_certifySeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SlotsCovered.of_certifySeed

/--
info: 'Tamalean.Metatheory.Refutation.Seed.seedOf_slotsCovered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Seed.seedOf_slotsCovered

/--
info: 'Tamalean.Metatheory.Refutation.Seed.guardedB_simpGoal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Seed.guardedB_simpGoal

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanE_leafPlanData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanE_leafPlanData

/--
info: 'Tamalean.Metatheory.Refutation.Search.checkLeafPlan_leafPlanOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_leafPlanOf

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafPlanData_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafPlanData_accepted

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafPlanOf_leanLeaves_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leafPlanOf_leanLeaves_nil

/--
info: 'Tamalean.Metatheory.Refutation.Search.certifyData_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms certifyData_trace

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanUntil_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanUntil_eq

/--
info: 'Tamalean.Metatheory.Refutation.Search.synthPlanUntil_firstLeafStop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms synthPlanUntil_firstLeafStop

/--
info: 'Tamalean.Metatheory.Refutation.Search.allTracesData_of_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms allTracesData_of_plan

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_eager

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_notBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_notBefore

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_actionWithoutStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_actionWithoutStep

/--
info: 'Tamalean.Metatheory.Refutation.Search.accept_solveAction_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms accept_solveAction_table

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_unsplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_unsplit

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_unmerged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_unmerged

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_unordered

/--
info: 'Tamalean.Metatheory.Refutation.Search.movesAt_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms movesAt_unordered

/--
info: 'Tamalean.Metatheory.Refutation.Search.movesAt_freshTwice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms movesAt_freshTwice

/--
info: 'Tamalean.Engine.Refutation.Search.Reached.normal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.normal

/--
info: 'Tamalean.Metatheory.Refutation.Search.movesAt_kdOfVariable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms movesAt_kdOfVariable

/--
info: 'Tamalean.Metatheory.Refutation.Search.movesAt_unopened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms movesAt_unopened

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafCloses_of_kuBeforeKD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leafCloses_of_kuBeforeKD

/--
info: 'Tamalean.Metatheory.Refutation.Search.cyclicOrder_of_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cyclicOrder_of_cycle

/--
info: 'Tamalean.Metatheory.Refutation.Search.sort_of_firstFailure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sort_of_firstFailure

/--
info: 'Tamalean.Metatheory.Refutation.Search.sidesRecorded_of_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sidesRecorded_of_eager

/--
info: 'Tamalean.Metatheory.Refutation.Search.movesAt_sort_of_argwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms movesAt_sort_of_argwise

/--
info: 'Tamalean.Metatheory.Refutation.Search.sort_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sort_residual

/--
info: 'Tamalean.Metatheory.Refutation.Search.groupUnsolved_of_noMove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms groupUnsolved_of_noMove

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_groupSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_groupSolution

/--
info: 'Tamalean.Metatheory.Refutation.Search.openEq_divP_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms openEq_divP_solution

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafCloses_of_sort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leafCloses_of_sort

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_freshTwice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_freshTwice

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_freshGenerated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_freshGenerated

/--
info: 'Tamalean.Metatheory.Refutation.Search.freshTwice_takesOrGenerates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshTwice_takesOrGenerates

/--
info: 'Tamalean.Metatheory.Refutation.Search.not_equation_of_noMove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_equation_of_noMove

/--
info: 'Tamalean.Metatheory.Refutation.Search.occursPair_of_unread' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms occursPair_of_unread

/--
info: 'Tamalean.Metatheory.Refutation.Search.resolved_of_eager' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms resolved_of_eager

/--
info: 'Tamalean.Metatheory.Refutation.Search.equation_of_noMove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equation_of_noMove

/--
info: 'Tamalean.Metatheory.Refutation.Search.resolved_or_sortedUnmet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolved_or_sortedUnmet

/--
info: 'Tamalean.Metatheory.Refutation.Search.equation_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms equation_residual

/--
info: 'Tamalean.Metatheory.Refutation.Search.groundEquation_of_noMove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms groundEquation_of_noMove

/--
info: 'Tamalean.Metatheory.Refutation.Search.groundEquation_of_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms groundEquation_of_failure

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafCloses_of_groundSort' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leafCloses_of_groundSort

/--
info: 'Tamalean.Metatheory.Refutation.Search.groundNormal_of_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms groundNormal_of_failure

/--
info: 'Tamalean.Metatheory.Refutation.Search.GroundHeads.of_addGround' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GroundHeads.of_addGround

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_foreignAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_foreignAction

/--
info: 'Tamalean.Metatheory.Refutation.Search.hasMove_of_twoRules' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasMove_of_twoRules

/--
info: 'Tamalean.Metatheory.Refutation.Checker.resolveN_ctxDefs_resolveN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Checker.resolveN_ctxDefs_resolveN

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SearchReachable.reached

/--
info: 'Tamalean.Metatheory.Refutation.Search.checkLeafPlan_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_reached

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafFailure_ne_reducible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leafFailure_ne_reducible

/--
info: 'Tamalean.Metatheory.Refutation.Search.leafFailure_ne_unrecordedGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leafFailure_ne_unrecordedGuard

/--
info: 'Tamalean.Metatheory.Refutation.Search.FormulaMoves.acceptedMoves_ne_nil_of_saturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.acceptedMoves_ne_nil_of_saturation

/--
info: 'Tamalean.Metatheory.Refutation.Search.FormulaMoves.saturationMove?_isSome_of_uninstantiated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.saturationMove?_isSome_of_uninstantiated

/--
info: 'Tamalean.Metatheory.Refutation.Search.FormulaMoves.acceptedMoves_ne_nil_of_unopened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.acceptedMoves_ne_nil_of_unopened

/--
info: 'Tamalean.Metatheory.Refutation.Search.FormulaMoves.acceptedMoves_ne_nil_of_falsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FormulaMoves.acceptedMoves_ne_nil_of_falsum

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_unopened_msg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_unopened_msg

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_not_openedIn_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_not_openedIn_any

/--
info: 'Tamalean.Metatheory.Refutation.Search.not_unrestatedFresh_of_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_unrestatedFresh_of_eager

/--
info: 'Tamalean.Metatheory.Refutation.Search.substitutionMove?_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms substitutionMove?_isSome

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.evalT_exM_of_term_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.evalT_exM_of_term_instance

/--
info: 'Tamalean.Metatheory.Refutation.Search.checkReductionFromG_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkReductionFromG_decomposition

/--
info: 'Tamalean.Engine.Refutation.Search.Reached.holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.holds

/--
info: 'Tamalean.Metatheory.Refutation.Search.chainAtKD_of_leafCloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chainAtKD_of_leafCloses

/--
info: 'Tamalean.Metatheory.Refutation.Search.SearchNames.dac_of_mem_acceptedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchNames.dac_of_mem_acceptedMoves

/--
info: 'Tamalean.Metatheory.Refutation.Search.SearchNamesUnprimed.of_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchNamesUnprimed.of_scope

/--
info: 'Tamalean.Metatheory.Refutation.Search.SearchInstances.instanceOK_of_mem_rankedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SearchInstances.instanceOK_of_mem_rankedMoves

/--
info: 'Tamalean.Engine.Refutation.Search.Reached.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.invariant

/--
info: 'Tamalean.Engine.Refutation.Search.Reached.invariantOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.invariantOn

/--
info: 'Tamalean.Metatheory.Refutation.Search.TableScope.invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TableScope.invariant

/--
info: 'Tamalean.Engine.Refutation.Search.Reached.holds_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Reached.holds_seed

/--
info: 'Tamalean.Metatheory.Refutation.Search.TableScope.reached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TableScope.reached

/--
info: 'Tamalean.Metatheory.Refutation.Search.eval_resolveN_of_unifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_resolveN_of_unifies

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.edgesJoin_of_edgesUnified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.edgesJoin_of_edgesUnified

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.actionsObserved_of_actionsUnified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.actionsObserved_of_actionsUnified

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.trace_of_traceFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.trace_of_traceFailure

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.traceFailure_of_firstFailure' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.traceFailure_of_firstFailure

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.laidPos_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.laidPos_inj

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.solvedBuilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.solvedBuilt

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.laid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.laid

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.timed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.timed

/--
info: 'Tamalean.Metatheory.Refutation.Search.chainUnfolded_of_solved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chainUnfolded_of_solved

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.edge_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.edge_lt

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.laidRealization_iv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.laidRealization_iv

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.laidRealization_iv_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.laidRealization_iv_eq_iff

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.layoutOrder_follows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.layoutOrder_follows

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.mem_layoutOrder' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.mem_layoutOrder

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.realized

/--
info: 'Tamalean.Metatheory.Refutation.Search.CarrierCertificate.builtRealized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CarrierCertificate.builtRealized

/--
info: 'Tamalean.Metatheory.Refutation.Search.RealizedResidual.or_apart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RealizedResidual.or_apart

/--
info: 'Tamalean.Metatheory.Refutation.Search.CriteriaScope.splitArgwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CriteriaScope.splitArgwise

/--
info: 'Tamalean.Metatheory.Refutation.Search.CriteriaScope.not_realizedResidual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CriteriaScope.not_realizedResidual

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.holdsB_chain_of_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_chain_of_edge

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.deconKdAt?_of_unfolding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.deconKdAt?_of_unfolding

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.holdsB_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_chain

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.holdsB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.edge_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.edge_facts

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.acceptedMoves_ne_nil_of_twoInstances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.acceptedMoves_ne_nil_of_twoInstances

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.leafFailure_ne_disequation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.leafFailure_ne_disequation

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_sharedEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_sharedEdge

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.openContra_of_negatedLogged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.openContra_of_negatedLogged

/--
info: 'Tamalean.Engine.Refutation.Search.SearchReachable.slotsCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Engine.Refutation.Search.SearchReachable.slotsCovered

/--
info: 'Tamalean.Metatheory.Refutation.Search.SlotsCovered.anchored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Search.SlotsCovered.anchored

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_eq_rankedMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_eq_rankedMoves

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_openChainAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_openChainAt

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_supplyMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_supplyMoves

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.headPosition_of_leafCloses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.headPosition_of_leafCloses

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_actionMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_actionMoves

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_explainMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_explainMoves

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_unexplainedKD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_unexplainedKD

/--
info: 'Tamalean.Metatheory.Refutation.Search.kdPlaced_of_leafFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kdPlaced_of_leafFailure

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_unexplained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_unexplained

/--
info: 'Tamalean.Metatheory.Refutation.Search.kuPlaced_of_leafFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuPlaced_of_leafFailure

/--
info: 'Tamalean.Metatheory.Refutation.Search.chainWaitsAt?_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chainWaitsAt?_eq_none

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.holdsB_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_edge

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.holdsB_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.holdsB_action

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.replays_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.replays_of

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.kdSupplied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.kdSupplied

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.rules_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.rules_of

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.edgeProviders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.edgeProviders

/--
info: 'Tamalean.Metatheory.Refutation.Search.OpenReachable.nonRedundantB_eq_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Search.OpenReachable.nonRedundantB_eq_false

/--
info: 'Tamalean.Metatheory.Refutation.Search.trace_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Search.trace_residual

/--
info: 'Tamalean.Metatheory.Refutation.Search.OpenReachable.nonRedundantB_of_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Search.OpenReachable.nonRedundantB_of_trace

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.nonRedundantB_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.nonRedundantB_of

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.kd_reader_of_termFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.kd_reader_of_termFacts

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.kd_alone_of_requirements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.kd_alone_of_requirements

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.steplessSupplied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.steplessSupplied

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.edgesProvided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.edgesProvided

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.freshUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.freshUnique

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.realizesB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.realizesB

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.formulas

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.holdsB_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.holdsB_equation

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_formulas

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_universal

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.evalT_guarded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.evalT_guarded

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.usefulInstance_eq_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.usefulInstance_eq_false

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.matchRead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.matchRead

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.matchRead_of_guardsObserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.matchRead_of_guardsObserved

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.instanceRead_of_bindsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.instanceRead_of_bindsAt

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.guardsObservedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.guardsObservedAt

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.eq_of_eval_openNames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.eq_of_eval_openNames

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.matchTermPat_of_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.matchTermPat_of_eval

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.realRun_of_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.realRun_of_observed

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.mem_matchEqGuards_of_guardedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.mem_matchEqGuards_of_guardedOf

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.mem_matchEqGuards_of_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.mem_matchEqGuards_of_bind

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.eqsBind_of_guardedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.eqsBind_of_guardedOf

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.binders_of_guardedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.binders_of_guardedOf

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.noneBetween' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.noneBetween

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.ne_of_notTEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.ne_of_notTEq

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_disequation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_disequation

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_notAction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_notAction

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_notAction_stepless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.SolvedBuilt.evalT_notAction_stepless

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.openNamesFaithful_of_unprimedNamesB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.openNamesFaithful_of_unprimedNamesB

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.publicName_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.publicName_injective

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.validTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.validTrace

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.evalT_formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.evalT_formulas

/--
info: 'Tamalean.Metatheory.Refutation.Search.BuiltFromSolved.violates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BuiltFromSolved.violates

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_backstop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_backstop

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance

/-! ## MinimalPSK is in the scope -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- The data `certify` runs with on MinimalPSK (`builtinData`): its criteria's, the built-in ones', with
the model's table and the table of its premise goals, computed with them, as graph sources. -/
abbrev D := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  (.ofConstruction registryFreshConstruction) registry_sourceTable registry_premiseTable

/-- They are the data of the model's criteria, as the frontend registers them
(`HasRedundancyCriteria`), with the two tables as graph sources: the frontend makes the table of
premise goals for every model, MinimalPSK's carrier in the scope among them. -/
example : D = (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
    (Tamalean.Engine.Refutation.Checker.SourceEntry.graphSources registry_sourceTable ++
      Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises
        registry_premiseTable) :=
  rfl

/-- They are the graph sources the frontend registers for the model, which `certify` reads. -/
example : D.graphSources =
    Tamalean.Engine.Refutation.Checker.DefaultGraphSourcesUnderCriteria.sources registry := by
  show Tamalean.Engine.Refutation.Checker.SourceEntry.graphSources registry_sourceTable ++
      Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTable = _
  rw [← Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesD_map_eq
      registry_sourceTable_data_eq,
    ← Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesD_true_eq
      registry_premiseTable_data_eq]
  rfl

/-- MinimalPSK's evidence is the checks' own record, which the statements read: the frontend's
`registryEvidence_eq` (`RegistryEvidence.ofSplit_eq_ofChecks`). -/
private theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  registryEvidence_eq

/-- **MinimalPSK's table is in the scope**: every entry of it is in the scope, checked with the
criteria's own data and the model's evidence, which is the checks' own record, and with no leaf
closed in Lean's context, which the kernel decides (`TableScope.of_scopeB`). -/
private theorem tableScope : TableScope registry (D.withGraphSources []) registry_sourceTable :=
  TableScope.of_scopeB evidence_eq rfl
    (fun e he => (registry_sourceTable.checked e he).checks) registry_facts.kuLogged
    (by decide +kernel) (by decide +kernel)

/-- **MinimalPSK's carrier has the certificate** (`CarrierCertificate.of_structural`), every gap
proved: structural, without a table of variants or a group, argument-wise at every constructor. -/
theorem carrierCertificate : CarrierCertificate registry :=
  .of_structural (by decide +kernel) (GTermSignature.forall_of_funSymbols (by decide +kernel))

/-- **MinimalPSK's table of premise goals is in the scope** (`PremiseTableScope`): the kernel
decides that each entry passes the test of a premise entry (`SourceEntry.premiseScopeB`). -/
private theorem premiseTableScope :
    PremiseTableScope registry (D.withGraphSources []) registry_premiseTable :=
  ⟨registry_facts.kuLogged, rfl, by decide +kernel⟩

/-- MinimalPSK's rules pass the shape tests of the scope. -/
private theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

/-- The entries of the table of premise goals, certified as premise sources over the traces the
criteria keep. -/
private theorem premiseSources :
    ∀ g ∈ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises
        registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  evidence_eq ▸ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremisesExtendOn
    registry _ registry_premiseTable.checked

/-- The two tables as graph sources, certified over the traces the criteria keep. -/
private theorem tableSources :
    ∀ g ∈ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSources registry_sourceTable ++
        Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises
          registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_append
    (evidence_eq ▸ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesExtendOn registry _
      registry_sourceTable.checked) premiseSources

/-- **MinimalPSK's model is in the scope**: a structural carrier without tables of variants,
groups or commutative symbols, argument-wise at every constructor; rules without destructors whose
side conditions are on variables and Tamarin's intruder (the attacker's rules, `pub` and
`gen_fresh`, the construction rule of every constructor, each rule concluding a `KU` logging it
and each logging a `KU` concluding it, `fr` the only rule concluding `Fr`), which every registry
the frontend builds has (`registry_facts`, `RegistryFacts.ofSplit`); its table as its graph
sources, every entry of it in the scope, checked with the criteria's own data and the model's
evidence, which is the checks' own record, and with no leaf closed in Lean's context, which the
kernel decides (`TableScope.of_scopeB`), the entries of its table of premise goals as premise
sources, each in the scope by the kernel's verdict (`GraphScope.ofTables`), symbol tables with
every fact and action symbol, and no public name with a prime. -/
theorem modelScope : ModelScope registry D :=
  { registry_facts with
    graphSources := ⟨registry_sourceTable, tableScope, .ofTables rfl premiseTableScope
      carrierCertificate.invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- **MinimalPSK's criteria are in the scope**: the built-in criteria, with their forbidden patterns
and normal deduction's requirements, and a search that substitutes definitions as soon as it has
them. -/
theorem criteriaScope :
    CriteriaScope registry D [registryPairingHead] registryDeductionOrder
      (.ofConstruction registryFreshConstruction) :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _

/-- The built-in criteria's theory has no symbols: the attacks over them are in the strong form
(`SearchReachable.attack_of_solved`, `SearchReachable.not_holds_of_solved`). -/
example : NoTheorySymbols registryDeductionOrder := ⟨rfl, rfl⟩

/-- **The same, from the checks the earlier scope asked** (`CriteriaScope.of_checks`):
deconstruction before construction's check with the carrier's roots law, and fresh names'
construction check, with the registry's shape and a carrier without commutative symbols.  The requirements it
builds keep the traces of the ones the frontend declares. -/
example :=
  CriteriaScope.of_checks (heads := [registryPairingHead]) (GTermSignature.forall_of_funSymbols (by decide +kernel))
    registry_mergeFacts ⟨_, _, _, registry_split⟩
    (by decide +kernel) registryDeconstructionFirst.roots registryFreshConstruction (by simp)
    (by decide +kernel)

/-- The same data with the search's substitution of definitions off
(`tamalean.certifySubstitution false`, for measurements) are outside the criteria's part of the
scope (`CriteriaScope.eagerSubstitution`), a condition on the tool's configuration, not on the
model. -/
example : ¬CriteriaScope registry D.withoutEagerSubstitution [registryPairingHead]
    registryDeductionOrder (.ofConstruction registryFreshConstruction) :=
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
the scope, the witness evaluator decides its negation, and it is guarded as Tamarin asks.  Its
graph sources are its table's entries, which their plan checks certify: the table has no seeds, so
no other certificate is asked of them (`SourcesCertified.ofTables`, `SeedsCertified.unseeded`),
and the entries of its table of premise goals, which their certificates certify. -/
private theorem nonceSecrecyScope : LemmaScope registry D nonceSecrecy [] [registryPairingHead]
    registryDeductionOrder (.ofConstruction registryFreshConstruction) where
  model := modelScope
  carrier := carrierCertificate
  criteria := criteriaScope
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified :=
    ⟨registry_sourceTable, tableScope, .ofTables rfl (.unseeded rfl) premiseSources⟩

/-- **`certify` proves MinimalPSK's nonce secrecy, reports an attack on it, or runs out of
fuel**, whatever the fuel (`certify_proves`): the data `certify` runs with are the criteria's own
with the model's two tables as graph sources, which the tables' certificates certify
(`registry_sourceTable.checked`, `registry_premiseTable.checked`).  So the hypotheses of the
statement that `certify` proves the lemma hold of a model and a lemma of the scope. -/
example (fuel : Nat) := certify_proves nonceSecrecyScope (by simp) HasRedundancyCriteria.criteria
  tableSources rfl fuel "" true "attack" []

/-- **`certify` proves MinimalPSK's nonce secrecy as the `.spthy` file states it, against the
textbook attacker, reports an attack on it, or runs out of fuel**, whatever the fuel
(`certify_proves_lemma`), with no hypothesis left but the kernel's decisions and the model's
declarations: the lemma's scope above, its bridges to the registry's attacker
(`TraceFormula.stuckInvariantB`), decided by the kernel, and the model's facts about its rules
(`registry_mergeFacts`) and its requirements for the bridge from the textbook attacker
(`TextbookRequirements`), which the frontend declares.  No table
certificate is taken: the scope's table condition gives it. -/
example (fuel : Nat) := certify_proves_lemma registry_mergeFacts nonceSecrecyScope
  (by decide +kernel) (by simp) (heuristic := .searchOrder) fuel "" true "attack" []

/-- **The same in any order of the moves** (`certify … ranked_by h`, a model's
`DefaultHeuristic`): the scope is stated on the data without the heuristic, which neither the
plan checker nor the scope reads. -/
example (h : Tamalean.Engine.Refutation.Heuristic _) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts nonceSecrecyScope (by decide +kernel) (by simp)
    (heuristic := h) fuel "" true "attack" []

/-- A lemma about `KU` (`Test/Redundancy/Pairing.lean`, `ku_pair_component`): the attacker who
knows `<'1', x>` knows `x`, over the traces the criteria keep, Tamarin's reading of it. -/
private def kuPairComponent : TraceFormula protocolSig :=
  tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j

/-- **A lemma about `KU` is a lemma of the scope**: its negation's universal `∀ #j. ¬ KU(x) @ #j`
is guarded by `KU`, which the scope admits, as Tamarin admits any action as a guard
(`formulaToGuarded`): the trace read off a solved leaf logs a `KU` only where the leaf observes it
(`SolvedForm.SolvedBuilt.observed_of_logged`). -/
private theorem kuPairScope : LemmaScope registry D kuPairComponent [] [registryPairingHead]
    registryDeductionOrder (.ofConstruction registryFreshConstruction) where
  model := modelScope
  carrier := carrierCertificate
  criteria := criteriaScope
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified :=
    ⟨registry_sourceTable, tableScope, .ofTables rfl (.unseeded rfl) premiseSources⟩

/-- **`certify` proves the lemma about `KU`, reports an attack on it, or runs out of fuel**,
whatever the fuel (`certify_proves`), over the traces the criteria keep. -/
example (fuel : Nat) := certify_proves kuPairScope (by simp) HasRedundancyCriteria.criteria
  tableSources rfl fuel "" true "attack" []

/-- A lemma in the shape of a sources lemma: a nonce a step keeps as a secret is an initiator's,
or the attacker knew it before. -/
private def nonceSources : TraceFormula protocolSig :=
  tamarinFormula All A B n #i. Secret(A, B, n) @ #i
    ==> (Ex X Y #j. Running("R", "I", ⟨⟨X, Y⟩, n⟩) @ #j) | (Ex #k. KU(n) @ #k & #k < #i)

/-- **It is a lemma of the scope**: its negation's universal `∀ #k. ¬ KU(n) @ #k ∨ ¬ #k < #i` is
guarded by `KU`. -/
private theorem nonceSourcesScope : LemmaScope registry D nonceSources [] [registryPairingHead]
    registryDeductionOrder (.ofConstruction registryFreshConstruction) where
  model := modelScope
  carrier := carrierCertificate
  criteria := criteriaScope
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified :=
    ⟨registry_sourceTable, tableScope, .ofTables rfl (.unseeded rfl) premiseSources⟩

end MinimalPSK

/-! ## The seed's part of the scope, decided on a lemma's seed -/

open Lean Meta Elab Tactic Tamalean.Engine.Refutation.Interactive
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker in
/-- `seed_in_scope` enters the goal's seed as `refute_enter` does, unsimplified, and reports, as an
error, the checks the scope asks of it (`Ctx.seedScopeB`, `SeedScope`): it has no constraint but
formulas (`Ctx.formulasOnlyB`), applies no destructor (`Ctx.constructorOnlyB`),
its universals are guarded by actions other than the built-in `Fresh` (`Ctx.guardedUniversalsB`),
its existentials are guarded as the witness evaluator decides them, with the registry's theory
(`Ctx.guardedExistentialsB`), and so are its universals (`Ctx.decidedUniversalsB`); every binder
of its formulas occurs in its body (`Ctx.bindersOccurB`); none of its public names has a prime
(`Ctx.unprimedNamesB`); every application of it is at its symbol's arity (`Ctx.wellFormedB`). -/
elab "seed_in_scope" : tactic => do
  Tamalean.Engine.Tactics.ModelBridge.bridgeGoal "seed_in_scope"
  refuteEnterCore none "seed_in_scope" (entry := .fallback) (simplify := false)
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    let formulas ← kernelWhnf (← mkAppM ``Ctx.formulasOnlyB #[ctx])
    let noDestructor ← kernelWhnf (← mkAppM ``Ctx.constructorOnlyB #[ctx])
    let guarded ← kernelWhnf (← mkAppM ``Ctx.guardedUniversalsB #[ctx])
    let theory ← Tamalean.Engine.Refutation.Checker.mkAppMI ``GRuleRegistry.theory #[registry]
    let existentials ← kernelWhnf (← mkAppM ``Ctx.guardedExistentialsB #[theory, ctx])
    let universals ← kernelWhnf (← mkAppM ``Ctx.decidedUniversalsB #[theory, ctx])
    let binders ← kernelWhnf (← mkAppM ``Ctx.bindersOccurB #[ctx])
    let names ← kernelWhnf (← mkAppM ``Ctx.unprimedNamesB #[ctx])
    let wellFormed ← kernelWhnf (← mkAppM ``Ctx.wellFormedB #[ctx])
    throwError m!"formulas: {formulas}, noDestructor: {noDestructor}, \
      guarded: {guarded}, existentials: {existentials}, universals: {universals}, \
      binders: {binders}, names: {names}, wellFormed: {wellFormed}"

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : Tamalean.Examples.Minimal.Properties.nonceSecrecyProperty := by
  seed_in_scope

/-! ## Lemmas outside the scope -/

open Tamalean.Engine.Frontend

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

/-- error: formulas: true, noDestructor: false, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = ⟨a, b⟩ ==> not (a = a)) := by
  seed_in_scope

/-! The same lemma without the pair, its first element written as itself, is in the scope. -/

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i & B(a) @ #i ==> not (a = a)) := by
  seed_in_scope

/-! **A lemma with a name that has a prime is outside the scope**: the construction gives the
public variables a leaf leaves open the names `A'`, `B'`, …, and the name `A'` of the lemma could
be one of them.  No quoted name of Tamarin has a prime; the frontend takes a Lean string for a
name too, and a Lean string can have one. -/

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: false, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i & B(a) @ #i ==> not (a = "A'")) := by
  seed_in_scope

/-- The model's rules have no name with a prime. -/
example : FstLemma.registry.unprimedNamesB = true := by decide +kernel


/-- The model's rules that log a `KU` or a `K`, the attacker's, log nothing else. -/
example : FstLemma.registry.attackerActionsAloneB = true := by decide +kernel

/-! **A lemma whose negation has a universal guarded by `KU` is in the scope**: the check reads
such a universal as any other guarded universal, as Tamarin reads a guard against every action of
a system, `KU` among them (`impliedFormulas`): the trace read off a solved leaf logs a `KU` only
where the leaf observes it. -/

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (tamarinFormula All a #i. A(a) @ #i ==> Ex #j. KU(a) @ #j) := by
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
not decide it; `certify` ends at a solved leaf whose trace is no attack.  The lemma,
`All a #i. Act(a) @ #i ==> not (Ex y. not (Other(y) @ #i))`, is written with the constructors,
since `tamarinFormula` rejects it as unguarded, as Tamarin does. -/

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: false, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant TimeEq.registry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Act [.metaVar ⟨0⟩]) ⟨0⟩)
        (.neg (.exM .msg ⟨1⟩ (.neg (.action (.ProtoAction .Other [.metaVar ⟨1⟩]) ⟨0⟩))))))) := by
  seed_in_scope

/-! An existential that only an equality guards is in the scope: `∃x` of the negation is guarded
by `x = y`, through `y`, which `Act` guards, and `certify` refutes the lemma with an attack. -/

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant TimeEq.registry
    (tamarinFormula All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  seed_in_scope

/-! So is a time point that only an equality with one bound further out guards. -/

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant TimeEq.registry
    (tamarinFormula All a #i #j. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  seed_in_scope

/-! ## The Diffie–Hellman example's names

The Diffie–Hellman example is outside the scope by its carrier, which has an equational builtin.
Its rules and the seed of its lemma `ni_agreement_init`, whose names `'I'` and `'R'` the frontend
reads from Lean strings, have no name with a prime. -/

example : Tamalean.Examples.DH.Dh.registry.unprimedNamesB = true := by decide +kernel

/-- No rule of the Diffie–Hellman example logs a `KU` or a `K` together with another action. -/
example : Tamalean.Examples.DH.Dh.registry.attackerActionsAloneB = true := by decide +kernel

/-- error: formulas: true, noDestructor: true, guarded: true, existentials: true, universals: true, binders: true, names: true, wellFormed: true -/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant Tamalean.Examples.DH.Dh.registry
    Tamalean.Test.Frontend.DHModel.niAgreementInitFormula := by
  seed_in_scope

/-! ## A lemma whose negation has `⊥` among its parts

The true lemma `All a #i. A(a) @ #i ==> T`, over `FstLemma`, has the negation
`∃a #i. A(a) @ #i ∧ ⊥`, which is in the scope.  The search opens it, and closes the leaf with `⊥`
by the instance of `⊥` with no binding, which the checker accepts with no case
(`FormulaMoves.acceptedMoves_ne_nil_of_falsum`). -/

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- The seed of `All a #i. A(a) @ #i ==> T`. -/
private def falsumSeed : Ctx FstLemma.protocolSig :=
  [.formula (.exM .msg ⟨0⟩ (.exT ⟨0⟩
    (.and (.atom true (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)) .ff)))]

#guard falsumSeed.formulasOnlyB && falsumSeed.constructorOnlyB &&
  falsumSeed.guardedUniversalsB && falsumSeed.guardedExistentialsB FstLemma.registry.theory &&
  falsumSeed.bindersOccurB && falsumSeed.unprimedNamesB

/-- The search's state after its first `n` steps from a context, down the first case of each. -/
private def walk : Nat → Supply → Ctx FstLemma.protocolSig → Memo FstLemma.protocolSig →
    Option (Supply × Ctx FstLemma.protocolSig × Memo FstLemma.protocolSig)
  | 0, next, ctx, memo => some (next, ctx, memo)
  | n + 1, next, ctx, memo =>
      match searchStep FstLemma.registry {} next ctx memo with
      | .move r (c :: _) =>
          walk n c.1 c.2 (Memo.atCase FstLemma.registry {} next ctx
            (Memo.step FstLemma.registry {} ctx memo r next) r c)
      | _ => none

/-! The search opens the two existentials and the conjunction; at the leaf with `⊥` its first
move is the instance of `⊥`, which has no case. -/

#guard match walk 3 (Supply.ofCtx falsumSeed) falsumSeed {} with
  | some (next, ctx, memo) =>
      ctx.contains (.formula .ff) &&
        (searchStep FstLemma.registry {} next ctx memo matches .move (.instantiate .ff [] []) [])
  | none => false

#guard (checkReduction FstLemma.registry [.formula .ff] (.instantiate .ff [] [])) == some []

set_option tamalean.certifyStats true in
/--
info: certify: plan of 1 nodes, no leaf, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` proves `All a #i. A(a) @ #i ==> T`**: it enters the goal with the negation's
existentials and conjunction opened, so that its plan is the instance of `⊥` alone. -/
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩) .tt))) := by
  certify

/-! ## An equation of two names, or of one head at two arities

An equation that, as the leaf records it, is of two different names, or of two applications of one
head with two arities, is one the search does not decompose.  Two different names are closed under
every carrier: `atomDistinctClash` compares two sides without metavariables by their values, and
every carrier fixes names (`leafCloses_of_names`).  Two arities never occur in the scope: the seed
is well formed (`Ctx.wellFormedB`), and so is every context the checker reaches
(`Invariant.shape`), so two applications of one head have one arity.  The frontend reads no
fresh constant and checks every arity, so only a lemma written in Lean has such an equation.
Below, the definitions make the second equation of the variable `~5 = ~3`, which that closer closes
at once: over `FstLemma`'s carrier, with the search's substitution of definitions or without it,
and over the same carrier with a clash test that tells nothing apart.  A lemma that applies `pair`
to one argument is outside the scope; `certify` proves it all the same, the clash test of
`FstLemma`'s carrier telling the two pairs apart, as that of every carrier of the frontend does
(`GTermPattern.clashGated`). -/

/-- `All x #i. A(x) @ #i & x = ~3 & x = ~5 ==> F`, with two fresh names written in Lean. -/
private def twoFreshNames : TraceFormula FstLemma.protocolSig :=
  .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp
    (.and (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)
      (.and (.mEq (.metaVar ⟨0⟩) (.fresh 3)) (.mEq (.metaVar ⟨0⟩) (.fresh 5)))) .ff))

/-! The lemma is in the seed's part of the scope. -/

#guard (Refutation.Seed.seedOf twoFreshNames).seedScopeB FstLemma.registry.theory

set_option tamalean.certifyStats true in
/--
info: certify: plan of 1 nodes, 1 leaf, by a reflected closer: atomDistinctClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: ; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` proves `All x #i. A(x) @ #i & x = ~3 & x = ~5 ==> F`** at its seed: the
definitions make the second equation `~5 = ~3`, which the closer of distinct names closes. -/
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)
        (.and (.mEq (.metaVar ⟨0⟩) (.fresh 3)) (.mEq (.metaVar ⟨0⟩) (.fresh 5)))) .ff))) := by
  certify

set_option tamalean.certifySubstitution false in
set_option tamalean.certifyStats true in
/--
info: certify: plan of 1 nodes, 1 leaf, by a reflected closer: atomDistinctClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: ; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **The same without the search's substitution**: the closer reads the equation after the
definitions. -/
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)
        (.and (.mEq (.metaVar ⟨0⟩) (.fresh 3)) (.mEq (.metaVar ⟨0⟩) (.fresh 5)))) .ff))) := by
  certify

/-- `FstLemma`'s registry over its carrier with a clash test that tells nothing apart, which is
sound: a carrier of the scope may have it. -/
private def blindRegistry : GRuleRegistry FstLemma.protocolSig := FstLemma.registry

private instance : RegistryCarrier blindRegistry :=
  ⟨{ FstLemma.registry.theory with
      clashTerm := constFalse₂
      clashTerm_sound := fun h => by simp at h }⟩

/-- Its equations are `FstLemma`'s, and its normalizer is faithful to them. -/
private instance : ModuloTheory blindRegistry where
  equations := (inferInstance : ModuloTheory FstLemma.registry).equations

private instance : LawfulCarrier blindRegistry where
  normalizing := (inferInstance : LawfulCarrier FstLemma.registry).normalizing
  fresh_fixed := (inferInstance : LawfulCarrier FstLemma.registry).fresh_fixed
  const_fixed := (inferInstance : LawfulCarrier FstLemma.registry).const_fixed

/-! Its clash test does not tell `~5` from `~3`; `FstLemma`'s does. -/

#guard !blindRegistry.theory.clashTerm (.fresh 5) (.fresh 3)
#guard FstLemma.registry.theory.clashTerm (.fresh 5) (.fresh 3)

/-! At the lemma's seed, the blind carrier's clash test closes nothing, and the closer of distinct
names closes it. -/

#guard !clashEquation blindRegistry (Refutation.Seed.seedOf twoFreshNames)
#guard atomDistinctClash blindRegistry (Refutation.Seed.seedOf twoFreshNames)

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 1 nodes, 1 leaf, by a reflected closer: atomDistinctClash ×1, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: ; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify_all_traces` proves the lemma over the blind carrier**: the closer of distinct names
closes `~5 = ~3` whatever the clash test says. -/
example : ModuloTheory.Holds blindRegistry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)
        (.and (.mEq (.metaVar ⟨0⟩) (.fresh 3)) (.mEq (.metaVar ⟨0⟩) (.fresh 5)))) .ff))) := by
  certify_all_traces

set_option tamalean.certifyStats true in
/--
warning: certify: this lemma is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the atom `?0 = pair(?1)` of the lemma's negation applies a symbol to another number of arguments than its arity.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: clashEquation ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` proves `All x y #i. A(x) @ #i & B(y) @ #i & x = pair(y) & x = pair(y, y) ==> F`**,
with `pair` applied to one argument in Lean: it substitutes the first definition of `x`, and the
leaf's equation of the two pairs, of two arities, is one the clash test tells apart.  The lemma is
outside the scope (below). -/
example : ModuloTheory.HoldsNonRedundant FstLemma.registry
    (.allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)
        (.and (.action (.ProtoAction .B [.metaVar ⟨1⟩]) ⟨0⟩)
          (.and (.mEq (.metaVar ⟨0⟩) (.func FstLemma.Fun.pair [.metaVar ⟨1⟩]))
            (.mEq (.metaVar ⟨0⟩)
              (.func FstLemma.Fun.pair [.metaVar ⟨1⟩, .metaVar ⟨1⟩]))))) .ff)))) := by
  certify

/-- `All x y #i. A(x) @ #i & B(y) @ #i & x = pair(y) & x = pair(y, y) ==> F`, as above. -/
private def onePair : TraceFormula FstLemma.protocolSig :=
  .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
    (.and (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨0⟩)
      (.and (.action (.ProtoAction .B [.metaVar ⟨1⟩]) ⟨0⟩)
        (.and (.mEq (.metaVar ⟨0⟩) (.func FstLemma.Fun.pair [.metaVar ⟨1⟩]))
          (.mEq (.metaVar ⟨0⟩)
            (.func FstLemma.Fun.pair [.metaVar ⟨1⟩, .metaVar ⟨1⟩]))))) .ff)))

/-! **A seed that applies a symbol at another arity than its own is outside the scope**
(`SeedScope.wellFormed`): `pair` applied to one argument.  Its other checks pass. -/

#guard !(Refutation.Seed.seedOf onePair).wellFormedB
#guard !(Refutation.Seed.seedOf onePair).seedScopeB FstLemma.registry.theory
#guard (Refutation.Seed.seedOf onePair).constructorOnlyB &&
  (Refutation.Seed.seedOf onePair).unprimedNamesB &&
  (Refutation.Seed.seedOf onePair).bindersOccurB

/-! **Data at another arity are refused** (`Reduction.dataPasses`): `Reached` follows no
reduction whose data apply a symbol at another arity than its own, the search's filter keeps none
(`acceptedMoves`, `Reduction.dataChecked`), and neither does a plan the search keeps (`planKept`).
An instance binding `x` to `pair(y)` is refused, the same at `pair(y, y)` is not. -/

#guard !(Refutation.Reduction.instantiate (.tt : NNFFormula FstLemma.protocolSig)
  [(⟨0⟩, .func FstLemma.Fun.pair [.metaVar ⟨1⟩])] []).dataPasses .wellFormed
#guard !(Refutation.Reduction.instantiate (.tt : NNFFormula FstLemma.protocolSig)
  [(⟨0⟩, .func FstLemma.Fun.pair [.metaVar ⟨1⟩])] []).dataChecked
#guard (Refutation.Reduction.instantiate (.tt : NNFFormula FstLemma.protocolSig)
  [(⟨0⟩, .func FstLemma.Fun.pair [.metaVar ⟨1⟩, .metaVar ⟨1⟩])] []).dataChecked
#guard !(Refutation.Plan.reduce (.instantiate (.tt : NNFFormula FstLemma.protocolSig)
  [(⟨0⟩, .func FstLemma.Fun.pair [.metaVar ⟨1⟩])] []) [.close .contra]).dataPasses
    .wellFormed
#guard !(Refutation.LeafPlan.reduce (.instantiate (.tt : NNFFormula FstLemma.protocolSig)
  [(⟨0⟩, .func FstLemma.Fun.pair [.metaVar ⟨1⟩])] []) [.leaf .lean]).dataPasses
    .wellFormed

/-- A context that observes `A(pair(~1))`, `pair` at one argument, and the universal
`∀x #i. ¬A(x) @ #i`, guarded by `A`. -/
private def illFormedObservation : Ctx FstLemma.protocolSig :=
  [.formula (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.atom false (.action (.ProtoAction .A [.metaVar ⟨0⟩])
      ⟨0⟩)))),
    Constraint.observed (.ProtoAction .A [.func FstLemma.Fun.pair [.fresh 1]]) ⟨1⟩]

/-- The same with `pair` at its two arguments. -/
private def wellFormedObservation : Ctx FstLemma.protocolSig :=
  [.formula (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.atom false (.action (.ProtoAction .A [.metaVar ⟨0⟩])
      ⟨0⟩)))),
    Constraint.observed (.ProtoAction .A [.func FstLemma.Fun.pair [.fresh 1, .fresh 1]]) ⟨1⟩]

/-! **The saturation skips an instance at another arity**: the universal's guard matches the
observation and binds `x` to `pair(~1)`, which the search's test refuses, so the saturation
proposes no instance there; at `pair(~1, ~1)` it proposes the instance. -/

#guard (saturationMove? FstLemma.registry illFormedObservation {}).isNone
#guard (saturationMove? FstLemma.registry wellFormedObservation {}).isSome

/-! ## A negated action at a slot without an observed action

A negated action at a slot whose class has neither a node nor an observed action holds on the
trace read off a solved leaf: the class gets a dummy `fr` of a name of its own
(`SolvedForm.dummyStep`), and the solved check reads no such action as a failure.  Before, the
check did, and the gap on it was closed only from a seed that covers the free slots of its
formulas with an action (`SlotsCovered`): without a source table, every leaf the search reaches
covers them (`SearchReachable.slotsCovered`), and at a leaf that has opened all its formulas a
covered slot has a node or an observed action in its class (`SlotsCovered.anchored`).  The seed
`[¬Finish()@#0]` of MinimalPSK does not cover `#0`.  The seed of a closed lemma can be such a
seed too, where the lemma's time point has no guard: the seed of
`All #i #j. A()@#i & not (B()@#j) ==> F` (written by hand: the property DSL refuses the unguarded
`#j`) passes every check of the seed's part of the
scope, and has `¬B()@#1` at a slot that nothing guards, which it does not cover.  The statement
about the lemma excludes it, as Tamarin does: `#j` is unguarded (`LemmaScope.guarded`), and the
witness evaluator does not decide its negation (`LemmaScope.negationDecided`).  The seed of
`All #i. A()@#i | B()@#i ==> C()@#i` has `¬C()@#0`, whose slot only the disjunction guards, until
the search splits it; it covers the slot, but Tamarin refuses the lemma, whose antecedent is no
conjunction of guards, and so does the statement about the lemma.  The seed of a guarded lemma
covers its slots (`SlotsCovered.of_certifySeed`): that of `All #i #j. A()@#i & #i = #j ==> C()@#j`
solves the time equation, and has `¬C()@#0` at the slot of its observation. -/

tamarin_theory NegSlot
rule R1:
  [ ] --[ A(), B(), C() ]-> [ ]
end

section NegSlot

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Seed Tamalean.Engine.Refutation.Seed NegSlot

/-- `All #i #j. A()@#i & not (B()@#j) ==> F`. -/
private def unguarded : TraceFormula protocolSig :=
  .allT ⟨0⟩ (.allT ⟨1⟩ (.imp (.and (.action (.ProtoAction .A []) ⟨0⟩)
    (.neg (.action (.ProtoAction .B []) ⟨1⟩))) .ff))

#guard seedOf unguarded == ([Constraint.observed (.ProtoAction .A []) ⟨0⟩,
  .formula (.atom false (.action (.ProtoAction .B []) ⟨1⟩)), .formula .tt] : Ctx protocolSig)

#guard (unguarded.toNNF true).closed && (seedOf unguarded).seedScopeB registry.theory &&
  !TraceEval.decidesB registry.theory (unguarded.toNNF false) && !unguarded.guardedB

/-- `All #i. A()@#i | B()@#i ==> C()@#i`. -/
private def disjunctive : TraceFormula protocolSig :=
  .allT ⟨0⟩ (.imp (.or (.action (.ProtoAction .A []) ⟨0⟩) (.action (.ProtoAction .B []) ⟨0⟩))
    (.action (.ProtoAction .C []) ⟨0⟩))

#guard seedOf disjunctive == ([.formula (.or (.atom true (.action (.ProtoAction .A []) ⟨0⟩))
    (.atom true (.action (.ProtoAction .B []) ⟨0⟩))),
  .formula (.atom false (.action (.ProtoAction .C []) ⟨0⟩))] : Ctx protocolSig)

#guard (disjunctive.toNNF true).closed && (seedOf disjunctive).seedScopeB registry.theory &&
  TraceEval.decidesB registry.theory (disjunctive.toNNF false) && !disjunctive.guardedB

/-- `All #i #j. A()@#i & #i = #j ==> C()@#j`. -/
private def timeEq : TraceFormula protocolSig :=
  .allT ⟨0⟩ (.allT ⟨1⟩ (.imp (.and (.action (.ProtoAction .A []) ⟨0⟩) (.tEq ⟨0⟩ ⟨1⟩))
    (.action (.ProtoAction .C []) ⟨1⟩)))

#guard seedOf timeEq == ([Constraint.observed (.ProtoAction .A []) ⟨0⟩,
  .formula (.atom false (.action (.ProtoAction .C []) ⟨0⟩))] : Ctx protocolSig)

#guard (timeEq.toNNF true).closed && timeEq.guardedB

open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search in
/-- The seed of `All #i #j. A()@#i & #i = #j ==> C()@#j` covers its slots, as the seed of every
closed guarded lemma does. -/
example : SlotsCovered (seedOf timeEq) := seedOf_slotsCovered (by decide +kernel) (by decide +kernel)

open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search in
/-- The seed of `All #i. A()@#i | B()@#i ==> C()@#i` covers its slot: the disjunction guards it,
an action at `#0` on each side. -/
example : SlotsCovered ([.formula (.or (.atom true (.action (.ProtoAction .A []) ⟨0⟩))
    (.atom true (.action (.ProtoAction .B []) ⟨0⟩))),
    .formula (.atom false (.action (.ProtoAction .C []) ⟨0⟩))] : Ctx protocolSig) := by
  have hcov : Covered ([.formula (.or (.atom true (.action (.ProtoAction .A []) ⟨0⟩))
      (.atom true (.action (.ProtoAction .B []) ⟨0⟩))),
      .formula (.atom false (.action (.ProtoAction .C []) ⟨0⟩))] : Ctx protocolSig) ⟨0⟩ :=
    Covered.of_guards List.mem_cons_self (.or (.action _ _) (.action _ _))
  intro φ hφ _ s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Constraint.formula.injEq] at hφ
  rcases hφ with rfl | rfl <;>
    simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas] at hs <;>
    subst hs <;> exact hcov

open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search in
/-- The seed of `All #i #j. A()@#i & not (B()@#j) ==> F` does not cover its slot `#1`: no node,
no observed action and no equation of slots puts it in a class with an action, and no formula of
the seed guards it.  The statement about the lemma excludes the lemma (`LemmaScope.guarded`,
`LemmaScope.negationDecided`). -/
example : ¬SlotsCovered ([Constraint.observed (.ProtoAction .A []) ⟨0⟩,
    .formula (.atom false (.action (.ProtoAction .B []) ⟨1⟩)), .formula .tt] : Ctx protocolSig) := by
  intro h
  obtain ⟨n, hn⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl ⟨1⟩
    (by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
  induction n with
  | zero =>
      rcases hn with ⟨t, N, hN, -⟩ | ⟨B, t, hB, ht⟩
      · simp [Constraint.observed] at hN
      · simp only [Constraint.observed, List.mem_cons, Constraint.formula.injEq,
          List.not_mem_nil, or_false] at hB
        rcases hB with hB | hB | hB
        · simp only [NNFFormula.atom.injEq, FormulaAtom.action.injEq] at hB
          obtain ⟨-, -, rfl⟩ := hB
          have : sameSlot ([Constraint.observed (.ProtoAction .A []) ⟨0⟩,
              .formula (.atom false (.action (.ProtoAction .B []) ⟨1⟩)), .formula .tt] :
              Ctx protocolSig) ⟨0⟩ ⟨1⟩ = false := rfl
          rw [this] at ht
          cases ht
        · simp at hB
        · cases hB
  | succ n ih =>
      rcases hn with hn | ⟨ψ, hψ, hg⟩
      · exact ih hn
      · simp only [Constraint.observed, List.mem_cons, Constraint.formula.injEq,
          List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl
        · cases hg with
          | ff _ hf => cases hf
        · cases hg with
          | ff _ hf => cases hf
        · cases hg with
          | ff _ hf => cases hf

end NegSlot

/-! ## A `KU` at a slot without a rule, whose class has a step

A run starts with a fresh name, and a public name the attacker sends is accepted (the model of
`known_late` in `Tamalean/Test/Search/ReportedTraces.lean`, here with the built-in criteria).  The
lemma that the attacker knows an accepted name before any run starts is false, and it is in the
scope: it mentions `KU` in its antecedent only, so its seed observes `KU(x) @ #j`.  The search
splits its negation's `¬(#j < #i)`.  In the case `#j = #i`, once the two loggings of `KU(x)` are
merged, the leaf observes the `KU` at slots without a rule, of the class of the `Start` step, which
does not log it (`ActionFailure.foreignAction`).  The search's last tier proposes the origin of
each there, since the built-in criteria merge two loggings of one `KU` (`actionMoves`,
`knowledgeOrigin`), and every case of the origin closes.  Before, the search took no origin of
such a `KU`, and stopped at that leaf without a move.  The leaf of the other case, `#i < #j`, is
solved, and `certify` reports its trace. -/

section KnownLate

tamarin_theory KnownLate
rule Start:
  [ Fr(~n) ]
  --[ Started(~n) ]->
  [ ]
rule Accept:
  [ In($x) ]
  --[ Accepted($x) ]->
  [ ]
end

open KnownLate Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

/-- The data `certify` runs with on the model: its criteria's, the built-in ones'. -/
abbrev knownD := (HasRedundancyCriteria.criteria (registry := registry)).checkerData

/-- **The model's carrier has the certificate** (`CarrierCertificate.of_structural`). -/
theorem knownLateCarrier : CarrierCertificate registry :=
  .of_structural (by decide +kernel) (GTermSignature.forall_of_funSymbols (by decide +kernel))

/-- **The model is in the scope**, with the empty source table. -/
theorem knownLateModelScope : ModelScope registry knownD :=
  { registry_facts with
    graphSources := ⟨[], TableScope.nil, .ofTable rfl⟩
    tables := ⟨nofun, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- The attacker knows an accepted name before any run starts: false. -/
private def knownFirst : TraceFormula protocolSig :=
  tamarinFormula All n x #i #j #k. Started(n) @ #i & Accepted(x) @ #k & KU(x) @ #j ==> #j < #i

/-- **The lemma is in the scope of the statement about a lemma** (`LemmaScope`), with no reused
lemma. -/
example : LemmaScope registry knownD knownFirst [] [registryPairingHead] registryDeductionOrder
    (.ofConstruction registryFreshConstruction) where
  model := knownLateModelScope
  carrier := knownLateCarrier
  criteria := CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified := ⟨[], TableScope.nil, .ofTable rfl (.unseeded rfl)⟩

/-- The search from the seed of `knownFirst` with `fuel`, and each of its open leaves: whether its
path ran out of fuel, the condition of the solved check it fails first, whether that is a `KU`
observed at a slot without a rule, and the tags of the moves the last tier proposes for its
observed actions (`actionMoves`), with the criteria's data and with the same data without the
merge of two loggings of one `KU`. -/
private def knownLeaves (fuel : Nat) :
    List (Bool × Option String × Bool × List String × List String) :=
  match synthPlanE registry knownD fuel (Seed.seedOf knownFirst) with
  | .ok _ => []
  | .error ls => ls.map fun l =>
      (l.fuelOut, (leafFailure registry knownD [] l).toOption.bind (·.map (·.condition)),
        (match leafFailure registry knownD [] l with
          | .ok (some (.goal (.action (.foreignAction (.KU _) s)))) => !hasRuleAt l.ctx s
          | _ => false),
        (actionMoves registry knownD l.ctx).map reductionTag,
        (actionMoves registry { knownD with kuUnique := false } l.ctx).map reductionTag)

-- with the fuel for three steps, the search stops at the leaf of the case `#j = #i`, which fails
-- the check with an observed `KU`: the criteria's merge has made the two loggings of `KU` one step,
-- and the renaming of its slot (`substituteSlot`) one logging, which the second renaming puts at
-- the slot of `Start`; the last tier proposes its origin, with the merge and without it
#guard knownLeaves 3 == [(true, some "observed actions", false, ["solveAction"], ["solveAction"]),
  (false, none, false, [], [])]
-- with more, the search closes that case: the one open leaf left is solved
#guard knownLeaves 40 == [(false, none, false, [], [])]

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the
kernel checked that it is a trace of the model that violates the lemma's formula and passes the
model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (5 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. Start: [Fr(~0)] --[Started(~0)]-> []
  2. pub: [] --[KU($A')]-> [KU($A')]
  3. isend: [KU($A')] --[K($A')]-> [In($A')]
  4. Accept: [In($A')] --[Accepted($A')]-> []
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry knownFirst := by
  certify

end KnownLate

/-! ## The gaps -/

/-- The fields of the structure `n`, and how many of them are marked as a gap: their docstring
starts with `TODO (completeness gap):`. -/
meta def markedFields (n : Name) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let fields := getStructureFields env n
  let marked ← fields.filterM fun f => do
    return ((← findDocString? env (n ++ f)).getD "").startsWith "TODO (completeness gap):"
  return (fields.size, marked.size)

/-! `EvaluatorGap` is a hypothesis of the statements from a seed only: the statement about the
lemma closes it (`EvaluatorGap.of_certifySeed`), so its field is no gap. -/

/-- info: (1, 0) -/
#guard_msgs in
#eval markedFields ``EvaluatorGap

/-- The declarations of the statements' namespace whose docstring starts with
`TODO (completeness gap):`: a hypothesis of a statement that is a gap. -/
meta def markedGaps : MetaM (List Name) := do
  let env ← getEnv
  let mut out := []
  for (n, _) in env.constants.toList do
    if (`Tamalean.Metatheory.Refutation.Search).isPrefixOf n then
      if ((← findDocString? env n).getD "").startsWith "TODO (completeness gap):" then
        out := n :: out
  return (out.toArray.qsort (·.toString < ·.toString)).toList

/-! The gaps are the fields of the carrier's certificate that a structural carrier gets from the
proofs (`CarrierCertificate.of_structural`) and every other carrier, WireGuard's among them,
takes as hypotheses (`CarrierGaps`): the statements take no other hypothesis on the moves, nor on
the trace read off a leaf.  A change that discharges one deletes its field here. -/

/--
info: [`Tamalean.Metatheory.Refutation.Search.CarrierGaps.equation,
  `Tamalean.Metatheory.Refutation.Search.CarrierGaps.realized,
  `Tamalean.Metatheory.Refutation.Search.CarrierGaps.reducible, `Tamalean.Metatheory.Refutation.Search.CarrierGaps.sort,
  `Tamalean.Metatheory.Refutation.Search.CarrierGaps.trace]
-/
#guard_msgs in
#eval markedGaps

/-- info: (5, 5) -/
#guard_msgs in
#eval markedFields ``CarrierGaps

open Tamalean.Metatheory.Witness Tamalean.Engine.Witness Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker in
/-- **The gap `realized` as main stated it gives the narrowed one**: the narrowing adds only the
premise `RealizedResidual`, and `BuiltFromSolved` reads neither `SolvedPre` nor `TermFacts`. -/
example {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {l : OpenLeaf Sig} {w : List (StepD Sig)} {rz : Realization Sig},
      AnyCriteriaScope registry D ctx₀ → LemmasHold registry lemmas →
      BuiltFromSolved registry D lemmas ctx₀ l w rz →
      CtxRealized registry (traceOfD registry w) l.ctx.withoutLast) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {l : OpenLeaf Sig} {w : List (StepD Sig)} {rz : Realization Sig},
      AnyCriteriaScope registry D ctx₀ → LemmasHold registry lemmas →
      BuiltFromSolved registry D lemmas ctx₀ l w rz → RealizedResidual registry D →
      CtxRealized registry (traceOfD registry w) l.ctx.withoutLast :=
  fun S hlem hB _ => old S hlem hB

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm in
/-- **The gap `equation` as main stated it gives the narrowed one**: the narrowing adds only the
premise `EquationResidual`. -/
example {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : MovesAt registry fun f => ∃ a b, f = .equations (.equation a b)) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      EquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho _ _ _ hf
  exact old S ho ⟨_, _, rfl⟩ hf

section SortAsMain

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The cases that leave a sorted metavariable defined by a group term unsolved, as main states
them before the search decomposed an equation between pairs that hides a group definition, and
before the linear moves in a torsion-free group: with `unequated`, a definition read off an equation
between argument-wise applications, and with `coefficients` read without the premise that the
search has no linear move on the equation. -/
inductive MainGroupUnsolved (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) : Prop where
  | unequated : (¬ ∃ d ∈ ctx, isEquationOf t (.metaVar x) d = true) →
      MainGroupUnsolved registry ctx x t
  | arity (G : SymbolGroup Sig.toGTermSignature) : G ∈ registry.theory.groups →
      G.headed t = true → (Sig.funArity G.op ≠ 2 ∨ ∃ i, G.inv = some i ∧ Sig.funArity i ≠ 1) →
      MainGroupUnsolved registry ctx x t
  | coefficients : (∀ G ∈ registry.theory.groups, G.headed t = true → ∀ y ∈ t.metas,
      groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, t]) (.metaVar x))).metas ∧
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, .metaVar x]) t)).metas) →
      MainGroupUnsolved registry ctx x t

/-- The residual cases of a sort condition, as main states them, with main's `GroupUnsolved`. -/
inductive MainSortResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) :
    GTermCondition Sig.toGTermSignature → Prop where
  | groupDefined (c : GTermCondition Sig.toGTermSignature) (x : TermMetaId) (h : Sig.FunSym)
      (bs : List Sig.GTermPattern) : condPattern c = .metaVar x →
      defsSubst (ctxDefs registry.theory ctx) x = .func h bs →
      registry.theory.groups.any (·.headed (.func h bs)) = true →
      MainGroupUnsolved registry ctx x (.func h bs) →
      MainSortResidual registry ctx c
  | otherHead (c : GTermCondition Sig.toGTermSignature) (f : Sig.FunSym)
      (as : List Sig.GTermPattern) :
      resolvedIn registry ctx (condPattern c) = .func f as → as ≠ [] →
      Sig.isDestructor f = false → as.length = Sig.funArity f →
      registry.theory.argwise f = false →
      splitVariantsOf registry.theory f as.length = none →
      registry.theory.groups.any (·.headed (.func f as)) = false →
      (∀ V, variantsOf registry.theory f as.length = some V →
        ∃ v ∈ V.cases, (variantArgHead registry.theory v v.result).isSome = false) →
      MainSortResidual registry ctx c

/-- Each narrowed case of an unsolved group definition is one of main's: the narrowing drops
`unequated`, and adds to `coefficients` only the premise that the search has no linear move on the
equation in a torsion-free group (`linearMove`). -/
theorem MainGroupUnsolved.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} (h : GroupUnsolved registry ctx x t) :
    MainGroupUnsolved registry ctx x t := by
  cases h with
  | arity G h₁ h₂ h₃ => exact .arity G h₁ h₂ h₃
  | coefficients h₁ _ => exact .coefficients h₁

/-- Each narrowed residual case of a sort condition is one of main's. -/
theorem MainSortResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (h : SortResidual registry ctx c) :
    MainSortResidual registry ctx c := by
  cases h with
  | groupDefined x f bs h₁ h₂ h₃ h₄ => exact .groupDefined _ x f bs h₁ h₂ h₃ (.of_narrowed h₄)
  | otherHead f as h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => exact .otherHead _ f as h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

/-- **The gap `sort` as main stated it gives the narrowed one**: the narrowing drops the case
`unequated` of an unsolved group definition, a definition read off an equation between
argument-wise applications, which the search now decomposes, and adds to the case `coefficients`
the premise that the search has no linear move on the equation in a torsion-free group. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      ∀ {c : GTermCondition Sig.toGTermSignature}, MainSortResidual registry l.ctx c →
      leafFailure registry D lemmas l = .ok (some (.equations (.sort c))) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      ∀ {c : GTermCondition Sig.toGTermSignature}, SortResidual registry l.ctx c →
      leafFailure registry D lemmas l = .ok (some (.equations (.sort c))) →
        HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho _ hr hf
  exact old S ho (.of_narrowed hr) hf

end SortAsMain

section GroundAsMain

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The cases the moves and closers at the ground heads leave, as main states them before the
narrowing of `occurs`, which read the occurs check below argument-wise heads only
(`occursPair`), and of `coveredModulo`, which did not say that the irreducible pattern after the
definitions is no open normal form, nor that the normal-form conditions leave a residual case, and
before the split of an application where the occurs check stops (`occursSplitTargets`) was a
move. -/
inductive MainGroundResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig) :
    Prop where
  | split (l r : Sig.GTermPattern) :
      ((l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx) →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) l r = false →
      (l, r) ∈ memo.variantSplit → MainGroundResidual registry ctx memo
  | coveredModulo (l i : Sig.GTermPattern) :
      Constraint.irreducible i ∈ ctx → resolvedIn registry ctx l = l →
      sameValue registry.theory l (resolvedIn registry ctx i) = true →
      resolvedIn registry ctx i ≠ l → MainGroundResidual registry ctx memo
  | occurs (m : TermMetaId) (R : Sig.GTermPattern) :
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx) →
      resolvedIn registry ctx R = R → R ≠ .metaVar m →
      occursPair registry.theory.argwise (.metaVar m) R = false →
      (∀ f as, R = .func f as → (variantsOf registry.theory f as.length).isSome = true →
        (irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) R).isSome =
          true) →
      MainGroundResidual registry ctx memo

/-- An equation an open leaf fails at one of a base's heads, as main states it before the
narrowing that leaves out a side the leaf marks irreducible that the closers or the decomposition
read against the other (`MarkedSide`), and a metavariable below argument-wise heads and marked
applications only, which the occurs check closes. -/
inductive MainBaseEquation (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (B : Sig.FunSym → Bool)
    (l : OpenLeaf Sig) : Prop where
  | step (p q : Sig.GTermPattern) : Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      resolvedIn registry l.ctx p = p → resolvedIn registry l.ctx q = q →
      checkDecomposeTermEqReduction registry l.next l.ctx p q = none →
      HeadsClash registry l.ctx p q = false →
      (∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true) → MainBaseEquation registry B l
  | occurs (m : TermMetaId) (R : Sig.GTermPattern) :
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx) →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry l.ctx (.metaVar m) = .metaVar m → resolvedIn registry l.ctx R = R →
      R ≠ .metaVar m → occursPair registry.theory.argwise (.metaVar m) R = false →
      (∃ f as, R = .func f as ∧ B f = true) → MainBaseEquation registry B l

/-- An equation an open leaf fails at one of a base's heads, as the narrowing that leaves out a
side the leaf marks irreducible (`MarkedSide`) states it, before the narrowing that leaves out the
equations the search's moves in a group answer (`GroupLeft`). -/
inductive MarkedBaseEquation (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (B : Sig.FunSym → Bool)
    (l : OpenLeaf Sig) : Prop where
  | step (p q : Sig.GTermPattern) : Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      resolvedIn registry l.ctx p = p → resolvedIn registry l.ctx q = q →
      checkDecomposeTermEqReduction registry l.next l.ctx p q = none →
      HeadsClash registry l.ctx p q = false →
      (∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true) →
      ¬ MarkedSide registry l.ctx p q → ¬ MarkedSide registry l.ctx q p →
      MarkedBaseEquation registry B l
  | occurs (m : TermMetaId) (R : Sig.GTermPattern) :
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx) →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry l.ctx (.metaVar m) = .metaVar m → resolvedIn registry l.ctx R = R →
      R ≠ .metaVar m →
      occursPairIn registry.theory.argwise
        ((irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx)) (.metaVar m) R =
          false →
      (∃ f as, R = .func f as ∧ B f = true) → MarkedBaseEquation registry B l

/-- **An equation the search's moves and closers in a group leave, before the root on a side that
is an unsorted metavariable was read** (`GroupLeft`): the linear move was read only where neither
side is an unsorted metavariable, so `?0 = inv(?0)`, whose root is `?0 = one`, was left. -/
def GroupLeftSides (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ¬ CountedApart registry (readCtx ctx) l r ∧
  AtomsSettled registry ctx memo l r ∧
  (AppsSettled registry ctx memo l r ∨ SmallerFails registry ctx l r) ∧
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    Sig.funArity G.op = 2 → (∀ i, G.inv = some i → Sig.funArity i = 1) →
    (∀ y ∈ l.metas ++ r.metas, groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, r]) l)).metas ∧
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, l]) r)).metas) ∧
    (registry.theory.torsionFree G = true →
      (∀ y, groupSorted registry ctx y = false → l ≠ .metaVar y ∧ r ≠ .metaVar y) →
      linearMove registry.theory (groupSorted registry ctx)
        (hasDef (ctxDefs registry.theory ctx)) G l r = none)

/-- Each equation the narrowed `GroupLeft` leaves is one the one before leaves: it drops the
premise that no side is an unsorted metavariable from the linear move. -/
theorem GroupLeftSides.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {l r : Sig.GTermPattern} (h : GroupLeft registry ctx memo l r) :
    GroupLeftSides registry ctx memo l r :=
  ⟨h.1, h.2.1, h.2.2.1, fun G hG hhd hop hinv =>
    ⟨(h.2.2.2 G hG hhd hop hinv).1, fun htf _ => (h.2.2.2 G hG hhd hop hinv).2 htf⟩⟩

/-- **An equation the search's moves and closers in a group leave, as the narrowing at a group's
heads stated it** (`GroupLeft`), before the split of two applications was read: no pairs of
applications (`AppsSettled`). -/
def GroupLeftBefore (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (l r : Sig.GTermPattern) : Prop :=
  ¬ CountedApart registry (readCtx ctx) l r ∧
  AtomsSettled registry ctx memo l r ∧
  ∀ G ∈ registry.theory.groups, (G.headed l || G.headed r) = true →
    Sig.funArity G.op = 2 → (∀ i, G.inv = some i → Sig.funArity i = 1) →
    (∀ y ∈ l.metas ++ r.metas, groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, r]) l)).metas ∧
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, l]) r)).metas) ∧
    (registry.theory.torsionFree G = true →
      (∀ y, groupSorted registry ctx y = false → l ≠ .metaVar y ∧ r ≠ .metaVar y) →
      linearMove registry.theory (groupSorted registry ctx)
        (hasDef (ctxDefs registry.theory ctx)) G l r = none)

/-- Each equation the narrowed `GroupLeft` leaves is one the one before leaves: it adds the pairs
of applications (`AppsSettled`), unless the leaf fails a smaller equation. -/
theorem GroupLeftBefore.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {l r : Sig.GTermPattern} (h : GroupLeftSides registry ctx memo l r) :
    GroupLeftBefore registry ctx memo l r :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- An equation an open leaf fails at one of a base's heads, as the narrowing at a group's heads
states it (`GroupLeftBefore`), before the split of two applications was read and before `step`
asked for a smallest equation that fails. -/
inductive GroupBaseEquation (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (B : Sig.FunSym → Bool)
    (l : OpenLeaf Sig) : Prop where
  | step (p q : Sig.GTermPattern) : Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      resolvedIn registry l.ctx p = p → resolvedIn registry l.ctx q = q →
      checkDecomposeTermEqReduction registry l.next l.ctx p q = none →
      HeadsClash registry l.ctx p q = false →
      (∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true) →
      ¬ MarkedSide registry l.ctx p q → ¬ MarkedSide registry l.ctx q p →
      GroupLeftBefore registry l.ctx l.memo p q → GroupBaseEquation registry B l
  | occurs (m : TermMetaId) (R : Sig.GTermPattern) :
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx) →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry l.ctx (.metaVar m) = .metaVar m → resolvedIn registry l.ctx R = R →
      R ≠ .metaVar m →
      occursPairIn registry.theory.argwise
        ((irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx)) (.metaVar m) R =
          false →
      (∃ f as, R = .func f as ∧ B f = true) →
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx →
        GroupLeftBefore registry l.ctx l.memo (.metaVar m) R) →
      (Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx →
        GroupLeftBefore registry l.ctx l.memo R (.metaVar m)) →
      GroupBaseEquation registry B l

/-- Each narrowed equation at a base's heads is one of those before the split of two applications
was read: `step` and `occurs` add to `GroupLeft` the pairs of applications, unless the leaf fails
a smaller equation (`GroupLeftBefore.of_narrowed`), and `step` adds the premise that no smaller
equation fails, so that its pairs of applications are settled. -/
theorem GroupBaseEquation.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {B : Sig.FunSym → Bool}
    {l : OpenLeaf Sig} (h : BaseEquation registry B l) : GroupBaseEquation registry B l := by
  cases h with
  | step p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ _ =>
      exact .step p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ (.of_narrowed (.of_narrowed h₁₀))
  | occurs m R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
      exact .occurs m R h₁ h₂ h₃ h₄ h₅ h₆ h₇ (fun h => .of_narrowed (.of_narrowed (h₈ h)))
        (fun h => .of_narrowed (.of_narrowed (h₉ h)))

/-- **At `step`, the pairs of applications are settled**: the narrowed case says that no smaller
equation fails, so `GroupLeft`'s pairs of applications are equal open terms, apart in the leaf, or
split on the path (`AppsSettled`); `pk(?0)·?2·?2 = pk(?1)` with nothing said of `pk(?0)` and
`pk(?1)` is no longer a case. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig} {memo : Memo Sig}
    {p q : Sig.GTermPattern} (h : GroupLeft registry ctx memo p q)
    (hs : ¬ SmallerFails registry ctx p q) : AppsSettled registry ctx memo p q :=
  h.2.2.1.resolve_right hs

/-- Each equation at a base's heads, as the narrowing at a group's heads states it, is one of
those before that narrowing: `step` and `occurs` add the premises that the search's moves in a
group leave the equation (`GroupLeftBefore`). -/
theorem MarkedBaseEquation.of_group {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {B : Sig.FunSym → Bool}
    {l : OpenLeaf Sig} (h : GroupBaseEquation registry B l) : MarkedBaseEquation registry B l := by
  cases h with
  | step p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ _ => exact .step p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  | occurs m R h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ _ => exact .occurs m R h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- Each narrowed equation at a base's heads is one of those before the narrowing at a group's
heads (`GroupBaseEquation.of_narrowed`, `MarkedBaseEquation.of_group`). -/
theorem MarkedBaseEquation.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {B : Sig.FunSym → Bool}
    {l : OpenLeaf Sig} (h : BaseEquation registry B l) : MarkedBaseEquation registry B l :=
  .of_group (.of_narrowed h)

/-- Each equation at a base's heads, as the narrowing at marked applications states it, is one of
main's: `step` adds two premises, and `occurs` reads the occurs check below argument-wise heads
and marked applications (`occursPairIn`), which fires wherever the one below argument-wise heads
only does (`occursPairIn_of_occursPair`). -/
theorem MainBaseEquation.of_marked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {B : Sig.FunSym → Bool}
    {l : OpenLeaf Sig} (h : MarkedBaseEquation registry B l) : MainBaseEquation registry B l := by
  cases h with
  | step p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ _ _ => exact .step p q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  | occurs m R h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      refine .occurs m R h₁ h₂ h₃ h₄ h₅ ?_ h₇
      cases hp : occursPair registry.theory.argwise (.metaVar m) R
      · rfl
      · rw [occursPairIn_of_occursPair hp] at h₆
        cases h₆

/-- Each narrowed equation at a base's heads is one of main's (`MarkedBaseEquation.of_narrowed`,
`MainBaseEquation.of_marked`). -/
theorem MainBaseEquation.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {B : Sig.FunSym → Bool}
    {l : OpenLeaf Sig} (h : BaseEquation registry B l) : MainBaseEquation registry B l :=
  .of_marked (.of_narrowed h)

/-- The residual cases of an equation an open leaf fails, as the narrowing at marked applications
states them: the narrowed ones, with its equations at a base's heads (`MarkedBaseEquation`). -/
inductive MarkedEquationResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (l : OpenLeaf Sig) : Prop where
  | sorted (p q : Sig.GTermPattern) (x : TermMetaId) (c : GTermCondition Sig.toGTermSignature) :
      Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      (x ∈ p.metas ∨ x ∈ q.metas) → Constraint.termCondition c ∈ readCtx l.ctx →
      condPattern c = .metaVar x →
      appliesSymbol (defsSubst (ctxDefs registry.theory (readCtx l.ctx)) x) = true →
      SortResidual registry l.ctx c → MarkedEquationResidual registry l
  | base : (∀ G B, GroundHeads registry.theory G B → MarkedBaseEquation registry B l) →
      MarkedEquationResidual registry l
  | ground : GroundResidual registry l.ctx l.memo → MarkedEquationResidual registry l
  | coveredModulo (s : Sig.GTermPattern) (f : Sig.FunSym) (is : List Sig.GTermPattern) :
      CoveredModulo registry l.ctx s f is → SubstitutedResidual registry l.ctx →
      MarkedEquationResidual registry l

/-- Each narrowed residual case of an equation is one of those the narrowing at marked
applications states: `base` reads its equations at a base's heads
(`MarkedBaseEquation.of_narrowed`). -/
theorem MarkedEquationResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {l : OpenLeaf Sig}
    (h : EquationResidual registry l) : MarkedEquationResidual registry l := by
  cases h with
  | sorted p q x c h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact .sorted p q x c h₁ h₂ h₃ h₄ h₅ h₆ h₇
  | base h => exact .base fun G B hG => .of_narrowed (h G B hG)
  | ground h => exact .ground h
  | coveredModulo s f is h h' => exact .coveredModulo s f is h h'

/-- **The gap `equation` as the narrowing at marked applications stated it gives the narrowed
one**: the narrowing adds to the cases `step` and `occurs` at a base's heads the premise that the
search's moves and closers in a group leave the equation (`GroupLeft`): the counting closers do
not refute it, every pair of a sorted metavariable and an atom of its sort is apart in the leaf or
split on the path, so is every pair of applications the split reads unless the leaf fails a
smaller equation, no unsorted metavariable has coefficient `1` or `-1`, and in a torsion-free
group the search has no linear move; and to `step` the premise that no smaller equation fails. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MarkedEquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      EquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual cases of an equation an open leaf fails, as the narrowing at a group's heads
states them: the narrowed ones, with its equations at a base's heads (`GroupBaseEquation`). -/
inductive GroupEquationResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (l : OpenLeaf Sig) : Prop where
  | sorted (p q : Sig.GTermPattern) (x : TermMetaId) (c : GTermCondition Sig.toGTermSignature) :
      Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      (x ∈ p.metas ∨ x ∈ q.metas) → Constraint.termCondition c ∈ readCtx l.ctx →
      condPattern c = .metaVar x →
      appliesSymbol (defsSubst (ctxDefs registry.theory (readCtx l.ctx)) x) = true →
      SortResidual registry l.ctx c → GroupEquationResidual registry l
  | base : (∀ G B, GroundHeads registry.theory G B → GroupBaseEquation registry B l) →
      GroupEquationResidual registry l
  | ground : GroundResidual registry l.ctx l.memo → GroupEquationResidual registry l
  | coveredModulo (s : Sig.GTermPattern) (f : Sig.FunSym) (is : List Sig.GTermPattern) :
      CoveredModulo registry l.ctx s f is → SubstitutedResidual registry l.ctx →
      GroupEquationResidual registry l

/-- Each narrowed residual case of an equation is one of those the narrowing at a group's heads
states: `base` reads its equations at a base's heads (`GroupBaseEquation.of_narrowed`). -/
theorem GroupEquationResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {l : OpenLeaf Sig}
    (h : EquationResidual registry l) : GroupEquationResidual registry l := by
  cases h with
  | sorted p q x c h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact .sorted p q x c h₁ h₂ h₃ h₄ h₅ h₆ h₇
  | base h => exact .base fun G B hG => .of_narrowed (h G B hG)
  | ground h => exact .ground h
  | coveredModulo s f is h h' => exact .coveredModulo s f is h h'

/-- **The gap `equation` as the narrowing at a group's heads stated it gives the narrowed one**:
the narrowing adds to the cases `step` and `occurs` at a base's heads the premise that the split
of two atoms that are applications (`appPair`: `pk(?0)` and `pk(?1)`) leaves the equation, unless
the leaf fails a smaller equation (`AppsSettled`, `SmallerFails`), and to `step` the premise that
no smaller equation fails. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      GroupEquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      EquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual cases of an equation an open leaf fails, as main states them, with main's
`base`, main's `ground` and main's residual cases of a sort condition (`MainSortResidual`). -/
inductive MainEquationResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (l : OpenLeaf Sig) : Prop where
  | sorted (p q : Sig.GTermPattern) (x : TermMetaId) (c : GTermCondition Sig.toGTermSignature) :
      Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      (x ∈ p.metas ∨ x ∈ q.metas) → Constraint.termCondition c ∈ readCtx l.ctx →
      condPattern c = .metaVar x →
      appliesSymbol (defsSubst (ctxDefs registry.theory (readCtx l.ctx)) x) = true →
      MainSortResidual registry l.ctx c → MainEquationResidual registry l
  | base : (∀ G B, GroundHeads registry.theory G B → MainBaseEquation registry B l) →
      MainEquationResidual registry l
  | ground : MainGroundResidual registry l.ctx l.memo → MainEquationResidual registry l

/-- Each narrowed case at the ground heads is one of main's: `occursUnmarked` reads the occurs
check below argument-wise heads and applications the leaf marks irreducible (`occursPairIn`),
which fires wherever the one below argument-wise heads only does (`occursPairIn_of_occursPair`),
and adds the premise that no split where the check stops is a move. -/
theorem MainGroundResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} (h : GroundResidual registry ctx memo) :
    MainGroundResidual registry ctx memo := by
  cases h with
  | split l r h₁ h₂ h₃ => exact .split l r h₁ h₂ h₃
  | occursUnmarked m R h₁ h₂ h₃ h₄ h₅ _ =>
      refine .occurs m R h₁ h₂ h₃ ?_ h₅
      cases hp : occursPair registry.theory.argwise (.metaVar m) R
      · rfl
      · rw [occursPairIn_of_occursPair hp] at h₄
        cases h₄

/-- Each narrowed residual case of an equation is one of main's: `coveredModulo` is main's case of
that name at the ground heads, with premises added, and `base` reads main's equations at a base's
heads (`MainBaseEquation.of_narrowed`). -/
theorem MainEquationResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {l : OpenLeaf Sig}
    (h : EquationResidual registry l) : MainEquationResidual registry l := by
  cases h with
  | sorted p q x c h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      exact .sorted p q x c h₁ h₂ h₃ h₄ h₅ h₆ (.of_narrowed h₇)
  | base h => exact .base fun G B hG => .of_narrowed (h G B hG)
  | ground h => exact .ground (.of_narrowed h)
  | coveredModulo s f is h _ => exact .ground (.coveredModulo s _ h.irreducible h.side h.same h.ne)

/-- **The gap `equation` as main stated it gives the narrowed one**: the narrowing replaces, in
the cases `occurs` at the ground heads and at a base's heads, the premise that the occurs check
below argument-wise heads does not fire by the premise that the one below argument-wise heads and
marked irreducible applications does not, which is stronger, and adds to the one at the ground
heads the premise that the split of no application where that check stops below the root is a
move; adds to the case `step` at a base's heads the premises that neither side is an application
the leaf marks irreducible that the closers or the decomposition read against the other
(`MarkedSide`), and to the cases `step` and `occurs` there the premise that the search's moves in
a group leave the equation (`GroupLeft`); adds to the case `coveredModulo` the
premises that the irreducible pattern after the definitions is no open normal form, that its head
has a table, and that the normal-form conditions leave a residual case (`SubstitutedResidual`); and
drops from the case `sorted` the unsolved group definition read off an equation between
argument-wise applications, and the one on whose equation the search has a linear move in a
torsion-free group. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainEquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      EquationResidual registry l → ∀ {a b : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) →
        HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ _ hf
  exact old S ho (.of_narrowed hr) hf

end GroundAsMain

section TraceAsMain

open Tamalean.Metatheory.Witness Tamalean.Engine.Witness Tamalean.Metatheory.Refutation
  Tamalean.Engine.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Refutation.SolvedForm
  Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

omit [Destructors Sig.toGTermSignature] in
/-- Deconstruction before construction at a gate holds at fresh names: a fresh name is no
application, transparent or outside the gate. -/
private theorem nameCoercedPairB_of_gate {heads : List (Sig.FunSym × Nat)}
    {argwise : Sig.FunSym → Bool} {a b : StepView Sig}
    (h : deconstructionFirstPairB heads argwise a b = true) : nameCoercedPairB a b = true := by
  simp only [deconstructionFirstPairB, List.all_eq_true] at h
  simp only [nameCoercedPairB, List.all_eq_true]
  intro f hf
  have hff := h f hf
  cases f with
  | KD t =>
      cases t with
      | fresh n => simpa [transparentB, nonArgwiseB] using hff
      | _ => rfl
  | _ => rfl

omit [Destructors Sig.toGTermSignature] in
/-- A trace that fails deconstruction before construction at fresh names fails it at every gate. -/
private theorem deconstructionFirst_gate_of_names {heads : List (Sig.FunSym × Nat)}
    {argwise : Sig.FunSym → Bool} {vs : List (StepView Sig)}
    (h : pairwiseOrderedB nameCoercedPairB vs = false) :
    pairwiseOrderedB (deconstructionFirstPairB heads argwise) vs = false := by
  cases hg : pairwiseOrderedB (deconstructionFirstPairB heads argwise) vs
  · rfl
  · rw [pairwiseOrderedB_iff_pairwise] at hg
    have := (pairwiseOrderedB_iff_pairwise _ vs).mpr (hg.imp fun hab => nameCoercedPairB_of_gate hab)
    rw [h] at this
    cases this

omit [Destructors Sig.toGTermSignature] in
/-- A `coerce` is no construction: a step that concludes the `KU` of a fresh name as a `coerce` is
no construction that may collapse to it. -/
private theorem nameCollapsePairB_of_coerced {argwise : Sig.FunSym → Bool} {a b : StepView Sig}
    (h : nameCoercedPairB a b = true) : nameCollapsePairB argwise a b = true := by
  simp only [nameCoercedPairB, List.all_eq_true] at h
  simp only [nameCollapsePairB, List.all_eq_true]
  intro f hf
  have hff := h f hf
  cases f with
  | KD t =>
      cases t with
      | fresh n =>
          simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_true_eq] at hff ⊢
          refine hff.imp id fun hc => ?_
          simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            not_and]
          intro g _ _ hg
          have := congrArg GProtocolRule.actions (hc ▸ hg)
          simp [AttackerRules.coerce, AttackerRules.kuApplyRule, GTermPattern.x] at this
      | _ => rfl
  | _ => rfl

omit [Destructors Sig.toGTermSignature] in
/-- A trace with a construction that may collapse to a fresh name the attacker has as `KD` fails
deconstruction before construction at fresh names. -/
private theorem names_of_collapse {argwise : Sig.FunSym → Bool} {vs : List (StepView Sig)}
    (h : pairwiseOrderedB (nameCollapsePairB argwise) vs = false) :
    pairwiseOrderedB nameCoercedPairB vs = false := by
  cases hg : pairwiseOrderedB nameCoercedPairB vs
  · rfl
  · rw [pairwiseOrderedB_iff_pairwise] at hg
    have := (pairwiseOrderedB_iff_pairwise _ vs).mpr
      (hg.imp fun hab => nameCollapsePairB_of_coerced (argwise := argwise) hab)
    rw [h] at this
    cases this

/-- The residual case of a leaf that fails only the trace check, as main states it before the
split by criteria: a carrier without the construction's facts, at a trace that fails one of them. -/
inductive MainTraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (l : OpenLeaf Sig) : Prop where
  | facts (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      nonRedundantB registry D (laidTrace registry l.ctx cert) = false →
      ¬ TermFacts registry → MainTraceResidual registry D l

/-- Each narrowed residual case is main's: each names a criterion the trace fails, so the trace
fails the criteria. -/
theorem MainTraceResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {l : OpenLeaf Sig} (h : TraceResidual registry D l) : MainTraceResidual registry D l := by
  cases h with
  | deconstructionFirst cert hc hrep hfr hku hD hf hT =>
      have hf' := deconstructionFirst_gate_of_names (heads := D.transparent)
        (argwise := registry.theory.argwise) (names_of_collapse hf)
      exact .facts cert hc hrep hfr hku (by simp [nonRedundantB, hD, hf']) hT

/-- **The gap `trace` as main stated it gives the narrowed one**: the narrowings split main's
residual case `facts` by the criterion the trace fails, and keep only deconstruction before
construction's. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainTraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual cases of a leaf that fails only the trace check, as main states them before
pairing was dropped: one per criterion the trace fails, pairing's at a collapsed premise
(`CoerceCollapsed`). -/
inductive MainCriterionTraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (l : OpenLeaf Sig) : Prop where
  | pairing (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      (views registry (laidTrace registry l.ctx cert)).all (noTransparentCoerceB D.transparent) =
        false →
      CoerceCollapsed registry D l.ctx → ¬ TermFacts registry →
      MainCriterionTraceResidual registry D l
  | freshNames (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.freshNames = true →
      (views registry (laidTrace registry l.ctx cert)).all kdHasFreshNameB = false →
      ¬ TermFacts registry → MainCriterionTraceResidual registry D l
  | kdMerge (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdUnique = true →
      pairwiseOrderedB (mergedPairB isKDFact) (views registry (laidTrace registry l.ctx cert)) =
        false →
      ¬ TermFacts registry → MainCriterionTraceResidual registry D l
  | deconstructionFirst (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdBeforeKu = true →
      pairwiseOrderedB (deconstructionFirstPairB D.transparent fun _ => true)
        (views registry (laidTrace registry l.ctx cert)) = false →
      ¬ TermFacts registry → MainCriterionTraceResidual registry D l

/-- Each narrowed residual case is main's: the narrowings drop `pairing`, `kdMerge` and
`freshNames`, and keep the leaves of `deconstructionFirst` whose trace fails the criterion at a
fresh name, which fail main's criterion too. -/
theorem MainCriterionTraceResidual.of_narrowed {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} (h : TraceResidual registry D l) :
    MainCriterionTraceResidual registry D l := by
  cases h with
  | deconstructionFirst cert hc hrep hfr hku hD hf hT =>
      exact .deconstructionFirst cert hc hrep hfr hku hD
        (deconstructionFirst_gate_of_names (names_of_collapse hf)) hT

/-- **The gap `trace` as main stated it gives the narrowed one**: the narrowings drop the residual
cases `pairing`, which no leaf the statements read is (`not_coerceCollapsed`), `kdMerge`
(`OpenReachable.kdMerged_of_trace`) and `freshNames` (`OpenReachable.kdFreshNamed_of_trace`), and
keep of `deconstructionFirst` the leaves whose trace fails the criterion at a fresh name, which
fail main's criterion too. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainCriterionTraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual cases of a leaf that fails only the trace check, as main states them before the
`KD` merge was dropped: one per criterion the trace fails, fresh names, the `KD` merge and
deconstruction before construction. -/
inductive MainMergeTraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (l : OpenLeaf Sig) : Prop where
  | freshNames (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.freshNames = true →
      (views registry (laidTrace registry l.ctx cert)).all kdHasFreshNameB = false →
      ¬ TermFacts registry → MainMergeTraceResidual registry D l
  | kdMerge (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdUnique = true →
      pairwiseOrderedB (mergedPairB isKDFact) (views registry (laidTrace registry l.ctx cert)) =
        false →
      ¬ TermFacts registry → MainMergeTraceResidual registry D l
  | deconstructionFirst (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdBeforeKu = true →
      pairwiseOrderedB (deconstructionFirstPairB D.transparent fun _ => true)
        (views registry (laidTrace registry l.ctx cert)) = false →
      ¬ TermFacts registry → MainMergeTraceResidual registry D l

/-- Each narrowed residual case is main's: the narrowings drop `kdMerge` and `freshNames`, and keep
the leaves of `deconstructionFirst` whose trace fails the criterion at a fresh name, which fail
main's criterion too. -/
theorem MainMergeTraceResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} (h : TraceResidual registry D l) :
    MainMergeTraceResidual registry D l := by
  cases h with
  | deconstructionFirst cert hc hrep hfr hku hD hf hT =>
      exact .deconstructionFirst cert hc hrep hfr hku hD
        (deconstructionFirst_gate_of_names (names_of_collapse hf)) hT

/-- **The gap `trace` as main stated it gives the narrowed one**: the narrowings drop the residual
cases `kdMerge`, which no leaf the statements read is (`OpenReachable.kdMerged_of_trace`), and
`freshNames` (`OpenReachable.kdFreshNamed_of_trace`), and keep of `deconstructionFirst` the leaves
whose trace fails the criterion at a fresh name, which fail main's criterion too. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainMergeTraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual cases of a leaf that fails only the trace check, as main states them before
fresh names were dropped: one per criterion the trace fails, fresh names and deconstruction before
construction. -/
inductive MainFreshTraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (l : OpenLeaf Sig) : Prop where
  | freshNames (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.freshNames = true →
      (views registry (laidTrace registry l.ctx cert)).all kdHasFreshNameB = false →
      ¬ TermFacts registry → MainFreshTraceResidual registry D l
  | deconstructionFirst (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdBeforeKu = true →
      pairwiseOrderedB (deconstructionFirstPairB D.transparent fun _ => true)
        (views registry (laidTrace registry l.ctx cert)) = false →
      ¬ TermFacts registry → MainFreshTraceResidual registry D l

/-- Each narrowed residual case is main's: the narrowings drop `freshNames`, and keep the leaves of
`deconstructionFirst` whose trace fails the criterion at a fresh name, which fail main's criterion
too. -/
theorem MainFreshTraceResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} (h : TraceResidual registry D l) :
    MainFreshTraceResidual registry D l := by
  cases h with
  | deconstructionFirst cert hc hrep hfr hku hD hf hT =>
      exact .deconstructionFirst cert hc hrep hfr hku hD
        (deconstructionFirst_gate_of_names (names_of_collapse hf)) hT

/-- **The gap `trace` as main stated it gives the narrowed one**: the narrowings drop the residual
case `freshNames`, which no leaf the statements read is (`OpenReachable.kdFreshNamed_of_trace`),
and keep of `deconstructionFirst` the leaves whose trace fails the criterion at a fresh name,
which fail main's criterion too. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainFreshTraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual case of a leaf that fails only the trace check, as main states it before
deconstruction before construction was narrowed to fresh names: the criterion fails at the
carrier's gate. -/
inductive MainDeconstructionTraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (l : OpenLeaf Sig) : Prop where
  | deconstructionFirst (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdBeforeKu = true →
      pairwiseOrderedB (deconstructionFirstPairB D.transparent registry.theory.argwise)
        (views registry (laidTrace registry l.ctx cert)) = false →
      ¬ TermFacts registry → MainDeconstructionTraceResidual registry D l

/-- The narrowed residual case is main's: the narrowing keeps the leaves of `deconstructionFirst`
whose trace fails the criterion at a fresh name, which fail it at the carrier's gate too. -/
theorem MainDeconstructionTraceResidual.of_narrowed {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} (h : TraceResidual registry D l) :
    MainDeconstructionTraceResidual registry D l := by
  cases h with
  | deconstructionFirst cert hc hrep hfr hku hD hf hT =>
      exact .deconstructionFirst cert hc hrep hfr hku hD
        (deconstructionFirst_gate_of_names (names_of_collapse hf)) hT

/-- **The gap `trace` as main stated it gives the narrowed one**: the narrowing keeps of
`deconstructionFirst` the leaves whose trace fails the criterion at a fresh name
(`SolvedForm.SolvedLaid.deconstructionFirst_of_names`), which fail it at the carrier's gate too. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainDeconstructionTraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

/-- The residual case of a leaf that fails only the trace check, as main states it before the
`KU` of a fresh name after its `KD` was narrowed to a construction that may collapse to the name:
a step that is no `coerce`. -/
inductive MainNamesTraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (l : OpenLeaf Sig) : Prop where
  | deconstructionFirst (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdBeforeKu = true →
      pairwiseOrderedB nameCoercedPairB (views registry (laidTrace registry l.ctx cert)) =
        false →
      ¬ TermFacts registry → MainNamesTraceResidual registry D l

/-- The narrowed residual case is main's: a construction that may collapse to a fresh name is no
`coerce`. -/
theorem MainNamesTraceResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} (h : TraceResidual registry D l) :
    MainNamesTraceResidual registry D l := by
  cases h with
  | deconstructionFirst cert hc hrep hfr hku hD hf hT =>
      exact .deconstructionFirst cert hc hrep hfr hku hD (names_of_collapse hf) hT

/-- **The gap `trace` as main stated it gives the narrowed one**: the narrowing keeps of
`deconstructionFirst` the leaves whose trace has the `KU` of a fresh name after its `KD` from a
construction that may collapse to the name (`Witness.nameCoercedPairB_of_collapse`), which is no
`coerce`. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainNamesTraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

end TraceAsMain

open Tamalean.Metatheory.Witness Tamalean.Engine.Witness Tamalean.Metatheory.Refutation
  Tamalean.Engine.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Refutation.SolvedForm
  Tamalean.Engine.Refutation.SolvedForm in
/-- **The gap `trace` as main stated it gives the narrowed one**: main's residual cases, stated
here as they were, were `facts`, a carrier without the construction's facts, and `rules`, a rule
that fails deconstruction before construction's check of one rule
(`DeconstructionFirst.ruleOkB`); the narrowing kept `facts` as it was, and dropped `rules`, and
`facts` has since been split by criterion (`MainTraceResidual.of_narrowed`). -/
example {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      (∃ cert : Certificate Sig, certificate registry l = .ok cert ∧
        (replayD registry (laidTrace registry l.ctx cert)).isSome = true ∧
        freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true ∧
        pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
          true ∧
        nonRedundantB registry D (laidTrace registry l.ctx cert) = false ∧
        (¬ TermFacts registry ∨
          ∃ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = false)) →
      ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      TraceResidual registry D l → ∀ {why : String},
      leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  cases MainTraceResidual.of_narrowed hr with
  | facts cert hc hrep hfr hku hnr hT => exact old S ho ⟨cert, hc, hrep, hfr, hku, hnr, .inl hT⟩ hf

section ReducibleAsMain

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The residual cases eager substitution leaves, as main states them before the narrowing of
`unnormal` to tables with an argument pattern not at heads that renaming keeps (`headsKept`), with
main's residual cases of a sort condition (`MainSortResidual`). -/
inductive MainSubstitutedResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Prop where
  | sorted (f : Sig.FunSym) (ps : List Sig.GTermPattern) (x : TermMetaId)
      (c : GTermCondition Sig.toGTermSignature) :
      Constraint.irreducible (.func f ps) ∈ ctx →
      (x ∈ (GTermPattern.func f ps).metas ∨ ∃ m ∈ (GTermPattern.func f ps).metas,
        x ∈ (defsSubst (ctxDefs registry.theory ctx) m).metas) →
      Constraint.termCondition c ∈ ctx → condPattern c = .metaVar x →
      appliesSymbol (defsSubst (ctxDefs registry.theory ctx) x) = true →
      MainSortResidual registry ctx c → MainSubstitutedResidual registry ctx
  | unnormal (f : Sig.FunSym) (ps : List Sig.GTermPattern) (a : Sig.GTermPattern) :
      Constraint.irreducible (.func f ps) ∈ ctx → a ∈ ps →
      registry.theory.normTerm ((resolvedIn registry ctx a).encodeMetas
          (normalOffset registry ctx (.func f ps))) ≠
        (resolvedIn registry ctx a).encodeMetas (normalOffset registry ctx (.func f ps)) →
      (∀ m ∈ (GTermPattern.func f ps).metas, ¬ Evaluable registry ctx m) →
      (∀ m ∈ (GTermPattern.func f ps).metas, hasDef (ctxDefs registry.theory ctx) m = true →
        evalNormal registry.theory (defsSubst (ctxDefs registry.theory ctx) m) = false ∧
          ∀ y ∈ (defsSubst (ctxDefs registry.theory ctx) m).metas,
            hasDef (ctxDefs registry.theory ctx) y = false) →
      ¬ ResolvedCase registry ctx f ps → MainSubstitutedResidual registry ctx

/-- The residual cases of a reducible normal-form condition, as main states them. -/
inductive MainReducibleResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (sources : List (GraphSource Sig))
    (ctx : Ctx Sig) : Prop where
  | ac (f : Sig.FunSym) (ps : List Sig.GTermPattern) :
      Constraint.irreducibleAC (.func f ps) ∈ ctx →
      (∃ g ∈ sources, g.BringsHead registry.theory (true, f)) →
      MainReducibleResidual registry sources ctx
  | untabled (f : Sig.FunSym) (ps : List Sig.GTermPattern) :
      Constraint.irreducible (.func f ps) ∈ ctx → variantsOf registry.theory f ps.length = none →
      ps.length = Sig.funArity f →
      (∃ g ∈ sources, g.BringsHead registry.theory (false, f)) →
      MainReducibleResidual registry sources ctx
  | substituted : MainSubstitutedResidual registry ctx → MainReducibleResidual registry sources ctx

/-- Each narrowed residual case is one of main's: `unnormal` only adds the premise that a case of
the table has an argument pattern not at heads that renaming keeps (`headsKept`), and `sorted`
reads the narrowed residual cases of a sort condition. -/
theorem MainReducibleResidual.of_narrowed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {sources : List (GraphSource Sig)} {ctx : Ctx Sig}
    (h : ReducibleResidual registry sources ctx) : MainReducibleResidual registry sources ctx := by
  cases h with
  | ac f ps h₁ h₂ => exact .ac f ps h₁ h₂
  | untabled f ps h₁ h₂ h₃ h₄ => exact .untabled f ps h₁ h₂ h₃ h₄
  | substituted h =>
      cases h with
      | sorted f ps x c h₁ h₂ h₃ h₄ h₅ h₆ =>
          exact .substituted (.sorted f ps x c h₁ h₂ h₃ h₄ h₅ (.of_narrowed h₆))
      | unnormal f ps a h₁ h₂ h₃ h₄ h₅ _ h₇ =>
          exact .substituted (.unnormal f ps a h₁ h₂ h₃ h₄ h₅ h₇)

/-- **The gap `reducible` as main stated it gives the narrowed one**: the narrowing adds a
premise to the residual case `unnormal`, that a case of the table has an argument pattern not at
heads that renaming keeps, and drops from the case `sorted` the unsolved group definition read
off an equation between argument-wise applications, and the one on whose equation the search has a
linear move in a torsion-free group. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (old : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      MainReducibleResidual registry D.graphSources l.ctx → ∀ {p : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.reducible p))) →
        HasMove registry D l) :
    ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
      {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
      {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
      Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
      ReducibleResidual registry D.graphSources l.ctx → ∀ {p : Sig.GTermPattern},
      leafFailure registry D lemmas l = .ok (some (.equations (.reducible p))) →
        HasMove registry D l := by
  intro _ _ _ _ _ _ S _ ho hr _ hf
  exact old S ho (.of_narrowed hr) hf

end ReducibleAsMain

/-- info: (7, 0) -/
#guard_msgs in
#eval markedFields ``CarrierCertificate

/-! ## The central list of invariants -/

/-- The fields of the structure `n`, and how many of them have a docstring. -/
meta def documentedFields (n : Name) : MetaM (Nat × Nat) := do
  let env ← getEnv
  let fields := getStructureFields env n
  let documented ← fields.filterM fun f => return (← findDocString? env (n ++ f)).isSome
  return (fields.size, documented.size)

/-- info: (16, 16) -/
#guard_msgs in
#eval documentedFields ``Invariant

/-! ## What the proofs read of the carrier -/

/-- info: (3, 3) -/
#guard_msgs in
#eval documentedFields ``CarrierFacts

/-- info: (7, 6) -/
#guard_msgs in
#eval documentedFields ``CarrierCertificate

/-- info: (5, 5) -/
#guard_msgs in
#eval documentedFields ``CarrierGaps

/-- info: (4, 4) -/
#guard_msgs in
#eval documentedFields ``TableLaws

/-- info: (1, 1) -/
#guard_msgs in
#eval documentedFields ``SearchFacts

/-- info: (3, 3) -/
#guard_msgs in
#eval documentedFields ``Tamalean.Metatheory.Refutation.SolvedForm.TermFacts

/-! ## The axioms of the theorems on a model's tables as graph sources -/

open Lean Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker in
run_meta do
  for thm in [``SourceEntry.casesAt?_toGraphSource_eq, ``SourceEntry.useAtAction?_toGraphSource,
      ``findSome?_toGraphSource, ``graphActionCases?_graphSources,
      ``SourceEntry.graphSourcesExtendOn, ``SourceEntry.graphSourcesExtendOn_all,
      ``graphPremiseCases?_graphSources, ``graphPremiseCases?_of_actions,
      ``checkReductionFromG_cases_of_actions, ``checkReductionFromG_solvePremise_of_actions,
      ``GraphScope.ofTable, ``SourcesCertified.ofTable, ``TableScope.keepsInvariant,
      ``ModelScope.inScope, ``GraphScope.ofTables, ``PremiseTableScope.premiseKeepsInvariant,
      ``PremiseTableScope.casesNoLast, ``PremiseImported.invariant, ``Reached.invariantInScope,
      ``Reached.holdsP, ``checkReductionFromG_cases, ``graphPremiseCases?_imported,
      ``AttackerMoves.graphPremiseCases?_progress, ``AttackerMoves.accept_solvePremise_of,
      ``GraphSource.KeepsInvariant.of_noCases, ``TableScope.of_scopeB,
      ``termCondition_mem_caseAt, ``formulasAndSortsB_of_formulasOnlyB,
      ``CriteriaScope.withSources, ``ModelScope.tableScope, ``ModelScope.graphScope,
      ``AttackerMoves.accept_of_progressG, ``Tamalean.Spec.GTermPattern.subst_congr,
      ``Reached.invariant, ``checkLeafPlan_reached, ``SearchReachable.reached,
      ``modelScope, ``TableScope.checkedOn, ``TableScope.invariant,
      ``Invariant.of_keepsButFormulas, ``SeedsCertified.ofChecked,
      ``SeedsCertified.unseeded, ``normalConditions_keeps,
      ``normalConditions_rewrites, ``normalConditions_replaces, ``normalConditions_respells,
      ``OpenReachable.reducible_atRoot, ``reducible_residual,
      ``acceptedMoves_ne_nil_of_unevaluated, ``Invariant.of_checks,
      ``acceptedMoves_ne_nil_of_sortVariants, ``acceptedMoves_ne_nil_of_sortedDef,
      ``acceptedMoves_ne_nil_of_nameTerm, ``atomDistinctClash_of_nullary,
      ``variantSortClash_of_headed, ``irreducibleClash_of_sortedMarked,
      ``appliesSymbol_of_sortedDef, ``acceptedMoves_ne_nil_of_unequated,
      ``acceptedMoves_ne_nil_of_aligned, ``equationTier_of_rankedMoves,
      ``normNodeTerm_args_of_argwise, ``toNormal_eqTerm_arg,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.holdsB_irreducible,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.holdsB_irreducibleAC,
      ``Tamalean.Metatheory.Normalization.RenamingKeeps.of_argwise,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.classRep_eq_of_ku,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.args_logged,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedPre.not_concluded,
      ``Tamalean.Engine.GTheory.NamesKept.of_normArgwise,
      ``Tamalean.Engine.GTheory.ConstructionLaws.of_normArgwise,
      ``Tamalean.Engine.RTheory.withDestructors_renamingKeeps_rule,
      ``Tamalean.Engine.RTheory.withDestructors_tableHeadsKept,
      ``Tamalean.Metatheory.Theories.DHGroup.withDestructors_renamingKeeps_exp,
      ``Tamalean.Metatheory.Theories.DHGroup.withDestructors_tableHeadsKept,
      ``Tamalean.Engine.GTheory.TableHeadsTabled.of_selfHeaded,
      ``Tamalean.Engine.GroundRules.ruleVariants_selfHeaded,
      ``Tamalean.Engine.RTheory.withDestructors_tableHeadsTabled,
      ``Tamalean.Metatheory.Theories.DHGroup.expVariants_selfHeaded,
      ``Tamalean.Metatheory.Theories.DHGroup.withDestructors_tableHeadsTabled, ``reducible_residual,
      ``SearchUnmarked.unm_of_mem_acceptedMoves, ``SearchReachable.holds,
      ``SearchReachable.normalHeadsKept, ``OpenReachable.normalHeadsKept,
      ``GraphSource.normalHead_found, ``checkLeafPlan_reachedUnmarked, ``ReachedUnmarked.holds,
      ``checkLeafPlan_normalHeads, ``SourceEntry.headsKept_of_checks, ``TableScope.headsKept,
      ``PremiseTableScope.headsKept, ``leafPlanOf_of_planChecksR,
      ``Tamalean.Engine.Refutation.Checker.GraphSource.InScope.headsKept,
      ``SearchReachable.normalOrigins, ``OpenReachable.normalOrigins, ``normalOrigins_keeps,
      ``GraphSource.originIn_at_use, ``checkLeafPlan_normalOrigins,
      ``SourceEntry.not_bringsHead_of_checks, ``PremiseTableScope.not_bringsHead,
      ``TableScope.not_bringsHead, ``ReducibleResidual.substituted_of_tables,
      ``sort_residual_of_unmet, ``noMove_not_pending, ``pending_of_defMeta,
      ``pending_of_unequated, ``sortMet_eq_false_of_appliesSymbol,
      ``irreducible_substituteNormal_ne, ``not_coerceCollapsed, ``trace_residual,
      ``Tamalean.Metatheory.Refutation.SolvedForm.normPat_func_of_eval,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.not_collapsed,
      ``param_resolved_of_eager, ``OpenReachable.kdMerged_of_trace,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.normRes_eq_of_kd,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.kdMerged,
      ``sortedResidual_or_substituted,
      ``substitutedResidual_of_reducible, ``CoveredModulo.substitutedResidual,
      ``tabled_of_sameValue, ``equation_residual,
      ``OpenReachable.kdFreshNamed_of_trace,
      ``Tamalean.Metatheory.Refutation.SolvedForm.normPat_freshFree_of_eval,
      ``Tamalean.Metatheory.Refutation.SolvedForm.SolvedLaid.kdFreshNamed,
      ``acceptedMoves_ne_nil_of_linearMove, ``not_mem_metas_of_linearMove_root,
      ``openEq_of_linearMove_root, ``Tamalean.Metatheory.Refutation.Checker.changeVar_extends,
      ``Tamalean.Metatheory.Refutation.Checker.root_extends, ``root_replaced,
      ``changeVar_decomposition] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

