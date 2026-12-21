module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Examples.DH.Types
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Examples.DH.Types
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
import all Tamalean.Examples.DH.Modulo
import all Tamalean.Examples.DH.Types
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
# Redundancy criteria and non-redundant traces

A lemma is stated over every trace (`model.Holds`, a `.spthy` file, or a hand-written
`ModuloTheory.Holds`), or over the traces the model's redundancy criteria keep
(`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`).  The criteria rule out attacker
derivations for which an equivalent derivation remains, and `certify` and the tactics that work
by hand search and check over the traces they keep, and over no others: a lemma over every trace
is taken there through the bridge, and refused where the bridge does not apply.  Proving a lemma
over every trace as it stands is `certify_all_traces`'s
(`Tamalean/Test/Tactics/CertifyAllTraces.lean`).
Every generated model that passes their requirements has the one set of built-in criteria
(`Builtin.criteria`): pairing and the merges, whose eliminations change traces
(`Tamalean.Test.Redundancy.Pairing`, `Tamalean.Test.Redundancy.Merges`), fresh names and
deconstruction before construction (`Tamalean.Test.Redundancy.FreshNames`,
`Tamalean.Test.Redundancy.DeconstructionFirst`), and, at the symbols of a theory, normal
construction, normal deduction and the commutative criterion.

What is checked here:

* the bridge's side condition (`TraceFormula.bridgeableB`: no `KU` action, time-guarded,
  closed), decided by `decide`;
* every generated model has a `HasRedundancyCriteria` instance, the Diffie-Hellman one included;
* statements over non-redundant traces proved by `certify`, for the model's criteria and for
  explicit ones;
* a criterion supplied by the user: two `RedundancyStep`s composed by `extend`, each discharging
  the composition obligation, and a model declaring them as its criteria; a goal over their
  traces that a trace would prove is refused by `certify`, which can show that the built-in
  criteria keep a trace, and no others;
* the bridge for all criteria (`RedundancyCriteria.holds_iff`), in term mode, and crossed by the
  tactics for criteria whose elimination is the identity only propositionally
  (`Tamalean.Test.Redundancy.NoAbort` has criteria whose elimination changes traces);
* how the tactics enter a goal: always over non-redundant traces, with `hnonredundant` in scope
  of the step tactics, a bridgeable lemma through the bridge (modulo the equations, and over
  normalized traces); and what they say of a lemma the bridge does not take there, for each
  reason: the formula mentions `KU`, has a time point that no action or equality with a guarded
  time point guards, or is not closed, or the model declares no criteria (where
  `certify_all_traces` proves a lemma, and `certify` a goal that a trace proves, all the same),
  and `refute_enter`, which enters such a lemma over every trace instead;
* which checker and which bridge each proof goes through.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NonRedundantTraces

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig

/-! ## The bridge's side condition -/

/-- Reachability: no `KU`, both time quantifiers guarded, closed. -/
example : (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j :
    TraceFormula S).bridgeableB = true := by decide

/-- A nested universal in the consequent is guarded by its own antecedent. -/
example : (tamarinFormula All I R n #i.
      Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i
        ==> All #ii. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #ii ==> #i = #ii :
    TraceFormula S).bridgeableB = true := by decide

/-- A `KU` atom anywhere keeps a formula off the bridge. -/
example : (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j :
    TraceFormula S).bridgeableB = false := by decide

example : (tamarinFormula All x #i. Reveal(x) @ #i ==> Ex #j. KU(x) @ #j :
    TraceFormula S).bridgeableB = false := by decide

private def reveal (x : Nat) : GActionPattern S := .ProtoAction .Reveal [.metaVar ⟨x⟩]
private def honest (x : Nat) : GActionPattern S := .ProtoAction .Honest [.metaVar ⟨x⟩]

/-- `∃ #i. ⊤` is not guarded, and neither is `∀ #i. ∀ #j. ¬ A @ #j`. -/
example : ((.exT ⟨0⟩ .tt : TraceFormula S).toNNF true).timeGuarded = false := by decide

example : ((.allT ⟨0⟩ (.allT ⟨1⟩ (.neg (.action (reveal 0) ⟨1⟩))) : TraceFormula S).toNNF
    true).timeGuarded = false := by decide

/-- A guard may sit under further quantifiers of its kind… -/
example : ((.exT ⟨0⟩ (.exM .msg ⟨0⟩ (.exT ⟨1⟩
    (.and (.action (reveal 0) ⟨1⟩) (.action (honest 0) ⟨0⟩)))) : TraceFormula S).toNNF
    true).timeGuarded = true := by decide

/-- …but not under a quantifier that binds its variable again. -/
example : ((.exT ⟨0⟩ (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) : TraceFormula S).toNNF
    true).timeGuarded = false := by decide

/-- A negated existential is a universal, guarded by the negated action. -/
example : ((.neg (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) : TraceFormula S).toNNF
    true).timeGuarded = true := by decide

/-- A free variable, time or message, keeps a formula off the bridge. -/
example : (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩) : TraceFormula S).bridgeableB = false := by decide

example : (.exM .msg ⟨0⟩ (.action (reveal 0) ⟨1⟩) : TraceFormula S).bridgeableB = false := by
  decide

example : (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) : TraceFormula S).bridgeableB =
    true := by decide

/-- A reduction that splits no pair needs no non-redundant traces… -/
example : (.freshUnique (.metaVar ⟨0⟩) : Reduction S).needsNonRedundant = false := rfl

/-- …one that does, needs them. -/
example : (.kuImplicit (.metaVar ⟨0⟩) ⟨0⟩ : Reduction S).needsNonRedundant = true := rfl

/-! ## Every generated model declares its criteria -/

/-- MinimalPSK's are the built-in ones, pairing, fresh names, the merges and deconstruction before
construction, which keep a trace with the labels of the empty one. -/
example : ∃ dt', registry.ValidTrace dt' ∧
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt' ∧
    dt'.kuFreeLabels = GDetailedTrace.kuFreeLabels ([] : GDetailedTrace S) :=
  (HasRedundancyCriteria.criteria (registry := registry)).eliminate (registry.traceOf [])
    ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

example : GDetailedTrace.kuFreeLabels ([] : GDetailedTrace S) = [] := rfl

-- The Diffie-Hellman model has criteria too: normal construction, pairing and the merges.
run_meta do
  let inst? ← Lean.Meta.synthInstance?
    (← mkAppMI ``HasRedundancyCriteria #[Lean.mkConst ``Tamalean.Examples.DH.Dh.registry])
  if inst?.isNone then throwError "the Diffie-Hellman model has no `HasRedundancyCriteria` instance"

/-! ## Statements over non-redundant traces -/

example {φ : TraceFormula S} (h : ModuloTheory.SatNonRedundant registry φ) :
    ModuloTheory.Sat registry φ :=
  ModuloTheory.sat_of_satNonRedundant h

/-- A witness becomes a non-redundant one through the bridge for all criteria. -/
example {φ : TraceFormula S} (hb : φ.bridgeableB = true) (h : ModuloTheory.Sat registry φ) :
    ModuloTheory.SatNonRedundant registry φ :=
  (ModuloTheory.sat_iff_satNonRedundant hb).mp h

/-- An attack on a bridgeable lemma is an attack on the model's non-redundant traces. -/
example {φ : TraceFormula S} (hb : φ.bridgeableB = true) (h : ¬ ModuloTheory.Holds registry φ) :
    ¬ ModuloTheory.HoldsNonRedundant registry φ :=
  (ModuloTheory.not_holds_iff_not_holdsNonRedundant hb).mp h

/-- A hand-written statement over the model's non-redundant traces. -/
theorem running_implies_fresh_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify

/-- A statement about `KU` over the model's non-redundant traces: the reading in which Tamarin
proves `first_message_payload`, once the model's criteria are Tamarin's conditions. -/
theorem first_message_payload_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x k #i. KU(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. KU(x) @ #j)) := by
  certify

/-- Entered over non-redundant traces, the hypothesis `hnonredundant` is in scope. -/
theorem running_implies_fresh_nonRedundant_steps :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn := hnonredundant
  certify_leaf

/-! ## A criterion supplied by the user

Two criteria that every valid trace already meets, so that their elimination is the identity:
every step fires one of the registry's rules, and fresh names are generated at most once.  They
are not `True`, and the second is stated on top of the first, so its elimination must keep the
first (`preserves`): the composition obligation. -/

/-- Every step of a run fires one of the registry's rules. -/
private theorem steps_registered {s₀ s : GState S} {dt : GDetailedTrace S}
    (h : GSteps registry s₀ dt s) : ∀ st ∈ dt, st.lawfulRule ∈ registry.rules := by
  induction h with
  | refl => intro st hst; simp at hst
  | ext _ hlast ih =>
      intro st hst
      simp only [List.mem_append, List.mem_singleton] at hst
      rcases hst with hp | hp
      · exact ih st hp
      · subst hp; cases hlast; assumption

/-- The first criterion, on top of none. -/
def registeredStep :
    RedundancyStep registry (RedundancyCriteria.none : RedundancyCriteria registry).NonRedundant
    where
  criterion dt := ∀ st ∈ dt, st.lawfulRule ∈ registry.rules
  eliminate := RedundancyStep.Pass.exists
    { eliminate dt := dt
      valid _ hv _ := hv
      establishes _ hv _ := let ⟨_, hs⟩ := hv.1; steps_registered hs
      preserves _ _ h := h
      labels _ _ _ := rfl }

/-- The criteria with the first criterion. -/
def registeredCriteria : RedundancyCriteria registry :=
  RedundancyCriteria.none.extend registeredStep

/-- The second criterion, on top of the first: its elimination must keep it. -/
def freshStep : RedundancyStep registry registeredCriteria.NonRedundant where
  criterion dt := dt.FreshUnique
  eliminate := RedundancyStep.Pass.exists
    { eliminate dt := dt
      valid _ hv _ := hv
      establishes _ hv _ := hv.2
      preserves _ _ h := h
      labels _ _ _ := rfl }

/-- The user's criteria. -/
def userCriteria : RedundancyCriteria registry := registeredCriteria.extend freshStep

/-- The criteria the user declared: the steps are registered, and fresh names are unique. -/
example (dt : GDetailedTrace S) :
    userCriteria.NonRedundant dt ↔
      (True ∧ ∀ st ∈ dt, st.lawfulRule ∈ registry.rules) ∧ dt.FreshUnique := Iff.rfl

/-- A statement over the user's criteria, by `certify`. -/
theorem register_fresh_unique_user :
    (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S)
      |>.HoldsNonRedundant registry userCriteria := by
  certify

/-- The same, entered over the traces the user's criteria keep: the checker over them takes the
criteria. -/
theorem register_fresh_unique_user_steps :
    (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S)
      |>.HoldsNonRedundant registry userCriteria := by
  refute_enter
  have _hn : userCriteria.NonRedundant _ := hnonredundant
  certify_leaf

/-- Back over every trace, through the bridge: the user's criteria keep every trace. -/
example : (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S).Holds
    registry :=
  (userCriteria.holds_iff_of_nonRedundant fun _ hv =>
    ⟨⟨trivial, let ⟨_, hs⟩ := hv.1; steps_registered hs⟩, hv.2⟩).mpr
    register_fresh_unique_user_steps

/-- The same through the bridge for all criteria, which takes the side condition instead. -/
example : (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S).Holds
    registry :=
  (userCriteria.holds_iff (by decide)).mpr register_fresh_unique_user_steps

/-!
A goal over the traces of the user's criteria that a trace proves: `certify` has no proof that
these criteria keep a trace (it has one for the built-in criteria alone, which
`Witness.nonRedundantB` decides), and needs none where the formula is bridgeable: the bridge takes
the trace, a trace of the model, to the traces they keep
(`Witness.satNonRedundant_of_check_of_bridgeable`,
`Witness.not_holdsNonRedundant_of_check_of_bridgeable`).  So the kernel checks the trace alone
(the proofs mention the bridge, and not the criteria: below).
-/

/-- `Ex m #i. Fresh(m) @ #i`, and `All m #i. Fresh(m) @ #i ==> F`, its negation as a lemma. -/
abbrev someFresh : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))
abbrev noFresh : TraceFormula S :=
  .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩) .ff))

/-- An exists-trace lemma over the traces the user's criteria keep, through the bridge. -/
theorem some_fresh_user : someFresh.SatNonRedundant registry userCriteria := by
  certify

/-- The negation of a lemma over them, through the bridge. -/
theorem no_fresh_fails_user : ¬ noFresh.HoldsNonRedundant registry userCriteria := by
  certify

-- The lemma itself is refuted as `certify` refutes a lemma over every trace, and the report says
-- that the bridge takes the attack to the traces the criteria keep.
/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the
kernel checked that it is a trace of the model that violates the lemma's formula.  The kernel's
check of a trace does not decide these criteria (these criteria are not the built-in ones), and
need not: the formula is bridgeable, so the trace's redundancy elimination is a trace they keep
that violates it too (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`)
-/
#guard_msgs (substring := true) in
example : noFresh.HoldsNonRedundant registry userCriteria := by
  certify

-- A formula the bridge does not take, one that mentions `KU`, is refused, for both reasons.
/--
error: certify: a trace proves a statement over non-redundant traces only with a proof that the
criteria keep it, and `certify` has one for the built-in criteria on a model without theory symbols
alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria are not the
built-in ones.  Nor does the bridge to the traces any criteria keep apply, which needs no such
proof: its formula mentions `KU`.
Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, `¬ ModuloTheory.Holds registry
φ`); or prove in Lean that the criteria keep the trace (`Witness.satNonRedundant_of_check`,
`Witness.not_holdsNonRedundant_of_check`).
-/
#guard_msgs in
example : TraceFormula.SatNonRedundant registry userCriteria
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.KU (.metaVar ⟨0⟩)) ⟨0⟩))) := by
  certify

section Declared

/-- A model that declares the user's criteria as its own: here MinimalPSK, locally. -/
local instance (priority := high) userDeclared : HasRedundancyCriteria registry :=
  ⟨userCriteria⟩

/-- A statement over the model's non-redundant traces now refers to the user's criteria. -/
example (φ : TraceFormula S) :
    ModuloTheory.HoldsNonRedundant registry φ ↔ φ.HoldsNonRedundant registry userCriteria :=
  Iff.rfl

/-- A bridgeable lemma, entered by hand: over the traces the declared criteria keep. -/
theorem register_fresh_unique_declared :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  have _hn : userCriteria.NonRedundant _ := hnonredundant
  certify_leaf

end Declared

/-! ### Criteria whose elimination is the identity only propositionally

`dt ++ []` is `dt`, but not by `rfl`.  The bridge is proved for all criteria, so a lemma over
every trace is entered over the non-redundant traces all the same, as a statement over them is. -/

/-- A criterion whose elimination appends nothing. -/
def appendNilStep :
    RedundancyStep registry (RedundancyCriteria.none : RedundancyCriteria registry).NonRedundant
    where
  criterion _ := True
  eliminate := RedundancyStep.Pass.exists
    { eliminate dt := dt ++ []
      valid dt hv _ := by simpa using hv
      establishes _ _ _ := trivial
      preserves _ _ _ := trivial
      labels dt _ _ := by simp }

/-- The criteria with it. -/
def appendNilCriteria : RedundancyCriteria registry := RedundancyCriteria.none.extend appendNilStep

section AppendNil

local instance (priority := high) appendNilDeclared : HasRedundancyCriteria registry :=
  ⟨appendNilCriteria⟩

/-- The bridge applies: the lemma is refuted over the non-redundant traces. -/
theorem running_implies_fresh_appendNil :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn : appendNilCriteria.NonRedundant _ := hnonredundant
  certify_leaf

/-- A statement over the model's non-redundant traces needs no bridge: it is entered over them. -/
theorem running_implies_fresh_appendNil_explicit :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn : appendNilCriteria.NonRedundant _ := hnonredundant
  certify_leaf

end AppendNil

/-! ## How the tactics enter a lemma over every trace

Over non-redundant traces, through the bridge, whatever the plan needs: the tactic decides. -/

/-- A bridgeable lemma, by `certify`: through the bridge, its plan checked over non-redundant
traces. -/
theorem running_implies_fresh :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify

/-- The same lemma entered by hand: through the same bridge, with `hnonredundant` in scope. -/
theorem running_implies_fresh_bridged :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn := hnonredundant
  certify_leaf

/-- The same lemma over normalized traces (`TraceFormula.Holds`): through the bridge from that
statement (`RedundancyCriteria.holds_iff`). -/
theorem running_implies_fresh_normalized :
    (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j : TraceFormula S).Holds
        registry := by
  certify

/-- A lemma of the Diffie-Hellman model, `ni_agreement_init` against the registry's attacker,
entered by hand: over its non-redundant traces, through the bridge. -/
theorem dh_ni_agreement_init_bridged :
    ModuloTheory.Holds Tamalean.Examples.DH.Dh.registry
      Tamalean.Test.Frontend.DHModel.niAgreementInitFormula := by
  refute_enter
  have _hn := hnonredundant
  certify_leaf

/-! ### Where the bridge does not apply

A lemma that mentions `KU` is not taken to non-redundant traces by the bridge, and neither is one
with a time point that no action or equality with a guarded time point guards, or one that is not
closed.  `certify` and the plan-taking tactics refuse such a goal at once, before any search,
and name the reason and the ways forward: the lemma stated over non-redundant traces
(`first_message_payload_nonRedundant` above is one), or a proof over every trace, by
`certify_all_traces` or by hand from `refute_enter`, which enters such a goal over every trace
instead of refusing it, and says so. -/

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula mentions `KU`.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- Stated against the textbook attacker, the tactics refuse it before any search
-- (`Tamalean/Test/Textbook/Tactics.lean`).
example :
    ModuloTheory.Holds registry (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  certify

/--
info: refute_enter: entered over every trace, since the bridge to non-redundant traces does not
apply (its formula mentions `KU`): the step tactics work with the data of no redundancy criteria
and the sources certified over every trace.
-/
#guard_msgs in
-- `refute_enter` does not refuse it: it enters it over every trace, where the steps prove it
-- (`Tamalean/Test/Tactics/AllTracesByHand.lean`).
example :
    ModuloTheory.Holds registry (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  refute_enter
  refute

/-- The same lemma over normalized traces is refused for the same reason. -/
example : True := by
  fail_if_success
    have : (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) :
        TraceFormula S).Holds registry := by
      certify
  trivial

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula has a time point that no action or equality with a guarded time point
guards.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
example : ModuloTheory.Holds registry (.exT ⟨0⟩ .tt) := by
  certify

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula is not closed.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
example : ModuloTheory.Holds registry (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) := by
  certify

/-- MinimalPSK's rules and theory in a registry that declares no redundancy criteria. -/
def bare : GRuleRegistry S := { rules := registry.rules }

instance : RegistryCarrier bare := ⟨registry.theory⟩

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: the model has no redundancy criteria (its registry has no
`HasRedundancyCriteria` instance).
`certify` works over non-redundant traces only.  Either declare the model's criteria, or state the
lemma over the traces explicit criteria `R` keep, as `TraceFormula.HoldsNonRedundant registry R φ`,
or prove it over every trace, with `certify_all_traces` or by hand from `refute_enter`, which enters
it there.
-/
#guard_msgs in
example : (tamarinFormula All I R n #i.
    Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j : TraceFormula S).Holds bare := by
  certify

/-- Over every trace it is proved as it stands, with no criteria. -/
theorem running_implies_fresh_bare : (tamarinFormula All I R n #i.
    Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j : TraceFormula S).Holds bare := by
  certify_all_traces

/-- A goal that a trace proves needs no criteria either: on this model `certify` searches for the
trace over every trace. -/
theorem initiator_starts_bare : TraceFormula.Sat bare
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-- The plan-taking tactics refuse it as well: by hand, `refute_enter` alone enters it, over every
trace. -/
example : True := by
  -- A lemma on `KU`, stated explicitly against the registry's attacker, as above: against the
  -- textbook attacker the refusal would be the other bridge's.
  fail_if_success
    have : ModuloTheory.Holds registry (tamarinFormula
        All x #i. KU(⟨"1", x⟩) @ #i
          ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
      check (.close .contra)
  fail_if_success
    have : ModuloTheory.Holds registry (tamarinFormula
        All x #i. KU(⟨"1", x⟩) @ #i
          ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
      check_open_partial (.close .contra)
  trivial

/-! ### Which proofs go through non-redundant traces

All of them: a proof by `certify` or by the step tactics mentions
`RedundancyCriteria.NonRedundant` and a checker over non-redundant traces (`certify`'s,
`checkLeafPlan_sound`, for its plan with explicit leaves, as `refute_enter`'s for the steps by
hand), and, for a lemma stated over every trace, the bridge. -/

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private meta partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

open Lean in
/-- A soundness theorem of the plan checker, with its forms for a plan checked in pieces with a
frame (`tamalean.settle "slice"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

open Lean Meta in
/-- Fail unless the proof of `thm` mentions `c` exactly when `expected`. -/
private meta def expectMention (thm c : Name) (expected : Bool) : MetaM Unit := do
  let found := (← proofConstants thm).contains c
  unless found == expected do
    throwError "the proof of {thm} {if found then "mentions" else "does not mention"} {c}"

open Lean Meta in
/-- Fail unless the proof of `thm` mentions one of the plan checker's soundness theorems `c` or
`c_graph` (the latter where the model's tables reach the checker as graph sources) exactly when
`expected`. -/
private meta def expectSound (thm c : Name) (expected : Bool) : MetaM Unit := do
  let consts ← proofConstants thm
  let found := (withFramed c ++ withFramed (c.appendAfter "_graph")).any consts.contains
  unless found == expected do
    throwError "the proof of {thm} {if found then "mentions" else "does not mention"} {c}"

run_meta do
  let bridge := ``Tamalean.Engine.ModuloTheory.holds_iff_holdsNonRedundant
  -- `certify` proves a bridgeable lemma against the textbook attacker through the bridge from it,
  -- then the one from the split attacker's traces to the non-redundant ones, by the checker over
  -- non-redundant traces, and not by the one over every trace
  expectMention ``running_implies_fresh ``TextbookAttacker.holds_iff true
  expectMention ``running_implies_fresh ``RedundancyCriteria.holds_iff true
  expectSound ``running_implies_fresh ``checkLeafPlan_sound true
  expectSound ``running_implies_fresh ``checkLeafPlan_sound_all false
  -- entered by hand, the same lemma goes through the same bridges
  expectMention ``running_implies_fresh_bridged ``TextbookAttacker.holds_iff true
  expectMention ``running_implies_fresh_bridged ``RedundancyCriteria.holds_iff true
  expectSound ``running_implies_fresh_bridged ``checkLeafPlan_sound true
  -- a lemma over every trace of the registry goes through the bridge from it
  expectMention ``dh_ni_agreement_init_bridged bridge true
  expectSound ``dh_ni_agreement_init_bridged ``checkLeafPlan_sound true
  expectMention ``register_fresh_unique_declared ``RedundancyCriteria.holds_iff true
  expectMention ``register_fresh_unique_declared ``userCriteria true
  -- the statement over normalized traces crosses the bridge from that statement
  expectMention ``running_implies_fresh_normalized ``RedundancyCriteria.holds_iff true
  expectMention ``running_implies_fresh_normalized bridge false
  expectSound ``running_implies_fresh_normalized ``checkLeafPlan_sound true
  -- a statement over non-redundant traces needs no bridge, and is proved over them
  expectMention ``running_implies_fresh_nonRedundant bridge false
  expectSound ``running_implies_fresh_nonRedundant ``checkLeafPlan_sound true
  expectSound ``running_implies_fresh_nonRedundant ``checkLeafPlan_sound_all false
  expectSound ``first_message_payload_nonRedundant ``checkLeafPlan_sound true
  expectSound ``register_fresh_unique_user ``checkLeafPlan_sound true
  expectMention ``register_fresh_unique_user ``userCriteria true
  -- entered by hand, over non-redundant traces
  expectSound ``running_implies_fresh_nonRedundant_steps ``checkLeafPlan_sound true
  expectSound ``register_fresh_unique_user_steps ``checkLeafPlan_sound true
  -- criteria whose elimination is the identity only propositionally: bridged all the same
  expectMention ``running_implies_fresh_appendNil ``RedundancyCriteria.holds_iff true
  expectSound ``running_implies_fresh_appendNil ``checkLeafPlan_sound true
  expectMention ``running_implies_fresh_appendNil ``appendNilCriteria true
  expectSound ``running_implies_fresh_appendNil_explicit ``checkLeafPlan_sound true
  expectMention ``running_implies_fresh_appendNil_explicit bridge false
  -- over the user's criteria, a trace proves a bridgeable goal through the bridge, and not
  -- through a proof that the criteria keep it
  expectMention ``some_fresh_user ``Witness.satNonRedundant_of_check_of_bridgeable true
  expectMention ``some_fresh_user ``Witness.satNonRedundant_of_check false
  expectMention ``no_fresh_fails_user ``Witness.not_holdsNonRedundant_of_check_of_bridgeable true
  expectMention ``no_fresh_fails_user ``Witness.not_holdsNonRedundant_of_check false
  -- the identity bridge is not what the tactics cross
  expectMention ``running_implies_fresh_bridged
    ``Tamalean.Engine.ModuloTheory.holds_iff_holdsNonRedundant_of_nonRedundant false

-- Lean's axioms only.
run_meta do
  for thm in [``running_implies_fresh_nonRedundant, ``first_message_payload_nonRedundant,
      ``running_implies_fresh_nonRedundant_steps, ``register_fresh_unique_user,
      ``register_fresh_unique_user_steps, ``register_fresh_unique_declared,
      ``running_implies_fresh, ``running_implies_fresh_bridged,
      ``running_implies_fresh_normalized, ``running_implies_fresh_bare,
      ``initiator_starts_bare, ``dh_ni_agreement_init_bridged, ``some_fresh_user,
      ``no_fresh_fails_user,
      ``running_implies_fresh_appendNil, ``running_implies_fresh_appendNil_explicit] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms running_implies_fresh_nonRedundant
#print axioms first_message_payload_nonRedundant
#print axioms register_fresh_unique_user_steps
#print axioms register_fresh_unique_declared
#print axioms dh_ni_agreement_init_bridged

end Tamalean.Test.Redundancy.NonRedundantTraces
