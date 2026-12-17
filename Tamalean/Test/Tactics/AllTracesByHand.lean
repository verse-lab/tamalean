module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories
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
import all Tamalean.Metatheory.Theories.DHGroup.Atoms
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
import all Tamalean.Metatheory.Theories.DHGroup.Swap
import all Tamalean.Metatheory.Theories.DHGroup.Theory
import all Tamalean.Engine.Theory.DHMonoidNormalize
import all Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import all Tamalean.Metatheory.Theories.DHMonoid.Theory
import all Tamalean.Engine.Theory.XorNormalize

/-!
# Hand proofs over every trace

A lemma over every trace (`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) is
entered by `refute_enter` over the traces the model's redundancy criteria keep, through the bridge,
where it applies.  Where it does not (the model declares no criteria, or the formula mentions
`KU`, has an unguarded time point or is not closed), `refute_enter` enters it over every trace,
as a lemma over the traces no criteria keep (`RedundancyCriteria.holds_iff_none`), and says so in
one info line; `refute_enter all_traces` enters it so even where the bridge applies.  The goals
are then the step tactics' goals, with `hnonredundant : RedundancyCriteria.none.NonRedundant dt`,
which every trace has, in scope.  The steps work with the data of no criteria, and read the graph
sources certified over every trace only, as `certify_all_traces` does
(`Tamalean/Test/Sources/SourcesUnderCriteria.lean` checks that sources certified under the
criteria only are refused).  What is checked here, each proof kernel-checked:

* MinimalPSK's rules and theory in a registry with no criteria (`bare`): `refute_enter`, then
  steps;
* a lemma about `KU` against the registry's attacker, which the bridge does not take: `refute_enter`
  and the steps, or `refute`;
* `refute_enter all_traces` on a lemma the bridge takes, and its refusal of a statement over
  non-redundant traces;
* `dh.spthy`'s model against the registry's attacker: the entry, the steps `steps?` lists, a
  leaf that the steps after it close modulo the Diffie–Hellman theory (`refute`), and a lemma
  proved under the criteria through the bridge, seeded with `with` where its own search over every
  trace does not end;
* lemmas seeded into a leaf over every trace: those that hold on every trace (`reuse`,
  `certify_leaf … with`), and the refusal of those that hold only on the traces some criteria keep;
* the axioms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.AllTracesByHand

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive

section Minimal

open Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig

/-! ## A model with no criteria -/

/-- MinimalPSK's rules and theory in a registry that declares no redundancy criteria. -/
def bare : GRuleRegistry S := { rules := registry.rules }

instance : RegistryCarrier bare := ⟨registry.theory⟩

/--
info: refute_enter: entered over every trace, since the bridge to non-redundant traces does not
apply (the model has no redundancy criteria): the step tactics work with the data of no redundancy
criteria and the sources certified over every trace.
---
info: applicable steps (bare `chase` applies the first):
  1. `origin Running` — the step that emitted Running($R, $I, pair(pair(?0, ?1), ?2)) — closes this goal
---
info: Applicable steps:
  [apply] origin Running -- the step that emitted Running($R, $I, pair(pair(?0, ?1), ?2)) — closes this goal
-/
#guard_msgs in
/-- `Running` implies `Fresh`, over every trace of the registry with no criteria, by one step. -/
theorem running_implies_fresh_bare : (tamarinFormula All I R n #i.
    Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j : TraceFormula S).Holds bare := by
  refute_enter
  steps?
  origin Running

/-! ## A lemma the bridge does not take -/

/-- A lemma about `KU`, against the registry's attacker. -/
abbrev pairedKU : TraceFormula S :=
  tamarinFormula
    All x #i. KU(⟨"1", x⟩) @ #i
      ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)

/--
info: refute_enter: entered over every trace, since the bridge to non-redundant traces does not
apply (its formula mentions `KU`): the step tactics work with the data of no redundancy criteria
and the sources certified over every trace.
---
info: applicable steps (bare `chase` applies the first):
  1. `chase` — decompose ((∀#1. ¬KU(?0) @ #1) ∧ (∀?1. (∀?2. (∀#1. ¬Running($R, $I, pair(pair(?1, ?2), ?0)) @ #1))))
  2. `origin KU` — the step that emitted KU(pair($1, ?0)) — splits this goal into 3
---
info: Applicable steps:
  [apply] chase -- decompose ((∀#1. ¬KU(?0) @ #1) ∧ (∀?1. (∀?2. (∀#1. ¬Running($R, $I, pair(pair(?1, ?2), ?0)) @ #1))))
  [apply] origin KU -- the step that emitted KU(pair($1, ?0)) — splits this goal into 3
-/
#guard_msgs in
/-- The attacker who knows `⟨'1', x⟩` knows `x`, or `x` is a responder's nonce: by the steps,
then `refute`. -/
theorem paired_ku_by_hand : ModuloTheory.Holds registry pairedKU := by
  refute_enter
  steps?
  chase
  refute

/-- The same lemma is proved by `certify_all_traces`. -/
theorem paired_ku : ModuloTheory.Holds registry pairedKU := by
  certify_all_traces

/-! ## `all_traces` -/

/-- The bridge takes this lemma to the model's non-redundant traces; `all_traces` enters it over
every trace instead. -/
theorem running_implies_fresh_all_traces : (tamarinFormula All I R n #i.
    Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j :
      TraceFormula S).Holds registry := by
  refute_enter all_traces
  origin Running

/-- `all_traces` does not take a statement over non-redundant traces. -/
example : True := by
  fail_if_success
    have : ModuloTheory.HoldsNonRedundant registry (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
      refute_enter all_traces
  trivial

/--
error: refute_enter all_traces: this goal is stated over the traces some redundancy criteria keep,
not over every trace; enter it without `all_traces`
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry (tamarinFormula All I R n #i.
    Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter all_traces

/-! ## Lemmas seeded over every trace

`secrecyKU` holds on every trace (`ReusableLemma.ofModuloHolds`, from `certify_all_traces`):
`reuse` and `certify_leaf … with` seed it into a leaf over every trace.  `secrecyKUNonRedundant`
holds only on the traces the model's criteria keep (`ReusableLemma.ofHoldsNonRedundant`): it is
refused, by `reuse` and `with` as anywhere, and by `reuse_nonredundant` and `with_nonredundant`,
which refute over the criteria's traces, since this goal is refuted over every trace. -/

open Tamalean.Test.Reuse.Lemmas
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-- Nonce secrecy over every trace, from `secrecy_KU` seeded by `reuse`. -/
theorem nonce_secrecy_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter all_traces
  reuse [secrecyKU]
  certify_leaf

/-- The same, seeded by `certify_leaf … with`. -/
theorem nonce_secrecy_with : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter all_traces
  certify_leaf with [secrecyKU]

/--
error: reuse: the lemma
  secrecyKUNonRedundant
is seeded as one that holds on the traces the criteria keep, and this goal is refuted over every
trace (`refute_enter` entered it so): it takes a lemma that holds on every trace, seeded with
`with` or `reuse` (`ofHolds`, `ofModuloHolds`, `ofTextbook`).
-/
#guard_msgs (drop info, error) in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter all_traces
  reuse_nonredundant [secrecyKUNonRedundant]

/--
error: reuse: the lemma
  secrecyKUNonRedundant
is seeded as one that holds on the traces the criteria keep, and this goal is refuted over every
trace (`refute_enter` entered it so): it takes a lemma that holds on every trace, seeded with
`with` or `reuse` (`ofHolds`, `ofModuloHolds`, `ofTextbook`).
-/
#guard_msgs (drop info, error) in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter all_traces
  certify_leaf with_nonredundant [secrecyKUNonRedundant]

/--
error: reuse: the lemma
  secrecyKUNonRedundant
holds only on the traces some redundancy criteria keep (`ReusableLemma.HoldsOn`), and `with` seeds
lemmas that hold on every trace.  Seed it with `with_nonredundant` in `certify` or `certify_leaf`,
or with `reuse_nonredundant`, which refute over the traces the criteria keep, or refine a table by
its theorem (`source_table with [thm]`); `certify_all_traces`, which refutes over every trace,
cannot use it, nor can a goal `refute_enter` entered over every trace.
-/
#guard_msgs (drop info, error) in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter all_traces
  reuse [secrecyKUNonRedundant]

end Minimal

/-! ## Diffie–Hellman, against the registry's attacker

Over every trace no search finishes on the lemmas of `dh.spthy` (a chain of deconstructions
through `d_exp` from a received `pk(~k)` has no end there, which the criteria's normal deduction
cuts).  The lemma below needs no deconstruction: Bob sends his half-key `'g'^~y` from one step
only.  Two steps that send it have equal half-keys; modulo the theory, `'g'^~y₁ = 'g'^~y₂` makes
the two nonces one, and the two steps consume one `Fr` fact, so they are one step.  The search's
closers do not decide the leaf where the two half-keys are equated; the steps after it do
(`refute`): they split `'g'^~y₁ = 'g'^~y₂` on the ways to identify its nonces and substitute the
one for the other, and the closers close every case. -/

section DH

open Tamalean.Examples.DH Tamalean.Test.Frontend

/-- Bob sends each half-key from one step only. -/
abbrev halfKeyOnce : TraceFormula Dh.protocolSig :=
  tamarinFormula
    All B A X Y B2 A2 X2 #i #j.
      OUT_BOB(format("0", B, A, X, Y)) @ #i & OUT_BOB(format("0", B2, A2, X2, Y)) @ #j
        ==> #i = #j

/--
info: refute_enter: entered over every trace (`all_traces`): the step tactics work with the data of
no redundancy criteria and the sources certified over every trace.
---
info: applicable steps (bare `chase` applies the first):
  1. `origin OUT_BOB 2` — the step that emitted OUT_BOB(format($0, ?4, ?5, ?6, ?3))
  2. `origin OUT_BOB 1` — the step that emitted OUT_BOB(format($0, ?0, ?1, ?2, ?3))
---
info: Applicable steps:
  [apply] origin OUT_BOB 2 -- the step that emitted OUT_BOB(format($0, ?4, ?5, ?6, ?3))
  [apply] origin OUT_BOB 1 -- the step that emitted OUT_BOB(format($0, ?0, ?1, ?2, ?3))
-/
#guard_msgs in
/-- By the steps, the last leaf closed by the steps the search takes there (`refute`). -/
theorem half_key_once : ModuloTheory.Holds Dh.registry halfKeyOnce := by
  refute_enter all_traces
  steps?
  origin OUT_BOB 1
  chase   -- the half-key is `'g'^~y`
  chase   -- the other sending step
  refute

/-- `certify_all_traces` proves it too. -/
theorem half_key_once_certified : ModuloTheory.Holds Dh.registry halfKeyOnce := by
  certify_all_traces

/-- `ni_agreement_init` against the registry's attacker, by `certify`, through the bridge. -/
theorem ni_agreement_init : ModuloTheory.Holds Dh.registry DHModel.niAgreementInitFormula := by
  certify

/-- It holds on every trace, ready to be seeded. -/
def niAgreementInit : ReusableLemma Dh.registry := ReusableLemma.ofModuloHolds ni_agreement_init

/--
info: refute_enter: entered over every trace (`all_traces`): the step tactics work with the data of
no redundancy criteria and the sources certified over every trace.
---
info: applicable steps (bare `chase` applies the first):
  1. `chase` — decompose (((∀#1. ¬Running($I, $R, pair(?0, pair(?1, ?2))) @ #1) ∧ (∀#1. ¬Corrupt(?0) @ #1)) ∧ (∀#1. ¬Corrupt(?1) @ #1))
  2. `origin Commit` — the step that emitted Commit($I, $R, pair(?0, pair(?1, ?2)))
---
info: Applicable steps:
  [apply] chase -- decompose (((∀#1. ¬Running($I, $R, pair(?0, pair(?1, ?2))) @ #1) ∧ (∀#1. ¬Corrupt(?0) @ #1)) ∧ (∀#1. ¬Corrupt(?1) @ #1))
  [apply] origin Commit -- the step that emitted Commit($I, $R, pair(?0, pair(?1, ?2)))
-/
#guard_msgs in
/-- `ni_agreement_init` over every trace: the entry and the steps it offers.  Its search does not
end there; the leaf is closed by the lemma itself, which holds on every trace (`certify` proves
it through the bridge, below), seeded with `with`. -/
theorem ni_agreement_init_all_traces :
    ModuloTheory.Holds Dh.registry DHModel.niAgreementInitFormula := by
  refute_enter all_traces
  steps?
  certify_leaf with [niAgreementInit]

end DH

/-! ## Axioms -/

#print axioms running_implies_fresh_bare
#print axioms paired_ku_by_hand
#print axioms running_implies_fresh_all_traces
#print axioms nonce_secrecy_reuse
#print axioms nonce_secrecy_with
#print axioms half_key_once
#print axioms ni_agreement_init_all_traces

end Tamalean.Test.Tactics.AllTracesByHand
