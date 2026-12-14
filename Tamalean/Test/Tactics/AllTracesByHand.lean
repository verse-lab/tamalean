module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories
import all Tamalean.Core
import all Tamalean.Core.EngineNames
import all Tamalean.Core.Textbook.DestructorConstructions.Bridge
import all Tamalean.Core.Textbook.DestructorConstructions.Inclusion
import all Tamalean.Core.Textbook.DestructorConstructions.Instance
import all Tamalean.Core.Textbook.DestructorConstructions.Origin
import all Tamalean.Core.Textbook.DestructorConstructions.Registry
import all Tamalean.Core.Textbook.RenamingInvarianceSound
import all Tamalean.Core.Textbook.DestructorConstructions.Requirements
import all Tamalean.Core.Textbook.DestructorConstructions.Simulation
import all Tamalean.Core.Textbook.DestructorConstructions.Swap
import all Tamalean.Core.Textbook.DestructorConstructions.Union
import all Tamalean.Core.ModuloE.EquationsSound
import all Tamalean.Core.ModuloE.QuotientSemantics
import all Tamalean.Core.NonRedundant.DeconstructionFirst
import all Tamalean.Core.NonRedundant.GuardedInvarianceSound
import all Tamalean.Core.NonRedundant.Known
import all Tamalean.Core.NonRedundant.Merges
import all Tamalean.Core.NonRedundant.Redundancy
import all Tamalean.Core.NonRedundant.TraceSurgery
import all Tamalean.Core.Normalized.ConstraintEvalSound
import all Tamalean.Core.Normalized.ConstraintLanguageSound
import all Tamalean.Core.Normalized.Constructible
import all Tamalean.Core.Normalized.ConstructorLaws
import all Tamalean.Core.Normalized.DeconChain
import all Tamalean.Core.Normalized.DestructorFreeSound
import all Tamalean.Core.Normalized.FormulaInstSound
import all Tamalean.Core.Normalized.FreshnessSound
import all Tamalean.Core.Normalized.LinearitySound
import all Tamalean.Core.Normalized.ModuloTheorySound
import all Tamalean.Core.Normalized.NodeSound
import all Tamalean.Core.Normalized.Origination
import all Tamalean.Core.Normalized.Providers
import all Tamalean.Core.Normalized.ProvidersReplay
import all Tamalean.Core.Normalized.QuotientTransfer
import all Tamalean.Core.Normalized.RegistrySound
import all Tamalean.Core.Normalized.Semantics
import all Tamalean.Core.Normalized.StandardRegistrySound
import all Tamalean.Core.Normalized.TraceEvalDecided
import all Tamalean.Core.Normalized.TraceEvalSound
import all Tamalean.Core.Normalized.TraceFormula
import all Tamalean.Core.Normalized.TraceReplay
import all Tamalean.Core.Normalized.UnionDeconstruction
import all Tamalean.Core.Normalized.WellFormed
import all Tamalean.Core.Normalized.WitnessSound
import all Tamalean.Core.Proof.Checker.DefVariantsSound
import all Tamalean.Core.Proof.Checker.EdgesSound
import all Tamalean.Core.Proof.Checker.ExploitSound
import all Tamalean.Core.Proof.Checker.InstantiateSound
import all Tamalean.Core.Proof.Checker.KdChainsSound
import all Tamalean.Core.Proof.Checker.LeafPlanCheckerSound
import all Tamalean.Core.Proof.Checker.LemmaReuseSound
import all Tamalean.Core.Proof.Checker.NodeBindingSound
import all Tamalean.Core.Proof.Checker.NodeEqSound
import all Tamalean.Core.Proof.Checker.RedundancyBuiltin
import all Tamalean.Core.Proof.Checker.RedundancyCheckerSound
import all Tamalean.Core.Proof.Checker.RedundancyCommutativeSound
import all Tamalean.Core.Proof.Checker.RedundancyDeduction
import all Tamalean.Core.Proof.Checker.RedundancyDeductionCriteria
import all Tamalean.Core.Proof.Checker.RedundancyDeductionOrder
import all Tamalean.Core.Proof.Checker.RedundancyDeductionSimulation
import all Tamalean.Core.Proof.Checker.RedundancyFreshSound
import all Tamalean.Core.Proof.Checker.RedundancyNormal
import all Tamalean.Core.Proof.Checker.RedundancyPairingSound
import all Tamalean.Core.Proof.Checker.RedundancyPatternsSound
import all Tamalean.Core.Proof.Checker.RedundancyUnion
import all Tamalean.Core.Proof.Checker.RefutationCheckerSound
import all Tamalean.Core.Proof.Checker.RenameSound
import all Tamalean.Core.Proof.Checker.SolveForSound
import all Tamalean.Core.Proof.Checker.SubstituteSound
import all Tamalean.Core.Proof.Constraints.AtomDistinctSound
import all Tamalean.Core.Proof.Constraints.AtomPartitionSound
import all Tamalean.Core.Proof.Constraints.ClashCloserSound
import all Tamalean.Core.Proof.Constraints.ConstraintSound
import all Tamalean.Core.Proof.Constraints.ExpandSound
import all Tamalean.Core.Proof.Constraints.Extending
import all Tamalean.Core.Proof.Constraints.FreshTwiceSound
import all Tamalean.Core.Proof.Constraints.HeadsSound
import all Tamalean.Core.Proof.Constraints.IrreducibleSound
import all Tamalean.Core.Proof.Constraints.OpenEqualitySound
import all Tamalean.Core.Proof.Constraints.SlotClassesSound
import all Tamalean.Core.Proof.Constraints.SortedClashSound
import all Tamalean.Core.Proof.Constraints.TimeGuardSound
import all Tamalean.Core.Proof.Invariants.ACLayerAtoms
import all Tamalean.Core.Proof.Invariants.ExposureCoverSound
import all Tamalean.Core.Proof.Invariants.ExposureGraphSound
import all Tamalean.Core.Proof.Invariants.FreshOrigin
import all Tamalean.Core.Proof.Invariants.InvariantCoverSound
import all Tamalean.Core.Proof.Invariants.KnowledgeAtom
import all Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
import all Tamalean.Core.Proof.Invariants.TheoryExposureSound
import all Tamalean.Core.Proof.Leaves.ACOp
import all Tamalean.Core.Proof.Leaves.Attr
import all Tamalean.Core.Proof.Leaves.Lemmas
import all Tamalean.Core.Proof.Leaves.Realize
import all Tamalean.Core.Proof.Leaves.Theory
import all Tamalean.Core.Proof.Matching.CertCheckSound
import all Tamalean.Core.Proof.Matching.Determinacy
import all Tamalean.Core.Proof.Matching.MatchDom
import all Tamalean.Core.Proof.Matching.UnifySound
import all Tamalean.Core.Proof.Matching.ValuationsBridge
import all Tamalean.Core.Proof.Sources.AtomicSourcesSound
import all Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import all Tamalean.Core.Proof.Sources.Deduction
import all Tamalean.Core.Proof.Sources.FreshSafeOnConstructorsSound
import all Tamalean.Core.Proof.Sources.GraphSourceCasesSound
import all Tamalean.Core.Proof.Sources.GraphSourcesSound
import all Tamalean.Core.Proof.Sources.SourceCasesSound
import all Tamalean.Core.Proof.Sources.TraceFacts
import all Tamalean.Core.Proof.Uniqueness.Lineage
import all Tamalean.Core.Proof.Uniqueness.LineageCheckSound
import all Tamalean.Core.Proof.Uniqueness.LinearCollisionSound
import all Tamalean.Core.Search.AttackerMoves
import all Tamalean.Core.Search.CaseSupply
import all Tamalean.Core.Search.CertifyData
import all Tamalean.Core.Search.Completeness
import all Tamalean.Core.Search.CoveredSlots
import all Tamalean.Core.Search.Driver
import all Tamalean.Core.Search.EagerMoves
import all Tamalean.Core.Search.EdgeMoves
import all Tamalean.Core.Search.EquationMoves
import all Tamalean.Core.Search.FormulaMoves
import all Tamalean.Core.Search.FormulasHold
import all Tamalean.Core.Search.FreshMoves
import all Tamalean.Core.Search.GoalReader
import all Tamalean.Core.Search.GraphProgress
import all Tamalean.Core.Search.GuardedSeed
import all Tamalean.Core.Search.GuardsMatch
import all Tamalean.Core.Search.GuardsObserved
import all Tamalean.Core.Search.Invariant.BindersOccur
import all Tamalean.Core.Search.Invariant.ChainStarts
import all Tamalean.Core.Search.Invariant.ChainsAtKD
import all Tamalean.Core.Search.Invariant.DecidedFormulas
import all Tamalean.Core.Search.Invariant.Decompositions
import all Tamalean.Core.Search.Invariant.EvalGuardSim
import all Tamalean.Core.Search.Invariant.Followed
import all Tamalean.Core.Search.Invariant.GuardSim
import all Tamalean.Core.Search.Invariant.GuardedUniversals
import all Tamalean.Core.Search.Invariant.InstanceSim
import all Tamalean.Core.Search.Invariant.KULogged
import all Tamalean.Core.Search.Invariant.NormalConditions
import all Tamalean.Core.Search.Invariant.NodesOfRegistry
import all Tamalean.Core.Search.Invariant.Pieces
import all Tamalean.Core.Search.Invariant.RenameSim
import all Tamalean.Core.Search.Invariant.SeedRealized
import all Tamalean.Core.Search.Invariant.Shape
import all Tamalean.Core.Search.Invariant.SidesRecorded
import all Tamalean.Core.Search.Invariant.TakersCover
import all Tamalean.Core.Search.Invariant.Unified
import all Tamalean.Core.Search.Invariant.Unifiers
import all Tamalean.Core.Search.Invariants
import all Tamalean.Core.Search.LaidCriteria
import all Tamalean.Core.Search.LaidFresh
import all Tamalean.Core.Search.LaidKD
import all Tamalean.Core.Search.LaidReplay
import all Tamalean.Core.Search.LaidRules
import all Tamalean.Core.Search.LayoutSound
import all Tamalean.Core.Search.OpeningMoves
import all Tamalean.Core.Search.OrderMoves
import all Tamalean.Core.Search.ProgressMoves
import all Tamalean.Core.Search.ProvenanceMoves
import all Tamalean.Core.Search.ReachedSound
import all Tamalean.Core.Search.RealizationSound
import all Tamalean.Core.Search.Resolution
import all Tamalean.Core.Search.SearchConcrete
import all Tamalean.Core.Search.SearchInstances
import all Tamalean.Core.Search.SeedSound
import all Tamalean.Core.Search.SolvedFormSound
import all Tamalean.Core.Search.SteplessSupplied
import all Tamalean.Core.Search.UnifiedFacts
import all Tamalean.Core.Search.UniversalsHold
import all Tamalean.Core.Search.VariableWalk
import all Tamalean.Core.Theory.ACComposable
import all Tamalean.Core.Theory.ACNormalizeSpec
import all Tamalean.Core.Theory.BagCountSound
import all Tamalean.Core.Theory.Canon
import all Tamalean.Core.Theory.ClashGatedSound
import all Tamalean.Core.Theory.ClashSound
import all Tamalean.Core.Theory.DestructorAlienHead
import all Tamalean.Core.Theory.DestructorConservativeSound
import all Tamalean.Core.Theory.DestructorLayerSound
import all Tamalean.Core.Theory.DestructorMatchSound
import all Tamalean.Core.Theory.FreshSubstSound
import all Tamalean.Core.Theory.FreshSubtermSound
import all Tamalean.Core.Theory.GroupsSound
import all Tamalean.Core.Theory.LayerAtomsSound
import all Tamalean.Core.Theory.NormalizationSpecSound
import all Tamalean.Core.Theory.RTheoryFreshSound
import all Tamalean.Core.Theory.RTheorySound
import all Tamalean.Core.Theory.RootHeads
import all Tamalean.Core.Theory.SortedInsertSound
import all Tamalean.Core.Theory.SpineSpec
import all Tamalean.Core.Theory.SpineSubterm
import all Tamalean.Core.Theory.TermOrderSound
import all Tamalean.Core.Theory.TheorySound
import all Tamalean.Core.Theory.UnionNormalForm
import all Tamalean.Core.Theory.VariantsSound
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.DH.Modulo
import all Tamalean.Examples.DH.Types
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Theories.ACU
import all Tamalean.Theories.DHGroup
import all Tamalean.Theories.DHGroup.Atoms
import all Tamalean.Theories.DHGroup.Chains
import all Tamalean.Theories.DHGroup.Composable
import all Tamalean.Theories.DHGroup.Conservative
import all Tamalean.Theories.DHGroup.Deduction
import all Tamalean.Theories.DHGroup.DeductionClosure
import all Tamalean.Theories.DHGroup.DeductionOrder
import all Tamalean.Theories.DHGroup.DeductionPatterns
import all Tamalean.Theories.DHGroup.FactorInvariant
import all Tamalean.Theories.DHGroup.Factors
import all Tamalean.Theories.DHGroup.FreshNames
import all Tamalean.Theories.DHGroup.FreshSubterm
import all Tamalean.Theories.DHGroup.Heads
import all Tamalean.Theories.DHGroup.LeafAttr
import all Tamalean.Theories.DHGroup.Leaves
import all Tamalean.Theories.DHGroup.MultRestricted
import all Tamalean.Theories.DHGroup.NormalDeduction
import all Tamalean.Engine.Theory.DHGroupNormalize
import all Tamalean.Theories.DHGroup.NormalizeSpec
import all Tamalean.Theories.DHGroup.Signed
import all Tamalean.Theories.DHGroup.Swap
import all Tamalean.Theories.DHGroup.Theory
import all Tamalean.Engine.Theory.DHMonoidNormalize
import all Tamalean.Theories.DHMonoid.NormalizeSpec
import all Tamalean.Theories.DHMonoid.Theory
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

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Tactics.AllTracesByHand

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive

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
