module

public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Test.Redundancy.Pairing
meta import Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Core
import all Tamalean.Core.EngineNames
import all Tamalean.Core.FullAttacker.Bridge
import all Tamalean.Core.FullAttacker.Inclusion
import all Tamalean.Core.FullAttacker.Instance
import all Tamalean.Core.FullAttacker.Origin
import all Tamalean.Core.FullAttacker.Registry
import all Tamalean.Core.FullAttacker.RenamingInvarianceSound
import all Tamalean.Core.FullAttacker.Requirements
import all Tamalean.Core.FullAttacker.Simulation
import all Tamalean.Core.FullAttacker.Swap
import all Tamalean.Core.FullAttacker.Union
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
import all Tamalean.Core.Normalized.GroundConservativeSound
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
import all Tamalean.Core.Proof.Checker.NormalizeSound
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
import all Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound
import all Tamalean.Core.Proof.Invariants.KeyedOriginSound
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
import all Tamalean.Core.Proof.Sources.GraphSourceSplitSound
import all Tamalean.Core.Proof.Sources.GraphSourcesSound
import all Tamalean.Core.Proof.Sources.SourceCasesSound
import all Tamalean.Core.Proof.Sources.TheorySources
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
import all Tamalean.Core.Search.Invariant.NoNormalForm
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
import all Tamalean.Core.Theory.GroundLayerSound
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
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Redundancy.Pairing
import all Tamalean.Test.Reuse.Lemmas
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
import all Tamalean.Theories.DHGroup.Exposure
import all Tamalean.Theories.DHGroup.FactorInvariant
import all Tamalean.Theories.DHGroup.Factors
import all Tamalean.Theories.DHGroup.FreshNames
import all Tamalean.Theories.DHGroup.FreshSubterm
import all Tamalean.Theories.DHGroup.Heads
import all Tamalean.Theories.DHGroup.LeafAttr
import all Tamalean.Theories.DHGroup.Leaves
import all Tamalean.Theories.DHGroup.MultRestricted
import all Tamalean.Theories.DHGroup.NormalDeduction
import all Tamalean.Theories.DHGroup.Normalize
import all Tamalean.Theories.DHGroup.NormalizeSpec
import all Tamalean.Theories.DHGroup.PossCover
import all Tamalean.Theories.DHGroup.Possible
import all Tamalean.Theories.DHGroup.Signed
import all Tamalean.Theories.DHGroup.Swap
import all Tamalean.Theories.DHGroup.Theory
import all Tamalean.Theories.DHMonoid.Normalize
import all Tamalean.Theories.DHMonoid.NormalizeSpec
import all Tamalean.Theories.DHMonoid.Theory
import all Tamalean.Theories.Multiset
import all Tamalean.Theories.Multiset.Attacker
import all Tamalean.Theories.Multiset.Exposure
import all Tamalean.Theories.Multiset.LeafAttr
import all Tamalean.Theories.Multiset.Leaves
import all Tamalean.Theories.Multiset.NormalForm
import all Tamalean.Theories.Multiset.Theory
import all Tamalean.Theories.Xor
import all Tamalean.Theories.Xor.Atoms
import all Tamalean.Theories.Xor.Bag
import all Tamalean.Theories.Xor.Composable
import all Tamalean.Theories.Xor.Deduction
import all Tamalean.Theories.Xor.DeductionClosure
import all Tamalean.Theories.Xor.DeductionPatterns
import all Tamalean.Theories.Xor.Exposure
import all Tamalean.Theories.Xor.Extraction
import all Tamalean.Theories.Xor.FreshSubterm
import all Tamalean.Theories.Xor.LeafAttr
import all Tamalean.Theories.Xor.Leaves
import all Tamalean.Theories.Xor.NormalDeduction
import all Tamalean.Theories.Xor.Normalize
import all Tamalean.Theories.Xor.NormalizeSpec
import all Tamalean.Theories.Xor.Swap
import all Tamalean.Theories.Xor.Theory

/-!
# The merges end to end

Every generated model declares, after pairing and fresh names, the merges among its built-in
redundancy criteria (`Builtin.criteria`): Tamarin's normal-form conditions N5↑ and N5↓, no step
derives a `KU` or a `KD` fact that an earlier step concluded.  A second derivation of known
knowledge adds nothing, since knowledge is persistent; their redundancy elimination drops it.
Every model also registers the checker's evidence for them, so that the checker over its
non-redundant traces merges two slots that log one `KU` (`Reduction.kuUnique`) or conclude one
`KD` (`Reduction.kdUnique`), and the search does so as soon as both are there, as Tamarin's
simplifier does (`enforceNodeUniqueness`).

What is checked here:

* the model's criteria and evidence, and those of a Diffie-Hellman model and of a model with a
  ground equation, which have the merges too;
* the elimination on a concrete trace, by `decide`: an attacker who coerces a revealed key twice
  and decrypts one ciphertext twice has the second coercion and the second decryption dropped;
  the result replays, has the same labels once `KU` actions and silent steps are dropped, and
  meets both merges, where the input meets neither;
* the branches of the two merges, by `rfl`: the checker over non-redundant traces adds the
  equality of the slots, the checker over every trace rejects both, and so do criteria without
  the evidence;
* one message under two patterns: `KU(?0)` and `KU(h(?1))` logged at two slots are merged once
  the context has `?0 = h(?1)`, by the checker and by the search, and not without the equation;
  likewise two conclusions `KD` of two receiving steps;
* `KU(x) @ #i & KU(x) @ #j ⇒ #i = #j`, Tamarin's N5↑ read as a lemma, proved by `certify` as an
  explicit statement over non-redundant traces, in one merge; over every trace it is false (the
  attacker may build a term twice): stated there, `certify` refuses it and says how to state
  Tamarin's reading, and `certify_all_traces` fails on it, with a report that points back to
  `certify`;
* the proofs' axioms.
-/

public section

namespace Tamalean.Test.Redundancy.Merges

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Reuse.Lemmas

abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The traces they keep: no coerced pair, no step concluding `KD` of a term without a fresh name
(`FreshNames`), no step deriving a `KU` or a `KD` fact an earlier step concluded, and
deconstruction before construction (`DeconstructionFirst`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔ pairingCriterion registry [registryPairingHead] dt ∧
      freshNamesCriterion dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt :=
  Builtin.nonRedundant_iff_order

/-- The model's rules derive the knowledge they conclude alone, so on its traces the merges say
what Tamarin's N5↑ and N5↓ say: no two steps conclude one `KU` fact, nor one `KD` fact. -/
example : registry.kuDerivesB = true := by decide +kernel
example : registry.kdDerivesB = true := by decide +kernel

example {dt : GDetailedTrace S} (htr : registry.DetailedTraces dt) :
    MergedBy GFact.isKU dt ↔ ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
      (u : Term), GFact.KU u ∈ (dt[i]'hi).conclusion → GFact.KU u ∈ (dt[j]'hj).conclusion →
        i = j :=
  kuMerged_iff (by decide +kernel) htr

/-- The checker's evidence the model registers enables both merges, besides eager splitting. -/
example : ReductionEvidence.kuUnique (R := criteria) = true := by decide
example : ReductionEvidence.kdUnique (R := criteria) = true := by decide

/-- The registry's rules derive the `KU` they log alone: the evidence's requirement, with
`kdDerivesB`. -/
example : registry.kuLogDerivesB = true := by decide +kernel

/-- A Diffie-Hellman model has the merges too, and their evidence: no normalizer decides a fact's
identity.  So does one with a ground equation over Diffie-Hellman, which also splits eagerly
(`NormalConstruction`). -/
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)) = true := by decide
example : ReductionEvidence.kdUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)) = true := by decide
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) = true := by decide
example : ReductionEvidence.transparent (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) = [(.pair, 2)] := by decide

/-- So does a model with a ground equation, `verify(sign(m, k), pk(k)) = true`. -/
example : ReductionEvidence.kuUnique (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)) = true := by decide

/-! ## The elimination on a concrete trace -/

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sid : Term := .fresh 1
private def n : Term := .fresh 2
private def one : Term := .const "1"

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- An initiator sends `senc(<'1', ~n>, ~psk)`; the key is revealed; the attacker receives it and
coerces it, receives the message and decrypts it, decrypts it again, coerces the key again, and
sends it. -/
private def repeated : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [psk]),
   (registerPsk, vals [psk, A, B]),
   (AttackerRules.fr S, vals [sid]),
   (initA, vals [sid, A, B, psk]),
   (AttackerRules.fr S, vals [n]),
   (i1Send, vals [A, sid, B, psk, n]),
   (revealPsk, vals [A, B, psk]),
   (AttackerRules.irecv S, vals [psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.irecv S, vals [sencT (pairT one n) psk]),
   (AttackerRules.kdApply S sdecAxiom, vals [pairT one n, psk]),
   (AttackerRules.kdApply S sdecAxiom, vals [pairT one n, psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.isend S, vals [psk])]

def dt : GDetailedTrace S := registry.traceOf repeated

/-- The run is a run of MinimalPSK… -/
example : (registry.replay repeated).isSome = true := by decide

/-- …that derives `KU(~psk)` twice and `KD(<'1', ~n>)` twice, so it meets neither merge. -/
example : ¬ MergedBy GFact.isKU dt := by decide
example : ¬ MergedBy GFact.isKD dt := by decide

/-- **The elimination drops the second coercion and the second decryption**, and keeps every other
step in order… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "isend"] := by
  decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped (the `K` of the sent
key among them)… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet both merges. -/
example : MergedBy GFact.isKU (criteria.eliminate dt) := by decide
example : MergedBy GFact.isKD (criteria.eliminate dt) := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The branches of the merges -/

private def x : S.GTermPattern := .metaVar ⟨0⟩

/-- `KU(?0)` logged at `#0` and at `#1`. -/
private def kuCtx : Ctx S := [Constraint.observed (.KU x) ⟨0⟩, Constraint.observed (.KU x) ⟨1⟩]

/-- **Over non-redundant traces the two loggings are one step**: one branch, which adds
`#0 = #1`. -/
example : checkReductionR registry criteria.checkerData kuCtx (.kuUnique x ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kuCtx] := rfl

/-- The checker over every trace rejects the merge… -/
example : checkReduction registry kuCtx (.kuUnique x ⟨0⟩ ⟨1⟩) = none := rfl

/-- …and so does the checker over the traces of criteria without the evidence… -/
example : checkReductionR registry (RedundancyCriteria.none (registry := registry)).checkerData
    kuCtx (.kuUnique x ⟨0⟩ ⟨1⟩) = none := rfl

/-- …and a merge of a slot with itself, or with a slot the context does not log `KU(?0)` at. -/
example : checkReductionR registry criteria.checkerData kuCtx (.kuUnique x ⟨0⟩ ⟨0⟩) = none :=
  rfl
example : checkReductionR registry criteria.checkerData kuCtx (.kuUnique x ⟨0⟩ ⟨2⟩) = none :=
  rfl

/-- The step at `#s` that receives `t`, a node of `irecv`, which concludes `KD(t)`. -/
private def kdAt (t : S.GTermPattern) (s : TimeMetaId) : Constraint S :=
  .node s (Node.ofSubst (AttackerRules.irecv S) fun _ => t)

/-- Two steps at `#0` and at `#1` that both conclude `KD(?0)`. -/
private def kdCtx : Ctx S := [kdAt x ⟨0⟩, kdAt x ⟨1⟩]

/-- **Over non-redundant traces they are one step**… -/
example : checkReductionR registry criteria.checkerData kdCtx (.kdUnique x ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kdCtx] := rfl

/-- …and the checker over every trace rejects the merge. -/
example : checkReduction registry kdCtx (.kdUnique x ⟨0⟩ ⟨1⟩) = none := rfl

/-- Both merges need non-redundant traces. -/
example : (.kuUnique x ⟨0⟩ ⟨1⟩ : Reduction S).needsNonRedundant = true := rfl
example : (.kdUnique x ⟨0⟩ ⟨1⟩ : Reduction S).needsNonRedundant = true := rfl

/-- With `#0 ≠ #1` on top, the merge's branch is contradictory: two steps that log one `KU`
would be a second derivation.  The branch closes syntactically, so the merge's node has no
case left. -/
def distinctCtx : Ctx S := Constraint.neIdx ⟨0⟩ ⟨1⟩ :: kuCtx

theorem distinctCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt distinctCtx := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  -- the merge's one case is closed in Lean's context at once: `#0 = #1` against `#0 ≠ #1`
  rstep (.kuUnique x ⟨0⟩ ⟨1⟩)

/-- Over every trace no plan of this shape checks. -/
example : checkPlan registry distinctCtx (.reduce (.kuUnique x ⟨0⟩ ⟨1⟩) []) = false := by
  decide

/-! ## One message under two patterns

The checker keeps the equations of a context, so a context can log `KU(?0)` at one slot and
`KU(h(?1))` at another with `?0 = h(?1)` among its equations: one message, under two patterns.
The merges compare the terms after the context's definitions, as Tamarin's simplifier compares
them after the substitution it has solved. -/

private def hy : S.GTermPattern := .func .h [.metaVar ⟨1⟩]

/-- `KU(?0)` logged at `#0` and `KU(h(?1))` at `#1`: two terms… -/
private def kuTwoCtx : Ctx S :=
  [Constraint.observed (.KU x) ⟨0⟩, Constraint.observed (.KU hy) ⟨1⟩]

/-- …and one, once the context has `?0 = h(?1)`. -/
def kuDefCtx : Ctx S := Constraint.eqTerm x hy :: kuTwoCtx

/-- The context's definitions take `?0` to `h(?1)`. -/
example : resolveN (ctxDefs registry.theory kuDefCtx) 2 x = hy := by decide

/-- **The two loggings are one step**, under either pattern: one branch, which adds `#0 = #1`. -/
example : checkReductionR registry criteria.checkerData kuDefCtx (.kuUnique x ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kuDefCtx] := by decide
example : checkReductionR registry criteria.checkerData kuDefCtx (.kuUnique hy ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kuDefCtx] := by decide

/-- Without the equation they are loggings of two terms, and nothing merges them. -/
example : checkReductionR registry criteria.checkerData kuTwoCtx (.kuUnique x ⟨0⟩ ⟨1⟩) =
    none := by
  decide
example : checkReductionR registry criteria.checkerData kuTwoCtx (.kuUnique hy ⟨0⟩ ⟨1⟩) =
    none := by
  decide

/-- Nor does the equation merge a logging with one of another term, `KU(h(?2))`. -/
example : checkReductionR registry criteria.checkerData
    (Constraint.observed (.KU (.func .h [.metaVar ⟨2⟩])) ⟨2⟩ :: kuDefCtx)
    (.kuUnique x ⟨0⟩ ⟨2⟩) = none := by
  decide

/-- **The search's merge move**: the younger logging into the older one, with the pattern the
older one is recorded under… -/
example : (match Search.mergeMoves registry criteria.checkerData kuDefCtx with
    | [.kuUnique t i j] => t == x && i == ⟨0⟩ && j == ⟨1⟩
    | _ => false) = true := by
  decide

/-- …and none without the equation, or once the two slots are merged. -/
example : (Search.mergeMoves registry criteria.checkerData kuTwoCtx).isEmpty = true := by decide
example : (Search.mergeMoves registry criteria.checkerData
    (Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kuDefCtx)).isEmpty = true := by
  decide

/-- The younger logging is then solved by the older one's: it gets no origin of its own. -/
example : Search.kuMergedAway registry criteria.checkerData
    (Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kuDefCtx) hy ⟨1⟩ = true := by
  decide
example : Search.kuMergedAway registry criteria.checkerData kuDefCtx hy ⟨1⟩ = false := by decide

/-- With `#0 ≠ #1` on top, the merge's branch closes: no non-redundant trace logs the one
message at two steps. -/
theorem kuDefCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) :
    ¬ CtxRealized registry dt (Constraint.neIdx ⟨0⟩ ⟨1⟩ :: kuDefCtx) := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  rstep (.kuUnique x ⟨0⟩ ⟨1⟩)

/-- Two steps that conclude `KD(?0)` and `KD(h(?1))`, with `?0 = h(?1)`. -/
private def kdDefCtx : Ctx S :=
  [Constraint.eqTerm x hy, kdAt x ⟨0⟩, kdAt hy ⟨1⟩]

/-- **They are one step**… -/
example : checkReductionR registry criteria.checkerData kdDefCtx (.kdUnique x ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: kdDefCtx] := by decide

/-- …which the search merges, and without the equation they are two. -/
example : (match Search.mergeMoves registry criteria.checkerData kdDefCtx with
    | [.kdUnique t i j] => t == x && i == ⟨0⟩ && j == ⟨1⟩
    | _ => false) = true := by
  decide
example : checkReductionR registry criteria.checkerData kdDefCtx.tail (.kdUnique x ⟨0⟩ ⟨1⟩) =
    none := by
  decide
example : (Search.mergeMoves registry criteria.checkerData kdDefCtx.tail).isEmpty = true := by
  decide

/-! ## Tamarin's N5↑, read as a lemma -/

/-- **A `KU` is logged once, over non-redundant traces**: Tamarin's reading of the lemma, where the
attacker derives each `KU` fact once.  `certify` merges the two loggings, and the equality of
their slots contradicts the negated consequent: a plan of one step. -/
theorem ku_once :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify

/-- The search's plan is the merge, alone. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  refute_enter
  guard_plan_exactly "kuUnique"
  certify_leaf

/-!
Over every trace the lemma is false: the attacker may build a term twice, a public name with two
`pub` steps say.  Stated there, `certify` refuses it: it mentions `KU`, so the bridge does not
take it to non-redundant traces.
-/

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula mentions `KU`.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every
trace with `certify_all_traces`.
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- As `tamarinProperty` states it, against the full attacker, the tactics refuse it before any
-- search (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ModuloTheory.Holds registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify

/-!
`certify_all_traces`, which proves a lemma over every trace, fails on it: with the merge out of
reach, the two `KU` are trivial goals, as in Tamarin, and the search has no move.  Its leaf is
not solved: two time points log one `KU`, which without the merge stay two, and the trace read
off the leaf would derive the message at each (the solved check's condition on merges,
`Tamalean/Engine/Search/SolvedCheck.lean`).  The search is stuck there, and the report says so,
and why.  That tactic builds no trace, and says so: its report points back to `certify`, on the
negated goal or on the lemma stated over non-redundant traces (`ku_once` above, where it holds).
On the negated goal `certify` finds no trace either, since the counterexample is a repeated
derivation, which no non-redundant trace has, and says that this does not settle every trace
(`Tamalean/Test/Search/AttackExtraction.lean`, where `witness` then takes the trace).
-/

/--
error: certify_all_traces: stuck: the leaf is not solved, and the search has no move for the
condition it fails (merges: one message is derived at two slots (KU(?0) logged at #0 and #1: one
step, #0 = #1))
  the criteria do not merge two loggings of one `KU`, and the trace read off the leaf would
derive the message twice, a name of the attacker's own from its one `Fr`
  outside the scope the solved check is designed for: the search runs without redundancy
criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search
over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬
ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
■ #1  KU(?0)
constraints: #0 ≠ #1
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant
traces and enter it with `refute_enter`.)
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- As `tamarinProperty` states it, against the full attacker, the tactics refuse it before any
-- search (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ModuloTheory.Holds registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify_all_traces

/-- The counterexample over every trace: `pub` twice. -/
private def twice : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.pub S, vals [A]), (AttackerRules.pub S, vals [A])]

example : (registry.replay twice).isSome = true := by decide

/-- It derives `KU('A')` twice, which the merges drop to once. -/
example : (registry.traceOf twice).map (·.label) = [{GAction.KU A}, {GAction.KU A}] := by decide
example : (criteria.eliminate (registry.traceOf twice)).length = 1 := by decide

/-! ## Axioms -/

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

run_meta do
  let consts ← proofConstants ``ku_once
  unless consts.contains ``checkLeafPlan_sound || consts.contains ``checkLeafPlan_sound_graph do
    throwError "the proof of ku_once does not mention checkLeafPlan_sound"
  unless consts.contains ``Reduction.kuUnique do
    throwError "the proof of ku_once does not mention Reduction.kuUnique"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_once, ``eliminate_dt, ``dt_valid, ``distinctCtx_not_realized,
      ``kuDefCtx_not_realized, ``Tamalean.Core.Refutation.Checker.logsKUAfter_sound,
      ``Tamalean.Core.Refutation.Checker.logsKUModulo_sound,
      ``Tamalean.Core.Refutation.Checker.sameModulo_sound,
      ``Tamalean.Core.Refutation.Checker.concludesKDAfter_sound,
      ``Tamalean.Core.Refutation.Checker.resolveN_ctxDefs_sound,
      ``Tamalean.Core.mergeEliminate_valid, ``Tamalean.Core.mergeEliminate_traces,
      ``Tamalean.Core.mergeEliminate_mergedBy, ``Tamalean.Core.kuFreeLabels_mergeEliminate,
      ``Tamalean.Core.mergeEliminate_sublist, ``Tamalean.Core.MergedBy.conclusionOnly,
      ``Tamalean.Core.MergedBy.eq_of_derives, ``Tamalean.Core.GStep.derives_of_kuLogged,
      ``Tamalean.Core.GStep.derives_of_kdConcluded, ``Tamalean.Core.kuLogged_unique,
      ``Tamalean.Core.kdConcluded_unique, ``Tamalean.Core.mergedBy_iff_unique,
      ``Tamalean.Core.kuMerged_iff, ``Tamalean.Core.kdMerged_iff,
      ``Tamalean.Core.GStep.derives_of_concluded, ``Tamalean.Core.Builtin.kuUnique,
      ``Tamalean.Core.Builtin.kdUnique, ``Tamalean.Core.Builtin.nonRedundant_iff,
      ``Tamalean.Core.Builtin.nonRedundant_sublist,
      ``Tamalean.Core.Refutation.Checker.Constraint.eqIdx_holds,
      ``Tamalean.Core.Refutation.Checker.checkKuUniqueReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkKdUniqueReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_step] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_once
#print axioms Tamalean.Core.mergeEliminate_valid
#print axioms Tamalean.Core.mergeEliminate_mergedBy
#print axioms Tamalean.Core.kuLogged_unique
#print axioms Tamalean.Core.kdConcluded_unique
#print axioms Tamalean.Core.Refutation.Checker.checkKuUniqueReduction_sound
#print axioms Tamalean.Core.Refutation.Checker.checkKdUniqueReduction_sound

end Tamalean.Test.Redundancy.Merges
