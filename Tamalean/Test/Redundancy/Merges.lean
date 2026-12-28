module

public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Test.Redundancy.Pairing
meta import Tamalean.Test.Frontend.GroundEquations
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
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Redundancy.Pairing
import all Tamalean.Test.Reuse.Lemmas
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
import all Tamalean.Metatheory.Theories.Multiset
import all Tamalean.Metatheory.Theories.Multiset.Attacker
import all Tamalean.Metatheory.Theories.Multiset.Exposure
import all Tamalean.Metatheory.Theories.Multiset.LeafAttr
import all Tamalean.Metatheory.Theories.Multiset.Leaves
import all Tamalean.Metatheory.Theories.Multiset.NormalForm
import all Tamalean.Metatheory.Theories.Multiset.Theory
import all Tamalean.Metatheory.Theories.Xor
import all Tamalean.Metatheory.Theories.Xor.Atoms
import all Tamalean.Metatheory.Theories.Xor.Bag
import all Tamalean.Metatheory.Theories.Xor.Composable
import all Tamalean.Metatheory.Theories.Xor.Deduction
import all Tamalean.Metatheory.Theories.Xor.DeductionClosure
import all Tamalean.Metatheory.Theories.Xor.DeductionPatterns
import all Tamalean.Metatheory.Theories.Xor.Exposure
import all Tamalean.Metatheory.Theories.Xor.FreshSubterm
import all Tamalean.Metatheory.Theories.Xor.LeafAttr
import all Tamalean.Metatheory.Theories.Xor.Leaves
import all Tamalean.Metatheory.Theories.Xor.NormalDeduction
import all Tamalean.Engine.Theory.XorNormalize
import all Tamalean.Metatheory.Theories.Xor.NormalizeSpec
import all Tamalean.Metatheory.Theories.Xor.Theory

/-!
# The merges end to end

Every generated model declares, after pairing, the merges among its built-in redundancy criteria
(`Builtin.criteria`): Tamarin's normal-form conditions N5↑ and N5↓, no step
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

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.Merges

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Reuse.Lemmas

abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The traces they keep (`Builtin.nonRedundant_iff_empty`): no coerced pair,
no step deriving a `KU` or a `KD` fact an earlier step concluded, deconstruction before
construction (`DeconstructionFirst`), and no step concluding `KD` of a term without a fresh name
(`FreshNames`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔ pairingCriterion registry [registryPairingHead] dt ∧
      MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl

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
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) =
      [(Tamalean.Test.Frontend.GroundEquations.GrDH.Fun.pair, 2)] := by decide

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
  [(TextbookAttacker.fr S, vals [psk]),
   (registerPsk, vals [psk, A, B]),
   (TextbookAttacker.fr S, vals [sid]),
   (initA, vals [sid, A, B, psk]),
   (TextbookAttacker.fr S, vals [n]),
   (i1Send, vals [A, sid, B, psk, n]),
   (revealPsk, vals [A, B, psk]),
   (AttackerRules.irecv S, vals [psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.irecv S, vals [sencT (pairT one n) psk]),
   (AttackerRules.kdApply S ⟨sdecAxiom, rfl⟩, vals [pairT one n, psk]),
   (AttackerRules.kdApply S ⟨sdecAxiom, rfl⟩, vals [pairT one n, psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.isend S, vals [psk])]

def dt : GDetailedTrace S := registry.traceOf repeated

/-- The run is a run of MinimalPSK… -/
example : (registry.replay repeated).isSome = true := by decide

/-- …that derives `KU(~psk)` twice and `KD(<'1', ~n>)` twice, so it meets neither merge. -/
example : ¬ MergedBy GFact.isKU dt := by decide
example : ¬ MergedBy GFact.isKD dt := by decide

/-- **The elimination drops the second coercion and the second decryption**, and keeps every other
step, receiving the message before it coerces the key… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "irecv",
      "coerce", "kd_sdec", "isend"] := by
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
  rstep_raw (.kuUnique x ⟨0⟩ ⟨1⟩)

/-- Over every trace no plan of this shape checks. -/
example : checkPlan registry distinctCtx (.reduce (.kuUnique x ⟨0⟩ ⟨1⟩) []) = false := by
  decide

/-! ## One message under two patterns

The checker keeps the equations of a context, so a context can log `KU(?0)` at one slot and
`KU(h(?1))` at another with `?0 = h(?1)` among its equations: one message, under two patterns.
The merges compare the terms after the context's definitions, as Tamarin's simplifier compares
them after the substitution it has solved. -/

private def hy : S.GTermPattern := .func Fun.h [.metaVar ⟨1⟩]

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
    (Constraint.observed (.KU (.func Fun.h [.metaVar ⟨2⟩])) ⟨2⟩ :: kuDefCtx)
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
  rstep_raw (.kuUnique x ⟨0⟩ ⟨1⟩)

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

/--
trace: [tamalean.step] refute_enter: KU(?0) logged at #0 and #1: one step, #0 = #1 — closes this case
-/
#guard_msgs in
set_option trace.tamalean.step true in
/-- The search's plan is the merge, alone, which `refute_enter` takes as the search's first
simplification. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  refute_enter

/-!
Over every trace the lemma is false: the attacker may build a term twice, a public name with two
`pub` steps say.  Stated there, `certify` refuses it: it mentions `KU`, so the bridge does not
take it to non-redundant traces.
-/

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula mentions `KU`.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- Stated against the textbook attacker, the tactics refuse it
-- before any search (`Tamalean/Test/Textbook/Tactics.lean`).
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
the search stopped here, at the first leaf with no move left: no plan closes the goal then, and
the search does not explore the cases after this leaf
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search
over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬
ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
■ #1  KU(?0)
constraints: #0 ≠ #1
(to continue by hand over every trace, enter the lemma with `refute_enter all_traces`, then
`steps?`, `chase`, `certify_leaf` or `refute`.)
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- Stated against the textbook attacker, the tactics refuse it
-- before any search (`Tamalean/Test/Textbook/Tactics.lean`).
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

open Lean in
/-- A soundness theorem of the plan checker, with its forms for a plan checked in pieces with a
frame (`tamalean.settle "slice"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

run_meta do
  let consts ← proofConstants ``ku_once
  unless (withFramed ``checkLeafPlan_sound ++ withFramed ``checkLeafPlan_sound_graph).any
      consts.contains do
    throwError "the proof of ku_once does not mention checkLeafPlan_sound"
  unless consts.contains ``Reduction.kuUnique do
    throwError "the proof of ku_once does not mention Reduction.kuUnique"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_once, ``eliminate_dt, ``dt_valid, ``distinctCtx_not_realized,
      ``kuDefCtx_not_realized, ``Tamalean.Metatheory.Refutation.Checker.logsKUAfter_sound,
      ``Tamalean.Metatheory.Refutation.Checker.concludesKDAfter_sound,
      ``Tamalean.Metatheory.Refutation.Checker.resolveN_ctxDefs_sound,
      ``Tamalean.Metatheory.mergeEliminate_valid, ``Tamalean.Metatheory.mergeEliminate_traces,
      ``Tamalean.Metatheory.mergeEliminate_mergedBy, ``Tamalean.Metatheory.kuFreeLabels_mergeEliminate,
      ``Tamalean.Metatheory.mergeEliminate_sublist, ``Tamalean.Metatheory.MergedBy.conclusionOnly,
      ``Tamalean.Metatheory.MergedBy.eq_of_derives, ``Tamalean.Metatheory.GStep.derives_of_kuLogged,
      ``Tamalean.Metatheory.GStep.derives_of_kdConcluded, ``Tamalean.Metatheory.kuLogged_unique,
      ``Tamalean.Metatheory.kdConcluded_unique, ``Tamalean.Metatheory.mergedBy_iff_unique,
      ``Tamalean.Metatheory.kuMerged_iff, ``Tamalean.Metatheory.kdMerged_iff,
      ``Tamalean.Metatheory.GStep.derives_of_concluded,
      ``Tamalean.Metatheory.Builtin.evidence_sound,
      ``Tamalean.Metatheory.Builtin.nonRedundant_iff_empty,
      ``Tamalean.Engine.Refutation.Checker.Constraint.eqIdx_holds,
      ``Tamalean.Metatheory.Refutation.Checker.checkKuUniqueReduction_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkKdUniqueReduction_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkReductionR_step] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_once
#print axioms Tamalean.Metatheory.mergeEliminate_valid
#print axioms Tamalean.Metatheory.mergeEliminate_mergedBy
#print axioms Tamalean.Metatheory.kuLogged_unique
#print axioms Tamalean.Metatheory.kdConcluded_unique
#print axioms Tamalean.Metatheory.Refutation.Checker.checkKuUniqueReduction_sound
#print axioms Tamalean.Metatheory.Refutation.Checker.checkKdUniqueReduction_sound

end Tamalean.Test.Redundancy.Merges
