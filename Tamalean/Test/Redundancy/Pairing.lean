module

public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
public import Tamalean.Core.Proof.Checker.RedundancyBuiltin
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Core.Proof.Checker.RedundancyBuiltin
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
import all Tamalean.Theories.Xor.FreshSubterm
import all Tamalean.Theories.Xor.LeafAttr
import all Tamalean.Theories.Xor.Leaves
import all Tamalean.Theories.Xor.NormalDeduction
import all Tamalean.Theories.Xor.Normalize
import all Tamalean.Theories.Xor.NormalizeSpec
import all Tamalean.Theories.Xor.Swap
import all Tamalean.Theories.Xor.Theory

/-!
# The pairing criterion end to end

Every generated model declares the built-in redundancy criteria (`Builtin.criteria`): pairing,
Tamarin's normal-form condition N2, for implicit pairing's `pair` — no `coerce` step concludes
`KU(<a, b>)`, since the attacker can take the pair apart and rebuild it.  MinimalPSK has no
equational builtin, so its criteria also let the checker split a logged `KU(<a, b>)` into
`KU(a)` and `KU(b)` at earlier slots (`Reduction.kuImplicit`), and the search does so eagerly,
as Tamarin's `insertAction` does.

What is checked here:

* the model's criteria: pairing with the pattern `illegalCoerce` (then fresh names, with
  `kdFresh`: `FreshNames`; the merges, `Merges`; and deconstruction before construction,
  `DeconstructionFirst`), and the checker's evidence the model registers for them, eager
  splitting of `pair`;
* which other models split eagerly: those whose normalizer brings no argument-wise head to the
  root (`GTheory.KeepsArgwiseRoots`), over multiset union or a ground equation; those over
  Diffie-Hellman or xor, where a construction can cancel to a pair, through normal construction
  (`NormalConstruction`); and `KU(<'1', x>) ⇒ KU(x)` over a multiset model's and a
  ground-equation model's non-redundant traces, by `certify`;
* the elimination on a concrete trace, by `decide`: an attacker who decrypts an initiator's first
  message after a reveal and coerces the pair `<'1', ~n>` has the `coerce` replaced by the
  projections, the components' coercions and `ku_pair`; the result replays, has the same labels
  once `KU` actions and silent steps are dropped, and coerces no pair (the model's fresh names
  then construct the component `'1'` instead of projecting and coercing it);
* the branch of eager splitting, by `decide`: the checker over non-redundant traces adds the
  components' `KU` before the pair's, the checker over every trace rejects the reduction, and so
  do criteria without the evidence;
* the forbidden pattern closing a leaf that names a coerced pair;
* a pair behind a variable: with `?1 = <'1', ?0>` among a context's equations, a `coerce` of `?1`
  is closed by the pattern, read off the premise a search records, and a logged `KU(?1)` is split
  by the checker and by the search; without the equation, or with `?1 = h(?0)`, neither;
* `KU(<'1', x>) @ #i ⇒ ∃ #j. KU(x) @ #j`, false over every trace, proved by `certify` as an
  explicit statement over non-redundant traces, in one split; stated over every trace, `certify`
  refuses it and says how to state Tamarin's reading, and `certify_all_traces` fails on it;
* the proofs' axioms.
-/

public section

namespace Tamalean.Test.Redundancy.Pairing

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Reuse.Lemmas

abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The checker's evidence for them, which the model registers: eager splitting of `pair`, with
its arity… -/
example : ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] := by decide

/-- …and the forbidden patterns: those of normal construction and normal deduction, which a model
without theory symbols never meets, `illegalCoerce`, and fresh names' `kdFresh` (`FreshNames`). -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh"] := rfl

/-- The traces they keep: those of the built-in criteria
(`Builtin.nonRedundant_iff_deductionOrderFresh_empty`), without a coerced pair, without a
deconstructed message without a fresh name, with the merges (`Merges`), and with deconstruction
before construction (`DeconstructionFirst`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      ((((True ∧ StepLocal (NoTransparentCoerce registry [registryPairingHead]) dt) ∧
        freshNamesCriterion dt) ∧ MergedBy GFact.isKU dt) ∧ MergedBy GFact.isKD dt) ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt :=
  Builtin.nonRedundant_iff_deductionOrderFresh_empty (fresh := registryFreshNames)
    (order := registryDeconstructionFirst) (fun _ => rfl) rfl

/-! ## Which models split eagerly -/

/-- A multiset model has pairing, and eager splitting: its normalizer keeps the head of every
constructor (AC union keeps `+` at the root), so it brings no pair to the root of another
construction… -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbMset.registry)) =
      [(.pair, 2)] := by decide

/-- …whose theory passes the decidable side condition: every constructor is argument-wise or
keeps its head (`RTheory.rootsKeptB`)… -/
example : Tamalean.Test.Frontend.Builtins.FbMset.rtheory.rootsKeptB = true := by decide +kernel

/-- …and a model with a ground equation, `verify(sign(m, k), pk(k)) = true`, whose ground head
`verify` normalizes to itself or to the constant `true` (`RTheory.withGround_keepsArgwiseRoots`). -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)) =
      [(.pair, 2)] := by decide

/-- A Diffie-Hellman model fails the side condition: under its equations a construction can
cancel to a pair, `(<a, b>^x)^(x⁻¹) = <a, b>`.  The same holds over xor, where
`(<a, b> ⊕ c) ⊕ c = <a, b>`. -/
example : Tamalean.Test.Frontend.Builtins.FbDHG.rtheory.rootsKeptB = false := by decide +kernel

example : Tamalean.Test.Frontend.Builtins.FbXor.rtheory.rootsKeptB = false := by decide +kernel

/-- Such models split eagerly all the same, through normal construction, which comes before
pairing among their criteria and rules out the constructions that cancel to a pair
(`NormalConstruction`). -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)) =
      [(.pair, 2)] := by
  decide

example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbXor.registry)) =
      [(.pair, 2)] := by
  decide

/-! ## The elimination on a concrete trace -/

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sid : Term := .fresh 1
private def n : Term := .fresh 2
private def one : Term := .const "1"

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- An initiator sends `senc(<'1', ~n>, ~psk)`; the key is revealed; the attacker decrypts the
message and coerces the pair it holds by deconstruction to construction knowledge, then sends
it. -/
private def coercedPair : List (GLawfulProtocolRule S × S.TermValuation) :=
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
   (AttackerRules.coerce S, vals [pairT one n]),
   (AttackerRules.isend S, vals [pairT one n])]

def dt : GDetailedTrace S := registry.traceOf coercedPair

/-- The run is a run of MinimalPSK… -/
example : (registry.replay coercedPair).isSome = true := by decide

/-- …with one coerced pair. -/
example : dt.map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "coerce", "isend"] := by decide

/-- **The pairing elimination replaces the coerced pair** by its projections, the components'
coercions and `ku_pair`, and keeps every other step… -/
example : (pairingEliminate registry [registryPairingHead] dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "kd_fst", "coerce", "kd_snd", "coerce", "ku_pair", "isend"] := by
  decide

/-- …and the model's deconstruction before construction with fresh names, which comes last,
constructs the public `'1'` instead of projecting and coercing it, and receives the message before
it coerces the key: -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "irecv",
      "coerce", "kd_sdec", "pub", "kd_snd", "coerce", "ku_pair", "isend"] := by
  decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped (the `K` of the sent
pair among them)… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and coerce no pair, where the input coerces one. -/
example : (dt.filter (transparentCoerce registry [registryPairingHead])).length = 1 := by
  decide

example :
    ((criteria.eliminate dt).filter (transparentCoerce registry [registryPairingHead])).length =
      0 := by
  decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The branch of eager splitting -/

private def pairPat : S.GTermPattern := .func .pair [one.toPattern, .metaVar ⟨0⟩]

/-- A logged `KU(<'1', ?0>)` at `#0`. -/
private def splitCtx : Ctx S := [Constraint.observed (.KU pairPat) ⟨0⟩]

/-- **Over non-redundant traces the pair splits** into its components' `KU`, logged at fresh
slots before it: one branch. -/
example : checkReductionR registry criteria.checkerData splitCtx (.kuImplicit pairPat ⟨0⟩) =
    some [[Constraint.observed (.KU (one.toPattern)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++ splitCtx] :=
  rfl

/-- The checker over every trace rejects the reduction… -/
example : checkReduction registry splitCtx (.kuImplicit pairPat ⟨0⟩) = none := rfl

/-- …and so does the checker over the traces of criteria without the evidence. -/
example : checkReductionR registry (RedundancyCriteria.none (registry := registry)).checkerData
    splitCtx (.kuImplicit pairPat ⟨0⟩) = none := rfl

/-- A `KU` that is not logged in the context does not split. -/
example : checkReductionR registry criteria.checkerData [] (.kuImplicit pairPat ⟨0⟩) = none :=
  rfl

/-- The reduction is one that needs non-redundant traces. -/
example : (.kuImplicit pairPat ⟨0⟩ : Reduction S).needsNonRedundant = true := rfl

/-! ## The forbidden pattern -/

/-- A leaf with a `coerce` step of `<'1', ?0>`. -/
def coerceCtx : Ctx S := [.node ⟨0⟩ ⟨AttackerRules.coerce S, [pairPat]⟩]

/-- The search over every trace cannot close it… -/
example : checkPlan registry coerceCtx (.close .contra) = false := by decide

/-- …the search over non-redundant traces can, by `illegalCoerce`. -/
example : checkPlanR registry criteria.checkerData coerceCtx (.close .contra) = true := by
  decide

/-- The plan checker closes it by that pattern, the sixth of the criteria. -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh"] := rfl

theorem coerceCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coerceCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 5) [0])) coerceCtx [] (by decide) (by simp)

/-! ## A pair behind a variable

The checker keeps the equations of a context and does not substitute them, so a `coerce` of
`?1`, or a logged `KU(?1)`, is of a pair once the context has `?1 = <'1', ?0>`.  The pattern and
the split read the term after the context's definitions, as Tamarin reads it after its
substitution. -/

private def v : S.GTermPattern := .metaVar ⟨1⟩

/-- A `coerce` of `?1` at `#0`, as the search records the step a logged `KU(?1)` came from: its
node, with its action next to it. -/
private def coerceVarCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [v]⟩, Constraint.observed (.KU v) ⟨0⟩]

/-- Nothing closes it: `?1` may be any message… -/
example : checkPlanR registry criteria.checkerData coerceVarCtx (.close .contra) = false := by
  decide

/-- …and with `?1 = <'1', ?0>` the step coerces a pair, which `illegalCoerce` closes. -/
def coercePairCtx : Ctx S := Constraint.eqTerm v pairPat :: coerceVarCtx

example : checkPlanR registry criteria.checkerData coercePairCtx (.close .contra) = true := by
  decide

example : (criteria.patterns.filter fun p => p.check coercePairCtx).map (·.name) =
    ["illegalCoerce"] := by
  decide

/-- With `?1 = h(?0)` it coerces no pair, and stays open. -/
example : checkPlanR registry criteria.checkerData
    (Constraint.eqTerm v (.func .h [.metaVar ⟨0⟩]) :: coerceVarCtx) (.close .contra) = false := by
  decide

/-- The node of a `coerce` of `?1` alone, without its logged `KU(?1)`, is read after the
definitions too: its premise `KD(?1)` and its conclusion `KU(?1)`, read off the node. -/
example : checkPlanR registry criteria.checkerData
    [Constraint.eqTerm v pairPat, .node ⟨0⟩ ⟨AttackerRules.coerce S, [v]⟩] (.close .contra) =
      true := by
  decide

theorem coercePairCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coercePairCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 5) [0, 1])) coercePairCtx [] (by decide) (by simp)

/-- A logged `KU(?1)` at `#0`, with `?1 = <'1', ?0>`. -/
private def splitVarCtx : Ctx S := [Constraint.eqTerm v pairPat, Constraint.observed (.KU v) ⟨0⟩]

/-- **It splits as the pair it is**: one branch, with the components' `KU` before it. -/
example : checkReductionR registry criteria.checkerData splitVarCtx (.kuImplicit pairPat ⟨0⟩) =
    some [[Constraint.observed (.KU (one.toPattern)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++ splitVarCtx] := by
  decide

/-- Without the equation `KU(?1)` is no pair's, and the reduction is rejected; a variable is
never split as it stands. -/
example : checkReductionR registry criteria.checkerData splitVarCtx.tail
    (.kuImplicit pairPat ⟨0⟩) = none := by
  decide
example : checkReductionR registry criteria.checkerData splitVarCtx (.kuImplicit v ⟨0⟩) =
    none := by
  decide

/-- **The search's split**: of `KU(?1)`, under the pair it resolves to… -/
example : Search.splitsKU registry criteria.checkerData splitVarCtx v = true := by decide

example : (match Search.eagerSplitMoves registry criteria.checkerData splitVarCtx with
    | [.kuImplicit t j] => t == pairPat && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- …and none without the equation, or once the components are logged before it. -/
example : Search.splitsKU registry criteria.checkerData splitVarCtx.tail v = false := by decide

example : (Search.eagerSplitMoves registry criteria.checkerData splitVarCtx.tail).isEmpty =
    true := by
  decide

example : (Search.eagerSplitMoves registry criteria.checkerData
    ([Constraint.observed (.KU (one.toPattern)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++
        splitVarCtx)).isEmpty = true := by
  decide

/-- A `KU(?1)` premise of a node, not logged, is not split: the search splits a logged `KU`, and
a node's `KU` premise is logged when the node is added (`withExploit`). -/
example : (Search.eagerSplitMoves registry criteria.checkerData
      [Constraint.eqTerm v pairPat, .node ⟨0⟩ ⟨AttackerRules.isend S, [v]⟩]).isEmpty = true := by
  decide

/-! ## A lemma on `KU`, in Tamarin's reading -/

/-- **`KU(<'1', x>) ⇒ KU(x)` over non-redundant traces**: Tamarin's reading of the lemma, where no
pair is coerced.  `certify` splits the logged pair into its components' `KU`, and the component's
`KU(x)` contradicts the negated consequent: a plan of one step.  Over every trace the same
lemma is false (the `example` below). -/
theorem ku_pair_component :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

/-- **Where Tamalean's semantics differ from Tamarin's.**  In Tamarin, the attacker knowing
`<'1', x>` means he knows `x`: a pair is never coerced from deconstruction knowledge (normal-form
condition N2), so the action `KU(<'1', x>)` is always preceded by `KU(x)`.  Tamalean's traces
are not restricted to normal form, and the property is false in them: after a reveal of the
key, the attacker decrypts an initiator's first message into `KD(<'1', ~n>)` and coerces that
to `KU(<'1', ~n>)` without ever logging `KU(~n)`.  So `certify_all_traces`, which proves a
lemma over every trace, must fail on it. -/
example : True := by
  -- A lemma on `KU`, stated explicitly against the registry's attacker, over whose every trace
  -- `certify_all_traces` searches: against the full attacker the tactic would refuse it unsearched.
  fail_if_success
    have : ModuloTheory.Holds registry (tamarinFormula
        All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
      certify_all_traces
  trivial

open Lean Elab Tactic in
/-- `guard_plan_exactly "t₁" … "tₙ"` fails unless the plan the search synthesizes at the current
refutation leaf has exactly the steps tagged `t₁`, …, `tₙ`, in pre-order. -/
elab (name := guardPlanExactly) "guard_plan_exactly " tags:str* : tactic => do
  let found ← leafPlanTags "guard_plan_exactly"
  unless found == tags.toList.map (·.getString) do
    throwError "guard_plan_exactly: the synthesized plan has the steps {found}"

-- A check by design, which leaves the goal as it is.
#allow_unused_tactic! Tamalean.Test.Redundancy.Pairing.guardPlanExactly

/-- The search's plan is the split, alone: the component's `KU` contradicts the negated
consequent, so its one branch closes at once. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  refute_enter
  guard_plan_exactly "kuImplicit"
  certify_leaf

/-- **The same lemma with the pair behind a variable**, `KU(p) & p = <'1', x> ⇒ KU(x)`: the search
splits `KU(p)` as the pair the equation makes it, and that is its whole plan. -/
theorem ku_pair_component_eq :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All p x #i. KU(p) @ #i & p = ⟨"1", x⟩ ==> Ex #j. KU(x) @ #j) := by
  certify

example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All p x #i. KU(p) @ #i & p = ⟨"1", x⟩ ==> Ex #j. KU(x) @ #j) := by
  refute_enter
  guard_plan_exactly "kuImplicit"
  certify_leaf

/-- The same lemma with the order: the component is known strictly before the pair. -/
theorem ku_pair_component_before :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j & #j < #i) := by
  certify

/-- The same lemma over a multiset model's non-redundant traces, by the same one split. -/
theorem mset_ku_pair_component :
    ModuloTheory.HoldsNonRedundant Tamalean.Test.Frontend.Builtins.FbMset.registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

/-- …and over a ground-equation model's. -/
theorem ground_ku_pair_component :
    ModuloTheory.HoldsNonRedundant Tamalean.Test.Frontend.GroundEquations.GrPair.registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

/-!
Stated over every trace, the lemma is refused by `certify`: it mentions `KU`, so the bridge does
not take it to non-redundant traces, and the rejection says how to state Tamarin's reading.
(`DeadEnds` pins the report of `certify_all_traces` on it.)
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
    (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

/-! ## Which proofs go through non-redundant traces -/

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
  let consts ← proofConstants ``ku_pair_component
  unless consts.contains ``checkLeafPlan_sound || consts.contains ``checkLeafPlan_sound_graph do
    throwError "the proof of ku_pair_component does not mention checkLeafPlan_sound"
  unless consts.contains ``Reduction.kuImplicit do
    throwError "the proof of ku_pair_component does not mention Reduction.kuImplicit"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_pair_component, ``ku_pair_component_before, ``eliminate_dt, ``dt_valid,
      ``coerceCtx_not_realized, ``mset_ku_pair_component, ``ground_ku_pair_component,
      ``ku_pair_component_eq, ``coercePairCtx_not_realized, ``Tamalean.Core.illegalCoerce,
      ``Tamalean.Core.ForbiddenPattern.ofStepResolved, ``Tamalean.Core.transparentPattern_sound,
      ``Tamalean.Core.resolvesTransparent_sound, ``Tamalean.Core.coerce_mem_premise_iff,
      ``Tamalean.Core.Refutation.Checker.logsKUAfter_slot,
      ``Tamalean.Core.RTheory.keepsArgwiseRoots, ``Tamalean.Core.RTheory.withGround_keepsArgwiseRoots,
      ``Tamalean.Core.GTheory.keepsArgwiseRoots_of_constructorStructural,
      ``Tamalean.Core.pairingEliminate_valid, ``Tamalean.Core.pairingEliminate_criterion,
      ``Tamalean.Core.kuFreeLabels_pairingEliminate, ``Tamalean.Core.deriveKU_runs,
      ``Tamalean.Core.transparentSplit, ``Tamalean.Core.Builtin.nonRedundant_iff,
      ``Tamalean.Core.Refutation.Checker.checkKuImplicitReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkLeafPlan_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_pair_component
#print axioms Tamalean.Core.pairingEliminate_valid
#print axioms Tamalean.Core.transparentSplit
#print axioms Tamalean.Core.RTheory.keepsArgwiseRoots
#print axioms Tamalean.Core.RTheory.withGround_keepsArgwiseRoots
#print axioms mset_ku_pair_component

end Tamalean.Test.Redundancy.Pairing
