module

public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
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
# The pairing criterion end to end

Every generated model declares the built-in redundancy criteria
(`Builtin.criteria`): pairing,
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

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.Pairing

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Reuse.Lemmas

abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The checker's evidence for them, which the model registers: eager splitting of `pair`, with
its arity… -/
example : ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] := by decide

/-- …and the forbidden patterns: those of normal construction and normal deduction, which a model
without theory symbols never meets, `illegalCoerce`, fresh names' `kdFresh` (`FreshNames`), and
the impossible-chain closer, whose table the frontend gives the model (`ImpossibleChain`). -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh", "impossibleChain"] := rfl

/-- The traces they keep (`Builtin.nonRedundant_iff_empty`): without a coerced
pair, with the merges (`Merges`), with deconstruction before construction
(`DeconstructionFirst`), and without a deconstructed message without a fresh name. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      StepLocal (NoTransparentCoerce registry [registryPairingHead]) dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl

/-! ## Which models split eagerly -/

/-- A multiset model has pairing, and eager splitting: its normalizer keeps the head of every
constructor (AC union keeps `+` at the root), so it brings no pair to the root of another
construction… -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbMset.registry)) =
      [(Tamalean.Test.Frontend.Builtins.FbMset.Fun.pair, 2)] := by decide

/-- …whose theory passes the decidable side condition: every constructor is argument-wise or
keeps its head (`RTheory.rootsKeptB`)… -/
example : Tamalean.Test.Frontend.Builtins.FbMset.rtheory.rootsKeptB = true := by decide +kernel

/-- …and a model with a ground equation, `verify(sign(m, k), pk(k)) = true`, whose ground head
`verify` normalizes to itself or to the constant `true` (`RTheory.withDestructors_keepsArgwiseRoots`). -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)) =
      [(Tamalean.Test.Frontend.GroundEquations.GrPair.Fun.pair, 2)] := by decide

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
      [(Tamalean.Test.Frontend.Builtins.FbDHG.Fun.pair, 2)] := by
  decide

example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbXor.registry)) =
      [(Tamalean.Test.Frontend.Builtins.FbXor.Fun.pair, 2)] := by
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

private def pairPat : S.GTermPattern := .func Fun.pair [one.toPattern, .metaVar ⟨0⟩]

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
    "kdFresh", "impossibleChain"] := rfl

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

example : (criteria.patterns.filter fun p => p.check (.of coercePairCtx) coercePairCtx).map (·.name) =
    ["illegalCoerce"] := by
  decide

/-- With `?1 = h(?0)` it coerces no pair, and stays open. -/
example : checkPlanR registry criteria.checkerData
    (Constraint.eqTerm v (.func Fun.h [.metaVar ⟨0⟩]) :: coerceVarCtx) (.close .contra) =
      false := by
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
  -- `certify_all_traces` searches: against the textbook attacker the tactic would refuse it
  -- unsearched.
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
allow_unused_tactic Tamalean.Test.Redundancy.Pairing.guardPlanExactly

/--
trace: [tamalean.step] refute_enter: split KU(pair($1, ?0)) at #0 into its components' KU, earlier — closes this case
-/
#guard_msgs in
set_option trace.tamalean.step true in
/-- The search's plan is the split, alone: the component's `KU` contradicts the negated
consequent, so its one branch closes at once.  `refute_enter` takes it, as the search's first
simplification. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  refute_enter

/-- **The same lemma with the pair behind a variable**, `KU(p) & p = <'1', x> ⇒ KU(x)`: the search
substitutes the pair for `p` and splits `KU(p)` as the pair; its own settling leaves the split
alone, the plan. -/
theorem ku_pair_component_eq :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All p x #i. KU(p) @ #i & p = ⟨"1", x⟩ ==> Ex #j. KU(x) @ #j) := by
  certify

/--
trace: [tamalean.step] refute_enter: substitute pair($1, ?1) for ?0, which the context defines so, then:
    split KU(pair($1, ?1)) at #0 into its components' KU, earlier — closes this case
-/
#guard_msgs in
set_option trace.tamalean.step true in
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All p x #i. KU(p) @ #i & p = ⟨"1", x⟩ ==> Ex #j. KU(x) @ #j) := by
  refute_enter

/- The plan as the search finds it from the seed as entered, unsimplified, which
`tamalean.settle "slice"` (the default) hands to the read trace unsettled: the substitution, then
the split. -/
open Tamalean.Engine.Refutation.Interactive in
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All p x #i. KU(p) @ #i & p = ⟨"1", x⟩ ==> Ex #j. KU(x) @ #j) := by
  run_tac refuteEnterCore none (simplify := false)
  guard_plan_exactly "substitute" "kuImplicit"
  certify_leaf

/- The plan as the search settles it (`tamalean.settle "auto"`): the split alone. -/
set_option tamalean.settle "auto" in
open Tamalean.Engine.Refutation.Interactive in
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All p x #i. KU(p) @ #i & p = ⟨"1", x⟩ ==> Ex #j. KU(x) @ #j) := by
  run_tac refuteEnterCore none (simplify := false)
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
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- Stated against the textbook attacker, the tactics refuse it
-- before any search (`Tamalean/Test/Textbook/Tactics.lean`).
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

open Lean in
/-- A soundness theorem of the plan checker, with its forms for a plan checked in pieces with a
frame (`tamalean.settle "slice"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

run_meta do
  let consts ← proofConstants ``ku_pair_component
  unless (withFramed ``checkLeafPlan_sound ++ withFramed ``checkLeafPlan_sound_graph).any
      consts.contains do
    throwError "the proof of ku_pair_component does not mention checkLeafPlan_sound"
  unless consts.contains ``Reduction.kuImplicit do
    throwError "the proof of ku_pair_component does not mention Reduction.kuImplicit"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_pair_component, ``ku_pair_component_before, ``eliminate_dt, ``dt_valid,
      ``coerceCtx_not_realized, ``mset_ku_pair_component, ``ground_ku_pair_component,
      ``ku_pair_component_eq, ``coercePairCtx_not_realized, ``Tamalean.Metatheory.illegalCoerce,
      ``Tamalean.Metatheory.ForbiddenPattern.ofStepResolved, ``Tamalean.Metatheory.transparentPattern_sound,
      ``Tamalean.Metatheory.resolvesTransparent_sound, ``Tamalean.Metatheory.coerce_mem_premise_iff,
      ``Tamalean.Metatheory.Refutation.Checker.logsKUAfter_slot,
      ``Tamalean.Engine.RTheory.keepsArgwiseRoots, ``Tamalean.Engine.RTheory.withDestructors_keepsArgwiseRoots,
      ``Tamalean.Engine.GTheory.keepsArgwiseRoots_of_constructorStructural,
      ``Tamalean.Metatheory.pairingEliminate_valid, ``Tamalean.Metatheory.pairingEliminate_criterion,
      ``Tamalean.Metatheory.kuFreeLabels_pairingEliminate, ``Tamalean.Metatheory.deriveKU_runs,
      ``Tamalean.Metatheory.transparentSplit,
      ``Tamalean.Metatheory.Builtin.nonRedundant_iff_empty,
      ``Tamalean.Metatheory.Refutation.Checker.checkKuImplicitReduction_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_pair_component
#print axioms Tamalean.Metatheory.pairingEliminate_valid
#print axioms Tamalean.Metatheory.transparentSplit
#print axioms Tamalean.Engine.RTheory.keepsArgwiseRoots
#print axioms Tamalean.Engine.RTheory.withDestructors_keepsArgwiseRoots
#print axioms mset_ku_pair_component

end Tamalean.Test.Redundancy.Pairing
