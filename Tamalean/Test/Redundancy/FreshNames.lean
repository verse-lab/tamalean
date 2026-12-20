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
import all Tamalean.Metatheory.Theories.Xor.Swap
import all Tamalean.Metatheory.Theories.Xor.Theory

/-!
# The fresh-names criterion end to end

Tamarin rejects every node that concludes `KD(t)` for a message `t` without a fresh name
(`hasForbiddenKD`, `Theory/Constraint/Solver/Contradictions.hs`): the attacker can build such a
message from public names.  Every generated model that passes the requirements of the built-in
criteria declares it among them (`Builtin.criteria`, with deconstruction before
construction): no step concludes `KD` of a term without a fresh name.

What is checked here, in a model whose one rule sends `h('c')`:

* the model's criteria: pairing, fresh names, the merges and deconstruction before construction,
  with the patterns `illegalCoerce` and `kdFresh`, and MinimalPSK's and those of a model with a
  ground equation; a Diffie-Hellman model fails the requirements (models with ground equations:
  `GroundCriteria`);
* the elimination on a concrete trace, by `decide`: an attacker who receives `h('c')` and
  coerces it has the reception removed and the `coerce` replaced by `pub 'c'` and `ku_h`; the
  result replays, has the same labels once `KU` actions and silent steps are dropped, and
  concludes no `KD` without a fresh name, where the input concludes one;
* the branches of solving `KU(h('c'))`, by `rfl`: the `coerce` branch places `KD(h('c'))` in a
  state, which `kdFresh` closes over non-redundant traces and nothing closes over every trace;
* terms that are not ground: `kdFresh` closes `KD(h(?0))` in a state when `?0` is public-sorted,
  or when the context's equations give it a value without a fresh name, and not when `?0` is
  unsorted or fresh-sorted;
* `KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i`, which Tamarin 1.10.0 verifies (solving the
  `KU` goal by `c_h` alone), proved by `certify` as an explicit statement over non-redundant
  traces; over every trace it is false, with the concrete trace as the counterexample;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive Tamalean.Examples.Minimal
open Tamalean.Spec

namespace Tamalean.Test.Redundancy.FreshNames

-- A model with `h`, whose one rule sends `h('c')`.
tamarin_theory FreshNamesModel
builtins: hashing
rule Publish: [ ] --> [ Out(h('c')) ]
end

open FreshNamesModel

abbrev S := protocolSig

/-! ## The model's criteria -/

abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model passes the requirements of fresh names (the frontend decided them: variable
origination through the premise positions its carrier keeps, `pub` and every construction rule,
and the closure of its rules, with the construction laws of its structural carrier)… -/
example : FreshNames.okB registry = true := registryFreshNames.ok

/-- …so its criteria are the built-in ones: normal construction and normal deduction, which a model
without theory symbols never meets, pairing, the merges, and deconstruction before construction
with fresh names, with their forbidden patterns. -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh", "impossibleChain"] := rfl

/-- The traces they keep (`Builtin.nonRedundant_iff_empty`): without a coerced
pair, with the merges, with deconstruction before construction, and without a step that
concludes `KD` of a term without a fresh name. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl

/-- MinimalPSK passes them too. -/
example : (HasRedundancyCriteria.criteria (registry := MinimalPSK.registry)).patterns.map
    (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh", "impossibleChain"] := rfl

/-- A Diffie-Hellman model does not: its theory-deconstruction rules (`d_exp`) conclude no
subterm of their `KD` premise.  It has fresh names in deconstruction before construction instead
(`Tamalean/Test/Redundancy/DeductionFresh.lean`), which needs the check of the rules without the
part on the rules that read `KD` (`FreshNames.constructOkB`).  Its forbidden patterns are normal
construction's, normal deduction's four (its rules pass the multiplication restriction: a product
of theirs sits under an exponent), pairing's, that of the rule at the second argument of `mult`,
and `kdFresh`. -/
example : FreshNames.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry = false := by decide +kernel

example : FreshNames.constructOkB Tamalean.Test.Frontend.Builtins.FbDHG.registry = true := by
  decide +kernel

example : (HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)).patterns.map
    (·.name) = ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain",
      "forbiddenExp"] := rfl

/-- A model with a ground equation (`verify(sign(m, k), pk(k)) = true`) passes them too: its
normalizer is not structural, but the layer of its destructor and ground equations has the construction
laws (`RTheory.withDestructors_constructionLaws`). -/
example : FreshNames.okB Tamalean.Test.Frontend.GroundEquations.GrPair.registry = true := by decide +kernel

example : (HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)).patterns.map (·.name) =
      ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
        "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] :=
  rfl

/-! ## The elimination on a concrete trace -/

def c : S.GTerm := .const "c"
def hc : S.GTerm := .func .h [c]

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The protocol sends `h('c')`; the attacker receives it and coerces it, so it logs `KU(h('c'))`
with no `KU('c')` before. -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(Publish, vals []),
   (AttackerRules.irecv S, vals [hc]),
   (AttackerRules.coerce S, vals [hc])]

def dt : GDetailedTrace S := registry.traceOf received

/-- The run is a run of the model. -/
example : (registry.replay received).isSome = true := by decide

/-- **The elimination removes the reception and constructs the coerced `h('c')`** from the public
name `'c'`… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) = ["Publish", "pub", "ku_h"] := by
  decide

/-- …which still replays… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and the same `KU(h('c'))`, now after a `KU('c')`. -/
example : (criteria.eliminate dt).map (·.label) =
    [0, ((([.KU c] : List (GAction S.toGActionSignature))) : ActionLabel S),
      ((([.KU hc] : List (GAction S.toGActionSignature))) : ActionLabel S)] := by
  decide

/-- The input concludes `KD(h('c'))`, without a fresh name… -/
example : (dt.filter fun st => touchesFreshFreeKD st).map (·.lawfulRule.rule.name) =
    ["irecv", "coerce"] := by
  decide

/-- …the result neither reads nor concludes such a `KD`. -/
example : ((criteria.eliminate dt).filter fun st => touchesFreshFreeKD st) = [] := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The branches of solving `KU(h('c'))` -/

def hcPat : S.GTermPattern := .func .h [c.toPattern]

/-- A logged `KU(h('c'))` at `#0`. -/
def goalCtx : Ctx S := [Constraint.observed (.KU hcPat) ⟨0⟩]

/-- The case of `pub`: its parameter has a sort and faces an application, so the unification
does not bind it (`unifyTerm`).  The node is of a public name `?0`, with the equation
`?0 = h('c')`. -/
private def pubCase : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.pub S) fun _ => .metaVar ⟨0⟩),
    .termCondition (.isConst (.metaVar ⟨0⟩)), .observed (.KU (.metaVar ⟨0⟩)) ⟨0⟩,
    Constraint.eqTerm (.metaVar ⟨0⟩) hcPat] ++ goalCtx

/-- **Where `KU(h('c'))` came from**: the rules that log a `KU`, each a node at `#0`, with its
side conditions, its action and its premises exploited: a `coerce` of `KD(h('c'))`, `pub` (of a
name that is `h('c')`, which is no constant), or `ku_h` from `KU('c')`, logged before it.
`gen_fresh` is no case: the `fr` node of its premise `Fr(h('c'))` sorts `h('c')` fresh, and the
pruning closes it. -/
example : checkReductionPruned registry goalCtx (.solveAction ⟨0⟩ (.KU hcPat)) =
    some [
      [.node ⟨0⟩ (Node.ofSubst (AttackerRules.coerce S) fun _ => hcPat),
        .observed (.KU hcPat) ⟨0⟩] ++ goalCtx,
      pubCase,
      [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kuApply S .h (by decide)) fun _ => c.toPattern),
        .observed (.KU hcPat) ⟨0⟩, .observed (.KU (c.toPattern)) ⟨1⟩, .ltIdx ⟨1⟩ ⟨0⟩] ++
        goalCtx] :=
  rfl

/-- The case of `pub` is not pruned, and the closer of sorts closes it: it reads the public name
and its equation with a hash. -/
example : sortedClash registry pubCase.expand = true ∧
    checkPlan registry pubCase (.close .contra) = true := by decide

/-- The `coerce` branch, `KD(h('c'))` in the state before it. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [hcPat]⟩, .observed (.KU hcPat) ⟨0⟩] ++ goalCtx

/-- Over every trace no closer of the search closes it… -/
example : checkPlan registry coerceCtx (.close .contra) = false := by decide

/-- …over non-redundant traces `kdFresh` does. -/
example : checkPlanR registry criteria.checkerData coerceCtx (.close .contra) = true := by
  decide

example : (criteria.patterns.filter fun p => p.check (.of coerceCtx) coerceCtx).map (·.name) = ["kdFresh"] := by
  decide

/-- The plan checker closes it by `kdFresh`, the last pattern of the criteria. -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh", "impossibleChain"] := rfl

theorem coerceCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coerceCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 7) [0])) coerceCtx [] (by decide) (by simp)

/-! ## Terms that are not ground

Tamarin's test is on open terms, after its substitution: `KD(t)` is forbidden when no instance of
`t` has a fresh name, that is, when `t` has no fresh name and no variable of sort fresh or
message (`neverContainsFreshPriv`).  A public-sorted variable stands for a public constant.  The
pattern reads `t` after the context's definitions, with the context's public-sorted
metavariables. -/

def hx : S.GTermPattern := .func .h [.metaVar ⟨0⟩]

/-- `KD(h(?0))` in a state, the premise of a `coerce`: `?0` may stand for a fresh name, so nothing
closes it… -/
def kdOpenCtx : Ctx S := [.node ⟨0⟩ ⟨AttackerRules.coerce S, [hx]⟩]

example : checkPlanR registry criteria.checkerData kdOpenCtx (.close .contra) = false := by
  decide

/-- …nor when `?0` is fresh-sorted: then every instance has a fresh name… -/
example : checkPlanR registry criteria.checkerData
    (.termCondition (.isFresh (.metaVar ⟨0⟩)) :: kdOpenCtx) (.close .contra) = false := by
  decide

/-- …and `kdFresh` closes it when `?0` is public-sorted: `KD(h($A))`. -/
def kdPublicCtx : Ctx S := .termCondition (.isConst (.metaVar ⟨0⟩)) :: kdOpenCtx

example : checkPlanR registry criteria.checkerData kdPublicCtx (.close .contra) = true := by
  decide

example : (criteria.patterns.filter fun p => p.check (.of kdPublicCtx) kdPublicCtx).map (·.name) = ["kdFresh"] := by
  decide

/-- So it does when the context's equations give `?0` a value without a fresh name, `'c'`, or
rename it to a public-sorted variable, `?1`… -/
def kdDefCtx : Ctx S := Constraint.eqTerm (.metaVar ⟨0⟩) (c.toPattern) :: kdOpenCtx

example : checkPlanR registry criteria.checkerData kdDefCtx (.close .contra) = true := by
  decide

example : checkPlanR registry criteria.checkerData
    ([Constraint.eqTerm (.metaVar ⟨0⟩) (.metaVar ⟨1⟩), .termCondition (.isConst (.metaVar ⟨1⟩))]
      ++ kdOpenCtx) (.close .contra) = true := by
  decide

/-- …and not when they give it one with an unsorted variable, `h(?1)`, or with a fresh name. -/
example : checkPlanR registry criteria.checkerData
    (Constraint.eqTerm (.metaVar ⟨0⟩) (.func .h [.metaVar ⟨1⟩]) :: kdOpenCtx)
    (.close .contra) = false := by
  decide

example : checkPlanR registry criteria.checkerData
    (Constraint.eqTerm (.metaVar ⟨0⟩) (.fresh 0) :: kdOpenCtx)
    (.close .contra) = false := by
  decide

/-- A variable the context defines as a term without a fresh name: `KD(?0)` with `?0 = h('c')`. -/
example : checkPlanR registry criteria.checkerData
    [Constraint.eqTerm (.metaVar ⟨0⟩) hcPat, .node ⟨0⟩ ⟨AttackerRules.coerce S, [.metaVar ⟨0⟩]⟩]
    (.close .contra) = true := by
  decide

theorem kdPublicCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt kdPublicCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 7) [0, 1])) kdPublicCtx [] (by decide) (by simp)

theorem kdDefCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt kdDefCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 7) [0, 1])) kdDefCtx [] (by decide) (by simp)

/-! ## A lemma on `KU`, in Tamarin's reading -/

/-- `All #i. KU(h('c')) @ #i ==> Ex #j. KU('c') @ #j & #j < #i`, written as a formula term (the
property DSL asks for a message variable in the `All` prefix, and this lemma has none). -/
abbrev kuHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.KU (.func .h [.const "c"])) ⟨0⟩)
    (.exT ⟨1⟩ (.and (.action (.KU (.const "c")) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))

/-- **`KU(h('c'))` follows `KU('c')`, over non-redundant traces**: Tamarin's reading of the lemma,
where no message without a fresh name is deconstructed.  `certify` solves `KU(h('c'))` by the rules
that log it: the `coerce` branch is closed by `kdFresh`, `pub` and `gen_fresh` by the checker
(`h('c')` is no constant, and no fresh name), and `ku_h` by the negated consequent: its premise
`KU('c')` is logged before it. -/
theorem ku_h_c : ModuloTheory.HoldsNonRedundant registry kuHc := by
  certify

/-- The search's plan, `solveAction [• | • | •]`: where `KU(h('c'))` came from, each case closed
at once, the `ku_h` one by its premise `KU('c')`, logged before it when its node is added. -/
example : ModuloTheory.HoldsNonRedundant registry kuHc := by
  refute_enter
  guard_plan_exactly "solveAction"
  certify_leaf

/-- **Over every trace the lemma is false**: on the concrete trace, the attacker logs `KU(h('c'))`
at `#2`, and `KU('c')` nowhere. -/
theorem ku_h_c_fails : ¬ ModuloTheory.Holds registry kuHc := by
  rw [ModuloTheory.holds_iff registry kuHc]
  intro h
  have hφ := h dt dt_valid.1 dt_valid.2
  have hku : ∀ k (hk : k < dt.length),
      (GActionPattern.KU (.const "c")).evalT registry.theory
        (TraceFormula.dummyTV S) ∈ dt[k].label → k ≥ 2 := by decide
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  obtain ⟨j, ⟨hj, hjl⟩, hlt⟩ := hφ 2 ⟨by decide, by decide⟩
  simp at hj hjl hlt
  have := hku j hj hjl
  omega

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
  let consts ← proofConstants ``ku_h_c
  unless (withFramed ``checkLeafPlan_sound ++ withFramed ``checkLeafPlan_sound_graph).any
      consts.contains do
    throwError "the proof of ku_h_c does not mention checkLeafPlan_sound"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_h_c, ``ku_h_c_fails, ``eliminate_dt, ``dt_valid, ``coerceCtx_not_realized,
      ``kdPublicCtx_not_realized, ``kdDefCtx_not_realized, ``Tamalean.Metatheory.kdFresh,
      ``Tamalean.Metatheory.ForbiddenPattern.ofFactResolved,
      ``Tamalean.Metatheory.ForbiddenPattern.constMetas_sound,
      ``Tamalean.Spec.GTerm.freshFree_of_isConst,
      ``Tamalean.Metatheory.freshEliminate_valid, ``Tamalean.Metatheory.freshEliminate_criterion,
      ``Tamalean.Metatheory.kuFreeLabels_freshEliminate, ``Tamalean.Metatheory.constructKU_runs,
      ``Tamalean.Metatheory.freshBlock_spec, ``Tamalean.Metatheory.dropped_spec,
      ``Tamalean.Metatheory.pairingCriterion_freshEliminate,
      ``Tamalean.Metatheory.freshNamesCriterion_conclusionOnly,
      ``Tamalean.Metatheory.Builtin.nonRedundant_iff_empty,
      ``Tamalean.Metatheory.reachable_constructible,
      ``Tamalean.Metatheory.reachable_wellFormed_of_structural,
      ``Tamalean.Metatheory.trace_wellFormed_of_structural] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_h_c
#print axioms ku_h_c_fails
#print axioms Tamalean.Metatheory.freshEliminate_valid
#print axioms Tamalean.Metatheory.freshEliminate_criterion
#print axioms Tamalean.Metatheory.reachable_wellFormed_of_structural

end Tamalean.Test.Redundancy.FreshNames
