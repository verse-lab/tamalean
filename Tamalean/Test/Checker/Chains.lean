module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.Xor.Model
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
public import Tamalean.Test.Spthy.DeepDestructors
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.Xor.Model
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Test.Spthy.DeepDestructors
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
import all Tamalean.Examples.Xor.Model
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Spthy.DeepDestructors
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
# Chains of deconstruction steps

Tamarin does not solve a `KD` premise backward, rule by rule: it solves it by a chain goal, the
premise being the end of a path of deconstruction steps that starts at the `KD` a received output
gives (`solvePremise` and `solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`).  Here
that goal is the chain constraint between two positions of nodes (`Constraint.chain s k t l`):
the `KD` conclusion `k` of the step at `#s` reaches the `KD` premise `l` of the step at `#t`
through edges, each as the trace's provider assignment says, and deconstruction steps
(`DeconPath`).  `solvePremise` on a `KD` premise adds one, from the conclusion of a new node of
`irecv`, and `chainStep s k t l` unfolds its first link
(`Tamalean/Engine/Proof/Checker/KdChains.lean`).

Three small Tamarin models, each read from its `.spthy` file, on which the derived sources
decline, so that `certify` solves their attacker facts by the rules and by chains, or by the
source tables the frontend registers:

* `chain_wrapped.spthy`: `Wrap` sends `senc(x, k)` for a received `x`.  Tamarin 1.10.0 verifies
  `secret`; with `--open-chains=0`, which keeps the chains in the proof, the branch of `Wrap` is
  `solve( (#vl, 0) ~~> (#vk, 0) )  case d_0_sdec  by contradiction /* cyclic */`;
* `chain_aenc.spthy`: asymmetric encryption with a reveal (a decryption key that is no argument
  of its ciphertext).  Tamarin 1.10.0 verifies `secret` (13 steps with `--open-chains=0`) and
  falsifies `secret_no_escape`;
* `chain_origin.spthy`: a hash sent below an encryption, and a lemma that mentions `KU`.

What is checked here, by the kernel:

* **the registry fact** (`GRuleRegistry.kdFromOutputsB`) that only `irecv` and the
  deconstruction rules conclude `KD`, which the case of a `KD` premise needs: on registries of the
  corpus, and that it fails on a registry with one more rule that concludes `KD`, which the
  completeness statements' scope admits all the same (`Search.ModelScope`); the registry's
  evidence that the frontend registers records it, whatever the model's criteria, union elements
  included;
* **`solvePremise` on a `KD` premise**: the one case, pinned, and through the expansion; without
  the registry fact the premise has the cases of the rules that conclude `KD`, as any premise;
  the checker over every trace has the same case;
* **`chainStep`'s cases**, pinned: the chain ends, an edge and the equation of its two terms, or
  its first link goes into the `KD` premise of a step of `kd_sdec`, whose parameters are bound to
  the parts of the chain's start; the start is read after the context's definitions; no case
  ends a chain whose two terms the theory tells apart; refused without the chain, without the
  nodes, or at a position that is no `KD`; the same over every trace, with no registry fact;
* **the equation of two patterns** (`unifyParts`), with which a chain ends;
* **the criteria on a chain's steps**: the merge of two steps that conclude one `KD` (`kdUnique`),
  the ordering of such a step before a logging of the term's `KU` (`kdBeforeKu`) and the
  fresh-names pattern (`kdFresh`) read the conclusion of the step `chainStep` adds, as recorded
  and, where an equation of the context defines its metavariable, after the context's
  definitions; and the search proposes the merge and the ordering, for a message variable too;
* **the cases against the trace**: the attack on `secret_no_escape` of `chain_aenc.spthy`
  realizes the case of `solvePremise` and the case of `chainStep` for `kd_adec`, under
  valuations and a provider assignment written by hand (`Witness.realizesB`, which walks a chain back along the provider
  assignment), and not with the chain's start at the reception of the key;
* **hand plans with Tamarin's cases**: `secret` of `chain_wrapped.spthy` and of
  `chain_aenc.spthy` over non-redundant traces, and `got_origin` of `chain_origin.spthy`, which
  mentions `KU`, over every trace (`checkLeafPlan_sound_all`).  They solve the attacker's `KU` by
  the origin of its logging (`solveAction`) over the rules, so the two over non-redundant traces
  are checked without the models' source tables.  The plan of `chain_wrapped.spthy` closes the
  branch of `Wrap` by the ordering of a deconstruction before a construction and the
  cycle closer, the search's move there; the case of `pub` for the attacker's knowledge of a
  fresh name, where one name is sorted both fresh and public, is closed by no closer of the
  checker, judged closed by the search (`Checker.sortConflict`) and closed by Lean's automation;
* **`certify`** on the four models: it proves `secret` of `chain_wrapped.spthy` and of
  `chain_aenc.spthy` and, as `certify_all_traces`, `got_origin`; it finds the attacks on
  `secret_no_escape` and on `secret` of `deep.spthy`, and the witness of `secret_reachable`.
  `chain_wrapped`, `chain_aenc` and `deep` have no default sources, so the frontend registers
  their source tables, whose entries solve the attacker's `KU` goals; with the empty table
  registered instead, the search solves them by the rules and by chains, as before tables, with
  the same verdicts and larger plans.  `got_origin` of `chain_origin` is proved with a table over
  every trace registered by hand too, as graph sources behind the model's;
* **the depth of a chain**: the search bounds the steps of a theory's deconstruction rules that
  it takes of the chains toward one premise before it defers a chain's next step to its last
  tier, and counts no step of a destructor rule (`Search.chainDepthBound`).  Which rules are destructor rules, on each kind of model, and the
  count on chains of both kinds of step; and `certify` on `chain_nested.spthy`, whose outputs
  hold a message below an encryption by the model's own equation and five pairs: it proves
  `secret` and finds the attack on `leaked_secret`, through chains of six steps;
* **in Lean's context**: a chain orders its two ends;
* **the solved check**: a context with a chain is not solved;
* the axioms.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive Tamalean.Metatheory.Witness Tamalean.Engine.Witness
open Tamalean.Spec

namespace Tamalean.Test.Checker.Chains

tamarin_theory_file "../Spthy/spthy/chain_wrapped.spthy"
tamarin_theory_file "../Spthy/spthy/chain_aenc.spthy"
tamarin_theory_file "../Spthy/spthy/chain_origin.spthy" restating [got_origin]

/-! ## The registry fact -/

/-- Both models pass: only `irecv` and the deconstruction rules conclude `KD`. -/
example : ChainWrapped.registry.kdFromOutputsB = true := by decide +kernel
example : ChainAenc.registry.kdFromOutputsB = true := by decide +kernel

/-- So do the other kinds of model of the corpus: MinimalPSK; an equation whose right-hand side
sits two levels below its carrier; a ground equation (which gives the attacker no rule); and the
equational builtins, whose theory deconstructions have the shape too. -/
example : Tamalean.Examples.Minimal.MinimalPSK.registry.kdFromOutputsB = true := by
  decide +kernel
example : Tamalean.Test.Spthy.DeepDestructors.Deep.registry.kdFromOutputsB = true := by
  decide +kernel
example : Tamalean.Test.Frontend.GroundEquations.GrPair.registry.kdFromOutputsB = true := by
  decide +kernel
example : Tamalean.Examples.DH.Dh.registry.kdFromOutputsB = true := by decide +kernel
example : Tamalean.Examples.Xor.LAK06.registry.kdFromOutputsB = true := by decide +kernel
example : Tamalean.Test.Frontend.Builtins.FbMset.registry.kdFromOutputsB = true := by
  decide +kernel

section
open Tamalean.Test.Frontend.Builtins

/-- A model over multiset union has the criteria of unions (`Builtin.unionCriteria`: union
elements on top of pairing and the merges, and fresh names on top), and its registry's evidence
records the fact: the fact is about the registry and not about the criteria, and the union
deconstruction (`d_mun`) has the shape of a deconstruction rule. -/
example : HasRedundancyCriteria.criteria (registry := FbMset.registry) =
    Builtin.unionCriteria FbMset.registry [FbMset.registryPairingHead] FbMset.Fun.mun
      FbMset.registryUnionElements (some FbMset.registryFreshNames) := rfl
example : RegistryEvidence.kdFromOutputs (registry := FbMset.registry) = true := rfl

end

namespace ChainWrapped

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def sencP (m k : S.GTermPattern) : S.GTermPattern := .func .senc [m, k]

/-- The frontend decided the fact for the registry, and its evidence records it, as a literal. -/
example : RegistryEvidence.kdFromOutputs (registry := registry) = true := rfl
example : registry.kdFromOutputs :=
  RegistryEvidence.kdFromOutputs_sound (registry := registry) rfl



/-- The registry's evidence without the fact that only `irecv` and deconstruction rules conclude
`KD`. -/
@[instance_reducible]
private def noFact : RegistryEvidence registry where
  __ := registryEvidence
  kdFromOutputs := false
  kdFromOutputs_sound := nofun

/-- `kd_sdec`, the deconstruction rule of `sdec(senc(m, k), k) = m`. -/
private def kdSdec : GLawfulProtocolRule S := AttackerRules.kdApply S ⟨sdecAxiom, rfl⟩

/-- A rule that concludes `KD` and is neither `irecv` nor a deconstruction: `[KU x] --> [KD x]`. -/
private def leak : GLawfulProtocolRule S :=
  ⟨{ name := "leak", params := [⟨0⟩], premises := [.KU (mv 0)], actions := [],
      conclusions := [.KD (mv 0)] }, .attacker, by decide⟩

/-- The registry with it. -/
private abbrev withLeak : GRuleRegistry S :=
  { rules := leak :: registry.rules }

private instance : RegistryCarrier withLeak := ⟨registry.theory⟩

/-- A registry with it fails: there a `KD` need not come from an output. -/
example : withLeak.kdFromOutputsB = false := by decide +kernel

/-- **It is in the model's part of the completeness statements' scope all the same**
(`Search.ModelScope`), with the empty source table: the scope asks nothing of the rules that
conclude `KD`, as every node records the conclusions of its rule instance. -/
example : Search.ModelScope withLeak {} where
  rules := by decide +kernel
  attacker := by decide +kernel
  inFromSend := by decide +kernel
  frFromFresh := by decide +kernel
  nameRules := by decide +kernel
  kuLogged := by decide +kernel
  kuConcluded := by decide +kernel
  frOnlyFromFr := by decide +kernel
  sides := by decide +kernel
  graphSources := ⟨[], Search.TableScope.nil, .ofTable rfl⟩
  tables := ⟨fun s => by cases s; decide +kernel, fun a => by cases a <;> decide +kernel⟩
  names := by decide +kernel
  actionsAlone := by decide +kernel
  frTakesAtom := by decide +kernel
  bound := by decide +kernel

/-- It passes the checks of the requirements of fresh names and of deconstruction before
construction too (`FreshNames.okB`, `DeconstructionFirst.okB`), which the built-in criteria of
the criteria's part of the scope take. -/
example : FreshNames.okB withLeak = true := by decide +kernel
example : DeconstructionFirst.okB withLeak = true := by decide +kernel

/-! ## `solvePremise` on a `KD` premise -/

/-- A `coerce` of `?0` at `#0`: its premise `KD(?0)`. -/
private def coerceCtx : Ctx S := [.node ⟨0⟩ ⟨AttackerRules.coerce S, [mv 0]⟩]

/-- **The one case**: a node of `irecv` at the fresh slot `#1`, which receives the fresh message
`?1` and concludes `KD(?1)`, and the chain from that conclusion to the premise of the `coerce`. -/
example : checkReductionR registry D coerceCtx (.solvePremise ⟨0⟩ 0) =
    some [[.node ⟨1⟩ ⟨AttackerRules.irecv S, [mv 1]⟩, .chain ⟨1⟩ 0 ⟨0⟩ 0] ++ coerceCtx] := by
  decide +kernel

/-- Through the expansion: the chain followed by the ordering of its two ends; the steps'
premises and conclusions are their nodes'. -/
example : (checkReductionR registry D coerceCtx (.solvePremise ⟨0⟩ 0)).map
    (·.map Ctx.expand) =
    some [[.chain ⟨1⟩ 0 ⟨0⟩ 0, Constraint.ltIdx ⟨1⟩ ⟨0⟩]] := by
  decide +kernel

/-- **Without the registry fact**, the premise has the cases of every rule that concludes a `KD`:
`irecv` and the three deconstruction rules, each a node with the edge from its conclusion, as any
premise has (the regress Tamarin avoids with the chain). -/
example : (@checkReductionR S _ registry _ noFact D coerceCtx (.solvePremise ⟨0⟩ 0)).map
    (·.length) = some 4 := by
  decide +kernel

/-- **The checker over every trace has it too**, with the same case. -/
example : checkReduction registry coerceCtx (.solvePremise ⟨0⟩ 0) =
    checkReductionR registry D coerceCtx (.solvePremise ⟨0⟩ 0) := by decide +kernel

/-! ## `chainStep` -/

/-- A node of `irecv` at `#0` that receives `senc(?0, ?1)`, a `coerce` of `?2` at `#1`, and the
chain from the conclusion of the first to the premise of the second. -/
private def chainCtx : Ctx S :=
  [.chain ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨0⟩ ⟨AttackerRules.irecv S, [sencP (mv 0) (mv 1)]⟩,
   .node ⟨1⟩ ⟨AttackerRules.coerce S, [mv 2]⟩]

/-- **The cases**: the chain ends, the edge from the conclusion of `#0` to the premise of `#1`
with the equation of their two terms; or its first link goes into the `KD` premise of `kd_sdec`
at the fresh slot `#2`, a node whose parameters are bound to the parts of the chain's start, the
message to `?0` and the key to `?1`, with no equation.  The step concludes `KD(?0)`, read off
the node, logs its key's `KU(?1)` before it, at `#5` (the exploitation of its premises),
and the chain goes on from its conclusion.  The projections `kd_fst` and `kd_snd` are no case:
their `KD` premise is a pair. -/
example : checkReductionR registry D chainCtx (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) =
    some [[.edge ⟨0⟩ 0 ⟨1⟩ 0, Constraint.eqTerm (sencP (mv 0) (mv 1)) (mv 2)] ++ chainCtx,
      [.edge ⟨0⟩ 0 ⟨2⟩ 0, .node ⟨2⟩ ⟨kdSdec, [mv 0, mv 1]⟩,
        .observed (.KU (mv 1)) ⟨5⟩, Constraint.ltIdx ⟨5⟩ ⟨2⟩, .chain ⟨2⟩ 0 ⟨1⟩ 0] ++
        chainCtx] := by
  decide +kernel

/-- The same chain, from a node that receives `?3`, with the equation `?3 = senc(?0, ?1)`. -/
private def definedChainCtx : Ctx S :=
  [.chain ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨0⟩ ⟨AttackerRules.irecv S, [mv 3]⟩,
   .node ⟨1⟩ ⟨AttackerRules.coerce S, [mv 2]⟩, Constraint.eqTerm (mv 3) (sencP (mv 0) (mv 1))]

/-- **The start is read after the context's definitions**: the cases are those of the chain from
`KD(senc(?0, ?1))`, and the node of `kd_sdec` is the same. -/
example : checkReductionR registry D definedChainCtx (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) =
    some [[.edge ⟨0⟩ 0 ⟨1⟩ 0, Constraint.eqTerm (sencP (mv 0) (mv 1)) (mv 2)] ++ definedChainCtx,
      [.edge ⟨0⟩ 0 ⟨2⟩ 0, .node ⟨2⟩ ⟨kdSdec, [mv 0, mv 1]⟩,
        .observed (.KU (mv 1)) ⟨5⟩, Constraint.ltIdx ⟨5⟩ ⟨2⟩, .chain ⟨2⟩ 0 ⟨1⟩ 0] ++
        definedChainCtx] := by
  decide +kernel

/-- **A chain whose two terms the theory tells apart does not end**: from a ciphertext to a pair,
only `kd_sdec` is a case. -/
example : (checkReductionR registry D
    [.chain ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨0⟩ ⟨AttackerRules.irecv S, [sencP (mv 0) (mv 1)]⟩,
     .node ⟨1⟩ ⟨AttackerRules.coerce S, [.func .pair [mv 2, mv 3]]⟩]
    (.chainStep ⟨0⟩ 0 ⟨1⟩ 0)).map (·.map (·.take 2)) =
    some [[.edge ⟨0⟩ 0 ⟨2⟩ 0, .node ⟨2⟩ ⟨kdSdec, [mv 0, mv 1]⟩]] := by
  decide +kernel

/-- **A chain from a message variable**: the checker accepts the step, with every deconstruction
rule as a case next to the one in which the chain ends; Tamarin waits until the variable has a
value. -/
example : (checkReductionR registry D
    [.chain ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨0⟩ ⟨AttackerRules.irecv S, [mv 0]⟩,
     .node ⟨1⟩ ⟨AttackerRules.coerce S, [mv 1]⟩]
    (.chainStep ⟨0⟩ 0 ⟨1⟩ 0)).map (·.length) = some 4 := by
  decide +kernel

/-- **Refused** without the chain, without a node at either end, and at a position that is no
`KD`: conclusion `1` of `irecv` does not exist, and premise `0` of `irecv` is an `Out`. -/
example : checkReductionR registry D chainCtx.tail (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) = none := by
  decide +kernel
example : checkReductionR registry D (chainCtx.take 2) (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) = none := by
  decide +kernel
example : checkReductionR registry D
    [.chain ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨1⟩ ⟨AttackerRules.coerce S, [mv 2]⟩]
    (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) = none := by
  decide +kernel
example : checkReductionR registry D (.chain ⟨0⟩ 1 ⟨1⟩ 0 :: chainCtx)
    (.chainStep ⟨0⟩ 1 ⟨1⟩ 0) = none := by
  decide +kernel
example : checkReductionR registry D (.chain ⟨1⟩ 0 ⟨0⟩ 0 :: chainCtx)
    (.chainStep ⟨1⟩ 0 ⟨0⟩ 0) = none := by
  decide +kernel

/-- **The checker over every trace** takes the step with the same cases, and the step needs no
fact about the registry. -/
example : checkReduction registry chainCtx (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) =
    checkReductionR registry D chainCtx (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) := by decide +kernel
example : @checkReduction S _ registry _ noFact chainCtx (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) =
    checkReduction registry chainCtx (.chainStep ⟨0⟩ 0 ⟨1⟩ 0) := by decide +kernel

/-! ## The equation of two patterns -/

-- two ciphertexts: the equations of their parts
example : unifyParts registry.theory (sencP (mv 3) (mv 4)) (sencP (mv 0) (mv 1)) =
    some [(mv 3, mv 0), (mv 4, mv 1)] := by decide +kernel
-- one pattern: nothing to say
example : unifyParts registry.theory (sencP (mv 0) (mv 1)) (sencP (mv 0) (mv 1)) = some [] := by
  decide +kernel
-- a part that is the same on both sides is dropped
example : unifyParts registry.theory (sencP (mv 3) (mv 1)) (sencP (mv 0) (mv 1)) =
    some [(mv 3, mv 0)] := by decide +kernel
-- a ciphertext and a pair: told apart
example : unifyParts registry.theory (sencP (mv 0) (mv 1)) (.func .pair [mv 2, mv 3]) = none := by
  decide +kernel

/-! ## The criteria on a chain's steps

A step that `chainStep` adds is a step of the context, with its `KD` conclusion recorded.  What
reads a `KD` conclusion reads it: the merge of two steps that conclude one `KD` (`kdUnique`,
Tamarin's N5), the ordering of such a step before a logging of the term's `KU` (`kdBeforeKu`,
N6), and the fresh-names pattern (`kdFresh`, Tamarin's forbidden `KD`).  A chain's step concludes
`KD` of what its rule's parameter is bound to, a part of the chain's start.  That part may be a
metavariable that an equation of the context defines, as a later reduction adds one, so each of
the three reads the term after the context's definitions.  Each is checked here twice: on a
conclusion that is the term as recorded, and on one that is the term only after the definitions,
with the equation put into the context after the step. -/

/-- The chain from a node of `irecv` at `#i` that receives `o` to the premise of a `coerce` of
`g` at `#j`. -/
private def chainOf (o g : S.GTermPattern) (i j : Nat) : Ctx S :=
  [.chain ⟨i⟩ 0 ⟨j⟩ 0, .node ⟨i⟩ ⟨AttackerRules.irecv S, [o]⟩,
   .node ⟨j⟩ ⟨AttackerRules.coerce S, [g]⟩]

/-- The case of `kd_sdec` of `chainStep #i 0 #j 0` at `ctx`: the first after the case in which
the chain ends. -/
private def sdecCase (ctx : Ctx S) (i j : Nat) : Ctx S :=
  ((checkReductionR registry D ctx (.chainStep ⟨i⟩ 0 ⟨j⟩ 0)).getD []).getD 1 []

/-- **Two chains**, from the ciphertexts `senc(?0, ?1)` and `senc(m, ?1)` that the nodes at `#0`
and at `#2` receive, each unfolded by its case of `kd_sdec`: the steps at `#4` and at `#8`
conclude `KD(?0)` and `KD(m)` (each logs its key's `KU` before it, at `#7` and at `#11`). -/
private def twoChainsOf (m : S.GTermPattern) : Ctx S :=
  sdecCase (sdecCase (chainOf (sencP (mv 0) (mv 1)) (mv 2) 0 1 ++
    chainOf (sencP m (mv 1)) (mv 3) 2 3) 0 1) 2 3

/-- Two chains from one ciphertext: both steps conclude `KD(?0)`, and no equation says so. -/
private def twoChains : Ctx S := twoChainsOf (mv 0)

/-- Two chains from the ciphertexts of `?0` and of `?4`, and then the equation `?4 = ?0`: the
second step concludes `KD(?4)`, which is `KD(?0)` after the context's definitions. -/
private def twoChainsDefined : Ctx S := Constraint.eqTerm (mv 4) (mv 0) :: twoChainsOf (mv 4)

example : [Constraint.node ⟨4⟩ ⟨kdSdec, [mv 0, mv 1]⟩,
    .node ⟨8⟩ ⟨kdSdec, [mv 0, mv 1]⟩].all
    twoChains.contains = true := by decide +kernel
example : [Constraint.node ⟨4⟩ ⟨kdSdec, [mv 0, mv 1]⟩,
    .node ⟨8⟩ ⟨kdSdec, [mv 4, mv 1]⟩,
    Constraint.eqTerm (mv 4) (mv 0)].all twoChainsDefined.contains = true := by decide +kernel

/-- **The merge**: the two steps conclude one `KD`, of `?0`, so they are one step.  As recorded,
and where the second step's conclusion is `KD(?0)` after the definitions. -/
example : ∀ ctx ∈ [twoChains, twoChainsDefined],
    checkReductionR registry D ctx (.kdUnique (mv 0) ⟨4⟩ ⟨8⟩) =
      some [Constraint.eqIdx ⟨4⟩ ⟨8⟩ :: ctx] := by decide +kernel

/-- Under the pattern the second step records, `?4`, as well: it is `?0` after the definitions,
as the first step's is. -/
example : checkReductionR registry D twoChainsDefined (.kdUnique (mv 4) ⟨4⟩ ⟨8⟩) =
    some [Constraint.eqIdx ⟨4⟩ ⟨8⟩ :: twoChainsDefined] := by decide +kernel

/-- Without the equation that defines `?4` they conclude two terms, and are not merged. -/
example : checkReductionR registry D (twoChainsOf (mv 4)) (.kdUnique (mv 0) ⟨4⟩ ⟨8⟩) =
    none := by decide +kernel

-- **The search proposes the merge**, the younger step into the older (next to the merge of the
-- two loggings of the key's `KU`), after the definitions too, and not without the equation.
#guard [twoChains, twoChainsDefined].all fun ctx =>
  (Search.mergeMoves registry D ctx).any (· matches .kdUnique _ ⟨4⟩ ⟨8⟩)
#guard !(Search.mergeMoves registry D (twoChainsOf (mv 4))).any (· matches .kdUnique ..)

/-- One chain from `senc(m, ?1)`, unfolded by `kd_sdec`: the step at `#2` concludes `KD(m)`. -/
private def oneStepOf (m : S.GTermPattern) : Ctx S :=
  sdecCase (chainOf (sencP m (mv 1)) (mv 2) 0 1) 0 1

/-- The chain from `senc(?0, ?1)`: the step at `#2` concludes `KD(?0)`. -/
private def oneStep : Ctx S := oneStepOf (mv 0)

/-- The chain from `senc(?4, ?1)`, and then the equation `?4 = ?0`: the step at `#2` concludes
`KD(?4)`, which is `KD(?0)` after the context's definitions. -/
private def oneStepDefined : Ctx S := Constraint.eqTerm (mv 4) (mv 0) :: oneStepOf (mv 4)

/-- A step at `#2` that concludes `KD` of `?0`: as recorded, and after the definitions. -/
private def oneSteps : List (Ctx S) := [oneStep, oneStepDefined]

example : oneStep.hasConclusion (.KD (mv 0)) ⟨2⟩ = true ∧
    oneStepDefined.hasConclusion (.KD (mv 4)) ⟨2⟩ = true := by decide +kernel

/-- **The ordering, of a term that is a metavariable**: with `KU(?0)` logged at `#9`, the step
that concludes its `KD` comes before the logging.  Nothing is said of the step at `#9`: the
`KU` of a message variable is logged by any rule that logs one. -/
example : ∀ ctx ∈ oneSteps,
    checkReductionR registry D (Constraint.observed (.KU (mv 0)) ⟨9⟩ :: ctx)
      (.kdBeforeKu (mv 0) ⟨2⟩ ⟨9⟩) =
    some [Constraint.ltIdx ⟨2⟩ ⟨9⟩ :: Constraint.observed (.KU (mv 0)) ⟨9⟩ :: ctx] := by
  decide +kernel

-- **The search proposes it**, for a variable too where a step concludes the `KD`…
#guard oneSteps.all fun ctx =>
  (Search.kdBeforeKuMoves registry D (Constraint.observed (.KU (mv 0)) ⟨9⟩ :: ctx)
    matches [.kdBeforeKu (.metaVar ⟨0⟩) ⟨2⟩ ⟨9⟩])

-- …and not for a `KD` of a variable that the context has in a state only, the premise of a
-- `coerce`.
#guard (Search.kdBeforeKuMoves registry D
  [Constraint.observed (.KU (mv 0)) ⟨9⟩, .node ⟨2⟩ ⟨AttackerRules.coerce S, [mv 0]⟩]).isEmpty

-- **No logging**: with `KU(?0)` in the state at `#9`, the premise of a sending step there, the
-- search proposes no eager move for it; the `KU` of a received message is logged with its sending
-- step from the moment its node is added (`withExploit`).
#guard oneSteps.all fun ctx =>
  (Search.eagerMoves registry D (.node ⟨9⟩ ⟨AttackerRules.isend S, [mv 0]⟩ :: ctx)).isEmpty

/-- A chain from `senc(senc(?0, ?1), ?2)`, unfolded by `kd_sdec`: the step at `#2` concludes
`KD(senc(?0, ?1))`. -/
private def nestedStep : Ctx S :=
  sdecCase (chainOf (sencP (sencP (mv 0) (mv 1)) (mv 2)) (mv 3) 0 1) 0 1

/-- The chain from `senc(?4, ?2)`, and then the equation `?4 = senc(?0, ?1)`: the step at `#2`
concludes `KD(?4)`, which is `KD(senc(?0, ?1))` after the context's definitions. -/
private def nestedStepDefined : Ctx S :=
  Constraint.eqTerm (mv 4) (sencP (mv 0) (mv 1)) ::
    sdecCase (chainOf (sencP (mv 4) (mv 2)) (mv 3) 0 1) 0 1

example : nestedStep.hasConclusion (.KD (sencP (mv 0) (mv 1))) ⟨2⟩ = true ∧
    nestedStepDefined.hasConclusion (.KD (mv 4)) ⟨2⟩ = true := by decide +kernel

/-- **The ordering, of an application**: the step comes before the logging, and the step that
logs the `KU` is a `coerce`. -/
example : ∀ ctx ∈ [nestedStep, nestedStepDefined],
    checkReductionR registry D (Constraint.observed (.KU (sencP (mv 0) (mv 1))) ⟨9⟩ :: ctx)
      (.kdBeforeKu (sencP (mv 0) (mv 1)) ⟨2⟩ ⟨9⟩) =
    some [[Constraint.ltIdx ⟨2⟩ ⟨9⟩, .node ⟨9⟩ ⟨AttackerRules.coerce S, [sencP (mv 0) (mv 1)]⟩] ++
      (Constraint.observed (.KU (sencP (mv 0) (mv 1))) ⟨9⟩ :: ctx)] := by
  decide +kernel

/-- A public constant. -/
private def cP : S.GTermPattern := .const "c"

/-- A chain from `senc('c', ?0)`, a ciphertext of a public constant, unfolded by `kd_sdec`: the
step at `#2` concludes `KD('c')`. -/
private def constStep : Ctx S :=
  sdecCase (chainOf (sencP cP (mv 0)) (mv 1) 0 1) 0 1

/-- The chain from `senc(?2, ?0)`, and then the equation `?2 = 'c'`: the step at `#2` concludes
`KD(?2)`, which is `KD('c')` after the context's definitions. -/
private def constStepDefined : Ctx S :=
  Constraint.eqTerm (mv 2) cP :: sdecCase (chainOf (sencP (mv 2) (mv 0)) (mv 1) 0 1) 0 1

/-- **The fresh-names pattern reads the step's conclusion**: no trace the criteria keep has a
step that concludes `KD` of a term without a fresh name, so the case is closed, by the pattern
and by no other closer; as recorded, and after the definitions.  Tamarin closes it as it adds
the node (`hasForbiddenKD`). -/
example : constStep.hasConclusion (.KD cP) ⟨2⟩ = true ∧
    constStepDefined.hasConclusion (.KD (mv 2)) ⟨2⟩ = true := by decide +kernel
example : ∀ ctx ∈ [constStep, constStepDefined],
    checkCloserR registry D ctx = true ∧ checkCloserT registry ctx .contra = false := by
  decide +kernel

/-- So does the plan checker, on the plan that takes the step and stops there: the case in which
the chain ends is an obligation, and the case of `kd_sdec` is closed by the pattern (the
fresh-names criterion's, the eighth of the model's; the impossible-chain closer comes last). -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh", "impossibleChain"] := rfl

example : (checkLeafPlan registry D (chainOf (sencP cP (mv 0)) (mv 1) 0 1)
    (.reduce (.chainStep ⟨0⟩ 0 ⟨1⟩ 0)
      [.leaf .lean, .leaf (.closer (.pattern 7) [1])])).map (·.length) = some 1 := by
  decide +kernel

/-- A `KD` conclusion of a node, of a ground term without a fresh name: the receipt of it. -/
example : checkCloserR registry D [.node ⟨0⟩ ⟨AttackerRules.irecv S, [cP]⟩] = true := by
  decide +kernel

/-- The step of the chain from `senc(?0, ?1)` concludes `KD(?0)`, and `?0` may stand for a term
with a fresh name: not closed.  Once the context sorts `?0` public, it is; so for the step that
concludes `KD(?4)` with `?4 = ?0`. -/
example : ∀ ctx ∈ oneSteps, checkCloserR registry D ctx = false ∧
    checkCloserR registry D (.termCondition (.isConst (mv 0)) :: ctx) = true := by
  decide +kernel

/-- Without the fresh-names criterion there is no such pattern. -/
example : ∀ ctx ∈ [constStep, constStepDefined],
    checkCloserR registry
      { D with patterns := [] }
      ctx = false := by
  decide +kernel

/-! ## `secret` -/

/-- **The plan**, with Tamarin's cases.  The attacker's `KU(~s)`, logged at `#3` before the step
that sends it, comes from a `coerce`, from `pub` or from his own fresh name: the origin of the
logging (`solveAction`), by the rules that log `KU`.

* `coerce`, at `#3`: its premise `KD(~s)` is reached by a chain from a received output
  (`solvePremise` on it), sent by `Setup` or by `Wrap` (`solvePremise` on the receiving node's
  `Out`).
  - `Setup` sent a fresh key.  The chain can only end there (`chainStep`, one case), so the key
    is `~s`: two rules take one fresh name (`substitute`, `freshUnique`).  Tamarin:
    `case Setup  by solve( (#vl, 0) ~~> (#vk, 0) )`.
  - `Wrap` sent `senc(x, k)`.  The chain's first link goes into `kd_sdec` (`chainStep`, one case),
    which concludes `KD(x)`.  `Wrap` received `x`, so the attacker had `KU(x)` logged before: the
    step that sent it and that logging are there since `Wrap`'s node was added (the exploitation
    of its premises).  The step that concludes `KD(x)` comes before that logging (`kdBeforeKu`),
    and the orderings have a cycle.  Tamarin: `case d_0_sdec  by contradiction /* cyclic */`.
    That is the move the search takes there (below).
* `pub`: `~s` would be a public name too.  No closer of the checker discharges that leaf.
* his own fresh name: `Sec` takes it too (`freshUnique`). -/
def secretPlan : Plan S :=
  .reduce (.openExistsAction (.exT ⟨1⟩ (.atom true (.action (.K (mv 0)) ⟨1⟩)))) [
  .reduce (.solveAction ⟨2⟩ (.K (mv 0))) [
  .reduce (.solveAction ⟨0⟩ (.ProtoAction .Secret [mv 0])) [
  .reduce (.solveAction ⟨3⟩ (.KU (mv 0))) [
    -- `coerce`
    .reduce (.solvePremise ⟨3⟩ 0) [
    .reduce (.solvePremise ⟨5⟩ 0) [
      -- `Setup`
      .reduce (.chainStep ⟨5⟩ 0 ⟨3⟩ 0) [
      .reduce (.substitute ⟨1⟩ (mv 0)) [
      .reduce (.freshUnique (mv 0)) []]],
      -- `Wrap`
      .reduce (.chainStep ⟨5⟩ 0 ⟨3⟩ 0) [
      .reduce (.kdBeforeKu (mv 2) ⟨9⟩ ⟨8⟩) [
      .close .contra]]]],
    -- `pub`
    .close .contra,
    -- `gen_fresh`
    .reduce (.freshUnique (mv 0)) []]]]]

section RulesOnly

/-! The plan solves the `KU` by the rules.  The model's source table, which the tactics read,
has an entry for the `KU` of a fresh name, whose cases `solveAction` would take instead; here the
table is left out. -/

local instance (priority := high) : DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

/-- **`secret`**, which Tamarin 1.10.0 verifies.  The kernel checks the plan with an explicit leaf
for every case, and `check`, which takes only leaves the search judges closed, takes it: the
closers close every leaf, the case of `pub` too, one name sorted fresh, as `Sec` took it, and
public, as `pub` says (`Checker.sortConflict`). -/
theorem secret : Lemmas.secret := by
  check secretPlan

end RulesOnly

/-- The plan's shape: fourteen nodes, two of them chain steps. -/
example : Search.planRender secretPlan =
    "openExistsAction → solveAction → solveAction → solveAction [solvePremise → solvePremise \
      [chainStep → substitute → freshUnique [] | chainStep → kdBeforeKu → •] | • | \
      freshUnique []]" := by
  decide +kernel

/-- The root of `secret`'s refutation, as `check` enters it. -/
private def seed : Ctx S :=
  [.formula (.atom true (.action (.ProtoAction .Secret [mv 0]) ⟨0⟩)),
   .formula (.exT ⟨1⟩ (.atom true (.action (.K (mv 0)) ⟨1⟩)))]

-- Given its explicit leaves, a closer of the search closes each, the leaf of `pub` too, a name
-- sorted fresh and public (`Checker.sortConflict`).
#guard (Search.leafPlanData registry D seed secretPlan true).toOption.map
  (fun d => (d.reasons.filter (·.isNone)).length) == some 0

/-- The case `k` of the reduction `r` at `ctx`. -/
private def caseOf (ctx : Ctx S) (r : Reduction S) (k : Nat) : Ctx S :=
  ((checkReductionPrunedR registry D ctx r).getD []).getD k []

/-- The context of the branch of `Wrap`, after the chain's step. -/
private def wrapBranch : Ctx S :=
  ([(.openExistsAction (.exT ⟨1⟩ (.atom true (.action (.K (mv 0)) ⟨1⟩))), 0),
    (.solveAction ⟨2⟩ (.K (mv 0)), 0), (.solveAction ⟨0⟩ (.ProtoAction .Secret [mv 0]), 0),
    (.solveAction ⟨3⟩ (.KU (mv 0)), 0), (.solvePremise ⟨3⟩ 0, 0), (.solvePremise ⟨5⟩ 0, 1),
    (.chainStep ⟨5⟩ 0 ⟨3⟩ 0, 0)] : List (Reduction S × Nat)).foldl
    (fun ctx rk => caseOf ctx rk.1 rk.2) seed

-- the step of `kd_sdec` at `#9`, fed by the receiving step at `#5`, and the chain on from it
#guard wrapBranch.contains (.node ⟨9⟩ ⟨kdSdec, [mv 2, mv 3]⟩)
#guard wrapBranch.contains (.edge ⟨5⟩ 0 ⟨9⟩ 0)
#guard wrapBranch.contains (.chain ⟨9⟩ 0 ⟨3⟩ 0)
#guard wrapBranch.hasConclusion (.KD (mv 2)) ⟨9⟩

/-- The search's first move at `ctx`, with the data `D'`, is of the kind `tag`, has one case,
and is free. -/
private def firstMove (ctx : Ctx S) (tag : String)
    (D' : CriteriaData S := D.withoutEagerSubstitution) : Bool :=
  match Search.acceptedMoves registry D' ctx {} with
  | (r, [_]) :: _ => Search.reductionTag r == tag && ({} : Search.Memo S).freeStep ctx r
  | _ => false

-- **The search's move there is the plan's**, free, where it does not substitute the chain's
-- definitions (for measurements): the ordering of the step before the logging of `KU(?2)` at
-- `#8`, which closes the leaf
#guard firstMove wrapBranch "kdBeforeKu"
-- as the search runs for every model, it substitutes the chain's definitions first
#guard firstMove wrapBranch "substitute" D
#guard Search.leafCloses registry (caseOf wrapBranch (.kdBeforeKu (mv 2) ⟨9⟩ ⟨8⟩) 0)

-- The ordering closes the leaf, for the search and for the kernel: the logging at `#8` is before
-- the sending step at `#7`, which is before `Wrap` at `#6`, before the reception at `#5`, before
-- the chain's step at `#9`, which is now before `#8`.
#guard !Search.leafCloses registry wrapBranch
example : cyclicOrder (caseOf wrapBranch (.kdBeforeKu (mv 2) ⟨9⟩ ⟨8⟩) 0).expand = true := by
  decide +kernel

/-- **The leaf no closer discharges**, at its smallest: one name sorted fresh and public.  The
solved check does not take it for a trace either. -/
example : checkCloserR registry D
    [.termCondition (.isFresh (mv 0)), .termCondition (.isConst (mv 0))] = false := by
  decide +kernel
/-! ## The solved check -/

/-- A context with a chain between two positions is not solved: no condition says yet when a
chain is. -/
example : (SolvedForm.firstFailure registry D [] [.chain ⟨0⟩ 0 ⟨1⟩ 0] {}
    matches some (.goal (.attacker (.openChainAt ..)))) = true := by decide +kernel

/-! ## `certify` -/

set_option tamalean.certifyStats true in
/--
info: certify: plan of 6 nodes, 2 leaves, all by a reflected closer: freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, openExistsAction 1; 0 substitute steps right after a source case or table entry; 2 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` proves `secret`**, with the model's source table, which the frontend registers:
the attacker's `KU(~s)` is solved by the entry of a fresh name (`solveAction`), whose cases have
the sending step `Setup` and `gen_fresh`. -/
theorem secret_certified : Lemmas.secret := by
  certify

section NoTable

/-- The empty table, in place of the model's, which the frontend registers as graph sources. -/
local instance (priority := high) : DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 19 nodes, 10 leaves, all by a reflected closer: freshTwiceClash ×2, syntactic ×6, cyclicOrder ×1, sortConflict ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, chainStep 2, solvePremise 2, kdBeforeKu 1, openExistsAction 1, substitute 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **Without the table** the attacker's `KU(~s)` has no source, so the search solves it by the
rules, the origin of its logging (`solveAction`), the `KD` premise of the `coerce` by a chain
(`solvePremise`), the receiving node's output by an edge, and unfolds the chain (`chainStep`):
the plan of `secret` above, with a substitution. -/
theorem secret_certified_rules : Lemmas.secret := by
  certify

end NoTable

end ChainWrapped

namespace ChainAenc

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `kd_adec`, the deconstruction rule of `adec(aenc(m, pk(sk)), sk) = m`: its key `sk` is no
argument of its carrier. -/
private def kdAdec : GLawfulProtocolRule S := AttackerRules.kdApply S ⟨adecAxiom, rfl⟩

example : toString kdAdec.rule = "kd_adec: [KD(aenc(?0, pk(?1))), KU(?1)] --[]-> [KD(?0)]" := by
  decide +kernel

/-! ## The cases against the trace -/

private def ltk : Term := .fresh 0
private def n : Term := .fresh 1
private def a : Term := .const "A"
private def pkA : Term := .func .pk [ltk]
private def c : Term := .func .aenc [n, pkA]

/-- **The attack on `secret_no_escape`**, which Tamarin finds: `A`'s key is registered and
revealed, a secret is sent to `A`, and the attacker receives the key and the ciphertext,
decrypts, and sends the secret. -/
private def attack : List (StepD S) := ofNamed registry
  [("fr", [ltk]), ("Register", [ltk, a]), ("fr", [n]), ("Send", [n, a, pkA]),
   ("Reveal", [a, ltk]), ("irecv", [ltk]), ("coerce", [ltk]), ("irecv", [c]),
   ("kd_adec", [n, ltk]), ("coerce", [n]), ("isend", [n])]


example : (replayD registry attack).isSome = true := by decide +kernel

/-- The rule of each step. -/
example : (instances registry attack).map (·.1.rule.name) =
    ["fr", "Register", "fr", "Send", "Reveal", "irecv", "coerce", "irecv", "kd_adec", "coerce",
      "isend"] := by decide +kernel

/-- The `coerce` of `?0` at `#0`: on the attack, of the secret at step 9. -/
private def coerceCtx : Ctx S := [.node ⟨0⟩ ⟨AttackerRules.coerce S, [mv 0]⟩]

/-- The case of `solvePremise` on its premise, and of it the case of `chainStep` for `kd_adec`
(the first after the one in which the chain ends). -/
private def sourced : Ctx S :=
  ((checkReductionR registry D coerceCtx (.solvePremise ⟨0⟩ 0)).getD []).headD []
private def stepped : Ctx S :=
  ((checkReductionR registry D sourced (.chainStep ⟨1⟩ 0 ⟨0⟩ 0)).getD []).getD 1 []

example : stepped.contains (.edge ⟨1⟩ 0 ⟨2⟩ 0) = true ∧
    stepped.contains (.chain ⟨2⟩ 0 ⟨0⟩ 0) = true := by decide +kernel

/-- The valuations: the secret; the ciphertext received (the new metavariable of `solvePremise`)
at step 7 (its new slot); the parameters of `kd_adec`, the secret and the key, at step 8, whose
`KU` the `coerce` at step 6 logs (the slot `#5` of its logging).  The provider assignment: the
conclusion of step 8 supplies the premise of the `coerce` at step 9, and the conclusion of step 7
the `KD` premise of step 8. -/
private def r : Realization S :=
  { terms := [(⟨0⟩, n), (⟨1⟩, c), (⟨2⟩, n), (⟨3⟩, ltk)]
    times := [(⟨0⟩, 9), (⟨1⟩, 7), (⟨2⟩, 8), (⟨5⟩, 6)]
    providers := [((9, 0), (8, 0)), ((8, 0), (7, 0))] }

/-- **The attack realizes the case of `solvePremise`**: the receiving step and the chain from its
conclusion, through the step of `kd_adec`, to the premise of the `coerce`… -/
example : realizesB registry attack r.tv r.iv r.π sourced = true := by decide +kernel

/-- **…and the case of `chainStep`**: the edge into the decryption step, its node with its key
logged before it, and the chain from its conclusion, which is an edge. -/
example : realizesB registry attack r.tv r.iv r.π stepped = true := by decide +kernel

/-- With the receiving step at the reception of the key, the trace does not realize the case: no
chain leads from the key to the secret. -/
example : realizesB registry attack r.tv (fun s => if s = ⟨1⟩ then 5 else r.iv s) r.π sourced =
    false := by decide +kernel

/-- Nor without the provider assignment: a chain's links are edges, and the assignment names
none. -/
example : realizesB registry attack r.tv r.iv (fun _ _ => none) sourced = false := by
  decide +kernel

/-! ## `secret` -/

/-- **The plan**, with Tamarin's cases.  The public key of the `Secret`'s agent was registered
(`solvePremise` on `Send`'s premise `!Pk`), and the attacker's `KU(~n)`, logged at `#3`, comes from
a `coerce`, from `pub` or from his own fresh name (`solveAction` on the logging, by the rules).
The `KD(~n)` of the `coerce` is reached by a chain from an output (`solvePremise` on it, then on
the receiving node's `Out`):

* of `Register`, a public key: no deconstruction applies, and it is no fresh name (`chainStep`, no
  case).  Tamarin: `case Register  by solve( (#vl, 0) ~~> (#vk, 0) )`;
* of `Reveal`, a long-term key, which `Register` made fresh (`solvePremise` on `!Ltk`): the chain
  ends there, so the key is `~n`, and two rules take one fresh name.  Tamarin: `case Reveal`;
* of `Send`, `aenc(n', pkB')`: the chain's first link goes into `kd_adec`, with a key `KU(sk)`,
  and then ends: `n'` is `~n`, so the two `Send` are one step, and `sk` is the long-term key of
  the `Secret`'s agent, which the plan substitutes into the logging of the key.  Tamarin:
  `case d_0_adec`, `case Var_fresh_1_n`.  Its `KU` comes from a `coerce`, `pub` or the attacker's
  own fresh name again, and the `KD` of the `coerce` from an output, with the same three cases:
  the last two end at `Reveal(A)`, which the lemma excludes (Tamarin:
  `case Var_fresh_1_ltk  by contradiction /* from formulas */`), and at a fresh name `Send` and
  `Register` both take. -/
def secretPlan : Plan S :=
  .reduce (.decomposeFormula (.and (.exT ⟨1⟩ (.atom true (.action (.K (mv 1)) ⟨1⟩)))
    (.allT ⟨1⟩ (.atom false (.action (.ProtoAction .Reveal [mv 0]) ⟨1⟩))))) [
  .reduce (.openExistsAction (.exT ⟨1⟩ (.atom true (.action (.K (mv 1)) ⟨1⟩)))) [
  .reduce (.solveAction ⟨2⟩ (.K (mv 1))) [
  .reduce (.solveAction ⟨0⟩ (.ProtoAction .Secret [mv 0, mv 1])) [
  .reduce (.solvePremise ⟨0⟩ 1) [
  .reduce (.solveAction ⟨3⟩ (.KU (mv 1))) [
    -- `coerce`
    .reduce (.solvePremise ⟨3⟩ 0) [
    .reduce (.solvePremise ⟨7⟩ 0) [
      -- `Register`
      .reduce (.chainStep ⟨7⟩ 0 ⟨3⟩ 0) [],
      -- `Reveal`
      .reduce (.solvePremise ⟨8⟩ 0) [
      .reduce (.chainStep ⟨7⟩ 0 ⟨3⟩ 0) [
      .reduce (.substitute ⟨6⟩ (mv 1)) [
      .reduce (.freshUnique (mv 1)) []]]],
      -- `Send`
      .reduce (.chainStep ⟨7⟩ 0 ⟨3⟩ 0) [
      .reduce (.chainStep ⟨10⟩ 0 ⟨3⟩ 0) [
      .reduce (.substitute ⟨7⟩ (mv 1)) [
      .reduce (.freshUnique (mv 1)) [
      .reduce (.nodeEq ⟨0⟩ ⟨8⟩) [
      .reduce (.decomposeTermEq (mv 4) (mv 9)) [
      .reduce (.substitute ⟨11⟩ (mv 5)) [
      .reduce (.solveAction ⟨13⟩ (.KU (mv 5))) [
        -- `coerce`
        .reduce (.solvePremise ⟨13⟩ 0) [
        .reduce (.solvePremise ⟨14⟩ 0) [
          -- `Register`
          .reduce (.chainStep ⟨14⟩ 0 ⟨13⟩ 0) [],
          -- `Reveal`
          .reduce (.solvePremise ⟨15⟩ 0) [
          .reduce (.chainStep ⟨14⟩ 0 ⟨13⟩ 0) [
          .reduce (.substitute ⟨12⟩ (mv 5)) [
          .reduce (.freshUnique (mv 5)) [
          .reduce (.nodeEq ⟨5⟩ ⟨16⟩) [
          .close .contra]]]]],
          -- `Send`
          .reduce (.chainStep ⟨14⟩ 0 ⟨13⟩ 0) [
          .reduce (.chainStep ⟨17⟩ 0 ⟨13⟩ 0) [
          .reduce (.substitute ⟨13⟩ (mv 5)) [
          .reduce (.freshUnique (mv 5)) []]]]]],
        -- `pub`
        .close .contra,
        -- `gen_fresh`
        .reduce (.freshUnique (mv 5)) []]]]]]]]]]],
    -- `pub`
    .close .contra,
    -- `gen_fresh`
    .reduce (.freshUnique (mv 1)) []]]]]]]

section RulesOnly

/-! The plan solves the `KU` by the rules, without the model's source table, which the tactics
read and whose entries `solveAction` would take instead. -/

local instance (priority := high) : DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

/-- **`secret`**, which Tamarin 1.10.0 verifies.  `check` takes the plan: the closers close its
leaves, the two of `pub` too, for the long-term key and for the secret: each is a fresh name that
`pub` says is public. -/
theorem secret : Lemmas.secret := by
  check secretPlan

end RulesOnly

set_option tamalean.certifyStats true in
/--
info: certify: plan of 21 nodes, 5 leaves, all by a reflected closer: freshTwiceClash ×4, openContra ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 7, solveAction 4, substituteSlot 4, freshUnique 3, nodeEq 2, decomposeFormula 1, openExistsAction 1, solvePremise 1; 5 substitute steps right after a source case or table entry; 21 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` proves `secret`**, with the model's source table: the entries of a fresh name and
of `aenc` have the cases with the chain for the attacker's `KU` of the long-term key, which
decrypts the secret. -/
theorem secret_certified : Lemmas.secret := by
  certify

section NoTable

/-- The empty table, in place of the model's, which the frontend registers as graph sources. -/
local instance (priority := high) : DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 59 nodes, 29 leaves, all by a reflected closer: syntactic ×22, freshTwiceClash ×4, openContra ×1, sortConflict ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 11, chainStep 8, solvePremise 7, solveAction 4, freshUnique 2, nodeEq 2, substituteSlot 2, decomposeFormula 1, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **Without the table**, by the rules and by chains, with a second chain for the attacker's
`KU` of the long-term key. -/
theorem secret_certified_rules : Lemmas.secret := by
  certify

/-- **The attack on `secret_no_escape` without the table**: the same trace. -/
theorem secret_no_escape_false_rules : ¬ Lemmas.secret_no_escape := by
  certify

end NoTable

/-- **`certify` finds the attack on `secret_no_escape`**, which Tamarin 1.8.0 finds too (5
steps there): the key is revealed, received and coerced, the ciphertext received and decrypted.
The kernel checks the trace. -/
theorem secret_no_escape_false : ¬ Lemmas.secret_no_escape := by
  certify

end ChainAenc

/-! ## A lemma over every trace

The chain reductions need a fact about the registry and no criterion, so the checker over every
trace has them too.  `chain_origin.spthy`: `Send` outputs `senc(h(~s), k)` under the key `Setup`
outputs, and `Recv` receives a hash.  `got_origin` says that a hash `Recv` receives was sent by
`Send` or built by the attacker from a preimage he knew: its formula mentions `KU`, so the
command names the layer it is stated on, every trace of the registry's attacker
(`restating [got_origin]`), where it holds; the bridge to non-redundant traces does not apply
to it.  It is proved over every trace, as the reader states it.  (Over `K` it would be another
lemma, and false: the attacker who hashes a name he knows need not send the name;
`got_origin_over_K_false`, `Tamalean/Test/Textbook/Frontend.lean`.)  Tamarin 1.10.0 verifies
it (4 steps). -/

namespace ChainOrigin

abbrev S := protocolSig
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
def hP (t : S.GTermPattern) : S.GTermPattern := .func .h [t]

/-- **The plan**, with Tamarin's cases.  `Recv` received `h(?0)`, which the attacker sent, with
`KU(h(?0))` logged at `#3` before (its node's premise exploited); his `KU(h(?0))` comes from a
`coerce`, from `pub`, or from hashing (`solveAction` on the logging, by the rules).

* `coerce`: its `KD(h(?0))` is reached by a chain from an output (`solvePremise` on it, then on
  the receiving node's `Out`), of `Setup`, a fresh key, from which no chain leads to a hash
  (`chainStep`, no case), or of `Send`, `senc(h(~s), k)`, whose first link goes into `kd_sdec`
  and which then ends at `h(~s)`, so `~s` is `?0`, sent before.  Tamarin: `case Send`,
  `case d_0_sdec`, `case h  by contradiction`.
* `pub`: a hash is no public name.
* hashing: he had `KU(?0)` before, logged when its node was added.  Tamarin: `case c_h  by
  contradiction`. -/
def gotOriginPlan : Plan S :=
  .reduce (.decomposeFormula (.and
      (.allT ⟨1⟩ (.or (.atom false (.action (.ProtoAction .Sent [mv 0]) ⟨1⟩))
        (.atom false (.tLt ⟨1⟩ ⟨0⟩))))
      (.allT ⟨1⟩ (.or (.atom false (.action (.KU (mv 0)) ⟨1⟩))
        (.atom false (.tLt ⟨1⟩ ⟨0⟩)))))) [
  .reduce (.solveAction ⟨0⟩ (.ProtoAction .Got [hP (mv 0)])) [
  .reduce (.solveAction ⟨3⟩ (.KU (hP (mv 0)))) [
    -- `coerce`
    .reduce (.solvePremise ⟨3⟩ 0) [
    .reduce (.solvePremise ⟨4⟩ 0) [
      -- `Setup`
      .reduce (.chainStep ⟨4⟩ 0 ⟨3⟩ 0) [],
      -- `Send`
      .reduce (.chainStep ⟨4⟩ 0 ⟨3⟩ 0) [
      .reduce (.chainStep ⟨7⟩ 0 ⟨3⟩ 0) [
      .close .contra]]]],
    -- `pub`
    .close .contra,
    -- `ku_h`
    .close .contra]]]

open Lean Meta Elab Tactic Tamalean.Engine.Witness.Tactic in
private meta unsafe def evalLeafPlanImpl (e : Expr) : MetaM (Except String Search.LeafPlanData) := do
  evalExpr (Except String Search.LeafPlanData)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Search.LeafPlanData]) e

open Lean Meta Elab Tactic Tamalean.Engine.Witness.Tactic in
@[implemented_by evalLeafPlanImpl]
private meta def evalLeafPlan (_e : Expr) : MetaM (Except String Search.LeafPlanData) :=
  return .error "not evaluated"

open Lean Meta Elab Tactic Tamalean.Engine.Witness.Tactic in
/-- Close a leaf entered over every trace by the plan `p` given by hand, with no sources: the plan
gets an explicit leaf for every case (`Search.leafPlanData`), the kernel checks it with the data
of no criteria (`checkLeafPlan_sound_all`), and its leaves are closed in Lean's context. -/
elab "close_over_every_trace " p:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let plan ← elabTerm p none
    let D ← criteriaData (← mkAppOptM ``RedundancyCriteria.none #[none, none, some registry, none])
    match ← evalLeafPlan (← mkAppM ``Search.leafPlanData #[registry, D, ctx, plan,
        toExpr true]) with
    | .ok d => discard <| closeWithLeafPlan "got_origin" g sig registry dt ctx htr hfu d true
    | .error e => throwError e
  replaceMainGoal []

/-- The formula of `got_origin`, which the reader states over every trace of the registry's
attacker. -/
abbrev gotOriginFormula : TraceFormula S :=
  tamarinFormula All x #i. Got(h(x)) @ #i
    ==> (Ex #j. Sent(x) @ #j & #j < #i) | (Ex #k. KU(x) @ #k & #k < #i)

example : Lemmas.got_origin = ModuloTheory.Holds registry gotOriginFormula := rfl

/-- **`got_origin`, over every trace of the registry's attacker**, by the plan on chains between
positions, checked by the plan checker with the data of no criteria. -/
theorem got_origin : Lemmas.got_origin := by
  run_tac enterSeedOverEveryTrace
  close_over_every_trace gotOriginPlan

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 5 nodes, 2 leaves, all by a reflected closer: timeGuardClash ×2, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: solveAction 2, decomposeFormula 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify_all_traces` proves it**: its search unfolds the chains too, over every trace, with
the registry's evidence and no criteria. -/
theorem got_origin_certified : Lemmas.got_origin := by
  certify_all_traces

section Table

/-! Its table over every trace is emitted here and registered by hand as graph sources
(`SourceEntry.graphSources`), behind the model's, which the frontend registers. -/

source_table_all_traces tableAll for registry

local instance (priority := high) : DefaultGraphSources registry :=
  ⟨SourceEntry.graphSources registry_sourceTableAll ++ SourceEntry.graphSources tableAll⟩
local instance : CertifiedGraphSources registry
    (SourceEntry.graphSources registry_sourceTableAll ++ SourceEntry.graphSources tableAll) :=
  ⟨GraphSource.extendsOn_append
    (SourceEntry.graphSourcesExtendOn_all registry registry_sourceTableAll.checked)
    (SourceEntry.graphSourcesExtendOn_all registry tableAll.checked)⟩

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 5 nodes, 2 leaves, all by a reflected closer: timeGuardClash ×2, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: solveAction 2, decomposeFormula 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **With the table over every trace**: the attacker's `KU(h(?0))` is solved by the entry of
`h`, whose cases are the construction and the chain from `Send`'s output. -/
theorem got_origin_by_table : Lemmas.got_origin := by
  certify_all_traces

end Table

end ChainOrigin

namespace Deep

open Tamalean.Test.Spthy.DeepDestructors.Deep

/-- **`certify` finds the attack on `secret`** of `deep.spthy`, whose equation's right-hand side
sits two levels below its carrier: the attacker receives `g(~s)`, builds `enc(g(~s), ~k')` with a
key of his own and decrypts it (`kd_0_0_dec_enc`, a chain of one step).  Tamarin 1.8.0 falsifies
it (3 steps). -/
theorem secret_false_certified : ¬ Lemmas.secret := by
  certify

/-- **`certify` proves `secret_reachable`** by the trace of that attack, which the kernel checks;
Tamarin 1.8.0 verifies it (3 steps). -/
theorem secret_reachable_certified : Lemmas.secret_reachable := by
  certify

end Deep

/-! ## The depth of a chain

Once the chains toward a premise have taken `Search.chainDepthBound` steps of a theory's
deconstruction rules (`Search.chainDepth`), which can go on without end, the search defers their
next step to its last tier, which it consults only where it accepts no other move.  So the fuel
ends such a chain.  The bound counts no step of a destructor rule (`Search.destructorRule`): such
a step concludes a proper part of the term it reads, so a chain of such steps ends by itself,
however deeply a message nests its parts.  The report of a search whose chains go past the bound is pinned in
`Test/Search/DeadEnds.lean`. -/

tamarin_theory_file "../Spthy/spthy/chain_nested.spthy"

/-- The deconstruction rules of a registry, each with whether it is a destructor rule. -/
private def ruleKinds {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    List (String × Bool) :=
  (registry.rules.filter (·.rule.isDeconstruction)).map fun lr =>
    (lr.rule.name, Search.destructorRule registry.theory lr.rule)

-- **The rules of a destructor equation are destructor rules**, by their shape and not by a name:
-- implicit pairing's and a builtin's, a model's own (`kd_unlock`), and the rule below the root of
-- an equation's argument (`kd_0_0_dec_enc`); over a carrier with ground equations too
#guard ruleKinds Tamalean.Examples.Minimal.MinimalPSK.registry ==
  [("kd_fst", true), ("kd_snd", true), ("kd_sdec", true)]
#guard ruleKinds ChainNested.registry == [("kd_fst", true), ("kd_snd", true), ("kd_unlock", true)]
#guard ruleKinds Tamalean.Test.Spthy.DeepDestructors.Deep.registry ==
  [("kd_fst", true), ("kd_snd", true), ("kd_dec", true), ("kd_0_0_dec_enc", true)]
#guard ruleKinds Tamalean.Test.Frontend.GroundEquations.GrPair.registry ==
  [("kd_fst", true), ("kd_snd", true)]

-- **The deconstruction rules at a symbol of an equational builtin are not**: the theory
-- deconstruction rules of Diffie–Hellman and of xor, which conclude an application of the term
-- they read, and the union deconstruction, whose `KD` premise is a union.  The rules of the
-- destructor equations of such a model are destructor rules, its own too (`kd_extract`, …)
#guard ruleKinds Tamalean.Examples.DH.Dh.registry ==
  [("kd_fst", true), ("kd_snd", true), ("kd_extract", true), ("kd_ex1", true), ("kd_ex2", true),
   ("kd_ex3", true), ("kd_ex4", true), ("kd_ex5", true), ("d_exp_0", false), ("d_exp_1", false),
   ("d_mult_0", false), ("d_mult_1", false), ("d_inv_0", false)]
#guard ruleKinds Tamalean.Examples.Xor.LAK06.registry ==
  [("kd_fst", true), ("kd_snd", true), ("d_xor_0", false), ("d_xor_1", false)]
#guard ruleKinds Tamalean.Test.Frontend.Builtins.FbMset.registry ==
  [("kd_fst", true), ("kd_snd", true), ("d_mun", false)]

/-- A context with the chains toward the premise of a `coerce` at `#1`, as `solvePremise` and
`chainStep` leave them: the one from a receiving step at `#0`, and one from a step of each of the
registry's rules named in `names`, at `#2`, `#3`, …. -/
private def chainsThrough {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (names : List String) : Ctx Sig :=
  [.chain ⟨0⟩ 0 ⟨1⟩ 0, .node ⟨0⟩ ⟨AttackerRules.irecv Sig, []⟩,
    .node ⟨1⟩ ⟨AttackerRules.coerce Sig, []⟩] ++
  (names.filterMap fun n => registry.rules.find? (·.rule.name == n)).zipIdx.flatMap
    fun (lr, i) => [.chain ⟨i + 2⟩ 0 ⟨1⟩ 0, .node ⟨i + 2⟩ ⟨lr, []⟩]

-- **The count**: six steps of destructor rules are none; of a chain through projections and
-- theory deconstructions, the latter; the union deconstruction counts
#guard Search.chainDepth ChainNested.registry (chainsThrough ChainNested.registry
  ["kd_unlock", "kd_snd", "kd_snd", "kd_snd", "kd_snd", "kd_snd"]) ⟨1⟩ 0 == 0
#guard Search.chainDepth Tamalean.Examples.DH.Dh.registry
  (chainsThrough Tamalean.Examples.DH.Dh.registry
    ["kd_snd", "d_exp_0", "kd_fst", "d_exp_0", "d_inv_0"]) ⟨1⟩ 0 == 3
#guard Search.chainDepth Tamalean.Test.Frontend.Builtins.FbMset.registry
  (chainsThrough Tamalean.Test.Frontend.Builtins.FbMset.registry
    ["kd_snd", "d_mun", "kd_fst", "d_mun"]) ⟨1⟩ 0 == 2
-- the chains toward another premise are not counted
#guard Search.chainDepth Tamalean.Examples.DH.Dh.registry
  (chainsThrough Tamalean.Examples.DH.Dh.registry ["d_exp_0", "d_exp_0"]) ⟨1⟩ 1 == 0

namespace ChainNested

set_option tamalean.certifyStats true in
/--
info: certify: plan of 7 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, openExistsAction 1; 0 substitute steps right after a source case or table entry; 3 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` proves `secret`** of `chain_nested.spthy`: the chain from the output of `Wrap`
takes `kd_unlock` and five second projections down to the received `x`, which the attacker knew
before (the ordering of a deconstruction before a construction, as for `chain_wrapped.spthy`), and
the chain from the output of `Leak` ends at a fresh name that `Leak` and `Sec` both take.  Each
has six steps of destructor rules, twice `Search.chainDepthBound`, which counts none of them. -/
theorem secret_certified : Lemmas.secret := by
  certify

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (15 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
   1. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
   2. Setup: [Fr(~2)] --[]-> [Key(~2), Out(~2)]
   3. Leak: [Fr(~0), Key(~2)] --[Leaked(~0)]-> [Out(lock(pair($1, pair($2, pair($3, pair($4, pair($5, ~0))))), ~2))]
   4. irecv: [Out(lock(pair($1, pair($2, pair($3, pair($4, pair($5, ~0))))), ~2))] --[]-> [KD(lock(pair($1, pair($2, pair($3, pair($4, pair($5, ~0))))), ~2))]
   5. irecv: [Out(~2)] --[]-> [KD(~2)]
   6. coerce: [KD(~2)] --[KU(~2)]-> [KU(~2)]
   7. kd_unlock: [KD(lock(pair($1, pair($2, pair($3, pair($4, pair($5, ~0))))), ~2)), KU(~2)] --[]-> [KD(pair($1, pair($2, pair($3, pair($4, pair($5, ~0))))))]
   8. kd_snd: [KD(pair($1, pair($2, pair($3, pair($4, pair($5, ~0))))))] --[]-> [KD(pair($2, pair($3, pair($4, pair($5, ~0)))))]
   9. kd_snd: [KD(pair($2, pair($3, pair($4, pair($5, ~0)))))] --[]-> [KD(pair($3, pair($4, pair($5, ~0))))]
  10. kd_snd: [KD(pair($3, pair($4, pair($5, ~0))))] --[]-> [KD(pair($4, pair($5, ~0)))]
  11. kd_snd: [KD(pair($4, pair($5, ~0)))] --[]-> [KD(pair($5, ~0))]
  12. kd_snd: [KD(pair($5, ~0))] --[]-> [KD(~0)]
  13. coerce: [KD(~0)] --[KU(~0)]-> [KU(~0)]
  14. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
-/
#guard_msgs in
/-- **`certify` finds the attack on `leaked_secret`**: the attacker receives the key and the
locked tuple, unlocks it and takes the second projection five times.  The search reaches it
through one chain of those six steps. -/
example : Lemmas.leaked_secret := by
  certify

/-- **`leaked_secret` is false**: `certify` proves the negation by that trace, which the kernel
checks. -/
theorem leaked_secret_false : ¬ Lemmas.leaked_secret := by
  certify

end ChainNested

/-! ## In Lean's context -/

/-- **A chain orders its two ends**, as a realized leaf states it. -/
example {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {nv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    {s t : TimeMetaId} {k l : Nat} (h : Leaf.realC registry dt nv iv π (.chain s k t l)) :
    iv s < iv t := by
  simp only [Leaf.realC] at h
  grind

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
frame (`tamalean.check "framed"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

-- The two proofs of `secret` by `certify` go through the soundness of the checker over
-- non-redundant traces, with the model's graph sources; the two by `check` without the
-- table, an empty list of graph sources, through the one without graph sources; and the proof of
-- `got_origin` through the one over every trace alone.
run_meta do
  for thm in [``ChainWrapped.secret_certified, ``ChainAenc.secret_certified] do
    let consts ← proofConstants thm
    unless (withFramed ``checkLeafPlan_sound_graph).any consts.contains do
      throwError "the proof of {thm} does not mention checkLeafPlan_sound_graph"
  for thm in [``ChainWrapped.secret, ``ChainAenc.secret] do
    let consts ← proofConstants thm
    unless (withFramed ``checkLeafPlan_sound).any consts.contains do
      throwError "the proof of {thm} does not mention checkLeafPlan_sound"
  let consts ← proofConstants ``ChainOrigin.got_origin
  unless (withFramed ``checkLeafPlan_sound_all).any consts.contains do
    throwError "the proof of got_origin does not mention checkLeafPlan_sound_all"
  for c in [``checkLeafPlan_sound, ``ModuloTheory.holds_iff_holdsNonRedundant] do
    if (withFramed c).any consts.contains then
      throwError "the proof of got_origin mentions {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``ChainWrapped.secret, ``ChainAenc.secret, ``ChainOrigin.got_origin,
      ``ChainNested.secret_certified, ``ChainNested.leaked_secret_false,
      ``Tamalean.Metatheory.deconPath_of_premise, ``Tamalean.Metatheory.DeconPath.snoc,
      ``Tamalean.Metatheory.Witness.deconPath_of_pathB,
      ``Tamalean.Engine.Refutation.Checker.Constraint.holds_of_holdsB,
      ``Tamalean.Metatheory.Refutation.Checker.stepRecord_holds,
      ``Tamalean.Metatheory.Refutation.Checker.unifyParts_sound,
      ``Tamalean.Metatheory.Refutation.Checker.kdPremiseBranch_extends,
      ``Tamalean.Metatheory.Refutation.Checker.chainStepAtBranches_extends,
      ``Tamalean.Metatheory.Refutation.Checker.checkChainStepAtReduction_sound,
      ``Tamalean.Metatheory.Refutation.Checker.solvePremise_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound,
      ``Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_all,
      ``Tamalean.Metatheory.Builtin.evidence_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Metatheory.deconPath_of_premise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deconPath_of_premise

/--
info: 'Tamalean.Metatheory.Refutation.Checker.kdPremiseBranch_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kdPremiseBranch_extends

/--
info: 'Tamalean.Metatheory.Refutation.Checker.chainStepAtBranches_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chainStepAtBranches_extends

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkChainStepAtReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkChainStepAtReduction_sound

/--
info: 'Tamalean.Test.Checker.Chains.ChainWrapped.secret' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ChainWrapped.secret

/--
info: 'Tamalean.Test.Checker.Chains.ChainAenc.secret' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ChainAenc.secret

end Tamalean.Test.Checker.Chains
