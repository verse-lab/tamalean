module

public import Tamalean.Examples.Minimal
public import Tamalean.Examples.DH
public import Tamalean.Examples.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory
public import Tamalean.Test.DSL.Equalities
public import Tamalean.Test.Spthy.SpthyReader
public import Tamalean.Test.Spthy.DeepDestructors
meta import Tamalean.Examples.Minimal
meta import Tamalean.Examples.DH
meta import Tamalean.Examples.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Test.DSL.Equalities
meta import Tamalean.Test.Spthy.SpthyReader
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
import all Tamalean.Examples.DH
import all Tamalean.Examples.DH.Lemmas
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.DH.Modulo
import all Tamalean.Examples.DH.Types
import all Tamalean.Examples.Minimal
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.ExampleTraces
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Examples.Minimal.SpthyLemmas
import all Tamalean.Examples.Minimal.TacticShowcase
import all Tamalean.Examples.Xor
import all Tamalean.Examples.Xor.AgreementTag
import all Tamalean.Examples.Xor.Carrier
import all Tamalean.Examples.Xor.ExposureLaw
import all Tamalean.Examples.Xor.FreshOrigin
import all Tamalean.Examples.Xor.Lemmas
import all Tamalean.Examples.Xor.Model
import all Tamalean.Examples.Xor.Properties
import all Tamalean.Examples.Xor.Secrecy
import all Tamalean.Examples.Xor.Traces
import all Tamalean.Test.DSL.Equalities
import all Tamalean.Test.Reuse.Lemmas
import all Tamalean.Test.Spthy.DeepDestructors
import all Tamalean.Test.Spthy.MinimalSpthy
import all Tamalean.Test.Spthy.SpthyReader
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
# Time points guarded by equalities

Tamarin's guarded fragment (`formulaToGuarded`, `Theory/Constraint/System/Guarded.hs`) reads a block
of quantifiers of one kind at once, and guards a variable of the block by an action among its
guard's atoms, or by an equality among them whose other side has no variable of the block that is
still unguarded: the actions first, then the equalities once each, in order.  A variable bound
outside the block counts as guarded.  The bridges to non-redundant traces and from the textbook
attacker guard time points the same way (`NNFFormula.timeGuarded`, in `TraceFormula.bridgeableB` and
`TraceFormula.stuckInvariantB`), and so does the property DSL for a lemma's `All` prefix
(`checkGuarded`, through the same `remainingUnguarded`).

Each formula below was added as a lemma to `minimal.spthy` and checked with Tamarin 1.10.0's
wellformedness check; the bridges' verdicts on time points are Tamarin's:

| formula (on MinimalPSK)                                          | Tamarin | before | now |
|------------------------------------------------------------------|---------|--------|-----|
| `All A B s #i #j. Secret(A,B,s)@i & #j = #i ==> Honest(A)@j`     | accepts | no     | yes |
| `Ex A B s #i #j. Secret(A,B,s)@i & #j = #i & not Reveal(A)@j`    | accepts | no     | yes |
| `All A B s #i. Secret(A,B,s)@i ==> Ex #j. #j = #i & Honest(A)@j` | accepts | yes    | yes |
| `All A B s #i. Secret(A,B,s)@i ==> (All #j. #j = #i ==> Honest(A)@j)` | accepts | no | yes |
| `All A B s #i #j. #j = #i & Secret(A,B,s)@i ==> Honest(A)@j`     | accepts | no     | yes |
| `All A B s #i #j #k. Secret(A,B,s)@i & #j = #i & #k = #j ==> …`  | accepts | no     | yes |
| `All A B s #i #j #k. Secret(A,B,s)@i & #j = #k ==> Honest(A)@j`  | rejects | no     | no  |
| `All A B s #i #j. Secret(A,B,s)@i & #j < #i ==> Honest(A)@j`     | rejects | no     | no  |
| `All A B s #i #j #k. Secret(A,B,s)@i & #k = #j & #j = #i ==> …`  | rejects | no     | no  |
| `All A B s #i #j. Secret(A,B,s)@i & not (#j = #i) ==> …`         | rejects | no     | no  |
| `All A B s #i #j. Secret(A,B,s)@i & (#j = #i | #j < #i) ==> …`   | rejects | no     | no  |
| `Ex A B s #i #j #k. Secret(A,B,s)@i & #j = #k`                   | rejects | no     | no  |

The equalities are read once, in order, as Tamarin reads them: `#k = #j & #j = #i` leaves `#k`
unguarded, since `#j` is not guarded yet when `#k = #j` is read.  Lemmas of the accepted shapes
are proved by `certify`, through the bridge to non-redundant traces; the rejected ones are
refused by it, and the DSL rejects those it can write.  A false lemma of an accepted shape is
refuted by an attack, and an exists-trace lemma proved by a witness, whose check decides a time
point an equality guards (`TraceEval.posTimeGuards`), in any order of the quantifiers.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.GuardedEqualities

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Secret(A, B, s) @ #i`, `Honest(A) @ #i` and `Reveal(A) @ #i`, with `A`, `B`, `s` the message
variables `0`, `1`, `2`. -/
private def secretAt (i : Nat) : TraceFormula S :=
  .action (.ProtoAction .Secret [mv 0, mv 1, mv 2]) ⟨i⟩
private def honestAt (i : Nat) : TraceFormula S := .action (.ProtoAction .Honest [mv 0]) ⟨i⟩
private def revealAt (i : Nat) : TraceFormula S := .action (.ProtoAction .Reveal [mv 0]) ⟨i⟩

/-- `All A B s #0 … #(n-1). body`, as the DSL writes a lemma's prefix. -/
private def allABs (n : Nat) (body : TraceFormula S) : TraceFormula S :=
  .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩
    ((List.range n).foldr (fun t φ => .allT ⟨t⟩ φ) body)))

/-! ## Accepted, as by Tamarin -/

/-- `secret_step_honest`: `#j` is guarded by its equality with `#i`, which `Secret` guards. -/
private def stepHonest : TraceFormula S :=
  tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j

example : stepHonest = allABs 2 (.imp (.and (secretAt 0) (.tEq ⟨1⟩ ⟨0⟩)) (honestAt 1)) := rfl
example : stepHonest.bridgeableB = true := by decide
example : stepHonest.stuckInvariantB = true := by decide

/-- No action guards `#j`: the check by actions alone (`negGuard`) does not guard it, the block's
guard does (`negBlockGuards`). -/
example : ((NNFFormula.or (.or (.atom false (.action (.ProtoAction .Secret [mv 0, mv 1, mv 2]) ⟨0⟩))
      (.atom false (.tEq ⟨1⟩ ⟨0⟩))) (.atom true (.action (.ProtoAction .Honest [mv 0]) ⟨1⟩)) :
      NNFFormula S).negGuard ⟨1⟩, (stepHonest.toNNF true).timeGuarded) = (false, true) := by
  decide

theorem secret_step_honest :
    model.Holds
      (tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j) := by
  certify

set_option maxHeartbeats 1000000 in
/-- An exists-trace lemma: `Ex A B s #i #j. Secret(A, B, s) @ #i & #j = #i & Honest(A) @ #j`. -/
theorem step_honest_exists : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.and (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.tEq ⟨1⟩ ⟨0⟩)) (.action (.ProtoAction .Honest [.metaVar ⟨0⟩]) ⟨1⟩))))))) := by
  certify

/-- Through the bridge, its witness becomes one the model's criteria keep. -/
example : ModuloTheory.SatNonRedundant registry
    (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.and (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.tEq ⟨1⟩ ⟨0⟩)) (.action (.ProtoAction .Honest [.metaVar ⟨0⟩]) ⟨1⟩))))))) :=
  (ModuloTheory.sat_iff_satNonRedundant (by decide)).mp step_honest_exists

/-- `Ex A B s #i #j. Secret(A, B, s) @ #i & #j = #i & not (Reveal(A) @ #j)`: a secret step that
logs no reveal of `A`, where only the equality guards `#j`.  It is bridgeable, so a witness over
every trace is one over the non-redundant traces. -/
private def stepUnrevealed : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
    (.and (.and (secretAt 0) (.tEq ⟨1⟩ ⟨0⟩)) (.neg (revealAt 1)))))))

example : stepUnrevealed.bridgeableB = true := by decide

example : ModuloTheory.Sat registry stepUnrevealed ↔
    ModuloTheory.SatNonRedundant registry stepUnrevealed :=
  ModuloTheory.sat_iff_satNonRedundant (by decide)

/-- `certify` finds its witness: the evaluator that checks a witness decides `∃ #j` from the
equality with `#i` (`TraceEval.posTimeGuards`). -/
theorem step_unrevealed_exists : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.and (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.tEq ⟨1⟩ ⟨0⟩)) (.neg (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨1⟩)))))))) := by
  certify

example : ModuloTheory.Sat registry stepUnrevealed := step_unrevealed_exists

/-- A time point bound further out counts as guarded: `#j`, guarded here by its action too. -/
theorem secret_honest_later :
    model.Holds (tamarinFormula
      All A B s #i. Secret(A, B, s) @ #i ==> Ex #j. #j = #i & Honest(A) @ #j) := by
  certify

/-- The same with `#j` guarded by its equality with `#i`, bound further out, alone.  The search
opens the negated consequent's `#j`, equal to `#i`, and renames the witness's slot to `#i`
(`substituteSlot`), as Tamarin substitutes `#j` by `#i`; the record of the opened existential is
renamed with it, so the existential stays opened.  The leaf has `¬ Honest(A) @ #i` next to the
step at `#i`, which logs `Honest(A)`, and the syntactic closer closes it. -/
example : (tamarinFormula
    All A B s #i. Secret(A, B, s) @ #i ==> (All #j. #j = #i ==> Honest(A) @ #j) :
    TraceFormula S).bridgeableB = true := by decide

theorem secret_honest_all_eq :
    model.Holds (tamarinFormula
      All A B s #i. Secret(A, B, s) @ #i ==> (All #j. #j = #i ==> Honest(A) @ #j)) := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 5 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: openExistsFormula 1, solveAction 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example :
    model.Holds (tamarinFormula
      All A B s #i. Secret(A, B, s) @ #i ==> (All #j. #j = #i ==> Honest(A) @ #j)) := by
  certify

/-- The order of the guard's atoms does not matter between actions and equalities: the actions
are read first. -/
theorem secret_step_honest_eq_first :
    model.Holds
      (tamarinFormula All A B s #i #j. #j = #i & Secret(A, B, s) @ #i ==> Honest(A) @ #j) := by
  certify

/-- A chain of equalities, in an order that reads each after the time point it rests on. -/
example : (tamarinFormula
    All A B s #i #j #k. Secret(A, B, s) @ #i & #j = #i & #k = #j ==> Honest(A) @ #k :
    TraceFormula S).bridgeableB = true := by decide

/-- Either side of an equality may be the guarded one. -/
example : (tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #i = #j ==> Honest(A) @ #j :
    TraceFormula S).bridgeableB = true := by decide

/-! ## Rejected, as by Tamarin -/

/-- `All A B s #i #j #k. Secret(A, B, s) @ #i & #j = #k ==> Honest(A) @ #j`: an equality between
two unguarded time points guards neither. -/
private def eqUnguarded : TraceFormula S :=
  allABs 3 (.imp (.and (secretAt 0) (.tEq ⟨1⟩ ⟨2⟩)) (honestAt 1))

/-- `All A B s #i #j. Secret(A, B, s) @ #i & #j < #i ==> Honest(A) @ #j`: an ordering is no
guard. -/
private def lessOnly : TraceFormula S :=
  allABs 2 (.imp (.and (secretAt 0) (.tLt ⟨1⟩ ⟨0⟩)) (honestAt 1))

/-- `#k = #j & #j = #i`: when `#k = #j` is read, neither side is guarded yet. -/
private def chainOutOfOrder : TraceFormula S :=
  allABs 3 (.imp (.and (.and (secretAt 0) (.tEq ⟨2⟩ ⟨1⟩)) (.tEq ⟨1⟩ ⟨0⟩)) (honestAt 2))

/-- A negated equality is no guard. -/
private def negatedEq : TraceFormula S :=
  allABs 2 (.imp (.and (secretAt 0) (.neg (.tEq ⟨1⟩ ⟨0⟩))) (honestAt 1))

/-- An equality under a disjunction is no guard. -/
private def eqInDisjunction : TraceFormula S :=
  allABs 2 (.imp (.and (secretAt 0) (.or (.tEq ⟨1⟩ ⟨0⟩) (.tLt ⟨1⟩ ⟨0⟩))) (honestAt 1))

/-- `Ex A B s #i #j #k. Secret(A, B, s) @ #i & #j = #k`. -/
private def exEqUnguarded : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩ (.exT ⟨2⟩
    (.and (secretAt 0) (.tEq ⟨1⟩ ⟨2⟩)))))))

example : [eqUnguarded, lessOnly, chainOutOfOrder, negatedEq, eqInDisjunction,
    exEqUnguarded].map (·.bridgeableB) = [false, false, false, false, false, false] := by decide

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula has a time point that no action or equality with a guarded time point
guards.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
example : ModuloTheory.Holds registry eqUnguarded := by
  certify

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula has a time point that no action or equality with a guarded time point
guards.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace,
with `certify_all_traces` or by hand from `refute_enter`, which enters it there.
-/
#guard_msgs in
example : ModuloTheory.Holds registry lessOnly := by
  certify

-- The DSL rejects them too, by the same rule.
/--
error: unguarded variable(s) #j, #k in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula
  All A B s #i #j #k. Secret(A, B, s) @ #i & #j = #k ==> Honest(A) @ #j

/--
error: unguarded variable(s) #k in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula
  All A B s #i #j #k. Secret(A, B, s) @ #i & #k = #j & #j = #i ==> Honest(A) @ #k

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_step_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_step_honest

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.step_honest_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_honest_exists

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.step_unrevealed_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_unrevealed_exists

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_honest_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_honest_later

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_step_honest_eq_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_step_honest_eq_first

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_honest_all_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_honest_all_eq

/-! ## The DSL and the bridges agree on time points, on the corpus

The property DSL applies Tamarin's rule to a lemma's `All` prefix (`checkGuarded`), and the
`.spthy` reader reads files Tamarin accepts.  Every lemma that the examples, the DSL's tests and
the reader's tests state by name, over every trace or exists-trace, is time-guarded in the
bridges' sense.  (A lemma that mentions `KU` is still not bridgeable.) -/

/-- The formula of a statement `ModuloTheory.Holds registry φ` or `ModuloTheory.Sat registry φ`, or
of a lemma of a model (`model.Holds φ`, `model.Sat φ`), or their negations, looking through
definitions. -/
private meta partial def statementFormula? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let e ← Lean.instantiateMVars e
  if e.hasLooseBVars then return none
  if e.isAppOfArity ``Not 1 then return ← statementFormula? e.appArg!
  if e.isAppOfArity ``ModuloTheory.Holds 5 || e.isAppOfArity ``ModuloTheory.Sat 5 ||
      e.isAppOfArity ``Model.Holds 3 || e.isAppOfArity ``Model.Sat 3 then
    return some e.appArg!
  match ← Lean.Meta.unfoldDefinition? e with
  | some e' => statementFormula? e'
  | none => return none

open Lean Meta in
run_meta do
  let env ← getEnv
  let scope := [`Tamalean.Examples, `Tamalean.Test.DSL, `Tamalean.Test.Spthy]
  let mut checked : Std.HashSet Expr := {}
  let mut unguarded : Array Name := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless scope.any (·.isPrefixOf mod) do continue
    for ci in data.constants do
      let n := ci.name
      let stmt? := match ci with
        | .thmInfo t => some t.type
        | .defnInfo d => if d.type.isProp then some d.value else none
        | _ => none
      let some stmt := stmt? | continue
      let some φ ← statementFormula? stmt | continue
      if checked.contains φ then continue
      checked := checked.insert φ
      let g ← mkAppM ``NNFFormula.timeGuarded #[← mkAppM ``TraceFormula.toNNF #[mkConst ``true, φ]]
      unless (← Refutation.Checker.kernelWhnf g).isConstOf ``true do unguarded := unguarded.push n
  unless unguarded.isEmpty do throwError "not time-guarded: {unguarded}"
  unless checked.size ≥ 40 do throwError "only {checked.size} formulas found"

/-! The bridges and the lemmas behind the widened check. -/

/--
info: 'Tamalean.Spec.TraceFormula.evalT_congr_kuFreeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.evalT_congr_kuFreeLabels

/--
info: 'Tamalean.Spec.TraceFormula.evalT_congr_renaming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.evalT_congr_renaming

/--
info: 'Tamalean.Spec.TraceFormula.bridgeableB_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.bridgeableB_neg

/--
info: 'Tamalean.Metatheory.RedundancyCriteria.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RedundancyCriteria.holds_iff

/--
info: 'Tamalean.Metatheory.RedundancyCriteria.sat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RedundancyCriteria.sat_iff

/--
info: 'Tamalean.Engine.ModuloTheory.holds_withDestructorConstructions_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ModuloTheory.holds_withDestructorConstructions_iff

/--
info: 'Tamalean.Metatheory.remainingUnguarded_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms remainingUnguarded_sound

/--
info: 'Tamalean.Engine.NNFFormula.evalT_of_negBlockGuards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NNFFormula.evalT_of_negBlockGuards

/--
info: 'Tamalean.Engine.NNFFormula.marked_of_posBlockGuards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NNFFormula.marked_of_posBlockGuards

/--
info: 'Tamalean.Spec.TraceFormula.timeGuardedIn_toNNF_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.timeGuardedIn_toNNF_not

end Tamalean.Test.Semantics.GuardedEqualities

/-! ## Attacks on a variable that only an equality guards

A false lemma whose negation has `∃ #j` guarded by `#j = #i` alone: the search ends at a solved
leaf, and the trace built from it is an attack only if the evaluator that checks it decides
`∃ #j`.  It does, from the equality: with `#i` bound further out, the position of `#i`; with `#i`
bound after `#j`, through `#i`'s action (`TraceEval.posTimeGuards`).  So does a universal that
only an equality guards, which the solved leaf keeps and the trace must satisfy
(`TraceEval.negTimeGuards`), and so does a message variable that only an equality with one bound
after it guards (`TraceEval.posGuards`, `negGuards`). -/

namespace Tamalean.Test.Semantics.GuardedEqualities

open Tamalean.Engine.Frontend

/-! Two rules, each with a fresh name and an action of its own. -/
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

end Tamalean.Test.Semantics.GuardedEqualities

namespace Tamalean.Test.Semantics.GuardedEqualities.TimeEq

open Tamalean.Metatheory Tamalean.Engine

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (2 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. RA: [Fr(~0)] --[Act(~0)]-> []
-/
#guard_msgs in
example : model.Holds (tamarinFormula All a #i #j. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  certify

theorem act_other :
    ¬ model.Holds (tamarinFormula All a #i #j. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  certify

/-- `#j` bound before `#i`: the equality guards `#j` through `#i`, which `Act` guards. -/
theorem act_other_reversed :
    ¬ model.Holds (tamarinFormula All a #j #i. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  certify

/-- A chain of equalities. -/
theorem act_other_chain :
    ¬ model.Holds
      (tamarinFormula All a #i #j #k. Act(a) @ #i & #j = #i & #k = #j ==> Other(a) @ #k) := by
  certify

/-- A universal that the solved leaf keeps, and that only an equality guards: the negation has
`∀ #j. ¬(#j = #i) ∨ Act(a) @ #j`, which the trace built from the leaf must satisfy. -/
theorem act_not_act :
    ¬ model.Holds
      (tamarinFormula All a #i. Act(a) @ #i ==> (Ex #j. #j = #i & not (Act(a) @ #j))) := by
  certify

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms act_other

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_reversed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_reversed

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_chain

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_not_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_not_act

/-! A message variable that only an equality with one bound after it guards: `∃x`, guarded by
`x = y`, where `y` is bound after `x` and `Act(y)` guards it, is decided through `y`
(`TraceEval.posGuards`), so the trace built from the solved leaf is an attack, in either order of
`x` and `y`. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (2 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. RA: [Fr(~0)] --[Act(~0)]-> []
-/
#guard_msgs in
example : model.Holds (tamarinFormula All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  certify

theorem act_other_msg_later :
    ¬ model.Holds (tamarinFormula All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  certify

theorem act_other_msg :
    ¬ model.Holds (tamarinFormula All y x #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  certify

/-- A chain of equalities, bound in reverse, and the other orientation. -/
theorem act_other_msg_chain :
    ¬ model.Holds (tamarinFormula All x z y #i. Act(y) @ #i & z = y & x = z ==> Other(x) @ #i) := by
  certify

theorem act_other_msg_reversed :
    ¬ model.Holds (tamarinFormula All x y #i. Act(y) @ #i & y = x ==> Other(x) @ #i) := by
  certify

/-- Through a pair: `x`'s candidates are `⟨y, y⟩` at each value `Act` admits for `y`. -/
theorem act_other_msg_pair :
    ¬ model.Holds (tamarinFormula All x y #i. Act(y) @ #i & x = ⟨y, y⟩ ==> Other(x) @ #i) := by
  certify

/-- A universal that the solved leaf keeps, and that only an equality with a variable bound after
it guards: the negation has `∀ y b #j. ¬ Other(b) @ #j ∨ y ≠ b`, which the trace built from the
leaf must satisfy (`TraceEval.negGuards`). -/
theorem act_other_exists :
    ¬ model.Holds
      (tamarinFormula All a #i. Act(a) @ #i ==> (Ex y b #j. Other(b) @ #j & y = b)) := by
  certify

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_msg_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_msg_later

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_exists

/-! What the evaluator leaves undecided: a quantifier with no guard, a lemma outside the scope
of the completeness statements, which asks the seed's existentials to be guarded as the evaluator
decides them (`SeedScope.guardedExistentials`, in `Tamalean/Metatheory/Search/Completeness.lean`).
This lemma, `All a #i. Act(a) @ #i ==> not (Ex y. not (Other(y) @ #i))`, which Tamarin's
wellformedness check rejects as unguarded, has no guard for `y`: its one leaf is solved and keeps
`∃y. ¬ Other(y) @ #i`, so the trace built from it is no attack, and the report says the leaf is
outside the scope.  It is written with the constructors, since `tamarinFormula` rejects it as
Tamarin does. -/

/--
warning: certify: this lemma is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∃ ?1. ¬Other(?1) @ #0`.
- it is not guarded as Tamarin asks of a lemma: no action or equation among the conjuncts after the block of quantifiers over `?1` guards `?1`.
- the witness evaluator reads no guard of `?1` in the existential `∃ ?1. ¬Other(?1) @ #0` of the lemma's negation: it needs an action in which `?1` occurs, or an equation whose other side is fixed further out.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the leaf has an existential without a guard the witness evaluator reads
attack extraction: the trace built from this leaf is no attack: the formula is outside the fragment the evaluator decides: the quantifier ∃?1 of (∃?1. ¬Other(?1) @ #0) is not decided: ?1 has no guard, an action of its body in which it occurs where normalization keeps it (not under a theory symbol), or an equation whose other side is fixed further out or guarded in turn
no leaf the search stopped at with no move left gives a trace that is accepted, and this is the first of them; on a model and a seed the completeness statements cover, the trace of such a leaf is accepted, so this goal lies outside them
this lemma is outside the completeness statements, as the warning before the search says: the witness evaluator does not decide its negation: it reads no guard of `?1` in `∃ ?1. ¬Other(?1) @ #0` (and 2 more, which the warning lists)
path from the goal (2 steps):
  1. open (∃?1. ¬Other(?1) @ #0) → ¬Other(?2) @ #0
  2. `origin Act` — the step that emitted Act(~?0) → RA at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #1  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0)]
■ #0  RA
    consumes: Fr(~?0)
    actions:  Act(~?0)
constraints: ¬Other(?2) @ #0; (∃?1. ¬Other(?1) @ #0)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide
<n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Act [.metaVar ⟨0⟩]) ⟨0⟩)
      (.neg (.exM .msg ⟨1⟩ (.neg (.action (.ProtoAction .Other [.metaVar ⟨1⟩]) ⟨0⟩))))))) := by
  certify

end Tamalean.Test.Semantics.GuardedEqualities.TimeEq
