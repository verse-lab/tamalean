module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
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
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties

/-!
# Attack extraction: traces built from the leaves of a failed search

When the search of `certify` fails, it ends in leaves it could not close.  `certify` builds a
trace from the first leaf it stopped at for want of a move, not of fuel (`SolvedForm.build`), and
from no other, and a trace is an attack once the kernel
has run the witness check on it (`Witness.check`, as the tactic `witness` does).  This file pins
down, on MinimalPSK:

* **attacks on false lemmas**, printed by `certify`: an initiator starts a run no responder
  commits to, and, over non-redundant traces, the attacker knows a name he never sends;
* **the negations of those lemmas**, proved by bare `certify`, and **exists-trace lemmas**, proved
  by bare `certify`: no witness is written out, and the proofs use no axiom beyond Lean's.  The
  trace is searched for over non-redundant traces, and is a trace: so the negation of a lemma
  that mentions `KU` is proved over every trace too;
* **the same goals over non-redundant traces** (`SatNonRedundant`, `¬ HoldsNonRedundant`), where
  the kernel also evaluates the redundancy criteria on the trace;
* **what `certify` says when there is no trace**: the lemma holds, or holds over non-redundant
  traces, which for a formula with `KU` says nothing about every trace, or the search gives no
  trace;
* **the leaves in which two steps take one fresh name**.  The search identifies two such steps as
  soon as both are there (`Search.collisionMoves`), so an open leaf has one step for them, and a
  trace can be built from it.  Nonce secrecy without its escape (`DeadEnds.lean`) has the key
  registered for the responder and for the reveal, and in `minimal.spthy`'s `executable` the
  initiator and the responder each chase their `!Psk`: bare `certify` prints the attack on the
  first, and proves the second by the 17-step happy path.

The redundancy criteria on a witness (`Witness.nonRedundantB`), which the kernel evaluates for an
attack on a lemma over non-redundant traces, are tested in
`Tamalean/Test/Redundancy/NonRedundantWitness.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Search.AttackExtraction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK

/-! ## Attacks, printed

An initiator starts a run, and no responder commits to it; the same lemma stated over the model's
non-redundant traces has the same attack, which must then pass the redundancy criteria too, and
the kernel checks that it does.  The attacker knows a name of his own, which he never sends: that
lemma mentions `KU`, so `certify` takes it stated over non-redundant traces (it refuses the lemma
over every trace, which the bridge does not take there; its negation is proved below). -/

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (2 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. gen_fresh: [Fr(~0)] --[KU(~0)]-> [KU(~0)]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : model.Holds (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
    ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-! ## The negation of a lemma, and exists-trace lemmas, by bare `certify` -/

-- A lemma on `KU`: stated explicitly against the registry's attacker, since the tactics refuse
-- it against the textbook attacker.
theorem attacker_name_not_sent :
    ¬ (ModuloTheory.Holds registry
      (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j)) := by
  certify

theorem initiator_alone :
    ¬ model.Holds (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-- Some initiator generates a nonce: `exists-trace "Ex n #i. Fresh(n) @ i"`. -/
theorem initiator_starts : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-- The same in the checker's semantics (`TraceFormula.Sat`). -/
example : TraceFormula.Sat registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-! ### A formula named by a definition

A lemma's formula may be a definition (`def`, which `simp` and `whnfR` do not unfold) rather
than a literal or an `abbrev`, and its patterns may be definitions too.  `certify` unfolds them
before it reads the goal (`unfoldFormulaDefinitions`), for an exists-trace lemma and for a lemma
over every trace alike. -/

/-- The nonce of `startedFormula`, a named pattern. -/
def startedNonce : protocolSig.GTermPattern := .metaVar ⟨0⟩

/-- `initiator_starts`'s formula, named. -/
def startedFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [startedNonce]) ⟨0⟩))

theorem initiator_starts_named : ModuloTheory.Sat registry startedFormula := by
  certify

/-- `running_implies_fresh`'s formula, named. -/
def runningFreshFormula : TraceFormula protocolSig :=
  tamarinFormula All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j

theorem running_implies_fresh_named : ModuloTheory.Holds registry runningFreshFormula := by
  certify

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_starts_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initiator_starts_named

/--
info: 'Tamalean.Test.Search.AttackExtraction.running_implies_fresh_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms running_implies_fresh_named

/--
info: 'Tamalean.Test.Search.AttackExtraction.attacker_name_not_sent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attacker_name_not_sent

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_alone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms initiator_alone

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_starts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms initiator_starts

/-! ## The same goals over non-redundant traces

Stated over the traces the model's criteria keep (`ModuloTheory.SatNonRedundant`,
`¬ ModuloTheory.HoldsNonRedundant`), such a goal needs a trace that the criteria keep.  The
search asks its leaves for one, and the kernel evaluates the built-in criteria on it
(`Witness.nonRedundantB`) next to the witness check.  A lemma that mentions `KU` is among them:
over non-redundant traces it is no special case. -/

/-- Some initiator generates a nonce, on a trace the model's criteria keep. -/
theorem initiator_starts_nonRedundant : ModuloTheory.SatNonRedundant registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-- The same with the criteria written out (`TraceFormula.SatNonRedundant registry R φ`). -/
example : TraceFormula.SatNonRedundant registry HasRedundancyCriteria.criteria
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

theorem initiator_alone_nonRedundant :
    ¬ ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

theorem attacker_name_not_sent_nonRedundant :
    ¬ ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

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

-- The proofs are the two theorems on a checked witness whose trace the criteria keep, with the
-- soundness of the criteria's check on a witness.
run_meta do
  for (thm, closer) in [(``initiator_starts_nonRedundant, ``Witness.satNonRedundant_of_check),
      (``initiator_alone_nonRedundant, ``Witness.not_holdsNonRedundant_of_check),
      (``attacker_name_not_sent_nonRedundant, ``Witness.not_holdsNonRedundant_of_check)] do
    let consts ← proofConstants thm
    for c in [closer, ``Builtin.nonRedundant_of_nonRedundantB] do
      unless consts.contains c do throwError "the proof of {thm} does not mention {c}"

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_starts_nonRedundant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initiator_starts_nonRedundant

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_alone_nonRedundant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initiator_alone_nonRedundant

/--
info: 'Tamalean.Test.Search.AttackExtraction.attacker_name_not_sent_nonRedundant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attacker_name_not_sent_nonRedundant

/-! ## No trace

A lemma that holds has no attack, and a formula no trace satisfies has no witness: the search
proves the opposite lemma, and `certify` says so.  The search is over non-redundant traces.  For
a formula the bridge applies to, that settles every trace.  For one that mentions `KU` it does
not, and the report says so: a `KU` is logged once on a non-redundant trace, and twice on the
trace with two `pub` steps for one name, which `witness` takes. -/

/--
error: certify: no non-redundant trace violates the lemma: the search found a proof of it over
non-redundant traces.  That says nothing about every trace: the bridge to non-redundant traces does
not apply (its formula mentions `KU`), so a redundant trace may still violate the lemma.  A trace
can be supplied with `witness w`.
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker, since the tactics refuse
-- it against the textbook attacker.
example : ¬ (ModuloTheory.Holds registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j)) := by
  certify

/-!
Stated over non-redundant traces, the same goal is false, and `certify` says that the lemma
holds there.
-/

/--
error: certify: the lemma holds over non-redundant traces: the search found a proof of it, so no
non-redundant trace violates it
-/
#guard_msgs in
example : ¬ ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify

/--
error: certify: no non-redundant trace satisfies the formula: the search found a proof of its
negation over non-redundant traces
-/
#guard_msgs in
example : ModuloTheory.SatNonRedundant registry
    (.exT ⟨0⟩ (.and (.action (.ProtoAction .Finish []) ⟨0⟩)
      (.neg (.action (.ProtoAction .Finish []) ⟨0⟩)))) := by
  certify

/-- The attack that needs a redundant trace, by hand. -/
-- A lemma on `KU`: stated explicitly against the registry's attacker, since the tactics refuse
-- it against the textbook attacker.
theorem ku_logged_twice :
    ¬ (ModuloTheory.Holds registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j)) := by
  witness Witness.ofNamed registry [("pub", [.const "A"]), ("pub", [.const "A"])]

/--
error: certify: the lemma holds against the textbook attacker: the search found a proof of it
against the registry's attacker, which the bridge from the textbook attacker carries over, so no
trace violates it
-/
#guard_msgs in
example : ¬ model.Holds (tamarinFormula All A B k #i. Register(A, B, k) @ #i
    ==> Ex #j. Register(A, B, k) @ #j) := by
  certify

/--
error: certify: no trace satisfies the formula: the search found a proof of its negation
-/
#guard_msgs in
example : ModuloTheory.Sat registry
    (.exT ⟨0⟩ (.and (.action (.ProtoAction .Finish []) ⟨0⟩)
      (.neg (.action (.ProtoAction .Finish []) ⟨0⟩)))) := by
  certify

/-! ## A witness the search does not reach

When the search gives no trace, its report says why.  Here the fuel bound of 3 stops the search
for `minimal.spthy`'s `executable` before the attacker's knowledge of the reply the initiator
receives is explained (the initiator's state, its setup and its key are one case of the table of
premise goals): every leaf ran out of fuel, so no trace is built from any, and the report says
that the search ran out of fuel. -/

/--
error: certify: no witness trace: the search for a proof of the formula's negation failed and gave no trace.  Its report:
out of fuel: this path used up the fuel bound of 3 proof steps; the search's next move there: `origin KU` — the step that emitted KU(senc(pair($2, h(~?4)), ~?3))
  raise it (`certify 6`) or continue by hand
  the leaf is not solved: attacker facts: nothing explains KU(senc(pair($2, h(~?4)), ~?3)), needed at #4: no step of the leaf concludes it, and no source case solved it
path from the goal (3 steps):
  1. open the witness of (∃#0. Finish() @ #0) → Finish() @ #1
  2. `origin Finish` — the step that emitted Finish() → a2Receive at #1
  3. `chase St_I_1` — case-split the sources of St_I_1($?0, ~?1, $?2, ~?3, ~?4) → registerPsk at #12
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #5  KU(senc(pair($2, h(~?4)), ~?3))
    ⤷ before #4  [KU(senc(pair($2, h(~?4)), ~?3))]
■ #9  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #6  [Fr(~?4)]
■ #11  fr
    actions:  FreshBuiltin(~?1)
    ⤷ before #10  [Fr(~?1)]
■ #13  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #12  [Fr(~?3)]
■ #4  isend
    consumes: KU(senc(pair($2, h(~?4)), ~?3))
    actions:  K(senc(pair($2, h(~?4)), ~?3))
    ⤷ before #1  [In(senc(pair($2, h(~?4)), ~?3))]
■ #12  registerPsk
    consumes: Fr(~?3)
    actions:  Register($?0, $?2, ~?3)
    ⤷ before #10  [Psk($?0, $?2, ~?3)]
■ #10  initA
    consumes: Fr(~?1), Psk($?0, $?2, ~?3)
    ⤷ before #6  [Setup_I($?0, ~?1, $?2, ~?3)]
■ #6  i1Send
    consumes: Setup_I($?0, ~?1, $?2, ~?3), Fr(~?4)
    actions:  Running($R, $I, pair(pair($?0, $?2), ~?4)), Fresh(~?4)
    ⤷ before #1  [St_I_1($?0, ~?1, $?2, ~?3, ~?4)]
■ #1  a2Receive
    consumes: St_I_1($?0, ~?1, $?2, ~?3, ~?4), In(senc(pair($2, h(~?4)), ~?3))
    actions:  Finish(), Secret($?0, $?2, ~?4), Commit($I, $R, pair(pair($?0, $?2), ~?4)), Honest($?0), Honest($?2)
constraints: (∃#0. Finish() @ #0); ⊤
(supply the trace by hand with `witness w`.)
-/
#guard_msgs in
example : ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify 3

/-! ## Two steps that take one fresh name

Nonce secrecy without its escape (`DeadEnds.lean`): the key is registered for the responder, for
the initiator and for the reveal, and the search identifies each `registerPsk` step with the
first when it appears.  The leaf then gives the attack: an initiator sends its nonce under the
key, the key is revealed, the attacker passes the ciphertext on to the responder, who claims the
nonce secret, and the attacker decrypts it.  The key's reveal comes before the steps that the
decryption's source case records (`SolvedForm.derivationEdges`). -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (20 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~14)]-> [Fr(~14)]
   1. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
   2. registerPsk: [Fr(~6)] --[Register($B', $A', ~6)]-> [Psk($B', $A', ~6)]
   3. fr: [] --[FreshBuiltin(~11)]-> [Fr(~11)]
   4. initA: [Fr(~11), Psk($B', $A', ~6)] --[]-> [Setup_I($B', ~11, $A', ~6)]
   5. i1Send: [Setup_I($B', ~11, $A', ~6), Fr(~14)] --[Running($R, $I, pair(pair($B', $A'), ~14)), Fresh(~14)]-> [St_I_1($B', ~11, $A', ~6, ~14), Out(senc(pair($1, ~14), ~6))]
   6. irecv: [Out(senc(pair($1, ~14), ~6))] --[]-> [KD(senc(pair($1, ~14), ~6))]
   7. coerce: [KD(senc(pair($1, ~14), ~6))] --[KU(senc(pair($1, ~14), ~6))]-> [KU(senc(pair($1, ~14), ~6))]
   8. isend: [KU(senc(pair($1, ~14), ~6))] --[K(senc(pair($1, ~14), ~6))]-> [In(senc(pair($1, ~14), ~6))]
   9. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  10. initB: [Fr(~4), Psk($B', $A', ~6)] --[]-> [Setup_R($A', ~4, $B', ~6)]
  11. r1Receive: [Setup_R($A', ~4, $B', ~6), In(senc(pair($1, ~14), ~6))] --[]-> [St_R_1($A', ~4, $B', ~6, ~14)]
  12. b2Send: [St_R_1($A', ~4, $B', ~6, ~14)] --[Secret($A', $B', ~14), Running($I, $R, pair(pair($B', $A'), ~14)), Commit($R, $I, pair(pair($B', $A'), ~14)), Honest($A'), Honest($B')]-> [St_R_2($A', ~4, $B', ~6, ~14), Out(senc(pair($2, h(~14)), ~6))]
  13. revealPsk: [Psk($B', $A', ~6)] --[Reveal($B'), Reveal($A')]-> [Out(~6)]
  14. irecv: [Out(~6)] --[]-> [KD(~6)]
  15. coerce: [KD(~6)] --[KU(~6)]-> [KU(~6)]
  16. kd_sdec: [KD(senc(pair($1, ~14), ~6)), KU(~6)] --[]-> [KD(pair($1, ~14))]
  17. kd_snd: [KD(pair($1, ~14))] --[]-> [KD(~14)]
  18. coerce: [KD(~14)] --[KU(~14)]-> [KU(~14)]
  19. isend: [KU(~14)] --[K(~14)]-> [In(~14)]
-/
#guard_msgs in
example : model.Holds
    (tamarinFormula All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify

theorem nonce_not_secret_without_escape :
    ¬ model.Holds
      (tamarinFormula All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify

/-- `minimal.spthy`'s `executable`.  The initiator and the responder each chase their `!Psk`, and
the responder's input leads back to the initiator's send: the two `registerPsk` steps, and then
the two `i1Send` steps, are identified, and the leaf gives the happy path. -/
theorem executable :
    ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/--
info: 'Tamalean.Test.Search.AttackExtraction.nonce_not_secret_without_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_not_secret_without_escape

/--
info: 'Tamalean.Test.Search.AttackExtraction.executable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms executable

end Tamalean.Test.Search.AttackExtraction
