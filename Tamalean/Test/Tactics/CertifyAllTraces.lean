module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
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
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties

/-!
# `certify_all_traces`: a lemma proved over every trace

`certify` searches and checks over the traces the model's redundancy criteria keep, and takes a
lemma over every trace there through the bridge.  `certify_all_traces` proves a lemma over every
trace without the bridge and without the criteria: its search runs with no criteria, and the
kernel checks its plan, with an explicit leaf for every case, with the data of no criteria
(`checkLeafPlan_sound_all`); its leaves are closed in Lean's context.  It is there for a lemma the bridge
does not apply to, such as one that mentions `KU`.  Such a lemma is stated explicitly against the
registry's attacker (`ModuloTheory.Holds registry (tamarinFormula …)`): the bridge from the full
attacker, against which `tamarinProperty` states a lemma, does not take `KU` either.  What is
checked here, on MinimalPSK:

* a lemma that mentions `KU`, proved over every trace of the registry's attacker, modulo the
  equations and over normalized traces, and what its proof goes through;
* a lemma against the full attacker, which the tactic takes to the registry's attacker through
  the bridge, and proves there over every trace;
* that the tactic only proves: an exists-trace lemma, the negation of a lemma and a statement
  over non-redundant traces are refused, with a pointer to `certify`.

Its report on a lemma that is probably false, which points back to `certify`, is in
`Tamalean/Test/Redundancy/Merges.lean`.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.CertifyAllTraces

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig

/-! ## A lemma that mentions `KU` -/

/-- A first-message payload the attacker knows as a pair: he built it from the nonce, or took it
out of an initiator's first message.  Over every trace of the registry's attacker, modulo the
equations. -/
theorem first_payload_pair :
    ModuloTheory.Holds registry (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  certify_all_traces

/-- The same over every normalized trace (`TraceFormula.Holds`). -/
theorem first_payload_pair_normalized :
    (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) :
      TraceFormula S).Holds registry := by
  certify_all_traces

/-- A lemma the bridge to non-redundant traces applies to is proved over every trace all the
same, without it.  It is stated against the full attacker, as `tamarinProperty` states a lemma:
the tactic takes it to the registry's attacker through the bridge from the full one. -/
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify_all_traces

/-! ### What the proofs go through

The plan checker over every trace, and neither the bridge to non-redundant traces nor the
criteria; for the lemma against the full attacker, the bridge from it. -/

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
  for thm in [``first_payload_pair, ``first_payload_pair_normalized, ``running_implies_fresh] do
    let consts ← proofConstants thm
    unless consts.contains ``checkLeafPlan_sound_all ||
        consts.contains ``checkLeafPlan_sound_all_graph do
      throwError "the proof of {thm} does not mention checkLeafPlan_sound_all"
    for c in [``RedundancyCriteria.NonRedundant, ``checkLeafPlan_sound, ``checkLeafPlan_sound_graph,
        ``ModuloTheory.holds_iff_holdsNonRedundant, ``RedundancyCriteria.holds_iff] do
      if consts.contains c then throwError "the proof of {thm} mentions {c}"
  unless (← proofConstants ``running_implies_fresh).contains
      ``ModuloTheory.holds_withDestructorConstructions_iff do
    throwError "the lemma against the full attacker is not taken through the bridge from it"

/--
info: 'Tamalean.Test.Tactics.CertifyAllTraces.first_payload_pair' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms first_payload_pair

/--
info: 'Tamalean.Test.Tactics.CertifyAllTraces.first_payload_pair_normalized' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_payload_pair_normalized

/-! ## It only proves

A goal that a trace proves, and a statement over non-redundant traces, are `certify`'s. -/

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is an exists-trace lemma, which a trace proves: use `certify`
-/
#guard_msgs in
example : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify_all_traces

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is the negation of a lemma, which a trace proves: use `certify`
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker.  An attack on it there is
-- one against the full attacker too, by the inclusion (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ¬ (ModuloTheory.Holds registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j)) := by
  certify_all_traces

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is stated over non-redundant traces: use `certify`
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify_all_traces

/--
error: certify_all_traces: this tactic proves an all-traces lemma over every trace
(`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) and nothing else, and this goal
is stated over non-redundant traces: use `certify`
-/
#guard_msgs in
example : ModuloTheory.SatNonRedundant registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify_all_traces

end Tamalean.Test.Tactics.CertifyAllTraces
