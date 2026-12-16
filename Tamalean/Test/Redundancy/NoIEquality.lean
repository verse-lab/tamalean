module

public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Core.NonRedundant.TraceSurgery
public import Tamalean.Core.Proof.Checker.RedundancyPatternsSound
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Core
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Core.NonRedundant.TraceSurgery
meta import Tamalean.Core.Proof.Checker.RedundancyPatternsSound
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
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
import all Tamalean.Examples.Minimal.MinimalPSK

/-!
# A redundancy criterion end to end: no equality checks

The template for a criterion a model's author adds, a custom theory's say.  The attacker's
equality check `iequality` (`[KU x, KD x] --> []`) matters only for observational equivalence:
Tamarin adds it in diff mode alone.  So a trace-mode proof search may ignore traces that use it:
`noIEquality` is the criterion "no step fires `iequality`", and its redundancy elimination drops
those steps.

What its author proves is about traces only, from `TraceSurgery`:
* the step concludes nothing, so dropping it keeps a run a run
  (`GRuleRegistry.DetailedTraces.filter`);
* it logs nothing, so dropping it keeps `kuFreeLabels` (`GDetailedTrace.kuFreeLabels_filter`), and
  with them fresh-name uniqueness (`GRuleRegistry.ValidTrace.of_kuFreeLabels`);
* the elimination is a filter, so it establishes the criterion (`StepLocal.filter`) and keeps
  every earlier criterion that survives dropping steps;
* a context with an equality check (a node of `iequality`) is a forbidden pattern
  (`ForbiddenPattern.ofStep`), which the checker over non-redundant traces closes.

No formula appears: the bridge to the traces the criterion keeps is proved once, for every
criteria (`RedundancyCriteria.holds_iff`).

What is checked here, on MinimalPSK:
* the elimination on a concrete trace with an equality check, by `decide`: the check is gone, the
  other steps are unchanged and still replay, the labels are the same, and the result meets the
  criterion while the input does not;
* the model declaring the criterion on top of its built-in criteria (pairing, fresh names, the
  merges and deconstruction before construction), the composition obligation discharged because
  the built-in criteria survive dropping steps, and a bridgeable lemma refuted over the traces
  without coerced pairs, deconstructed messages without fresh names, repeated derivations,
  deconstruction after construction and equality checks, through the bridge for all criteria;
* a witness with an equality check turned into a non-redundant one by the elimination
  (`RedundancyCriteria.eliminate_witness`), the step a completeness argument over non-redundant
  traces takes to reach every trace;
* the criterion's pattern closing a leaf that the checker over every trace cannot close.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NoIEquality

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK

/- The criterion is this file's: the shape of its forbidden pattern is a function of this file,
which no library precompiles, so the searches here run it interpreted, which the check of the
test library refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false

section Criterion

variable {Sig : GProtocolSignature}

/-- The step fires the attacker's equality check. -/
def FiresIEquality (st : GStep Sig) : Prop := st.lawfulRule = AttackerRules.iequality Sig

/-- An equality check concludes nothing. -/
theorem not_mem_conclusion {st : GStep Sig} (h : FiresIEquality st) (f : GFact Sig) :
    f ∉ st.conclusion := by
  simp [FiresIEquality] at h
  simp [GStep.conclusion, h, AttackerRules.iequality]

/-- An equality check logs nothing. -/
theorem not_mem_label {st : GStep Sig} (h : FiresIEquality st) (a : GAction Sig) :
    a ∉ st.label := by
  simp [FiresIEquality] at h
  simp [GStep.label, h, AttackerRules.iequality]

/-- **The criterion "no equality checks"**, on top of earlier criteria `Pre` that survive dropping
steps. -/
def noIEquality (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Pre : GDetailedTrace Sig → Prop)
    (hPre : ∀ dt dt', List.Sublist dt' dt → Pre dt → Pre dt') : RedundancyStep registry Pre where
  criterion := StepLocal fun st => ¬ FiresIEquality st
  eliminate := List.filter fun st => st.lawfulRule != AttackerRules.iequality Sig
  labels dt _ _ := GDetailedTrace.kuFreeLabels_filter fun st _ hk a ha =>
    absurd ha (not_mem_label (by simpa [FiresIEquality] using hk) a)
  valid dt hv _ := hv.of_kuFreeLabels
    (hv.1.filter fun st _ hk f => not_mem_conclusion (by simpa [FiresIEquality] using hk) f)
    (GDetailedTrace.kuFreeLabels_filter fun st _ hk a ha =>
      absurd ha (not_mem_label (by simpa [FiresIEquality] using hk) a))
  establishes dt _ _ st hst := by
    simpa [FiresIEquality] using StepLocal.filter _ dt st hst
  preserves dt _ hpre := hPre _ _ List.filter_sublist hpre
  patterns := [ForbiddenPattern.ofStep "iequality" (fun r _ _ => r == AttackerRules.iequality Sig)
    fun hn st hst _ _ _ _ hbad hm => hn.2 st hst (hm.1.trans (by simpa using hbad))]

end Criterion

/-- MinimalPSK's criteria survive dropping steps: as a model without theory symbols, they keep
the traces with pairing, the merges, deconstruction before construction and fresh names
(`Builtin.nonRedundant_iff_empty`), each a condition on single steps or on
ordered pairs of steps. -/
theorem declared_sublist {dt dt' : GDetailedTrace protocolSig} (hs : dt'.Sublist dt)
    (h : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt' := by
  obtain ⟨hp, hku, hkd, hdf, hf⟩ :=
    (Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl).mp h
  exact (Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl).mpr
    ⟨StepLocal.sublist hp hs, MergedBy.sublist hku hs, MergedBy.sublist hkd hs,
      PairwiseOrdered.sublist hdf hs, StepLocal.sublist hf hs⟩

/-- MinimalPSK's criteria with the template: those the model declares, then no equality checks,
on top of them (`declared_sublist`). -/
def criteria : RedundancyCriteria registry :=
  (HasRedundancyCriteria.criteria (registry := registry)).extend
    (noIEquality registry _ fun _ _ hs h => declared_sublist hs h)

/-- The traces they keep: those the built-in criteria keep, without an equality check. -/
example (dt : GDetailedTrace protocolSig) :
    criteria.NonRedundant dt ↔ (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt
      ∧ StepLocal (fun st => ¬ FiresIEquality st) dt := Iff.rfl

/-! ## The elimination on a concrete trace -/

abbrev S := protocolSig

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- A key registered and revealed; the attacker receives it, coerces it, checks it against itself
and sends it. -/
private def withCheck : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [psk]),
   (registerPsk, vals [psk, A, B]),
   (revealPsk, vals [A, B, psk]),
   (AttackerRules.irecv S, vals [psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.iequality S, vals [psk]),
   (AttackerRules.isend S, vals [psk])]

/-- The same run without the check. -/
private def withoutCheck : List (GLawfulProtocolRule S × S.TermValuation) :=
  withCheck.filter fun r => r.1 != AttackerRules.iequality S

private def dt : GDetailedTrace S := registry.traceOf withCheck

/-- The run is a run of MinimalPSK… -/
example : (registry.replay withCheck).isSome = true := by decide

/-- …and it is not non-redundant: it checks an equality. -/
example : ¬ StepLocal (fun st => ¬ FiresIEquality st) dt := by
  unfold StepLocal FiresIEquality; decide

/-- **The elimination drops the check**, and keeps the other steps in order… -/
example : (criteria.eliminate dt).map (·.lawfulRule) =
    (registry.traceOf withoutCheck).map (·.lawfulRule) := by decide

example : (criteria.eliminate dt).length = 6 := by decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet the criterion. -/
example : StepLocal (fun st => ¬ FiresIEquality st) (criteria.eliminate dt) := by
  unfold StepLocal FiresIEquality; decide

/-- The same, from the elimination's specification. -/
example : criteria.NonRedundant (criteria.eliminate dt) :=
  (criteria.eliminate_spec dt ⟨GRuleRegistry.replay_traces (by decide),
    GDetailedTrace.freshUnique_of_occ (by decide)⟩).2.1

/-! ## The model declares the criterion -/

section Declared

local instance (priority := high) declared : HasRedundancyCriteria registry := ⟨criteria⟩

/-- **A bridgeable lemma, refuted over the traces without equality checks**: the tactics cross the
bridge for these criteria, whose elimination changes traces. -/
theorem running_implies_fresh :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn : criteria.NonRedundant _ := hnonredundant
  certify_leaf

/-- The same by `certify`, which crosses the same bridge and has its plan checked over the same
traces. -/
theorem running_implies_fresh_certify :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify

/-- A hand-written statement over the traces without equality checks… -/
theorem running_implies_fresh_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  certify_leaf

/-- …carried over every trace by the bridge, in term mode. -/
example : (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j : TraceFormula S).Holds
    registry :=
  (criteria.holds_iff (by decide)).mpr running_implies_fresh_nonRedundant

end Declared

/-! ## A witness becomes a non-redundant witness -/

/-- `∃ A #i. Reveal(A) @ #i`, as an exists-trace lemma states it. -/
private def someReveal : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨0⟩))

example : someReveal.bridgeableB = true := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

private theorem dt_reveals :
    someReveal.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV :=
  ⟨A, trivial, 2, by simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx]; decide⟩

/-- **The witness, run through the elimination**, is a non-redundant witness. -/
example : someReveal.SatNonRedundant registry criteria :=
  let ⟨hv, hn, hφ⟩ := criteria.eliminate_witness (by decide) dt_valid dt_reveals
  ⟨_, hv, hn, hφ⟩

/-- The same through the bridge for witnesses. -/
example : someReveal.SatNonRedundant registry criteria :=
  (criteria.sat_iff (by decide)).mp ⟨dt, dt_valid.1, dt_valid.2, dt_reveals⟩

/-! ## The criterion's pattern closes a leaf -/

/-- A leaf whose context has an equality check. -/
def checkCtx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.iequality S) fun m => .metaVar m)]

/-- The search over every trace cannot close it… -/
example : checkPlan registry checkCtx (.close .contra) = false := by decide

/-- …the search over the traces without equality checks can, by the criterion's pattern. -/
example : checkPlanR registry criteria.checkerData checkCtx (.close .contra) = true := by
  decide

example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument", "kdFresh",
    "impossibleChain", "iequality"] := rfl

/-- The plan checker closes it by that pattern, the reflected closer the leaf's hint names. -/
example : checkLeafPlan registry criteria.checkerData checkCtx (.leaf (.closer (.pattern 9) [0])) =
    some [] := by
  decide

/-- So no trace without equality checks realizes the context. -/
theorem checkCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt checkCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 9) [0])) checkCtx [] (by decide) (by simp)

/-! ## Which proofs go through the bridge -/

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
  let consts ← proofConstants ``running_implies_fresh
  for c in [``Tamalean.Core.TextbookAttacker.holds_iff,
      ``Tamalean.Core.RedundancyCriteria.holds_iff,
      ``criteria, ``checkLeafPlan_sound_graph] do
    unless consts.contains c do throwError "the proof of running_implies_fresh does not mention {c}"
  let consts ← proofConstants ``running_implies_fresh_certify
  for c in [``Tamalean.Core.TextbookAttacker.holds_iff,
      ``Tamalean.Core.RedundancyCriteria.holds_iff,
      ``declared, ``checkLeafPlan_sound_graph] do
    unless consts.contains c do
      throwError "the proof of running_implies_fresh_certify does not mention {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``running_implies_fresh, ``running_implies_fresh_certify,
      ``running_implies_fresh_nonRedundant, ``dt_valid, ``dt_reveals, ``checkCtx_not_realized] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms running_implies_fresh

end Tamalean.Test.Redundancy.NoIEquality
