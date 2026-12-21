module

public import Tamalean.Metatheory.NonRedundant.TraceSurgery
public import Tamalean.Metatheory.Proof.Checker.RedundancyPatternsSound
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory
meta import Tamalean.Metatheory.NonRedundant.TraceSurgery
meta import Tamalean.Metatheory.Proof.Checker.RedundancyPatternsSound
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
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

/-!
# A redundancy criterion end to end: no aborts

The template for a criterion a model's author adds, a custom theory's say.  In the model below a
session may be given up: `abort` (`[Session(n)] --> []`) concludes and logs nothing, so no trace
property depends on it, and a proof search may ignore traces that use it: `noAbort` is the
criterion "no step fires `abort`", and its redundancy elimination drops those steps.

What its author proves is about traces only, from `TraceSurgery`:
* the step concludes nothing, so dropping it keeps a run a run
  (`GRuleRegistry.DetailedTraces.filter`);
* it logs nothing, so dropping it keeps `kuFreeLabels` (`GDetailedTrace.kuFreeLabels_filter`), and
  with them fresh-name uniqueness (`GRuleRegistry.ValidTrace.of_kuFreeLabels`);
* the elimination is a filter, so it establishes the criterion (`StepLocal.filter`) and keeps
  every earlier criterion that survives dropping steps;
* a context with an abort (a node of `abort`) is a forbidden pattern
  (`ForbiddenPattern.ofStep`), which the checker over non-redundant traces closes.

No formula appears: the bridge to the traces the criterion keeps is proved once, for every
criteria (`RedundancyCriteria.holds_iff`).

What is checked here:
* the criterion's elimination on a concrete trace with an abort, by `decide`: the abort is gone,
  the other steps are unchanged and still replay, the labels are the same, and the result meets
  the criterion while the input does not;
* the model declaring the criterion on top of its built-in criteria (pairing, fresh names, the
  merges and deconstruction before construction), the composition obligation discharged because
  the built-in criteria survive dropping steps, and a bridgeable lemma refuted over the traces
  without coerced pairs, deconstructed messages without fresh names, repeated derivations,
  deconstruction after construction and aborts, through the bridge for all criteria;
* a witness with an abort turned into a non-redundant one by the elimination
  (`RedundancyCriteria.eliminate_witness`), the step a completeness argument over non-redundant
  traces takes to reach every trace;
* the criterion's pattern closing a leaf that the checker over every trace cannot close.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NoAbort

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/- The criterion is this file's: the shape of its forbidden pattern is a function of this file,
which no library precompiles, so the searches here run it interpreted, which the check of the
test library refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false

-- A session is started, then finished or given up.
tamarin_theory Sessions

rule start:
  [ Fr(~n) ]
  --[ Start(~n) ]->
  [ Session(~n) ]

rule finish:
  [ Session(n) ]
  --[ Finish(n) ]->
  [ Out(n) ]

rule abort:
  [ Session(n) ]
  -->
  [ ]

end

open Sessions

abbrev S := protocolSig

section Criterion

/-- The step fires `abort`. -/
def FiresAbort (st : GStep S) : Prop := st.lawfulRule = abort

/-- An abort concludes nothing. -/
theorem not_mem_conclusion {st : GStep S} (h : FiresAbort st) (f : GFact S) :
    f ∉ st.conclusion := by
  simp [FiresAbort] at h
  simp [GStep.conclusion, h, abort, abortRule]

/-- An abort logs nothing. -/
theorem not_mem_label {st : GStep S} (h : FiresAbort st) (a : GAction S) :
    a ∉ st.label := by
  simp [FiresAbort] at h
  simp [GStep.label, h, abort, abortRule]

/-- The elimination of "no aborts": it drops the steps that fire `abort`. -/
def dropAborts (dt : GDetailedTrace S) : GDetailedTrace S :=
  dt.filter fun st => st.lawfulRule != abort

/-- **The criterion "no aborts"**, on top of earlier criteria `Pre` that survive dropping
steps. -/
def noAbort (Pre : GDetailedTrace S → Prop)
    (hPre : ∀ dt dt', List.Sublist dt' dt → Pre dt → Pre dt') :
    RedundancyStep registry Pre where
  criterion := StepLocal fun st => ¬ FiresAbort st
  eliminate := RedundancyStep.Pass.exists
    { eliminate := dropAborts
      labels dt _ _ := GDetailedTrace.kuFreeLabels_filter fun st _ hk a ha =>
        absurd ha (not_mem_label (by simpa [FiresAbort] using hk) a)
      valid dt hv _ := hv.of_kuFreeLabels
        (hv.1.filter fun st _ hk f => not_mem_conclusion (by simpa [FiresAbort] using hk) f)
        (GDetailedTrace.kuFreeLabels_filter fun st _ hk a ha =>
          absurd ha (not_mem_label (by simpa [FiresAbort] using hk) a))
      establishes dt _ _ st hst := by
        simpa [FiresAbort] using StepLocal.filter _ dt st hst
      preserves dt _ hpre := hPre _ _ List.filter_sublist hpre }
  patterns := [ForbiddenPattern.ofStep "abort" (fun r _ _ => r == abort)
    fun hn st hst _ _ _ _ hbad hm => hn.2 st hst (hm.1.trans (by simpa using hbad))]

end Criterion

/-- The model's criteria survive dropping steps: as a model without theory symbols, they keep
the traces with pairing, the merges, deconstruction before construction and fresh names
(`Builtin.nonRedundant_iff_empty`), each a condition on single steps or on
ordered pairs of steps. -/
theorem declared_sublist {dt dt' : GDetailedTrace S} (hs : dt'.Sublist dt)
    (h : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt' := by
  obtain ⟨hp, hku, hkd, hdf, hf⟩ :=
    (Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl).mp h
  exact (Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl).mpr
    ⟨StepLocal.sublist hp hs, MergedBy.sublist hku hs, MergedBy.sublist hkd hs,
      PairwiseOrdered.sublist hdf hs, StepLocal.sublist hf hs⟩

/-- The model's criteria with the template: those the model declares, then no aborts,
on top of them (`declared_sublist`). -/
def criteria : RedundancyCriteria registry :=
  (HasRedundancyCriteria.criteria (registry := registry)).extend
    (noAbort _ fun _ _ hs h => declared_sublist hs h)

/-- The traces they keep: those the built-in criteria keep, without an abort. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔ (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt
      ∧ StepLocal (fun st => ¬ FiresAbort st) dt := Iff.rfl

/-! ## The elimination on a concrete trace -/

private def n₀ : S.GTerm := .fresh 0
private def n₁ : S.GTerm := .fresh 1

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- A session started and given up; a second one started and finished, and the attacker
receives its nonce. -/
private def withAbort : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n₀]),
   (start, vals [n₀]),
   (abort, vals [n₀]),
   (TextbookAttacker.fr S, vals [n₁]),
   (start, vals [n₁]),
   (finish, vals [n₁]),
   (AttackerRules.irecv S, vals [n₁])]

/-- The same run without the abort. -/
private def withoutAbort : List (GLawfulProtocolRule S × S.TermValuation) :=
  withAbort.filter fun r => r.1 != abort

private def dt : GDetailedTrace S := registry.traceOf withAbort

/-- The run is a run of the model… -/
example : (registry.replay withAbort).isSome = true := by decide

/-- …and it is not non-redundant: it aborts a session. -/
example : ¬ StepLocal (fun st => ¬ FiresAbort st) dt := by
  unfold StepLocal FiresAbort; decide

/-- **The criterion's elimination drops the abort** (`dropAborts`), and keeps the other steps in
order… -/
example : (dropAborts dt).map (·.lawfulRule) =
    (registry.traceOf withoutAbort).map (·.lawfulRule) := by decide

example : (dropAborts dt).length = 6 := by decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (dropAborts dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (dropAborts dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet the criterion. -/
example : StepLocal (fun st => ¬ FiresAbort st) (dropAborts dt) := by
  unfold StepLocal FiresAbort; decide

/-- The criteria keep a valid trace with the labels of `dt`. -/
example : ∃ dt', registry.ValidTrace dt' ∧ criteria.NonRedundant dt' ∧
    dt'.kuFreeLabels = dt.kuFreeLabels :=
  criteria.eliminate dt ⟨GRuleRegistry.replay_traces (by decide),
    GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-! ## The model declares the criterion -/

section Declared

local instance (priority := high) declared : HasRedundancyCriteria registry := ⟨criteria⟩

/-- **A bridgeable lemma, refuted over the traces without aborts**: the tactics cross the
bridge for these criteria, whose elimination changes traces. -/
theorem finish_implies_start :
    model.Holds (tamarinFormula
      All n #i. Finish(n) @ #i ==> Ex #j. Start(n) @ #j) := by
  refute_enter
  have _hn : criteria.NonRedundant _ := hnonredundant
  certify_leaf

/-- The same by `certify`, which crosses the same bridge and has its plan checked over the same
traces. -/
theorem finish_implies_start_certify :
    model.Holds (tamarinFormula
      All n #i. Finish(n) @ #i ==> Ex #j. Start(n) @ #j) := by
  certify

/-- A hand-written statement over the traces without aborts… -/
theorem finish_implies_start_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All n #i. Finish(n) @ #i ==> Ex #j. Start(n) @ #j) := by
  refute_enter
  certify_leaf

/-- …carried over every trace by the bridge, in term mode. -/
example : (tamarinFormula All n #i. Finish(n) @ #i ==> Ex #j. Start(n) @ #j :
      TraceFormula S).Holds registry :=
  (criteria.holds_iff (by decide)).mpr finish_implies_start_nonRedundant

end Declared

/-! ## A witness becomes a non-redundant witness -/

/-- `∃ n #i. Start(n) @ #i`, as an exists-trace lemma states it. -/
private def someStart : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨0⟩))

example : someStart.bridgeableB = true := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

private theorem dt_starts :
    someStart.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV :=
  ⟨n₀, trivial, 1, by simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx]; decide⟩

/-- **The witness, run through the elimination**, is a non-redundant witness. -/
example : someStart.SatNonRedundant registry criteria :=
  criteria.eliminate_witness (by decide) dt_valid dt_starts

/-- The same through the bridge for witnesses. -/
example : someStart.SatNonRedundant registry criteria :=
  (criteria.sat_iff (by decide)).mp ⟨dt, dt_valid.1, dt_valid.2, dt_starts⟩

/-! ## The criterion's pattern closes a leaf -/

/-- A leaf whose context has an abort. -/
def abortCtx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst abort fun m => .metaVar m)]

/-- The search over every trace cannot close it… -/
example : checkPlan registry abortCtx (.close .contra) = false := by decide

/-- …the search over the traces without aborts can, by the criterion's pattern. -/
example : checkPlanR registry criteria.checkerData abortCtx (.close .contra) = true := by
  decide

example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument", "kdFresh",
    "impossibleChain", "abort"] := rfl

/-- The plan checker closes it by that pattern, the reflected closer the leaf's hint names. -/
example : checkLeafPlan registry criteria.checkerData abortCtx (.leaf (.closer (.pattern 9) [0])) =
    some [] := by
  decide

/-- So no trace without aborts realizes the context. -/
theorem abortCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt abortCtx :=
  checkLeafPlan_sound registry criteria hv hn
    (.leaf (.closer (.pattern 9) [0])) abortCtx [] (by decide) (by simp)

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

open Lean in
/-- A soundness theorem of the plan checker, with its forms for a plan checked in pieces with a
frame (`tamalean.settle "slice"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

run_meta do
  let consts ← proofConstants ``finish_implies_start
  for c in [``Tamalean.Metatheory.TextbookAttacker.holds_iff,
      ``Tamalean.Metatheory.RedundancyCriteria.holds_iff,
      ``criteria, ``checkLeafPlan_sound_graph] do
    unless (withFramed c).any consts.contains do
      throwError "the proof of finish_implies_start does not mention {c}"
  let consts ← proofConstants ``finish_implies_start_certify
  for c in [``Tamalean.Metatheory.TextbookAttacker.holds_iff,
      ``Tamalean.Metatheory.RedundancyCriteria.holds_iff,
      ``declared, ``checkLeafPlan_sound_graph] do
    unless (withFramed c).any consts.contains do
      throwError "the proof of finish_implies_start_certify does not mention {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``finish_implies_start, ``finish_implies_start_certify,
      ``finish_implies_start_nonRedundant, ``dt_valid, ``dt_starts, ``abortCtx_not_realized] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms finish_implies_start

end Tamalean.Test.Redundancy.NoAbort
