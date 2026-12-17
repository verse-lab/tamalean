module

public import Tamalean.Engine.Normalized.Witness
public import Tamalean.Metatheory.Normalized.TraceEvalSound
public import Tamalean.Metatheory.Normalized.TraceReplay
public import Tamalean.Metatheory.Normalized.ModuloTheorySound

/-!
# Witness traces, checked by evaluation: soundness

A witness that passes `Witness.check registry φ` (`Witness.lean`) proves `φ` satisfiable:
`sat_of_check`.  Its trace is `traceOfD registry w`, the steps of `w` as rule instances
(`GRuleRegistry.traceOf`, `TraceReplay.lean`), and each conjunct of the check gives one part of
`TraceFormula.Sat`:

* the replay over list states is the replay over the semantics' states (`replayD_sound`), so the
  trace is a trace of the registry (`GRuleRegistry.replay_traces`);
* the fresh-name check gives `FreshUnique` (`freshUnique_of_freshUniqueB`);
* the evaluator's verdict gives the formula (`TraceEval.evalT_of_evalG`).

The corollaries are the statements the tactic `witness` proves: `ModuloTheory.sat_of_witness` for
an exists-trace lemma and `ModuloTheory.not_holds_of_witness` for an attack on an all-traces lemma,
modulo the registry's equations, and `sat_of_check` and `not_holds_of_check` in the checker's
semantics.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Witness
open Tamalean.Engine Tamalean.Engine.Witness

open Tamalean.Metatheory Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The trace of a witness -/

/-- **The detailed trace of a witness**: its steps as rule instances of the registry. -/
def traceOfD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (w : List (StepD Sig)) : GDetailedTrace Sig :=
  registry.traceOf (instances registry w)

@[simp] theorem labelsOf_traceOfD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (w : List (StepD Sig)) :
    labelsOf (traceOfD registry w) = labelsD registry w := by
  simp [labelsOf, traceOfD, GRuleRegistry.traceOf, GRuleRegistry.stepOf, labelsD, List.map_map,
    Function.comp_def]

/-! ## Replay -/

end Tamalean.Metatheory.Witness

namespace Tamalean.Engine.Witness
open Tamalean.Metatheory Tamalean.Metatheory.Witness
open Tamalean.Metatheory Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A list state as a state of the semantics. -/
def StateD.toState (s : StateD Sig) : GState Sig := ⟨↑s.linear, s.persistent.toFinset⟩

end Tamalean.Engine.Witness

namespace Tamalean.Metatheory.Witness
open Tamalean.Engine Tamalean.Engine.Witness
open Tamalean.Metatheory Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem condB_iff (T : GTheory Sig) (ρ : Sig.TermValuation)
    (c : GTermCondition Sig.toGTermSignature) : condB T ρ c = true ↔ c.evalT T ρ := by
  cases c with
  | isFresh t =>
      simp only [condB, GTermCondition.evalT]
      split <;> simp_all [GTerm.IsFresh]
  | isConst t =>
      simp only [condB, GTermCondition.evalT]
      split <;> simp_all [GTerm.IsConst]

theorem eraseAll_eq_diff {α : Type} [DecidableEq α] :
    ∀ (m l : List α), eraseAll m l = m.diff l
  | m, [] => by simp [eraseAll]
  | m, a :: l => by rw [eraseAll, eraseAll_eq_diff, List.diff_cons]

theorem subMultisetB_iff {α : Type} [DecidableEq α] (l m : List α) :
    subMultisetB l m = true ↔ List.Subperm l m := by
  rw [List.subperm_ext_iff]
  simp [subMultisetB]

/-- A step that fires on list states fires on the semantics' states, to the same state. -/
theorem fireD_sound {registry : GRuleRegistry Sig} [RegistryCarrier registry] {s s' : StateD Sig}
    {r : GLawfulProtocolRule Sig} {ρ : Sig.TermValuation} (hr : r ∈ registry.rules)
    (h : fireD registry.theory s r ρ = some s') :
    registry.fire s.toState (registry.stepOf r ρ) = some s'.toState := by
  unfold fireD at h
  split_ifs at h with hf
  simp only [Option.some.injEq] at h
  subst h
  simp only [firesB, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨hside, hpers⟩, hlin⟩ := hf
  have hprem : (registry.stepOf r ρ).premise = ↑(premisesOf registry.theory r ρ) := rfl
  have hconc : (registry.stepOf r ρ).conclusion = ↑(conclusionsOf registry.theory r ρ) := rfl
  have hfl : ∀ l : List (GFact Sig), filterLinear (↑l : Multiset (GFact Sig)) = ↑(linearOf l) := by
    intro l; simp [filterLinear, linearOf]
  have hfp : ∀ l : List (GFact Sig), filterPersistent (↑l : Multiset (GFact Sig)) =
      (persistentOf l).toFinset := by
    intro l; simp [filterPersistent, persistentOf]
  have hcond : r ∈ registry.rules ∧ (registry.stepOf r ρ).sideConditionsHold ∧
      filterPersistent (registry.stepOf r ρ).premise ⊆ s.toState.persistent ∧
      filterLinear (registry.stepOf r ρ).premise ≤ s.toState.linear := by
    refine ⟨hr, ?_, ?_, ?_⟩
    · intro c hc
      exact (condB_iff _ _ c).mp (hside c hc)
    · rw [hprem, hfp]
      intro f hf
      have := hpers f (List.mem_toFinset.mp hf)
      simpa [StateD.toState] using this
    · rw [hprem, hfl]
      exact Multiset.coe_le.mpr ((subMultisetB_iff _ _).mp hlin)
  unfold GRuleRegistry.fire
  split_ifs with hc
  · simp only [StateD.toState, hprem, hconc, hfl, hfp, Option.some.injEq, GState.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [Multiset.coe_sub, Multiset.coe_add, eraseAll_eq_diff]
    · ext f
      simp
  · exact absurd hcond hc

/-- **A replay over list states is a replay over the semantics' states.** -/
theorem replayFromD_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    ∀ (w : List (StepD Sig)) (s s' : StateD Sig), replayFromD registry s w = some s' →
      registry.replayFrom s.toState (traceOfD registry w) = some s'.toState
  | [], s, s', h => by
      simp only [replayFromD, Option.some.injEq] at h
      subst h
      rfl
  | st :: sts, s, s', h => by
      simp only [replayFromD] at h
      split at h
      · cases h
      · rename_i r hr
        split at h
        · rename_i s₁ hf
          have hmem : r ∈ registry.rules := List.mem_of_getElem? hr
          have htr : traceOfD registry (st :: sts) =
              registry.stepOf r st.valuation :: traceOfD registry sts := by
            simp [traceOfD, instances, hr, GRuleRegistry.traceOf]
          rw [htr, GRuleRegistry.replayFrom, fireD_sound hmem hf]
          exact replayFromD_sound registry sts s₁ s' h
        · cases h

/-- A witness that replays is a trace of the registry. -/
theorem traces_of_replayD {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {w : List (StepD Sig)}
    (h : (replayD registry w).isSome = true) : registry.DetailedTraces (traceOfD registry w) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  have := replayFromD_sound registry w ⟨[], []⟩ s hs
  apply GRuleRegistry.replay_traces
  rw [GRuleRegistry.replay, ← traceOfD]
  have h0 : (⟨[], []⟩ : StateD Sig).toState = initialState := by
    simp [StateD.toState, initialState]
  rw [h0] at this
  rw [this]
  rfl

/-! ## Fresh names -/

theorem mem_freshOccs {L : Labels Sig} {k : Nat} {l : List (GAction Sig)} {t : Sig.GTerm}
    (hl : L[k]? = some l) (ht : GAction.Fresh t ∈ l) : (t, k) ∈ freshOccs L := by
  simp only [freshOccs, List.mem_flatMap]
  refine ⟨(l, k), List.mem_zipIdx_iff_getElem?.mpr hl, ?_⟩
  exact List.mem_filterMap.mpr ⟨_, ht, rfl⟩

theorem pairwiseB_spec : ∀ (occ : List (Sig.GTerm × Nat)), pairwiseB occ = true →
    ∀ a ∈ occ, ∀ b ∈ occ, a.1 = b.1 → a.2 = b.2
  | [], _ => by simp
  | c :: cs, h => by
      simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
      obtain ⟨hc, hcs⟩ := h
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · rcases hc b hb' with h' | h'
        · exact absurd hab h'
        · exact h'
      · rcases hc a ha' with h' | h'
        · exact absurd hab.symm h'
        · exact h'.symm
      · exact pairwiseB_spec cs hcs a ha' b hb' hab

/-- The fresh-name check gives the freshness discipline of the trace. -/
theorem freshUnique_of_freshUniqueB {dt : GDetailedTrace Sig}
    (h : freshUniqueB (labelsOf dt) = true) : dt.FreshUnique := by
  intro t i j hi hj
  obtain ⟨li, hli, hti⟩ := (actionAtIdx_iff dt _ i).mp hi
  obtain ⟨lj, hlj, htj⟩ := (actionAtIdx_iff dt _ j).mp hj
  exact pairwiseB_spec _ h _ (mem_freshOccs hli hti) _ (mem_freshOccs hlj htj) rfl

/-! ## The check -/

theorem evalT_of_satisfiesB {T : GTheory Sig} {dt : GDetailedTrace Sig} {φ : TraceFormula Sig}
    (h : satisfiesB T (labelsOf dt) φ = true) :
    φ.evalT T dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV := by
  unfold satisfiesB at h
  split at h
  · rename_i heq
    exact evalT_of_evalG T dt φ _ _ heq
  · cases h

/-- A checked witness is a trace of the registry. -/
theorem traces_of_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    {w : List (StepD Sig)} (h : check registry φ w = true) :
    registry.DetailedTraces (traceOfD registry w) := by
  simp only [check, Bool.and_eq_true] at h
  exact traces_of_replayD h.1.1

/-- A checked witness generates every fresh name once. -/
theorem freshUnique_of_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    {w : List (StepD Sig)} (h : check registry φ w = true) :
    (traceOfD registry w).FreshUnique := by
  simp only [check, Bool.and_eq_true] at h
  exact freshUnique_of_freshUniqueB (by rw [labelsOf_traceOfD]; exact h.1.2)

/-- A checked witness satisfies the formula. -/
theorem evalT_of_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    {w : List (StepD Sig)} (h : check registry φ w = true) :
    φ.evalT registry.theory (traceOfD registry w) (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV := by
  simp only [check, Bool.and_eq_true] at h
  exact evalT_of_satisfiesB (by rw [labelsOf_traceOfD]; exact h.2)

/-- **A checked witness proves the formula satisfiable**, in the checker's semantics. -/
theorem sat_of_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    {w : List (StepD Sig)} (h : check registry φ w = true) : φ.Sat registry :=
  ⟨traceOfD registry w, traces_of_check h, freshUnique_of_check h, evalT_of_check h⟩

/-- **A checked witness against `φ` refutes it**, in the checker's semantics. -/
theorem not_holds_of_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    {w : List (StepD Sig)} (h : check registry φ.neg w = true) : ¬ φ.Holds registry :=
  TraceFormula.not_Holds_of_Sat_neg (sat_of_check h)

end Tamalean.Metatheory.Witness

namespace Tamalean.Engine.ModuloTheory
open Tamalean.Metatheory

open Tamalean.Engine Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]

/-- **An exists-trace lemma, modulo the equations, by a checked witness.** -/
theorem sat_of_witness {φ : TraceFormula Sig} {w : List (StepD Sig)}
    (h : check registry φ w = true) : ModuloTheory.Sat registry φ :=
  ModuloTheory.sat_of_checker registry (sat_of_check h)

/-- **An all-traces lemma, modulo the equations, refuted by a checked witness.** -/
theorem not_holds_of_witness {φ : TraceFormula Sig} {w : List (StepD Sig)}
    (h : check registry φ.neg w = true) : ¬ ModuloTheory.Holds registry φ :=
  fun hh => not_holds_of_check h ((ModuloTheory.holds_iff registry φ).mp hh)

end Tamalean.Engine.ModuloTheory
