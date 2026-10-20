import Tamalean.Engine.Normalized.ConstraintEval
import Tamalean.Core.Normalized.ConstraintLanguageSound
import Tamalean.Core.Normalized.WitnessSound

/-!
# Evaluating a constraint on a witness: soundness

A constraint that `Constraint.holdsB` (`ConstraintEval.lean`) finds true on a witness holds on
the witness's trace, under the same valuations: `Constraint.holds_of_holdsB`.  So a context the
witness realizes, as `realizesB` finds, is realized by its trace: `ctxRealized_of_realizesB`.

Each constraint is read off one part of the witness, and each part is the trace's:

* the labels are the trace's (`labelsOf_traceOfD`), so a formula the witness evaluator finds true
  holds (`TraceEval.evalG_sound`); a statement that no step lies between two slots is decided by
  what it says (`evalT_of_adjacentSlots`);
* a state of the replay is the state of the trace after as many steps
  (`gsteps_take_of_stateAtD`): the steps before it fire, so they are steps of the trace, one for
  one (`traceOfD_take`), and a replay over list states is a run of the registry;
* a step of the witness whose rule is in range is the step of the trace at its position
  (`getElem_traceOfD`).

Nothing asks the witness to replay: a state is read only where the steps before it fire, and
`holdsB` is false elsewhere.
-/

namespace Tamalean.Core.Witness

open Tamalean.Core TraceEval Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The states of a replay -/

/-- A state of the replay is the result of replaying the steps before it. -/
theorem replayFromD_take_of_statesFromD (registry : GRuleRegistry Sig) :
    ∀ (w : List (StepD Sig)) (s st : StateD Sig) (k : Nat),
      (statesFromD registry s w)[k]? = some st → replayFromD registry s (w.take k) = some st
  | [], s, st, k, h => by
      cases k with
      | zero => simpa [statesFromD, replayFromD] using h
      | succ k => simp [statesFromD] at h
  | st₀ :: sts, s, st, k, h => by
      cases k with
      | zero => simpa [statesFromD, replayFromD] using h
      | succ k =>
          simp only [statesFromD, List.getElem?_cons_succ] at h
          simp only [List.take_succ_cons, replayFromD]
          split at h
          · rename_i r hr
            split at h
            · rename_i s' hf
              simp only [hr, hf]
              exact replayFromD_take_of_statesFromD registry sts s' st k h
            · simp at h
          · simp at h

/-- The steps of a witness that fire are steps of its trace, one for one. -/
theorem instances_take_of_replayFromD (registry : GRuleRegistry Sig) :
    ∀ (w : List (StepD Sig)) (s st : StateD Sig) (k : Nat),
      replayFromD registry s (w.take k) = some st →
        instances registry (w.take k) = (instances registry w).take k
  | [], _, _, k, _ => by simp [instances]
  | st₀ :: sts, s, st, k, h => by
      cases k with
      | zero => simp [instances]
      | succ k =>
          simp only [List.take_succ_cons, replayFromD] at h
          split at h
          · cases h
          · rename_i r hr
            split at h
            · rename_i s' hf
              have ih := instances_take_of_replayFromD registry sts s' st k h
              simp only [instances] at ih ⊢
              simp [List.take_succ_cons, hr, ih]
            · cases h

/-- The trace of the steps of a witness that fire is a prefix of its trace. -/
theorem traceOfD_take {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {s st : StateD Sig}
    {k : Nat} (h : replayFromD registry s (w.take k) = some st) :
    traceOfD registry (w.take k) = (traceOfD registry w).take k := by
  simp only [traceOfD, GRuleRegistry.traceOf,
    instances_take_of_replayFromD registry w s st k h, List.map_take]

theorem length_traceOfD_le (registry : GRuleRegistry Sig) (w : List (StepD Sig)) :
    (traceOfD registry w).length ≤ w.length := by
  simp only [traceOfD, GRuleRegistry.traceOf, List.length_map, instances]
  exact List.length_filterMap_le _ _

/-- **A state of the replay is a state of the trace**: the state at the time point `k` is the
state the trace reaches after its first `k` steps. -/
theorem gsteps_take_of_stateAtD {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {k : Nat}
    {st : StateD Sig} (h : stateAtD registry w k = some st) :
    GSteps registry initialState ((traceOfD registry w).take k) st.toState := by
  have hrep := replayFromD_take_of_statesFromD registry w ⟨[], []⟩ st _ h
  have hrun := replayFromD_sound registry _ _ _ hrep
  rw [traceOfD_take hrep] at hrun
  have h0 : (⟨[], []⟩ : StateD Sig).toState = initialState := by
    simp [StateD.toState, initialState]
  rw [h0] at hrun
  have htake : (traceOfD registry w).take k = (traceOfD registry w).take (min k w.length) := by
    rcases Nat.le_total k w.length with hk | hk
    · rw [Nat.min_eq_left hk]
    · rw [Nat.min_eq_right hk, List.take_of_length_le (length_traceOfD_le registry w),
        List.take_of_length_le (Nat.le_trans (length_traceOfD_le registry w) hk)]
  rw [htake]
  refine GRuleRegistry.replayFrom_sound _ (fun st' hst' => ?_) hrun
  have hmem := List.mem_of_mem_take hst'
  simp only [traceOfD, GRuleRegistry.traceOf, List.mem_map] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  rfl

/-! ## The steps of a witness -/

/-- A step of the witness whose rule is in range is the step of the trace at its position. -/
theorem getElem_traceOfD {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {k : Nat}
    {p : GLawfulProtocolRule Sig × Sig.TermValuation} (h : (instances registry w)[k]? = some p) :
    ∃ hk : k < (traceOfD registry w).length,
      (traceOfD registry w)[k] = registry.stepOf p.1 p.2 := by
  have hk : k < (instances registry w).length := (List.getElem?_eq_some_iff.mp h).1
  have hp : (instances registry w)[k] = p := (List.getElem?_eq_some_iff.mp h).2
  refine ⟨by simpa [traceOfD, GRuleRegistry.traceOf] using hk, ?_⟩
  simp [traceOfD, GRuleRegistry.traceOf, hp]

/-- What `stepB` finds true of a step is true of the step of the trace at that position. -/
theorem stepB_spec {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {k : Nat}
    {test : GLawfulProtocolRule Sig → Sig.TermValuation → Bool}
    (h : stepB registry w k test = true) :
    ∃ (r : GLawfulProtocolRule Sig) (ρ : Sig.TermValuation)
      (hk : k < (traceOfD registry w).length),
      (traceOfD registry w)[k] = registry.stepOf r ρ ∧ test r ρ = true := by
  unfold stepB at h
  split at h
  · rename_i p hp
    obtain ⟨hk, hst⟩ := getElem_traceOfD hp
    exact ⟨p.1, p.2, hk, hst, h⟩
  · cases h

/-! ## Formulas -/

theorem adjacentSlots?_eq_some {φ : NNFFormula Sig} {a b : TimeMetaId}
    (h : adjacentSlots? φ = some (a, b)) :
    ∃ k, φ = .allT k (.or (.atom false (.tLt a k)) (.atom false (.tLt k b))) ∧ a ≠ k ∧ b ≠ k := by
  unfold adjacentSlots? at h
  split at h
  · rename_i k a' k' k'' b'
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, ha, hb⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, ha, hb⟩
    · cases h
  · cases h

/-- **A statement that no step lies between two slots says that the second is at most one after
the first.** -/
theorem evalT_of_adjacentSlots {T : GTheory Sig} {dt : GDetailedTrace Sig} {φ : NNFFormula Sig}
    {a b : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : adjacentSlots? φ = some (a, b)) (hle : iv b ≤ iv a + 1) : φ.evalT T dt tv iv := by
  obtain ⟨k, rfl, ha, hb⟩ := adjacentSlots?_eq_some h
  intro n
  simp only [NNFFormula.evalT, FormulaAtom.evalT, TimeValuation.set, ha, hb, ↓reduceIte]
  omega

/-- A formula that `formulaB` finds true on the labels of a trace holds on the trace. -/
theorem evalT_of_formulaB {T : GTheory Sig} {dt : GDetailedTrace Sig} {φ : NNFFormula Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : formulaB T (labelsOf dt) tv iv φ = true) : φ.evalT T dt tv iv := by
  unfold formulaB at h
  split at h
  · rename_i a b hadj
    exact evalT_of_adjacentSlots hadj (by simpa using h)
  · split at h
    · rename_i heval
      exact (evalG_sound T dt φ tv iv true heval).mpr rfl
    · cases h

/-! ## Edges and chains by positions -/

/-- **What `edgeB` finds true is an edge of the witness's trace**: the first time point is before
the second, the two facts are one, and `π` names the conclusion as the premise's provider. -/
theorem edge_of_edgeB {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {π : Nat → Nat → Option (Nat × Nat)} {i k j l : Nat}
    (h : edgeB registry w π i k j l = true) :
    ∃ f, i < j ∧ (traceOfD registry w).conclusion? i k = some f ∧
      (traceOfD registry w).premise? j l = some f ∧ π j l = some (i, k) := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hπ⟩, hs⟩ := h
  obtain ⟨r, ρ, hks, hsts, ht⟩ := stepB_spec hs
  obtain ⟨r', ρ', hkt, hstt, hm⟩ := stepB_spec ht
  split at hm
  · rename_i f g hf hg
    have hfg : f = g := of_decide_eq_true hm
    subst hfg
    refine ⟨f, hlt, ?_, ?_, hπ⟩
    · refine GDetailedTrace.conclusion?_eq_some.mpr ⟨hks, ?_⟩
      rw [hsts]
      simpa [GStep.conclusion?, conclusionsOf, GRuleRegistry.stepOf] using hf
    · refine GDetailedTrace.premise?_eq_some.mpr ⟨hkt, ?_⟩
      rw [hstt]
      simpa [GStep.premise?, premisesOf, GRuleRegistry.stepOf] using hg
  · cases hm

/-- What `deconKdAt?` finds: the step is one of a deconstruction rule, and its premise at that
position is a `KD` fact. -/
theorem deconKdAt?_spec {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {d kd : Nat}
    (h : deconKdAt? registry w d = some kd) :
    ∃ hd : d < (traceOfD registry w).length,
      ((traceOfD registry w)[d]'hd).lawfulRule.rule.isDeconstruction = true ∧
      ∃ m, (traceOfD registry w).premise? d kd = some (.KD m) := by
  unfold deconKdAt? at h
  obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
  split at hb
  · rename_i hdec
    obtain ⟨hd, hst⟩ := getElem_traceOfD hp
    obtain ⟨hkd, hP, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hb
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hP
    have hPc := DeconstructionFirst.kdArg?_eq_some.mp hc
    refine ⟨hd, by rw [hst]; exact hdec, registry.theory.normTerm (c.eval p.2),
      GDetailedTrace.premise?_eq_some.mpr ⟨hd, ?_⟩⟩
    rw [hst]
    simp [GStep.premise?, GRuleRegistry.stepOf, List.getElem?_eq_getElem hkd, hPc,
      GFactPattern.evalT, registry.theory.normFact_eq, GFactPattern.eval, GFact.mapTerms]
  · cases hb

/-- **What `pathB` finds true is a chain by positions of the witness's trace** (`DeconPath`): an
edge, or the walk back through the conclusion of a deconstruction step to its `KD` premise. -/
theorem deconPath_of_pathB {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {π : Nat → Nat → Option (Nat × Nat)} {i k : Nat} :
    ∀ (n j l : Nat), pathB registry w π i k n j l = true →
      DeconPath (traceOfD registry w) π i k j l
  | 0, _, _, h => by simp [pathB] at h
  | n + 1, j, l, h => by
      simp only [pathB, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨f, hlt, hc, hp, hπ⟩ := edge_of_edgeB h
        exact .here hlt hπ hc hp
      · split at h
        · rename_i d _
          simp only [Bool.and_eq_true] at h
          obtain ⟨he, hrest⟩ := h
          split at hrest
          · rename_i kd hkd
            obtain ⟨f, hlt, hc, hp, hπ⟩ := edge_of_edgeB he
            obtain ⟨hd, hdec, m, hpm⟩ := deconKdAt?_spec hkd
            exact (deconPath_of_pathB n d kd hrest).snoc hpm hd hdec hlt hπ hc hp
          · cases hrest
        · cases h

end Tamalean.Core.Witness

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.Witness TraceEval

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **`holdsB` is sound**: a constraint it finds true on a witness, under `tv`, `iv` and `π`,
holds on the witness's trace under them. -/
theorem Constraint.holds_of_holdsB {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {tv : Sig.TermValuation} {iv : TimeValuation} {c : Constraint Sig}
    (h : c.holdsB registry w tv iv π = true) : c.holds registry (traceOfD registry w) tv iv π := by
  cases c with
  | formula φ =>
      exact evalT_of_formulaB (by rw [labelsOf_traceOfD]; exact h)
  | frPremise n s =>
      simp only [Constraint.holdsB] at h
      obtain ⟨r, ρ, hk, hst, ht⟩ := stepB_spec h
      refine ⟨hk, ?_⟩
      rw [hst]
      have hmem : (GFactPattern.Fr n).evalT registry.theory tv ∈ premisesOf registry.theory r ρ :=
        List.contains_iff_mem.mp ht
      have hlin : ((GFactPattern.Fr n).evalT registry.theory tv).isPersistent = false := by
        simp [GFactPattern.evalT, registry.theory.normFact_eq, GFactPattern.eval, GFact.mapTerms]
      exact Multiset.mem_filter.mpr ⟨hmem, hlin⟩
  | factInState F s =>
      simp only [Constraint.holdsB] at h
      split at h
      · rename_i st hst
        refine ⟨st.toState, gsteps_take_of_stateAtD hst, ?_⟩
        simp only [Bool.or_eq_true, List.contains_iff_mem] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_toFinset.mpr h)
      · cases h
  | premiseAt F s =>
      simp only [Constraint.holdsB] at h
      obtain ⟨r, ρ, hk, hst, ht⟩ := stepB_spec h
      refine ⟨hk, ?_⟩
      rw [hst]
      exact List.contains_iff_mem.mp ht
  | termCondition c => exact (condB_iff _ _ c).mp h
  | ruleAt rule s =>
      simp only [Constraint.holdsB] at h
      obtain ⟨r, ρ, hk, hst, ht⟩ := stepB_spec h
      refine ⟨hk, ?_⟩
      rw [hst]
      exact of_decide_eq_true ht
  | conclusionAt F s =>
      simp only [Constraint.holdsB] at h
      obtain ⟨r, ρ, hk, hst, ht⟩ := stepB_spec h
      refine ⟨hk, ?_⟩
      rw [hst]
      exact List.contains_iff_mem.mp ht
  | node s n =>
      simp only [Constraint.holdsB] at h
      obtain ⟨r, ρ, hk, hst, ht⟩ := stepB_spec h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
      obtain ⟨rfl, hall⟩ := ht
      refine ⟨hk, ?_, ?_⟩
      · rw [hst]; rfl
      · intro x hx
        rw [hst]
        exact hall x hx
  | edge s k t l => exact edge_of_edgeB h
  | chain s k t l => exact deconPath_of_pathB _ _ _ h
  | irreducible p =>
      simp only [Constraint.holdsB, decide_eq_true_eq] at h
      exact h
  | irreducibleAC p =>
      simp only [Constraint.holdsB, decide_eq_true_eq] at h
      exact h

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Witness

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **`realizesB` is sound**: a context the witness realizes under `tv`, `iv` and `π` is
realized by the witness's trace, when `π` is a provider assignment of it (`providersB`). -/
theorem ctxRealized_of_realizesB {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    {ctx : Ctx Sig} (hπ : providersB (traceOfD registry w) π = true)
    (h : realizesB registry w tv iv π ctx = true) :
    CtxRealized registry (traceOfD registry w) ctx :=
  ⟨tv, iv, π, providers_of_providersB hπ,
    fun c hc => Constraint.holds_of_holdsB (List.all_eq_true.mp h c hc)⟩

end Tamalean.Core.Witness
