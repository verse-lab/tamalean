module

import Tamalean.Core.Search.SteplessSupplied
public import Tamalean.Core.Search.GuardsMatch

/-!
# The trace read off a solved leaf logs a guard's action where the leaf observes it

A guarded universal of a solved leaf holds on the built trace where the saturation reads a match
at every value of its binders at which its guards hold (`MatchRead`).  It reads one where the leaf
observes each action guard's action at a slot of the guard's time point, one slot for each binder
(`GuardsObservedAt`, `matchRead_of_guardsObserved` in `GuardsMatch.lean`).  This file proves that
it does (`SolvedBuilt.guardsObservedAt`): a guard is no `KU` and no `Fresh`
(`guards_of_guardedUniversals`, the check deciding the leaf's universals), and every step of the
trace that logs another action is the step of a class with a node, whose actions the leaf observes
at the node's slot.

* **The steps in front and the dummy steps** are `fr` steps of fresh names (`prefixSteps`,
  `dummyStep`), which log a `Fresh` alone (`fresh_of_fr_label`).
* **The step of a class without a node that observes an action** logs it, a `KU` (the check's
  condition on observed actions, `SolvedPre.stepless_action`), and so nothing else, every rule
  that logs a `KU` logging nothing else (`GRuleRegistry.attackerActionsAloneB`); the construction
  adds no step of its own that logs anything else (`SolvedBuilt.node_of_logged`).
* **The step of a class with a node** is the step of every node of the class
  (`SolvedLaid.stepOfNode`), whose actions the leaf observes at the node's slot as actions to
  which every solution of its equations modulo the theory gives their normal forms
  (`ActionsUnified`), the construction's valuation among them (`SolvedLaid.observed_of_node`).
-/

public section

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-- **The guards of a guarded universal of a context whose universals the check decides are no
`KU` and no `Fresh`** (`GuardedUniversals`, `universalDecided`). -/
theorem guards_of_guardedUniversals {X : Ctx Sig} (hg : GuardedUniversals X)
    {ψ : NNFFormula Sig} (hψ : Constraint.formula ψ ∈ readCtx X) {g : Guarded Sig}
    (hgo : guardedOf ψ = some g) :
    ∀ p ∈ g.guards, (∀ t, p.1 ≠ .KU t) ∧ ∀ t, p.1 ≠ .Fresh t := by
  obtain ⟨hxs, his, hne, -, -⟩ := guardedOf_spec hgo
  have hX : Constraint.formula ψ ∈ X := by
    rcases formula_of_mem_readCtx hψ with hX | ⟨i, j, rfl⟩
    · exact hX
    · simp [NNFFormula.peelAll, NNFFormula.peelAllAux] at hxs his
      rw [hxs, his] at hne
      simp at hne
  have hd := (guardedIn_iff.mpr hg) _ hX
  have hdec : universalDecided ψ = true := by
    cases ψ with
    | allM so x b =>
        simp only [Constraint.guardOK, universalsDecided, Bool.false_or, Bool.and_eq_true] at hd
        exact hd.1
    | allT i b =>
        simp only [Constraint.guardOK, universalsDecided, Bool.false_or, Bool.and_eq_true] at hd
        exact hd.1
    | _ =>
        simp [NNFFormula.peelAll, NNFFormula.peelAllAux] at hxs his
        rw [hxs, his] at hne
        simp at hne
  unfold universalDecided at hdec
  rw [hgo] at hdec
  intro p hp
  have := List.all_eq_true.mp hdec p hp
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> simp [ht] at this

section Observed

variable {registry : GRuleRegistry Sig} {X : Ctx Sig} {cert : Certificate Sig}

/-- An action an `fr` step logs is a `Fresh`. -/
theorem fresh_of_fr_label {st : StepD Sig} {a : GAction Sig}
    (ha : a ∈ (stepView registry.theory (AttackerRules.fr Sig) st).label) : ∃ t, a = .Fresh t := by
  simp only [stepView, AttackerRules.fr, List.mem_map] at ha
  obtain ⟨B, hB, rfl⟩ := ha
  simp only [List.mem_singleton] at hB
  subst hB
  refine ⟨registry.theory.normTerm ((AttackerRules.x (Sig := Sig)).eval st.valuation), ?_⟩
  simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval, GAction.mapTerms]

/-- **The label at a position of the trace read off a solved leaf** is the label of the step
there, of a rule of the registry. -/
theorem SolvedLaid.label_cases (h : SolvedLaid registry X cert) {j : Nat}
    {l : List (GAction Sig)} (hl : (labelsD registry (laidTrace registry X cert))[j]? = some l) :
    ∃ R st, stepRuleAt? registry (laidTrace registry X cert) j = some (R, st) ∧
      l = (stepView registry.theory R st).label := by
  rw [labelsD, List.getElem?_map, getElem?_instances h.rules] at hl
  cases hs : stepRuleAt? registry (laidTrace registry X cert) j with
  | none => simp [hs] at hl
  | some p =>
      obtain ⟨R, st⟩ := p
      simp only [hs, Option.map_some, Option.some.injEq] at hl
      exact ⟨R, st, rfl, hl.symm⟩

/-- **A step of the trace read off a solved leaf that logs an action that is no `KU` and no
`Fresh` is at the time point of a node of the leaf**: a step in front and the dummy step of a
class without a node and without an observed action are `fr` steps, which log a `Fresh`
(`mem_prefixSteps`, `classStep_dummy`); the step of a class without a node that observes an
action logs it, a `KU` (`SolvedPre.stepless_action`, `SolvedBuilt.evalT_action`), and so
nothing else, where every rule that logs a `KU` logs nothing else
(`label_eq_of_attackerActionsAlone`); and a class with a node has the node's slot
(`SolvedLaid.node_of_find?`). -/
theorem SolvedBuilt.node_of_logged (h : SolvedBuilt registry X cert)
    (halone : registry.attackerActionsAloneB = true) {j : Nat} {l : List (GAction Sig)}
    (hl : (labelsD registry (laidTrace registry X cert))[j]? = some l) {a : GAction Sig}
    (ha : a ∈ l) (hku : ∀ t, a ≠ .KU t) (hfr : ∀ t, a ≠ .Fresh t) :
    ∃ s n, Constraint.node s n ∈ X ∧ (laidRealization registry X cert).iv s = j := by
  obtain ⟨R, st, hst, rfl⟩ := h.label_cases hl
  -- an `fr` step logs a `Fresh`
  have hnofr : registry.rules[st.rule]? = some (AttackerRules.fr Sig) → False := by
    intro hR
    have hRR : R = AttackerRules.fr Sig := by
      unfold stepRuleAt? at hst
      obtain ⟨st', -, hR'⟩ := Option.bind_eq_some_iff.mp hst
      obtain ⟨R', hR'', he⟩ := Option.map_eq_some_iff.mp hR'
      cases he
      rw [hR] at hR''
      exact (Option.some.inj hR'').symm
    subst hRR
    obtain ⟨t, rfl⟩ := fresh_of_fr_label ha
    exact hfr t rfl
  have hw : (laidTrace registry X cert)[j]? = some st ∧ registry.rules[st.rule]? = some R := by
    unfold stepRuleAt? at hst
    obtain ⟨st', hst', hR'⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨R', hR'', he⟩ := Option.map_eq_some_iff.mp hR'
    cases he
    exact ⟨hst', hR''⟩
  rcases laidTrace_getElem?_cases hw.1 with ⟨-, hpre⟩ | ⟨r, hr, rfl, hcs⟩
  · obtain ⟨n, -, rfl⟩ := mem_prefixSteps hpre
    exfalso
    refine hnofr ?_
    have := ruleIndex_spec hw.2
    simp only [decide_eq_true_eq] at this
    rw [hw.2, this]
  · cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e => exact h.node_of_find? hf
    | none =>
        exfalso
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none =>
            rw [classStep_dummy hf hA] at hcs
            subst hcs
            exact hnofr (by rw [hw.2, dummyStep_rule hw.2])
        | some A =>
            -- the class observes a `KU`, which its step logs, and so logs nothing else
            obtain ⟨u, s₀, rfl, hs₀, hrep⟩ := h.stepless_action hf hA
            have hs₀r : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ readCtx X :=
              Ctx.mem_expand_of_mem hs₀ rfl
            have hBt := h.evalT_action hs₀r
            simp only [NNFFormula.evalT, FormulaAtom.evalT] at hBt
            rw [TraceEval.actionAtIdx_iff, labelsOf_traceOfD] at hBt
            obtain ⟨l', hl', hBl⟩ := hBt
            have hiv : (laidRealization registry X cert).iv s₀ = laidPos registry X cert r := by
              rw [laidRealization_iv (List.mem_flatMap.mpr ⟨_, hs₀, by
                simp [Constraint.freeSlots, NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
                  TraceFormula.timeMetas]⟩), hrep]
            rw [hiv, hl] at hl'
            cases hl'
            have h1 := label_eq_of_attackerActionsAlone halone hl hBl
              (.inl ⟨_, by simp [GActionPattern.evalT, GTheory.normAction_eq,
                GActionPattern.eval, GAction.mapTerms]; rfl⟩)
            rw [h1, List.mem_singleton] at ha
            subst ha
            exact hku _ (by simp [GActionPattern.evalT, GTheory.normAction_eq,
                GActionPattern.eval, GAction.mapTerms]; rfl)

/-- **An action the step at a node's time point logs is observed at the node's slot**, under the
construction's valuation: the step is the node's (`SolvedLaid.stepOfNode`), its action the node's
action under the valuation (`node_action`), which the leaf observes at the node's slot as one to
which every solution of the equations modulo the theory gives its normal form
(`ActionsUnified`), the valuation among them (`SolvedPre.unifies`). -/
theorem SolvedLaid.observed_of_node (h : SolvedLaid registry X cert)
    (hau : ActionsUnified registry.theory X)
    {s : TimeMetaId} {n : Checker.Node Sig} (hn : Constraint.node s n ∈ X)
    {l : List (GAction Sig)}
    (hl : (labelsD registry (laidTrace registry X cert))[(laidRealization registry X cert).iv s]? =
      some l) {a : GAction Sig} (ha : a ∈ l) :
    ∃ C, Constraint.observed C s ∈ X ∧
      C.evalT registry.theory (valuation registry X) = a := by
  obtain ⟨st, hst, hagree⟩ := h.stepOfNode hn
  obtain ⟨R, st', hst', rfl⟩ := h.label_cases hl
  rw [hst] at hst'
  cases hst'
  simp only [stepView, List.mem_map] at ha
  obtain ⟨B, hB, rfl⟩ := ha
  have hnode := node_action registry.theory hagree B (Checker.Node.mem_params_of_action hB)
  obtain ⟨C, hC, hAC⟩ := hau s n hn _ (List.mem_map.mpr ⟨B, hB, rfl⟩)
  refine ⟨C, hC, ?_⟩
  rw [← hnode]
  exact (hAC _ h.unifies).symm

/-- **The leaf observes the action of each action guard at a slot of the guard's time point**
(`GuardsObservedAt`), at values of the binders at which the guards hold on the trace read off a
solved leaf, the guards being no `KU` and no `Fresh`: the step at the guard's time point logs its
action, so it is the step of a node (`SolvedBuilt.node_of_logged`), whose actions the leaf
observes at its slot (`SolvedLaid.observed_of_node`).  The slot of a binder is the slot of a node
at its time point, one for each binder: every node there has the step there. -/
theorem SolvedBuilt.guardsObservedAt (h : SolvedBuilt registry X cert)
    (hau : ActionsUnified registry.theory X)
    (halone : registry.attackerActionsAloneB = true) {g : Guarded Sig}
    (hgd : ∀ p ∈ g.guards, (∀ t, p.1 ≠ .KU t) ∧ ∀ t, p.1 ≠ .Fresh t)
    (hgs : ∀ p ∈ g.guards, p.2 ∈ g.is) {v : TermMetaId → Sig.GTerm} {w : TimeMetaId → Nat}
    (hhold : GuardsHoldAt registry.theory (traceOfD registry (laidTrace registry X cert)) g
      (laidRealization registry X cert).tv (laidRealization registry X cert).iv v w) :
    ∃ slot, GuardsObservedAt registry.theory (readCtx X) g (laidRealization registry X cert).tv
      (laidRealization registry X cert).iv v w slot := by
  classical
  let P : TimeMetaId → TimeMetaId → Prop := fun i s =>
    ∃ n, Constraint.node s n ∈ X ∧ (laidRealization registry X cert).iv s = w i
  refine ⟨fun i => if hi : ∃ s, P i s then hi.choose else i, fun p hp => ?_⟩
  -- the guard's action, at its binder's time point
  have hG := hhold.1 p hp
  simp only [FormulaAtom.evalT, overT, hgs p hp, ↓reduceIte] at hG
  rw [TraceEval.actionAtIdx_iff, labelsOf_traceOfD] at hG
  obtain ⟨l, hl, hal⟩ := hG
  -- which is no `KU` and no `Fresh`
  have hku : ∀ t, p.1.evalT registry.theory (guardVal registry.theory g.xs
      (laidRealization registry X cert).tv v) ≠ .KU t := by
    intro t ht
    cases hp1 : p.1 with
    | KU u => exact (hgd p hp).1 u hp1
    | _ => rw [hp1] at ht; simp [GActionPattern.evalT, GTheory.normAction_eq,
        GActionPattern.eval, GAction.mapTerms] at ht
  have hfr : ∀ t, p.1.evalT registry.theory (guardVal registry.theory g.xs
      (laidRealization registry X cert).tv v) ≠ .Fresh t := by
    intro t ht
    cases hp1 : p.1 with
    | Fresh u => exact (hgd p hp).2 u hp1
    | _ => rw [hp1] at ht; simp [GActionPattern.evalT, GTheory.normAction_eq,
        GActionPattern.eval, GAction.mapTerms] at ht
  obtain ⟨s, n, hn, hiv⟩ := h.node_of_logged halone hl hal hku hfr
  have hex : ∃ s, P p.2 s := ⟨s, n, hn, hiv⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨n', hn', hiv'⟩ := hex.choose_spec
  refine ⟨hiv', ?_⟩
  rw [← hiv'] at hl
  obtain ⟨C, hC, hCv⟩ := h.observed_of_node hau hn' hl hal
  refine ⟨C, List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem hC rfl, rfl⟩, ?_⟩
  rw [← hCv]
  exact GActionPattern.evalT_congr registry.theory C fun m hm =>
    laidRealization_tv (List.mem_flatMap.mpr ⟨_, hC, by
      simpa [Constraint.observed, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.termMetas] using hm⟩)

end Observed

end Tamalean.Core.Refutation.SolvedForm
