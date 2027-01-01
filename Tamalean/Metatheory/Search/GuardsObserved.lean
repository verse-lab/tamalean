module

import Tamalean.Metatheory.Search.SteplessSupplied
import Tamalean.Metatheory.Search.FormulaMoves
public import Tamalean.Metatheory.Search.GuardsMatch

/-!
# The trace read off a solved leaf logs a guard's action where the leaf observes it

A guarded universal of a solved leaf holds on the built trace where the saturation reads a match
at every value of its binders at which its guards hold (`MatchRead`).  It reads one where the leaf
observes each action guard's action at a slot of the guard's time point, one slot for each binder
(`GuardsObservedAt`, `matchRead_of_guardsObserved` in `GuardsMatch.lean`).  This file proves
that it does (`SolvedBuilt.guardsObservedAt`): a guard is no built-in `Fresh`
(`guards_of_guardedUniversals`, the check deciding the leaf's universals), and every step of the
trace that logs another action logs only actions the leaf observes at one slot laid out at the
step's position (`SolvedBuilt.observed_of_logged`).  A `KU` guard is read as any other, as
Tamarin matches a guard against every action of a system (`impliedFormulas` over `allActions`,
`Theory/Constraint/System.hs`): the trace logs a `KU` only where the leaf observes it.

* **The steps in front and the dummy steps** are `fr` steps of fresh names (`prefixSteps`,
  `dummyStep`), which log a `Fresh` alone (`fresh_of_fr_label`).  The leaf does not observe these
  actions, so a universal guarded by `Fresh` stays outside.
* **The step of a class without a node that observes an action** logs it, a `KU` (the check's
  condition on observed actions, `SolvedPre.stepless_action`), and so nothing else, every rule
  that logs a `KU` logging nothing else (`GRuleRegistry.attackerActionsAloneB`); the leaf
  observes that `KU` at a slot of the class.
* **The step of a class with a node** is the step of every node of the class
  (`SolvedLaid.stepOfNode`), whose actions the leaf observes at the node's slot as actions to
  which every solution of its equations modulo the theory gives their normal forms
  (`ActionsUnified`), the construction's valuation among them (`SolvedLaid.observed_of_node`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The guards of a guarded universal of a context whose universals the check decides are no
built-in `Fresh`** (`GuardedUniversals`, `universalDecided`). -/
theorem guards_of_guardedUniversals {X : Ctx Sig} (hg : GuardedUniversals X)
    {ψ : NNFFormula Sig} (hψ : Constraint.formula ψ ∈ readCtx X) {g : Guarded Sig}
    (hgo : guardedOf ψ = some g) :
    ∀ p ∈ g.guards, ∀ t, p.1 ≠ .Fresh t := by
  obtain ⟨hxs, his, hne, -, -⟩ := guardedOf_spec hgo
  have hX : Constraint.formula ψ ∈ X := by
    rcases Search.formula_mem_of_mem_readCtx hψ with hX | ⟨i, j, rfl⟩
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
  intro p hp t ht
  have := List.all_eq_true.mp hdec p hp
  simp [ht] at this

section Observed

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- An action an `fr` step logs is a `Fresh`. -/
theorem fresh_of_fr_label {st : StepD Sig} {a : GAction Sig}
    (ha : a ∈ (stepView registry.theory (TextbookAttacker.fr Sig) st).label) : ∃ t, a = .Fresh t := by
  simp only [stepView, TextbookAttacker.fr, List.mem_map] at ha
  obtain ⟨B, hB, rfl⟩ := ha
  simp only [List.mem_singleton] at hB
  subst hB
  refine ⟨registry.theory.normTerm
    ((GTermPattern.x (TSig := Sig.toGTermSignature)).eval st.valuation), ?_⟩
  simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.eval, GAction.mapTerms]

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

/-- **The actions a step of the trace read off a solved leaf logs are observed by the leaf at one
slot laid out at the step's position, where the step logs an action other than a `Fresh`**, under
the construction's valuation: a step in front and the dummy step of a class without a node and
without an observed action are `fr` steps, which log a `Fresh` alone (`mem_prefixSteps`,
`classStep_dummy`); the step of a class with a node is the node's, whose actions the leaf
observes at the node's slot (`SolvedLaid.node_of_find?`, `SolvedLaid.observed_of_node`); and the
step of a class without a node that observes an action logs that action, a `KU`
(`SolvedPre.stepless_action`, `SolvedBuilt.evalT_action`), and nothing else, every rule that logs
a `KU` logging nothing else (`label_eq_of_attackerActionsAlone`).  So the trace logs a `KU` only
where the leaf observes it. -/
theorem SolvedBuilt.observed_of_logged (h : SolvedBuilt registry X cert)
    (hau : ActionsUnified registry.theory X)
    (halone : registry.attackerActionsAloneB = true) {j : Nat} {l : List (GAction Sig)}
    (hl : (labelsD registry (laidTrace registry X cert))[j]? = some l) {a : GAction Sig}
    (ha : a ∈ l) (hfr : ∀ t, a ≠ .Fresh t) :
    ∃ s, (laidRealization registry X cert).iv s = j ∧ ∀ b ∈ l, ∃ C,
      (C, s) ∈ observedList (readCtx X) ∧
      C.evalT registry.theory (laidRealization registry X cert).tv = b := by
  obtain ⟨R, st, hst, hlR⟩ := h.label_cases hl
  -- an `fr` step logs a `Fresh`
  have hnofr : registry.rules[st.rule]? = some (TextbookAttacker.fr Sig) → False := by
    intro hR
    have hRR : R = TextbookAttacker.fr Sig := by
      unfold stepRuleAt? at hst
      obtain ⟨st', -, hR'⟩ := Option.bind_eq_some_iff.mp hst
      obtain ⟨R', hR'', he⟩ := Option.map_eq_some_iff.mp hR'
      cases he
      rw [hR] at hR''
      exact (Option.some.inj hR'').symm
    subst hRR
    rw [hlR] at ha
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
    | some e =>
        -- the step of a class with a node is the node's, whose actions the leaf observes
        obtain ⟨s, n, hn, hiv⟩ := h.node_of_find? hf
        refine ⟨s, hiv, fun b hb => ?_⟩
        rw [← hiv] at hl
        obtain ⟨C, hC, hCv⟩ := h.observed_of_node hau hn hl hb
        refine ⟨C, List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem hC rfl, rfl⟩, ?_⟩
        rw [← hCv]
        exact GActionPattern.evalT_congr registry.theory C fun m hm =>
          laidRealization_tv (List.mem_flatMap.mpr ⟨_, hC, by
            simpa [Constraint.observed, Constraint.termMetas, NNFFormula.termMetas,
              NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hm⟩)
    | none =>
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none =>
            exfalso
            rw [classStep_dummy hf hA] at hcs
            subst hcs
            exact hnofr (by rw [hw.2, dummyStep_rule hw.2])
        | some A =>
            -- the class observes a `KU`, which its step logs, and nothing else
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
                GAction.eval, GAction.mapTerms]; rfl⟩)
            refine ⟨s₀, hiv, fun b hb => ?_⟩
            rw [h1, List.mem_singleton] at hb
            subst hb
            exact ⟨.KU u, List.mem_filterMap.mpr ⟨_, hs₀r, rfl⟩, rfl⟩

/-- **The leaf observes the action of each action guard at a slot of the guard's time point**
(`GuardsObservedAt`), at values of the binders at which the guards hold on the trace read off a
solved leaf, the guards being no built-in `Fresh`: the step at the guard's time point logs its
action, so the leaf observes every action of that step at one slot laid out there
(`SolvedBuilt.observed_of_logged`): a node's slot, or, for the step of a class without a node,
which logs one `KU`, the slot where the leaf observes it.  The slot of a binder is such a slot, one
for each binder: every guard at the binder has its action among the actions of the step there. -/
theorem SolvedBuilt.guardsObservedAt (h : SolvedBuilt registry X cert)
    (hau : ActionsUnified registry.theory X)
    (halone : registry.attackerActionsAloneB = true) {g : Guarded Sig}
    (hgd : ∀ p ∈ g.guards, ∀ t, p.1 ≠ .Fresh t)
    (hgs : ∀ p ∈ g.guards, p.2 ∈ g.is) {v : TermMetaId → Sig.GTerm} {w : TimeMetaId → Nat}
    (hhold : GuardsHoldAt registry.theory (traceOfD registry (laidTrace registry X cert)) g
      (laidRealization registry X cert).tv (laidRealization registry X cert).iv v w) :
    ∃ slot, GuardsObservedAt registry.theory (readCtx X) g (laidRealization registry X cert).tv
      (laidRealization registry X cert).iv v w slot := by
  classical
  -- a slot laid out at the binder's time point that observes every action logged there
  let P : TimeMetaId → TimeMetaId → Prop := fun i s =>
    (laidRealization registry X cert).iv s = w i ∧
      ∀ l, (labelsD registry (laidTrace registry X cert))[w i]? = some l → ∀ b ∈ l, ∃ C,
        (C, s) ∈ observedList (readCtx X) ∧
        C.evalT registry.theory (laidRealization registry X cert).tv = b
  refine ⟨fun i => if hi : ∃ s, P i s then hi.choose else i, fun p hp => ?_⟩
  -- the guard's action, at its binder's time point
  have hG := hhold.1 p hp
  simp only [FormulaAtom.evalT, overT, hgs p hp, ↓reduceIte] at hG
  rw [TraceEval.actionAtIdx_iff, labelsOf_traceOfD] at hG
  obtain ⟨l, hl, hal⟩ := hG
  -- which is no `Fresh`
  have hfr : ∀ t, p.1.evalT registry.theory (guardVal registry.theory g.xs
      (laidRealization registry X cert).tv v) ≠ .Fresh t := by
    intro t ht
    cases hp1 : p.1 with
    | Fresh u => exact hgd p hp u hp1
    | _ => rw [hp1] at ht; simp [GActionPattern.evalT, GTheory.normAction_eq,
        GAction.eval, GAction.mapTerms] at ht
  obtain ⟨s, hiv, hobs⟩ := h.observed_of_logged hau halone hl hal hfr
  have hex : ∃ s, P p.2 s := ⟨s, hiv, fun l' hl' => by rw [hl] at hl'; cases hl'; exact hobs⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨hiv', hobs'⟩ := hex.choose_spec
  exact ⟨hiv', hobs' l hl _ hal⟩

end Observed

end Tamalean.Metatheory.Refutation.SolvedForm
