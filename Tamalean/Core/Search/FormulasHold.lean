import Tamalean.Core.Search.RealizationSound
import Tamalean.Core.Search.ProgressMoves
import Tamalean.Core.Proof.Constraints.TimeGuardSound
import Tamalean.Core.Normalized.FormulaInstSound
import Tamalean.Core.Normalized.ConstraintEvalSound

/-!
# The formulas of a solved leaf on the built trace

The construction (`SolvedForm.lean`) builds a trace from a leaf that passes the solved check
(`SolvedCheck.lean`), with a realization: a value for each metavariable of the leaf and a time
point for each of its slots.  This file proves that the leaf's formulas hold on that trace under
the realization (`NNFFormula.evalT`), from the conditions of the check, the closers the search
tests first, and what the construction's state carries, except for the formulas listed below.

* **Atoms.**  An observed action and an equation hold where the realization is proved
  (`SolvedBuilt.holdsB_action`, `SolvedBuilt.evalT_equation`).  A time equality `#i = #j` holds:
  the two slots are one class (`classRep_eq_of_tEq`), and the realization gives every slot of a
  class the class's time point, or none (`Built.realization_iv_eq_of_classRep`).  An ordering
  `#i < #j` holds where both slots have time points: the construction records a time point only
  where it keeps the orderings with the time points recorded before (`SolvedBuilt.lt_of_tLt`).
  A negated ordering `¬(#i < #j)` holds where the orderings, equalities and adjacencies of the
  leaf do: the check's condition on the layout puts the two slots in one class or orders them
  (`before`), and the closer `orderClash` refutes the order the atom negates
  (`SolvedBuilt.not_lt_of_notBefore`).
* **Connectives.**  `⊤` holds, and the leaf has no `⊥` that is not a seeded lemma: the check
  reads it as not opened.  A conjunction, a disjunction and an existential hold where their parts
  and the instance the leaf has do: the check finds the parts, or an instance, in the leaf
  (`openedIn`), and an instance at a capture-free substitution says the existential's body at
  the instance's slot or value (`NNFFormula.evalT_subst`), with the value's sort from the sort
  conditions the opening adds.

**What is left**: the seeded lemmas, which the check exempts; the universals, which the check
finds saturated; and the kinds `FormulaLeft` lists: the disequations, negated time equalities and
negated actions, an ordering one slot of which has no time point, and an existential the leaf
opens only at instances that capture a variable.  The statement takes the three as hypotheses
(`SolvedBuilt.evalT_formulas`), which `Tamalean/Core/Search/Completeness.lean` states as gaps of
the construction.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The nesting of a formula**: of its connectives and quantifiers; `0` at an atom, `⊤` and `⊥`.
A substitution keeps it (`NNFFormula.nesting_subst`). -/
def NNFFormula.nesting : NNFFormula Sig → Nat
  | .tt | .ff | .atom _ _ => 0
  | .and a b | .or a b => max a.nesting b.nesting + 1
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.nesting + 1

/-- A substitution keeps the nesting of a formula. -/
theorem NNFFormula.nesting_subst :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      (φ.subst σ ρ).nesting = φ.nesting
  | .tt, _, _ | .ff, _, _ | .atom _ _, _, _ => rfl
  | .and a b, σ, ρ | .or a b, σ, ρ => by
      simp only [NNFFormula.subst, NNFFormula.nesting, nesting_subst a, nesting_subst b]
  | .allM _ _ b, _, _ | .exM _ _ b, _, _ | .allT _ b, _, _ | .exT _ b, _, _ => by
      simp only [NNFFormula.subst, NNFFormula.nesting, nesting_subst b]

end Tamalean.Core

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The formulas of the expansion -/

/-- **A formula of a context's expansion is one of the context**, or the ordering an edge or a
chain of it adds: a node's record has no formula. -/
theorem formula_of_mem_readCtx {X : Ctx Sig} {ψ : NNFFormula Sig}
    (h : Constraint.formula ψ ∈ readCtx X) :
    Constraint.formula ψ ∈ X ∨ ∃ i j, ψ = .atom true (.tLt i j) := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, h⟩ | ⟨s, k, t, l, -, he⟩
  · exact .inl h
  · simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
      List.mem_map, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · simp only [Constraint.ltIdx, Constraint.formula.injEq] at he
    exact .inr ⟨s, t, he⟩

/-- **A sort condition of a context's expansion is one of the context**: a node's record has
none, its side conditions standing next to it. -/
theorem termCondition_of_mem_readCtx {X : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (h : Constraint.termCondition c ∈ readCtx X) : Constraint.termCondition c ∈ X := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, h⟩ | ⟨s, k, t, l, -, he⟩
  · exact h
  · simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
      List.mem_map, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · cases he

/-- **A slot of a constraint of a context's expansion is a slot of the context.** -/
theorem slot_mem_of_mem_readCtx {X : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx X)
    {t : TimeMetaId} (ht : t ∈ c.timeMetas) : t ∈ X.flatMap Constraint.timeMetas := by
  obtain ⟨y, hy, ht⟩ := Ctx.slot_of_mem_expand hc ht
  exact List.mem_flatMap.mpr ⟨y, hy, ht⟩

/-- **A metavariable of a formula of a context's expansion is one of the context.** -/
theorem meta_mem_of_formula_mem_readCtx {X : Ctx Sig} {ψ : NNFFormula Sig}
    (hc : Constraint.formula ψ ∈ readCtx X) {m : TermMetaId}
    (hm : m ∈ (Constraint.formula ψ).termMetas) : m ∈ X.flatMap Constraint.termMetas := by
  rcases formula_of_mem_readCtx hc with hc | ⟨i, j, rfl⟩
  · exact List.mem_flatMap.mpr ⟨_, hc, hm⟩
  · simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
      TraceFormula.termMetas] at hm

/-! ## What the check reads of the formulas -/

/-- **A formula of the leaf that is not a seeded lemma is opened**, where the check's condition
on formulas holds: a conjunction has both parts in the leaf, a disjunction one, an existential an
instance (`openedIn`); `⊥` is not opened. -/
theorem openedIn_of_formulaFailure {registry : GRuleRegistry Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {next : Supply}
    (h : formulaFailure registry lemmas ctx next = none) {φ : NNFFormula Sig}
    (hφ : Constraint.formula φ ∈ ctx) (hl : lemmas.contains φ = false) :
    openedIn ctx (ctx.flatMap Constraint.timeMetas).eraseDups φ = true := by
  unfold formulaFailure at h
  rw [Option.map_eq_none_iff] at h
  have h₁ : (ctx.filter fun c => match c with
      | .formula φ => !lemmas.contains φ
      | _ => true).findSome? (fun c => match c with
      | .formula φ =>
          if openedIn ctx (ctx.flatMap Constraint.timeMetas).eraseDups φ then none
          else some (FormulaFailure.unopened φ)
      | _ => none) = none := by
    revert h
    cases (ctx.filter fun c => match c with
      | .formula φ => !lemmas.contains φ
      | _ => true).findSome? (fun c => match c with
      | .formula φ =>
          if openedIn ctx (ctx.flatMap Constraint.timeMetas).eraseDups φ then none
          else some (FormulaFailure.unopened φ)
      | _ => none) with
    | none => intro _; rfl
    | some _ => intro h; simp [Option.orElse] at h
  have := List.findSome?_eq_none_iff.mp h₁ _ (List.mem_filter.mpr ⟨hφ, by simp only; rw [hl]; rfl⟩)
  simp only at this
  split at this
  · assumption
  · cases this

/-- **The slots of a negated ordering of a solved leaf are one class, or ordered**: the check's
condition on the layout (`layoutFailure`). -/
theorem layout_of_layoutFailure {v : View Sig} {ctx : Ctx Sig} (h : layoutFailure v ctx = none)
    {i j : TimeMetaId} (hc : Constraint.formula (.atom false (.tLt i j)) ∈ ctx) :
    v.rep i = v.rep j ∨ before ctx j i = true ∨ before ctx i j = true := by
  unfold layoutFailure at h
  have := List.findSome?_eq_none_iff.mp h _ hc
  simp only at this
  split at this
  · rename_i hor
    simp only [Bool.or_eq_true, beq_iff_eq] at hor
    rcases hor with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · cases this

/-- **What a leaf that passes the solved check gives of its formulas**: its formulas other than
the seeded lemmas are opened (`openedIn_of_formulaFailure`), and the slots of each of its
negated orderings are one class or ordered (`layout_of_layoutFailure`), on its expansion. -/
theorem formulas_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (h : leafFailure registry refs D lemmas l = .ok none) :
    formulaFailure registry lemmas (readCtx l.ctx) l.next = none ∧
      ∀ i j, Constraint.formula (.atom false (.tLt i j)) ∈ readCtx l.ctx →
        classRep (slotClasses (readCtx l.ctx)) i.val =
          classRep (slotClasses (readCtx l.ctx)) j.val ∨
        before (readCtx l.ctx) j i = true ∨ before (readCtx l.ctx) i j = true := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => simp [hc, Except.map] at h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      simp only [firstFailure, firstOf_cons_eq_none] at h
      obtain ⟨-, -, hlay, -, -, -, -, hform, -⟩ := h
      exact ⟨hform, fun i j hij => layout_of_layoutFailure hlay hij⟩

/-! ## The realization's time points -/

section TimePoints

variable {registry : GRuleRegistry Sig}

/-- **The realization's time point of a slot of the context** is the point the construction
recorded first for the slot's class, or `0` where it recorded none. -/
theorem Built.realization_iv_eq (s : Built Sig) (ctx : Ctx Sig) (tv : Sig.TermValuation)
    {t : TimeMetaId} (ht : t ∈ ctx.flatMap Constraint.timeMetas) :
    (s.realization registry ctx tv).iv t =
      ((s.points.find? (·.1 == classRep (slotClasses ctx) t.val)).map (·.2)).getD 0 := by
  have htimes : (s.realization registry ctx tv).times =
      (ctx.flatMap Constraint.timeMetas).eraseDups.filterMap fun t =>
        (s.points.find? (·.1 == classRep (slotClasses ctx) t.val)).map fun p => (t, p.2) := rfl
  unfold Realization.iv
  rw [htimes]
  cases hf : s.points.find? (·.1 == classRep (slotClasses ctx) t.val) with
  | none =>
      have : ((ctx.flatMap Constraint.timeMetas).eraseDups.filterMap fun t =>
          (s.points.find? (·.1 == classRep (slotClasses ctx) t.val)).map
            fun p => (t, p.2)).find? (·.1 == t) = none := by
        rw [List.find?_eq_none]
        intro q hq hqt
        obtain ⟨t', -, hq⟩ := List.mem_filterMap.mp hq
        cases hf' : s.points.find? (·.1 == classRep (slotClasses ctx) t'.val) with
        | none => rw [hf'] at hq; cases hq
        | some p =>
            rw [hf'] at hq
            simp only [Option.map_some, Option.some.injEq] at hq
            subst hq
            have : t' = t := by simpa using hqt
            subst this
            rw [hf] at hf'
            cases hf'
      simp [this]
  | some p =>
      have hmem : (t, p.2) ∈ (ctx.flatMap Constraint.timeMetas).eraseDups.filterMap fun t =>
          (s.points.find? (·.1 == classRep (slotClasses ctx) t.val)).map fun p => (t, p.2) :=
        List.mem_filterMap.mpr ⟨t, List.mem_eraseDups.mpr ht, by rw [hf]; rfl⟩
      cases hq : ((ctx.flatMap Constraint.timeMetas).eraseDups.filterMap fun t =>
          (s.points.find? (·.1 == classRep (slotClasses ctx) t.val)).map
            fun p => (t, p.2)).find? (·.1 == t) with
      | none => exact absurd (List.find?_eq_none.mp hq _ hmem) (by simp)
      | some q =>
          have hqt : q.1 = t := by simpa using List.find?_some hq
          obtain ⟨t', -, hq'⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hq)
          cases hf' : s.points.find? (·.1 == classRep (slotClasses ctx) t'.val) with
          | none => rw [hf'] at hq'; cases hq'
          | some p' =>
              rw [hf'] at hq'
              simp only [Option.map_some, Option.some.injEq] at hq'
              subst hq'
              simp only at hqt
              subst hqt
              rw [hf] at hf'
              cases hf'
              rfl

/-- **Two slots of one class have one time point** in the realization: the point recorded for
the class, or none. -/
theorem Built.realization_iv_eq_of_classRep (s : Built Sig) (ctx : Ctx Sig)
    (tv : Sig.TermValuation) {a b : TimeMetaId} (ha : a ∈ ctx.flatMap Constraint.timeMetas)
    (hb : b ∈ ctx.flatMap Constraint.timeMetas)
    (h : classRep (slotClasses ctx) a.val = classRep (slotClasses ctx) b.val) :
    (s.realization registry ctx tv).iv a = (s.realization registry ctx tv).iv b := by
  rw [Built.realization_iv_eq s ctx tv ha, Built.realization_iv_eq s ctx tv hb, h]

end TimePoints

/-! ## The atoms -/

section Atoms

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
variable {X : Ctx Sig} {cert : Certificate Sig} {gs : List (Group Sig)} {s : Built Sig}

/-- The realization of the leaf `X` the construction's state `s` records. -/
abbrev leafRealization (registry : GRuleRegistry Sig) (X : Ctx Sig) (s : Built Sig) :
    Realization Sig :=
  s.realization registry X (valuation registry (readCtx X))

/-- **An ordering of a solved leaf holds on the built trace where both slots have time points**:
the class of the later slot records the class of the earlier one as ordered before it
(`Group.before`), and the construction records a time point only where it keeps those orderings
with the time points recorded so far (`Built.Sound.ordered`). -/
theorem SolvedBuilt.lt_of_tLt (h : SolvedBuilt registry D X cert gs s) {i j : TimeMetaId}
    (hc : Constraint.formula (.atom true (.tLt i j)) ∈ readCtx X)
    (hi : i ∈ (leafRealization registry X s).times.map Prod.fst)
    (hj : j ∈ (leafRealization registry X s).times.map Prod.fst) :
    (leafRealization registry X s).iv i < (leafRealization registry X s).iv j := by
  have hs := Built.realization_iv s X _ hi
  have ht := Built.realization_iv s X _ hj
  rw [← slotClasses_readCtx] at hs ht
  obtain ⟨nodes, -, rfl⟩ := groups_eq h.groups
  have hr : classRep (slotClasses (readCtx X)) j.val ∈
      classReps (readCtx X) (slotClasses (readCtx X)) := by
    unfold classReps
    rw [List.mem_mergeSort, List.mem_eraseDups]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hc, by simp [constraintSlots]⟩)
  refine h.sound.ordered _ hs _ ht _ (List.mem_map_of_mem hr) rfl ?_
  exact List.mem_filterMap.mpr ⟨_, hc, by simp⟩

/-- **A time equality of a solved leaf holds on the built trace**: its two slots are one class
(`classRep_eq_of_tEq`), whose slots the realization gives one time point. -/
theorem SolvedBuilt.eq_of_tEq {i j : TimeMetaId}
    (hc : Constraint.formula (.atom true (.tEq i j)) ∈ readCtx X) :
    (leafRealization registry X s).iv i = (leafRealization registry X s).iv j := by
  have hrep := classRep_eq_of_tEq hc
  rw [slotClasses_readCtx] at hrep
  exact Built.realization_iv_eq_of_classRep s X _
    (slot_mem_of_mem_readCtx hc (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
      NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]))
    (slot_mem_of_mem_readCtx hc (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
      NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])) hrep

/-- **A negated ordering of a solved leaf holds on the built trace where the leaf's orderings,
time equalities and adjacencies do**: the check's condition on the layout puts its two slots in
one class, which the realization gives one time point, or orders them as the atom says
(`before`, sound where those hold: `reachN_sound`), and the closer `orderClash`, which the search
tests first, refutes the order it negates. -/
theorem not_lt_of_notBefore {iv : TimeValuation} {ctx : Ctx Sig} {i j : TimeMetaId}
    (hlay : classRep (slotClasses ctx) i.val = classRep (slotClasses ctx) j.val ∨
      before ctx j i = true ∨ before ctx i j = true)
    (hclash : orderClash ctx = false)
    (hc : Constraint.formula (.atom false (.tLt i j)) ∈ ctx)
    (hclass : classRep (slotClasses ctx) i.val = classRep (slotClasses ctx) j.val → iv i = iv j)
    (hlt : ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ ctx → iv a < iv b)
    (heq : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ ctx → iv a = iv b)
    (hadj : ∀ e ∈ adjEdges ctx, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2)) :
    ¬ iv i < iv j := by
  rcases hlay with hrep | hb | hb
  · rw [hclass hrep]; exact Nat.lt_irrefl _
  · have hlt' : ∀ e ∈ ltEdges ctx, iv e.1 < iv e.2 := by
      intro e he
      simp only [ltEdges, List.mem_filterMap] at he
      obtain ⟨c, hc, hce⟩ := he
      split at hce
      · cases hce; exact hlt _ _ hc
      · simp at hce
    have heq' : ∀ e ∈ eqEdges ctx, iv e.1 = iv e.2 := by
      intro e he
      simp only [eqEdges, List.mem_filterMap] at he
      obtain ⟨c, hc, hce⟩ := he
      split at hce
      · cases hce; exact heq _ _ hc
      · simp at hce
    simp only [before, List.contains_iff_mem] at hb
    have := (reachN_sound (s := j) hlt' heq' (leEdges_sound hlt' hadj) _ _ (by simp)
      (by simp)).2 i hb
    omega
  · have : orderClash ctx = true :=
      List.any_eq_true.mpr ⟨_, hc, by simp only; exact hb⟩
    rw [hclash] at this
    cases this

/-- **An observed action of a solved leaf holds on the built trace**, where its slot has a time
point: the step there logs it (`SolvedBuilt.holdsB_action`). -/
theorem SolvedBuilt.evalT_action (h : SolvedBuilt registry D X cert gs s)
    (hplaced : ∀ c ∈ X, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst)
    {A : GActionPattern Sig} {t : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action A t)) ∈ readCtx X) :
    (NNFFormula.atom true (.action A t)).evalT registry.theory (traceOfD registry s.steps.reverse)
      (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  have hX : Constraint.formula (.atom true (.action A t)) ∈ X := by
    rcases formula_of_mem_readCtx hc with hX | ⟨i, j, he⟩
    · exact hX
    · cases he
  have hpt := hplaced _ hX rfl t (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
    NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
  have hB := h.holdsB_action hX (Built.realization_iv s X _ hpt)
    (tv := (leafRealization registry X s).tv)
    (fun m hm => Built.realization_tv s X _ (List.mem_flatMap.mpr ⟨_, hX, by
      simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm⟩)) (leafRealization registry X s).π
  exact evalT_of_formulaB (by rw [labelsOf_traceOfD]; exact hB)

/-- **An equation of a solved leaf holds on the built trace**: the solved check finds its sides
equal after the definitions, or as open terms, and the construction's valuation gives them one
value (`eval_eq_of_equated`). -/
theorem SolvedBuilt.evalT_equation (h : SolvedBuilt registry D X cert gs s)
    {a b : Sig.GTermPattern} (hc : Constraint.formula (.atom true (.mEq a b)) ∈ readCtx X) :
    (NNFFormula.atom true (.mEq a b)).evalT registry.theory (traceOfD registry s.steps.reverse)
      (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  have hX : Constraint.formula (.atom true (.mEq a b)) ∈ X := by
    rcases formula_of_mem_readCtx hc with hX | ⟨i, j, he⟩
    · exact hX
    · cases he
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have hn := List.findSome?_eq_none_iff.mp hE _ hc
  have heq : equated registry (leafView registry X cert).defs
      ((leafView registry X cert).defs.length + 1) a b = true := by
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    simp [hne] at hn
  have hnd := h.noDestructor _ hX
  simp only [Constraint.constructorOnly, NNFFormula.constructorOnly, FormulaAtom.toTrace,
    TraceFormula.constructorOnly, Bool.and_eq_true] at hnd
  have hv : a.eval (valuation registry (readCtx X)) = b.eval (valuation registry (readCtx X)) :=
    eval_eq_of_equated (read := readCtx X) h.structural h.noDestructor.expand hnd.1 hnd.2 heq
  have htv : ∀ m ∈ a.metas ++ b.metas, (leafRealization registry X s).tv m =
      valuation registry (readCtx X) m := fun m hm =>
    Built.realization_tv s X _ (List.mem_flatMap.mpr ⟨_, hX, by
      simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm⟩)
  have ha := GTermPattern.eval_congr a fun m hm => htv m (List.mem_append_left _ hm)
  have hb := GTermPattern.eval_congr b fun m hm => htv m (List.mem_append_right _ hm)
  simp only [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq, ha, hb, hv]

/-- **A sort condition of a solved leaf's expansion holds** under the realization's values. -/
theorem SolvedBuilt.condB_of_mem (h : SolvedBuilt registry D X cert gs s)
    {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ readCtx X) :
    condB registry.theory (leafRealization registry X s).tv c = true := by
  have hX := termCondition_of_mem_readCtx hc
  exact h.holdsB_termCondition hX (fun m hm => Built.realization_tv s X _
    (List.mem_flatMap.mpr ⟨_, hX, by simpa [Constraint.termMetas] using hm⟩)) (fun _ => 0)
    fun _ _ => none

end Atoms

/-! ## Existentials -/

section Existentials

variable {T : GTheory Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}

/-- **A conjunction of signed atoms holds where each of its atoms does.** -/
theorem evalT_of_conjSignedAtoms :
    ∀ (body : NNFFormula Sig) (atoms : List (Bool × FormulaAtom Sig)),
      conjSignedAtoms body = some atoms →
      (∀ sa ∈ atoms, (NNFFormula.atom sa.1 sa.2).evalT T dt tv iv) → body.evalT T dt tv iv
  | .atom b a, atoms, h, hall => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      exact hall _ List.mem_cons_self
  | .and l r, atoms, h, hall => by
      simp only [conjSignedAtoms] at h
      cases hl : conjSignedAtoms l with
      | none => simp [hl] at h
      | some ls =>
          cases hr : conjSignedAtoms r with
          | none => simp [hl, hr] at h
          | some rs =>
              simp only [hl, hr, Option.some.injEq] at h
              subst h
              exact ⟨evalT_of_conjSignedAtoms l ls hl fun sa hsa =>
                  hall sa (List.mem_append_left _ hsa),
                evalT_of_conjSignedAtoms r rs hr fun sa hsa =>
                  hall sa (List.mem_append_right _ hsa)⟩
  | .tt, _, h, _ | .ff, _, h, _ | .or _ _, _, h, _ | .allM _ _ _, _, h, _
  | .exM _ _ _, _, h, _ | .allT _ _, _, h, _ | .exT _ _, _, h, _ => by
      simp [conjSignedAtoms] at h

/-- **An atom with its bound slot renamed to `#p`** says the atom with the bound slot at `#p`'s
time point. -/
theorem evalT_atom_of_renameSlot {b : Bool} {a : FormulaAtom Sig} {bound p : TimeMetaId}
    (h : (NNFFormula.atom b (a.renameSlot bound p)).evalT T dt tv iv) :
    (NNFFormula.atom b a).evalT T dt tv (iv.set bound (iv p)) := by
  have e := FormulaAtom.renameSlot_evalT T (dt := dt) (tv := tv) (iv' := iv)
    (ivb := iv.set bound (iv p)) (src := bound) (dst := p) a (by simp [TimeValuation.set])
    (fun s _ hs => by simp [TimeValuation.set, hs])
  cases b <;> simp only [NNFFormula.evalT] at h ⊢ <;> rw [← e] <;> exact h

/-- **An existential of a time point holds where an instance of its body at a slot does**, at a
capture-free renaming: the body at the slot's time point. -/
theorem evalT_exT_of_instance {bound p : TimeMetaId} {body : NNFFormula Sig}
    (hcf : body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j) = true)
    (h : (body.subst (fun y => .metaVar y) (fun j => if j = bound then p else j)).evalT T dt tv
      iv) :
    (NNFFormula.exT bound body).evalT T dt tv iv := by
  rw [NNFFormula.evalT_subst T dt body _ _ tv iv hcf] at h
  refine ⟨iv p, ?_⟩
  have hiv : (fun j => iv (if j = bound then p else j)) = iv.set bound (iv p) := by
    funext j
    by_cases hj : j = bound <;> simp [TimeValuation.set, hj]
  rw [hiv] at h
  simp only [GTermPattern.eval_metaVar] at h
  exact (NNFFormula.evalT_normalizeTv T dt body tv _).mpr h

/-- **An existential of a message holds where an instance of its body at a metavariable does**,
at a capture-free substitution, where the metavariable's value has the existential's sort: the
body at that value. -/
theorem evalT_exM_of_instance {so : VarSort} {x k : TermMetaId} {body : NNFFormula Sig}
    (hcf : body.captureFree (openMsgSubst x k) id = true)
    (hsort : so.ok (T.normTerm (tv k)))
    (h : (body.subst (openMsgSubst x k) id).evalT T dt tv iv) :
    (NNFFormula.exM so x body).evalT T dt tv iv := by
  rw [NNFFormula.evalT_subst T dt body _ _ tv iv hcf] at h
  refine ⟨tv k, hsort, ?_⟩
  refine (NNFFormula.evalT_normalizeTv T dt body _ iv).mpr ?_
  have hfun : (fun y => T.normTerm (TermValuation.set tv x (T.normTerm (tv k)) y)) =
      fun y => T.normTerm ((openMsgSubst x k y).eval tv) := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp [TermValuation.set, openMsgSubst, T.normTerm_idempotent]
    · simp [TermValuation.set, openMsgSubst, hy]
  rw [hfun]
  exact h

end Existentials

/-! ## The formulas of a solved leaf -/

/-- **The formulas of a solved leaf other than its universals whose truth on the built trace
this file does not prove**, the leaf being `X` and the slots with a time point `placed`: a
disequation, a negated time equality and a negated action; an ordering one slot of which has no
time point; an existential of a time point over a body that is not a conjunction of atoms, at
every slot at which the leaf has its instance a renaming that captures a variable; and an
existential of a message, at every metavariable at which the leaf has its instance and the sort
conditions of its sort a substitution that captures one. -/
def FormulaLeft (X : Ctx Sig) (placed : List TimeMetaId) : NNFFormula Sig → Prop
  | .atom false (.mEq _ _) | .atom false (.tEq _ _) | .atom false (.action _ _) => True
  | .atom true (.tLt i j) => i ∉ placed ∨ j ∉ placed
  | .exT bound body => conjSignedAtoms body = none ∧
      ∀ p, Constraint.formula (body.subst (fun y => .metaVar y)
          (fun j => if j = bound then p else j)) ∈ readCtx X →
        body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j) = false
  | .exM so x body => ∀ k : TermMetaId,
      Constraint.formula (body.subst (openMsgSubst x k) id) ∈ readCtx X →
      (sortConditions so k).all (readCtx X).contains = true →
        body.captureFree (openMsgSubst x k) id = false
  | _ => False

section Formulas

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
variable {X : Ctx Sig} {cert : Certificate Sig} {gs : List (Group Sig)} {s : Built Sig}

/-- **The value of an opened metavariable has its sort**, where the leaf has the sort conditions
the opening adds (`sortConditions`): they hold under the realization's values. -/
theorem SolvedBuilt.sort_ok (h : SolvedBuilt registry D X cert gs s) {so : VarSort}
    {k : TermMetaId} (hk : (sortConditions so k).all (readCtx X).contains = true) :
    so.ok (registry.theory.normTerm ((leafRealization registry X s).tv k)) := by
  cases so with
  | msg => trivial
  | fresh =>
      have hc : Constraint.termCondition (.isFresh (.metaVar k)) ∈ readCtx X := by
        simpa [sortConditions] using hk
      have := h.condB_of_mem hc
      simp only [condB, GTermPattern.eval_metaVar] at this
      simp only [VarSort.ok]
      split at this
      · rename_i n hn; rw [hn]; trivial
      · cases this
  | pub =>
      have hc : Constraint.termCondition (.isConst (.metaVar k)) ∈ readCtx X := by
        simpa [sortConditions] using hk
      have := h.condB_of_mem hc
      simp only [condB, GTermPattern.eval_metaVar] at this
      simp only [VarSort.ok]
      split at this
      · rename_i n hn; rw [hn]; trivial
      · cases this

/-- **The formulas of a solved leaf hold on the built trace** under the realization, where the
seeded lemmas the leaf has, its universals and the formulas left (`FormulaLeft`) do.  The leaf
`X` passes the check's conditions on formulas and on the layout, the closer `orderClash` does not
close it, and the construction gives a time point to every slot of its steps, facts and observed
actions.

By induction on the nesting of the formula: an atom by its kind (`SolvedBuilt.evalT_action`,
`SolvedBuilt.evalT_equation`, `SolvedBuilt.eq_of_tEq`, `SolvedBuilt.lt_of_tLt`,
`not_lt_of_notBefore`), a negated ordering from the leaf's orderings, time equalities and
adjacencies; a conjunction, a disjunction and an existential of a time point over a conjunction
of atoms from the parts and the instance the check finds in the leaf (`openedIn`); another
existential from an instance the leaf has at a capture-free substitution (`evalT_exT_of_instance`,
`evalT_exM_of_instance`). -/
theorem SolvedBuilt.evalT_formulas (h : SolvedBuilt registry D X cert gs s)
    {lemmas : List (NNFFormula Sig)} {next : Supply}
    (hform : formulaFailure registry lemmas (readCtx X) next = none)
    (hlay : ∀ i j, Constraint.formula (.atom false (.tLt i j)) ∈ readCtx X →
      classRep (slotClasses (readCtx X)) i.val = classRep (slotClasses (readCtx X)) j.val ∨
        before (readCtx X) j i = true ∨ before (readCtx X) i j = true)
    (hclash : orderClash (readCtx X) = false)
    (hplaced : ∀ c ∈ X, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv)
    (huniv : ∀ ψ, Constraint.formula ψ ∈ readCtx X → lemmas.contains ψ = false →
      isUniversal ψ = true →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv)
    (hleft : ∀ ψ, Constraint.formula ψ ∈ readCtx X → lemmas.contains ψ = false →
      FormulaLeft X ((leafRealization registry X s).times.map Prod.fst) ψ →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv) :
    ∀ ψ, Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  -- a seeded lemma, or a formula left, holds
  have hbase : ∀ ψ, Constraint.formula ψ ∈ readCtx X →
      (lemmas.contains ψ = false →
        FormulaLeft X ((leafRealization registry X s).times.map Prod.fst) ψ) →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv := by
    intro ψ hψ hl
    cases hc : lemmas.contains ψ
    · exact hleft ψ hψ hc (hl hc)
    · exact hlem ψ (List.contains_iff_mem.mp hc) hψ
  -- a universal holds
  have hall : ∀ φ, Constraint.formula φ ∈ readCtx X → isUniversal φ = true →
      φ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv := by
    intro φ hφ hu
    cases hl : lemmas.contains φ
    · exact huniv φ hφ hl hu
    · exact hlem φ (List.contains_iff_mem.mp hl) hφ
  -- the orderings, time equalities and adjacencies of the leaf hold
  have hlt : ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ readCtx X →
      (leafRealization registry X s).iv a < (leafRealization registry X s).iv b := by
    intro a b hc
    by_cases hp : a ∈ (leafRealization registry X s).times.map Prod.fst ∧
        b ∈ (leafRealization registry X s).times.map Prod.fst
    · exact h.lt_of_tLt hc hp.1 hp.2
    · have := hbase _ hc fun _ => by
        simp only [FormulaLeft]
        exact (not_and_or.mp hp)
      simpa [NNFFormula.evalT, FormulaAtom.evalT] using this
  have heq : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ readCtx X →
      (leafRealization registry X s).iv a = (leafRealization registry X s).iv b :=
    fun a b hc => SolvedBuilt.eq_of_tEq hc
  have hadj : ∀ e ∈ adjEdges (readCtx X), ∀ k, ¬ ((leafRealization registry X s).iv e.1 < k ∧
      k < (leafRealization registry X s).iv e.2) := by
    intro e he k hk
    simp only [adjEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · rename_i k₀ a k' k'' b
      split_ifs at hce with hg
      obtain ⟨rfl, rfl, hak, hbk⟩ := hg
      cases hce
      have hholds := hall _ hc rfl
      simp only [NNFFormula.evalT, FormulaAtom.evalT] at hholds
      have := hholds k
      simp only [TimeValuation.set, hak, hbk, ↓reduceIte] at this
      simp only at hk
      omega
    · simp at hce
  -- by induction on the nesting
  suffices H : ∀ n ψ, ψ.nesting < n → Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv from
    fun ψ hψ => H _ ψ (Nat.lt_succ_self _) hψ
  intro n
  induction n with
  | zero => intro ψ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      intro ψ hn hψ
      cases hl : lemmas.contains ψ
      swap
      · exact hlem ψ (List.contains_iff_mem.mp hl) hψ
      have hop := openedIn_of_formulaFailure hform hψ hl
      cases ψ with
      | tt => trivial
      | ff => simp [openedIn] at hop
      | atom b a =>
          cases b with
          | false =>
              cases a with
              | action A t => exact hbase _ hψ fun _ => trivial
              | mEq p q => exact hbase _ hψ fun _ => trivial
              | tEq i j => exact hbase _ hψ fun _ => trivial
              | tLt i j =>
                  have hrep : classRep (slotClasses (readCtx X)) i.val =
                      classRep (slotClasses (readCtx X)) j.val →
                      (leafRealization registry X s).iv i =
                        (leafRealization registry X s).iv j := by
                    intro hr
                    rw [slotClasses_readCtx] at hr
                    exact Built.realization_iv_eq_of_classRep s X _
                      (slot_mem_of_mem_readCtx hψ (by simp [Constraint.timeMetas,
                        NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
                        TraceFormula.timeMetas]))
                      (slot_mem_of_mem_readCtx hψ (by simp [Constraint.timeMetas,
                        NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
                        TraceFormula.timeMetas])) hr
                  exact not_lt_of_notBefore (hlay i j hψ) hclash hψ hrep hlt heq hadj
          | true =>
              cases a with
              | action A t => exact h.evalT_action hplaced hψ
              | mEq p q => exact h.evalT_equation hψ
              | tEq i j => exact heq i j hψ
              | tLt i j => exact hlt i j hψ
      | and a b =>
          simp only [openedIn, Bool.and_eq_true, List.contains_iff_mem] at hop
          simp only [NNFFormula.nesting] at hn
          exact ⟨ih a (by omega) hop.1, ih b (by omega) hop.2⟩
      | or a b =>
          simp only [openedIn, Bool.or_eq_true, List.contains_iff_mem] at hop
          simp only [NNFFormula.nesting] at hn
          rcases hop with hop | hop
          · exact .inl (ih a (by omega) hop)
          · exact .inr (ih b (by omega) hop)
      | allM so x body => exact huniv _ hψ hl rfl
      | allT i body => exact huniv _ hψ hl rfl
      | exT bound body =>
          simp only [NNFFormula.nesting] at hn
          cases hca : conjSignedAtoms body with
          | some atoms =>
              simp only [openedIn, hca, List.any_eq_true, List.all_eq_true,
                List.contains_iff_mem] at hop
              obtain ⟨p, -, hp⟩ := hop
              refine ⟨(leafRealization registry X s).iv p, ?_⟩
              refine evalT_of_conjSignedAtoms body atoms hca fun sa hsa => ?_
              exact evalT_atom_of_renameSlot (ih _ (by simp [NNFFormula.nesting]; omega)
                (hp sa hsa))
          | none =>
              by_cases hinst : ∃ p, Constraint.formula (body.subst (fun y => .metaVar y)
                  (fun j => if j = bound then p else j)) ∈ readCtx X ∧
                  body.captureFree (fun y => .metaVar y)
                    (fun j => if j = bound then p else j) = true
              · obtain ⟨p, hp, hcf⟩ := hinst
                exact evalT_exT_of_instance hcf
                  (ih _ (by rw [NNFFormula.nesting_subst]; omega) hp)
              · refine hbase _ hψ fun _ => ⟨hca, fun p hp => ?_⟩
                cases hcf : body.captureFree (fun y => .metaVar y)
                    (fun j => if j = bound then p else j)
                · rfl
                · exact absurd ⟨p, hp, hcf⟩ hinst
      | exM so x body =>
          simp only [NNFFormula.nesting] at hn
          by_cases hinst : ∃ k : TermMetaId,
              Constraint.formula (body.subst (openMsgSubst x k) id) ∈ readCtx X ∧
              (sortConditions so k).all (readCtx X).contains = true ∧
              body.captureFree (openMsgSubst x k) id = true
          · obtain ⟨k, hk, hsort, hcf⟩ := hinst
            exact evalT_exM_of_instance hcf (h.sort_ok hsort)
              (ih _ (by rw [NNFFormula.nesting_subst]; omega) hk)
          · refine hbase _ hψ fun _ => fun k hk hsort => ?_
            cases hcf : body.captureFree (openMsgSubst x k) id
            · rfl
            · exact absurd ⟨k, hk, hsort, hcf⟩ hinst

end Formulas

end Tamalean.Core.Refutation.SolvedForm
