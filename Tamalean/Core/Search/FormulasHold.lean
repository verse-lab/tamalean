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
  `#i < #j`, the leaf's or one an edge or a chain of it adds, holds: the construction gives both
  slots time points (`needsTimePoint`), and records a time point only where it keeps the
  orderings with the time points recorded before (`SolvedBuilt.lt_of_tLt`).  A negated time
  equality `¬(#i = #j)` holds: the construction gives both slots time points, and records a time
  point only where no class the leaf separates from its class by a negated time equality has it
  (`SolvedBuilt.ne_of_notTEq`).
  A negated ordering `¬(#i < #j)` holds where the orderings, equalities and adjacencies of the
  leaf do: the check's condition on the layout puts the two slots in one class or orders them
  (`before`), and the closer `orderClash` refutes the order the atom negates
  (`SolvedBuilt.not_lt_of_notBefore`).
* **Disequations and negated actions.**  The check finds the sides of `a ≠ b` not `equated`, and
  where the construction's names for the variables the leaf leaves open are faithful
  (`OpenNamesFaithful`) the valuation gives them two values (`SolvedBuilt.evalT_disequation`).
  The names are faithful wherever no name the leaf or the rules mention has a prime
  (`openNamesFaithful_of_unprimedNamesB`): every public name the construction gives has one
  (`publicName`: `A'`, `B'`, …), and two variables get two names (`openNames_injective`).  A
  negated action at a class with a node is not logged by the step at the class's time point, the
  class's step, whose actions the leaf observes: one of the negated action's value would be equal
  to it as an open action, which the closer `openContra` refutes (`SolvedBuilt.evalT_notAction`).
  A negated action at a class without a node holds where those names are faithful and every
  rule that logs a `KU` or a `K` logs nothing else (`GRuleRegistry.attackerActionsAloneB`), as
  the attacker's rules do: the check finds a `KU` or a `K` observed at the class, which the step
  at its time point logs, and logs alone (`SolvedBuilt.evalT_notAction_stepless`).
* **Connectives.**  `⊤` holds, and the leaf has no `⊥` that is not a seeded lemma: the check
  reads it as not opened.  A conjunction, a disjunction and an existential hold where their parts
  and the instance the leaf has do: the check finds the parts, or an instance, in the leaf
  (`openedIn`), and an instance at a capture-free substitution says the existential's body at
  the instance's slot or value (`NNFFormula.evalT_subst`), with the value's sort from the sort
  conditions the opening adds.

* **Statements that no step lies between two slots** (`Constraint.adjacent`) hold: the
  construction records a time point for the second slot's class only where the first's has one,
  at most one before it (`SolvedBuilt.adjacent`).

**What is left**: the seeded lemmas, which the check exempts, and the other universals, which the
check finds saturated.  The statement takes the two as hypotheses (`SolvedBuilt.evalT_formulas`),
a universal's with the less nested formulas: `Tamalean/Core/Search/Completeness.lean` states the
first as a precondition of its statements, and `UniversalsHold.lean` proves the second where the
saturation reads a match at every value of a universal's binders at which its guards hold, which
`GuardsMatch.lean` proves where what is left of it holds, a gap of the construction that
`Completeness.lean` states.  The statement also asks that every slot of the
leaf that needs a time point have one (`needsTimePoint`: the construction fails where it gives
one none); that no name of the leaf and none of the rules has a prime (`Ctx.unprimedNamesB`,
`GRuleRegistry.unprimedNamesB`): every context the checker reaches from a seed of the scope has
none (`Search.Invariant.shape`); and that every rule that logs a `KU` or a `K` logs nothing
else (`GRuleRegistry.attackerActionsAloneB`), which the scope asks of a model.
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

/-- A renaming keeps the nesting of a formula. -/
theorem NNFFormula.nesting_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).nesting = φ.nesting
  | .tt | .ff | .atom _ _ => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.mapVars, NNFFormula.nesting, nesting_mapVars f g a,
        nesting_mapVars f g b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.mapVars, NNFFormula.nesting, nesting_mapVars f g b]

/-- A substitution with the binders renamed apart keeps the nesting of a formula. -/
theorem NNFFormula.nesting_substApart (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) : (φ.substApart σ ρ).nesting = φ.nesting := by
  unfold NNFFormula.substApart
  split
  · exact nesting_subst φ σ ρ
  · rw [nesting_subst, nesting_mapVars]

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
  rw [formulaFailure_eq] at h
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
  rw [layoutFailure_eq] at h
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
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (h : leafFailure registry D lemmas l = .ok none) :
    formulaFailure registry lemmas (readCtx l.ctx) l.next = none ∧
      ∀ i j, Constraint.formula (.atom false (.tLt i j)) ∈ readCtx l.ctx →
        classRep (slotClasses (readCtx l.ctx)) i.val =
          classRep (slotClasses (readCtx l.ctx)) j.val ∨
        before (readCtx l.ctx) j i = true ∨ before (readCtx l.ctx) i j = true := by
  unfold leafFailure at h
  cases hc : certificate registry l with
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

/-- **A negated time equality of a solved leaf holds on the built trace where both slots have
time points**: the class of the second slot records the class of the first as separated from it
(`Group.apart`), and the construction records a time point only where no class so separated has
it (`Built.Sound.apart`).  Where the two slots are one class, that class records itself, and gets
no time point. -/
theorem SolvedBuilt.ne_of_notTEq (h : SolvedBuilt registry D X cert gs s) {i j : TimeMetaId}
    (hc : Constraint.formula (.atom false (.tEq i j)) ∈ readCtx X)
    (hi : i ∈ (leafRealization registry X s).times.map Prod.fst)
    (hj : j ∈ (leafRealization registry X s).times.map Prod.fst) :
    (leafRealization registry X s).iv i ≠ (leafRealization registry X s).iv j := by
  have hs := Built.realization_iv s X _ hi
  have ht := Built.realization_iv s X _ hj
  rw [← slotClasses_readCtx] at hs ht
  obtain ⟨nodes, -, rfl⟩ := groups_eq h.groups
  have hr : classRep (slotClasses (readCtx X)) j.val ∈
      classReps (readCtx X) (slotClasses (readCtx X)) := by
    unfold classReps
    rw [List.mem_mergeSort, List.mem_eraseDups]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hc, by simp [constraintSlots]⟩)
  refine h.sound.apart _ hs _ ht _ (List.mem_map_of_mem hr) rfl ?_
  refine List.mem_filterMap.mpr ⟨_, hc, ?_⟩
  by_cases hij : classRep (slotClasses (readCtx X)) i.val =
      classRep (slotClasses (readCtx X)) j.val
  · simp [hij]
  · simp [hij]

/-- **A statement of a solved leaf that no step lies between two slots holds on the built
trace** (`Constraint.adjacent`): no time point lies strictly between theirs.  The class of the
second slot records the class of the first (`Group.adjAfter`), and the construction records a
time point for it only where the first has one, at most one before it (`Built.Sound.adjacent`,
`Built.Sound.adjacentPlaced`); a slot without a time point has the time point `0`, after which
nothing lies before. -/
theorem SolvedBuilt.adjacent (h : SolvedBuilt registry D X cert gs s) :
    ∀ e ∈ adjEdges (readCtx X), ∀ k, ¬ ((leafRealization registry X s).iv e.1 < k ∧
      k < (leafRealization registry X s).iv e.2) := by
  intro e he k hk
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp he
  -- the statement is a formula of the leaf, with its two slots
  have hshape : ∃ φ, c = .formula φ ∧ adjacentSlots? φ = some e := by
    split at hce
    · rename_i k₀ a k' k'' b
      split_ifs at hce with hg
      cases hce
      exact ⟨_, rfl, by simp [adjacentSlots?, hg]⟩
    · cases hce
  obtain ⟨φ, rfl, hφ⟩ := hshape
  obtain ⟨a, b⟩ := e
  have hX : Constraint.formula φ ∈ X := by
    rcases formula_of_mem_readCtx hc with hX | ⟨i, j, rfl⟩
    · exact hX
    · simp [adjacentSlots?] at hφ
  have hslots : a ∈ X.flatMap Constraint.timeMetas ∧ b ∈ X.flatMap Constraint.timeMetas := by
    unfold adjacentSlots? at hφ
    split at hφ
    · rename_i k₀ a' k' k'' b'
      split_ifs at hφ
      cases hφ
      exact ⟨List.mem_flatMap.mpr ⟨_, hX, by simp [Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]⟩,
        List.mem_flatMap.mpr ⟨_, hX, by simp [Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]⟩⟩
    · cases hφ
  simp only at hk
  rw [Built.realization_iv_eq s X _ hslots.1, Built.realization_iv_eq s X _ hslots.2] at hk
  cases hfb : s.points.find? (·.1 == classRep (slotClasses X) b.val) with
  | none => rw [hfb] at hk; simp at hk
  | some q =>
      have hq := List.mem_of_find?_eq_some hfb
      have hq1 : q.1 = classRep (slotClasses X) b.val := by simpa using List.find?_some hfb
      by_cases hab : classRep (slotClasses X) a.val = classRep (slotClasses X) b.val
      · rw [hab] at hk; omega
      obtain ⟨g, hg, hrep, -⟩ := h.sound.placed q hq
      obtain ⟨nodes, -, rfl⟩ := groups_eq h.groups
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
      have hmem : classRep (slotClasses X) a.val ∈
          (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
            (valuation registry (readCtx X)) nodes r).adjAfter := by
        simp only [Group.of] at hrep ⊢
        refine List.mem_filterMap.mpr ⟨_, hc, ?_⟩
        simp only [hφ, slotClasses_readCtx]
        rw [ite_eq_left (by rw [hrep, hq1]; simp)]
      obtain ⟨p, hp, hpa⟩ := h.sound.adjacentPlaced q hq _ hg hrep _ hmem
        (by rw [hq1]; exact hab)
      cases hfa : s.points.find? (·.1 == classRep (slotClasses X) a.val) with
      | none => exact absurd (List.find?_eq_none.mp hfa p hp) (by simp [hpa])
      | some p' =>
          have hp' := List.mem_of_find?_eq_some hfa
          have hp'1 : p'.1 = classRep (slotClasses X) a.val := by simpa using List.find?_some hfa
          have := h.sound.adjacent p' hp' q hq _ hg hrep (by rw [hp'1]; exact hmem)
            (by rw [hp'1, hq1]; exact hab)
          rw [hfa, hfb] at hk
          simp only [Option.map_some, Option.getD_some] at hk
          omega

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
  have hsh := h.shape _ hX
  simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace,
    TraceFormula.passes, Bool.and_eq_true] at hsh
  have hv : a.eval (valuation registry (readCtx X)) = b.eval (valuation registry (readCtx X)) :=
    eval_eq_of_equated (read := readCtx X) h.structural h.shape.expand hsh.1 hsh.2 heq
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

/-- **An existential of a message holds where an instance of its body at a term does**, at a
capture-free substitution: the body at the term's value, which a message has, whatever it is. -/
theorem evalT_exM_of_term_instance {x : TermMetaId} {t : Sig.GTermPattern}
    {body : NNFFormula Sig} (hcf : body.captureFree (substAt x t) id = true)
    (h : (body.subst (substAt x t) id).evalT T dt tv iv) :
    (NNFFormula.exM .msg x body).evalT T dt tv iv := by
  rw [NNFFormula.evalT_subst T dt body _ _ tv iv hcf] at h
  refine ⟨t.eval tv, trivial, ?_⟩
  refine (NNFFormula.evalT_normalizeTv T dt body _ iv).mpr ?_
  have hfun : (fun y => T.normTerm (TermValuation.set tv x (T.normTerm (t.eval tv)) y)) =
      fun y => T.normTerm ((substAt x t y).eval tv) := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp [TermValuation.set, substAt, T.normTerm_idempotent]
    · simp [TermValuation.set, substAt, hy]
  rw [hfun]
  exact h

end Existentials

/-! ## Open terms the check does not equate have two values

The construction gives a variable the leaf's definitions leave open a name of its own
(`openNames`): a fresh name above every fresh name of the leaf and the rules, or, for a variable
the leaf sorts public, a public name with a prime.  Where those names are faithful
(`OpenNamesFaithful`: two variables get two names, and no public name the construction gives is
one the leaf or the rules mention), two patterns of the leaf that the check does not find
`equated` have two values: their encodings differ, and putting the names back in for the
encoding's atoms is a renaming of atoms that keeps them apart (`GTerm.eq_of_substFresh_eq`). -/

section Names

variable {TSig : GTermSignature}

/-- The public names of an application are its arguments'. -/
theorem termConsts_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    termConsts (.func f args) = args.flatMap termConsts := by
  rw [termConsts]
  simp

/-- The public names of an application pattern are its arguments'. -/
theorem patConsts_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    patConsts (.func f args) = args.flatMap patConsts := by
  rw [patConsts]
  simp

/-- **Replacing fresh atoms keeps two terms apart** where the replacement is injective, gives
atoms, and gives no public name of the two terms. -/
theorem GTerm.eq_of_substFresh_eq {σ : Nat → GTerm TSig}
    (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) :
    ∀ s t : GTerm TSig, (∀ k c, σ k = .const c → c ∉ termConsts s ∧ c ∉ termConsts t) →
      s.substFresh σ = t.substFresh σ → s = t := by
  intro s
  induction s using GTerm.inductionOn with
  | fresh n =>
      intro t hc h
      cases t with
      | fresh n' => simp only [GTerm.substFresh_fresh] at h; rw [hinj n n' h]
      | const c =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_const] at h
          exact absurd (List.mem_singleton_self c) (by
            have := (hc n c h).2; simp [termConsts] at this)
      | func g bs =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_func] at h
          rcases hatom n with ⟨m, hm⟩ | ⟨c, hm⟩ <;> rw [hm] at h <;> cases h
  | const c =>
      intro t hc h
      cases t with
      | fresh n' =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_const] at h
          exact absurd (List.mem_singleton_self c) (by
            have := (hc n' c h.symm).1; simp [termConsts] at this)
      | const c' => simp only [GTerm.substFresh_const] at h; rw [h]
      | func g bs => simp at h
  | func f as ih =>
      intro t hc h
      cases t with
      | fresh n' =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_func] at h
          rcases hatom n' with ⟨m, hm⟩ | ⟨c, hm⟩ <;> rw [hm] at h <;> cases h
      | const c' => simp at h
      | func g bs =>
          simp only [GTerm.substFresh_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          congr 1
          have key : ∀ (xs ys : List (GTerm TSig)), (∀ a ∈ xs, a ∈ as) →
              (∀ k c, σ k = .const c → c ∉ xs.flatMap termConsts ∧ c ∉ ys.flatMap termConsts) →
              xs.map (GTerm.substFresh σ) = ys.map (GTerm.substFresh σ) → xs = ys := by
            intro xs
            induction xs with
            | nil => intro ys _ _ h; cases ys <;> simp_all
            | cons x xs ihx =>
                intro ys hsub hcs h
                cases ys with
                | nil => simp at h
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at h
                    have hxy := ih x (hsub x List.mem_cons_self) y (fun k c hk => by
                      have := hcs k c hk
                      simp only [List.flatMap_cons, List.mem_append, not_or] at this
                      exact ⟨this.1.1, this.2.1⟩) h.1
                    rw [hxy, ihx ys (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
                      (fun k c hk => by
                        have := hcs k c hk
                        simp only [List.flatMap_cons, List.mem_append, not_or] at this
                        exact ⟨this.1.2, this.2.2⟩) h.2]
          exact key as bs (fun _ h => h) (fun k c hk => by
            have := hc k c hk
            rw [termConsts_func, termConsts_func] at this
            exact this) hmap

/-- The public names of a pattern's encoding are the pattern's: a metavariable becomes a fresh
atom. -/
theorem termConsts_encodeMetas (off : Nat) :
    ∀ p : GTermPattern TSig, termConsts (p.encodeMetas off) = patConsts p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => simp [GTermPattern.encodeMetas, termConsts, patConsts]
  | fresh _ | const _ => simp [GTermPattern.encodeMetas, patConsts, termConsts]
  | func f args ih =>
      rw [GTermPattern.encodeMetas_func, termConsts_func, patConsts_func, List.flatMap_map]
      exact List.flatMap_congr ih

/-- **The fresh atoms of a pattern lie below `B`, and its public names are among `U`.** -/
def PatWithin (B : Nat) (U : List String) (p : GTermPattern TSig) : Prop :=
  p.freshCeil ≤ B ∧ ∀ c ∈ patConsts p, c ∈ U

/-- The ceiling of a list of patterns is below `B` where each pattern's is. -/
theorem freshCeilList_le {B : Nat} :
    ∀ ps : List (GTermPattern TSig), (∀ p ∈ ps, p.freshCeil ≤ B) →
      GTermPattern.freshCeilList ps ≤ B
  | [], _ => Nat.zero_le _
  | p :: ps, h => by
      simp only [GTermPattern.freshCeilList]
      exact Nat.max_le.mpr ⟨h p List.mem_cons_self,
        freshCeilList_le ps fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- An application is within `B` and `U` exactly where its arguments are. -/
theorem patWithin_func {B : Nat} {U : List String} (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    PatWithin B U (.func f args) ↔ ∀ a ∈ args, PatWithin B U a := by
  unfold PatWithin
  rw [patConsts_func]
  constructor
  · rintro ⟨hc, hu⟩ a ha
    exact ⟨Nat.le_trans (GTermPattern.freshCeil_le_of_mem ha) hc,
      fun c hcm => hu c (List.mem_flatMap.mpr ⟨a, ha, hcm⟩)⟩
  · intro h
    refine ⟨freshCeilList_le args fun a ha => (h a ha).1, fun c hcm => ?_⟩
    obtain ⟨a, ha, hcm⟩ := List.mem_flatMap.mp hcm
    exact (h a ha).2 c hcm

/-- A substitution keeps a pattern within `B` and `U` where what it substitutes is. -/
theorem patWithin_subst {B : Nat} {U : List String} {σ : TermMetaId → GTermPattern TSig}
    (hσ : ∀ m, PatWithin B U (σ m)) :
    ∀ p : GTermPattern TSig, PatWithin B U p → PatWithin B U (p.subst σ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; simpa using hσ id
  | fresh _ | const _ => intro h; simpa using h
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func, patWithin_func]
      rw [patWithin_func] at h
      intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact ih a' ha' (h a' ha')

end Names

section Within

variable {B : Nat} {U : List String}

/-- **Substituting definitions within `B` and `U` keeps a pattern within them.** -/
theorem patWithin_resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, PatWithin B U d.2) :
    ∀ (k : Nat) (p : Sig.GTermPattern), PatWithin B U p → PatWithin B U (resolveN defs k p) := by
  have hσ : ∀ m, PatWithin B U (defsSubst defs m) := by
    intro m
    unfold defsSubst
    split
    · rename_i d hd
      exact hdefs d (List.mem_of_find?_eq_some hd)
    · exact ⟨Nat.zero_le _, by simp [patConsts]⟩
  intro k
  induction k with
  | zero => intro p hp; exact hp
  | succ k ih =>
      intro p hp
      simp only [resolveN]
      split
      · exact hp
      · exact ih _ (patWithin_subst hσ p hp)

/-- The parts an equation is split into along argument-wise heads are within `B` and `U` where
its sides are. -/
theorem patWithin_alignArgwise (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), PatWithin B U l → PatWithin B U r →
      ∀ e ∈ alignArgwise argwise n l r, PatWithin B U e.1 ∧ PatWithin B U e.2
  | 0, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_singleton] at he
      subst he; exact ⟨hl, hr⟩
  | n + 1, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hl, hr⟩
      · split at he
        · rename_i f as g bs
          split at he
          · rename_i hc
            obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
            have hpa := List.of_mem_zip hp
            exact patWithin_alignArgwise argwise n p.1 p.2
              ((patWithin_func f as).mp hl _ hpa.1) ((patWithin_func g bs).mp hr _ hpa.2) e he
          · simp at he
        · simp at he

/-- A definition read off an equation is one of its sides, or a metavariable. -/
theorem orientWith_snd {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (h : orientWith defs e = some d) : d.2 = e.1 ∨ d.2 = e.2 ∨ ∃ m, d.2 = .metaVar m := by
  obtain ⟨l, r⟩ := e
  unfold orientWith at h
  split at h
  · split_ifs at h <;> cases h <;> simp
  · rename_i heq
    cases h
    simp only [Prod.mk.injEq] at heq
    exact .inr (.inl heq.2.symm)
  · rename_i heq
    cases h
    simp only [Prod.mk.injEq] at heq
    exact .inl heq.1.symm
  · cases h

/-- **The definitions of a context are within `B` and `U`** where the sides of its equations
are. -/
theorem patWithin_ctxDefs (T : GTheory Sig) {ctx : Ctx Sig}
    (h : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      PatWithin B U a ∧ PatWithin B U b) :
    ∀ d ∈ ctxDefs T ctx, PatWithin B U d.2 := by
  have hpairs : ∀ e ∈ (ctxEqPairs T ctx).reverse, PatWithin B U e.1 ∧ PatWithin B U e.2 := by
    intro e he
    rw [List.mem_reverse] at he
    unfold ctxEqPairs at he
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    split at he
    · rename_i a b
      obtain ⟨ha, hb⟩ := h a b hc
      exact patWithin_alignArgwise T.argwise _ a b ha hb e he
    · simp at he
  unfold ctxDefs
  generalize (ctxEqPairs T ctx).reverse = es at hpairs
  suffices ∀ (es : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (∀ e ∈ es, PatWithin B U e.1 ∧ PatWithin B U e.2) → (∀ d ∈ defs, PatWithin B U d.2) →
      ∀ d ∈ es.foldl addDef defs, PatWithin B U d.2 from this es [] hpairs (by simp)
  intro es
  induction es with
  | nil => intro defs _ hd; exact hd
  | cons e es ih =>
      intro defs hes hd
      refine ih _ (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro d hdm
      unfold addDef at hdm
      split at hdm
      · exact hd d hdm
      · rename_i d' hor
        split_ifs at hdm
        · exact hd d hdm
        · rcases List.mem_cons.mp hdm with rfl | hdm
          · rcases orientWith_snd hor with h1 | h1 | ⟨m, h1⟩
            · rw [h1]; exact (hes e List.mem_cons_self).1
            · rw [h1]; exact (hes e List.mem_cons_self).2
            · rw [h1]; exact ⟨Nat.zero_le _, by simp [patConsts]⟩
          · exact hd d hdm

end Within

/-- The base of the fresh names `openNames` gives: above every fresh name of the leaf's patterns
and the rules'. -/
def openBase (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Nat :=
  (ctx.flatMap constraintArgs ++ registry.rules.flatMap ruleArgs).foldl
    (fun b p => max b p.freshCeil) 0

/-- The public names the leaf's patterns and the rules' mention. -/
def usedNames (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List String :=
  (ctx.flatMap constraintArgs ++ registry.rules.flatMap ruleArgs).flatMap patConsts

/-- **The construction's names for the variables a leaf leaves open are faithful**: two variables
get two names, and no public name it gives is one the leaf or the rules mention.  `openNames`
gives a fresh name above every fresh name of the leaf and the rules to a variable the leaf does
not sort public, and to the `i`-th one it sorts public the `i`-th primed name `A'`, `B'`, …
(`publicName`).  So two variables always get two names (`openNames_injective`), and the names are
faithful wherever no name the leaf or the rules mention has a prime
(`openNamesFaithful_of_unprimed`). -/
def OpenNamesFaithful (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop :=
  (∀ m m' : TermMetaId, openNames registry ctx m = openNames registry ctx m' → m = m') ∧
    ∀ m c, openNames registry ctx m = .const c → c ∉ usedNames registry ctx

/-! ### The primed names -/

/-- The number a column name stands for, plus one: its letters read as the digits of bijective
base 26, `A` as 1 and `Z` as 26. -/
def columnValue (cs : List Char) : Nat := cs.foldl (fun v c => v * 26 + (c.toNat - 64)) 0

/-- The letter `columnLetter k` is the character `65 + k`, for `k` below 26. -/
theorem columnLetter_toNat : ∀ k : Fin 26, (columnLetter k.val).toNat = 65 + k.val := by decide

/-- Reading one more letter multiplies by 26 and adds the letter's digit. -/
theorem columnValue_append (cs : List Char) (c : Char) :
    columnValue (cs ++ [c]) = columnValue cs * 26 + (c.toNat - 64) := by
  simp [columnValue, List.foldl_append]

/-- **The letters of a column name read back to its number**, plus one, with enough fuel. -/
theorem columnValue_columnLetters :
    ∀ fuel n, n < fuel → columnValue (columnLetters fuel n) = n + 1
  | 0, n, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h => by
      unfold columnLetters
      split
      · rename_i hn
        have := columnLetter_toNat ⟨n, hn⟩
        simp only [columnValue, List.foldl_cons, List.foldl_nil] at this ⊢
        omega
      · rename_i hn
        have hlt : n / 26 - 1 < fuel := by omega
        have := columnLetter_toNat ⟨n % 26, Nat.mod_lt _ (by decide)⟩
        simp only at this
        rw [columnValue_append, columnValue_columnLetters fuel _ hlt, this]
        omega

/-- **Two indices get two primed names.** -/
theorem publicName_injective {i j : Nat} (h : publicName i = publicName j) : i = j := by
  have hl := List.append_cancel_right (String.ofList_injective h)
  have := congrArg columnValue hl
  rw [columnValue_columnLetters _ _ (Nat.lt_succ_self _),
    columnValue_columnLetters _ _ (Nat.lt_succ_self _)] at this
  omega

/-- **Every primed name has a prime.** -/
theorem unprimed_publicName (i : Nat) : unprimedName (publicName i) = false := by
  simp [unprimedName, publicName, String.toList_ofList]

/-- **Two variables get two names** from `openNames`: two variables the leaf sorts public get the
primed names of two indices, two others two fresh names, and a public name is no fresh one. -/
theorem openNames_injective (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    ∀ m m' : TermMetaId, openNames registry ctx m = openNames registry ctx m' → m = m' := by
  intro m m' h
  unfold openNames at h
  split at h <;> split at h
  · rename_i _ i hi _ j hj
    have hij := publicName_injective (GTerm.const.inj h)
    subst hij
    obtain ⟨_, hm, -⟩ := List.idxOf?_eq_some_iff.mp hi
    obtain ⟨_, hm', -⟩ := List.idxOf?_eq_some_iff.mp hj
    have hv : m.val = m'.val := hm.symm.trans hm'
    cases m; cases m'; simp only at hv; rw [hv]
  · cases h
  · cases h
  · have := GTerm.fresh.inj h
    have hv : m.val = m'.val := by omega
    cases m; cases m'; simp only at hv; rw [hv]

/-- A public name `openNames` gives is a primed name. -/
theorem openNames_const {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {m : TermMetaId}
    {c : String} (h : openNames registry ctx m = .const c) : ∃ i, c = publicName i := by
  unfold openNames at h
  split at h
  · rename_i i _
    exact ⟨i, (GTerm.const.inj h).symm⟩
  · cases h

/-- **The construction's names are faithful where no name the leaf or the rules mention has a
prime**: two variables get two names (`openNames_injective`), and every public name it gives has
a prime (`unprimed_publicName`), so it is none of those names. -/
theorem openNamesFaithful_of_unprimed {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : (usedNames registry ctx).all unprimedName = true) : OpenNamesFaithful registry ctx := by
  refine ⟨openNames_injective registry ctx, fun m c hc hmem => ?_⟩
  obtain ⟨i, rfl⟩ := openNames_const hc
  have := List.all_eq_true.mp h _ hmem
  rw [unprimed_publicName] at this
  cases this

section Unprimed

variable {TSig : GTermSignature}

/-- **`GTerm.unprimed` tests every public name of the term** (`termConsts`). -/
theorem termUnprimed_eq (t : GTerm TSig) : t.unprimed = (termConsts t).all unprimedName := by
  induction t using GTerm.inductionOn with
  | fresh n => simp [termConsts]
  | const c => simp [termConsts]
  | func f args ih =>
      rw [termConsts_func, GTerm.unprimed_func, List.all_flatMap, Bool.eq_iff_iff,
        List.all_eq_true, List.all_eq_true]
      exact ⟨fun h a ha => by rw [← ih a ha]; exact h a ha,
        fun h a ha => by rw [ih a ha]; exact h a ha⟩

end Unprimed

/-- **The test of names tests every public name of the pattern** (`patConsts`). -/
theorem patUnprimed_eq (p : Sig.GTermPattern) :
    p.passes (.concrete GTerm.unprimed) = (patConsts p).all unprimedName := by
  induction p using GTermPattern.inductionOn with
  | metaVar id => simp [patConsts]
  | fresh _ | const _ => simp [patConsts]
  | func f args ih =>
      rw [patConsts_func, GTermPattern.passes_func, ShapeTest.concrete_app, Bool.true_and,
        List.all_flatMap, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h a ha => by rw [← ih a ha]; exact h a ha,
        fun h a ha => by rw [ih a ha]; exact h a ha⟩

/-- **The construction's names are faithful where no name of the leaf and no name of the rules
has a prime** (`Ctx.unprimedNamesB`, `GRuleRegistry.unprimedNamesB`), the two checks the scope of
the completeness statements asks of a seed and of a model (`openNamesFaithful_of_unprimed`). -/
theorem openNamesFaithful_of_unprimedNamesB {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hr : registry.unprimedNamesB = true) (hc : ctx.unprimedNamesB = true) :
    OpenNamesFaithful registry ctx := by
  refine openNamesFaithful_of_unprimed ?_
  unfold usedNames
  rw [List.all_flatMap, List.all_append]
  unfold Ctx.unprimedNamesB at hc
  unfold GRuleRegistry.unprimedNamesB at hr
  simp only [← patUnprimed_eq]
  exact Bool.and_eq_true_iff.mpr ⟨hc, hr⟩

/-- The name `openNames` gives a variable is a public name, or the fresh name `openBase` up. -/
theorem openNames_cases (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (m : TermMetaId) :
    (∃ c, openNames registry ctx m = .const c) ∨
      openNames registry ctx m = .fresh (openBase registry ctx + m.val) := by
  unfold openNames
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

/-- A foldl of `max` is at least every value it folds. -/
theorem le_foldl_max {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (b : Nat) {x : α}, x ∈ xs → g x ≤ xs.foldl (fun b p => max b (g p)) b
  | [], _, _, h => by simp at h
  | y :: ys, b, x, h => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · have : ∀ (zs : List α) (c : Nat), c ≤ zs.foldl (fun b p => max b (g p)) c := by
          intro zs
          induction zs with
          | nil => intro c; exact Nat.le_refl _
          | cons z zs ihz => intro c; exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
        exact Nat.le_trans (Nat.le_max_right _ _) (this ys _)
      · exact le_foldl_max g ys _ h

/-- **A pattern of a constraint of the leaf is within the construction's base and the names
used.** -/
theorem patWithin_of_constraintArgs (registry : GRuleRegistry Sig) {ctx : Ctx Sig}
    {c : Constraint Sig} (hc : c ∈ ctx) {p : Sig.GTermPattern} (hp : p ∈ constraintArgs c) :
    PatWithin (openBase registry ctx) (usedNames registry ctx) p := by
  have hmem : p ∈ ctx.flatMap constraintArgs ++ registry.rules.flatMap ruleArgs :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hp⟩)
  exact ⟨le_foldl_max (fun p => p.freshCeil) _ 0 hmem,
    fun c hcm => List.mem_flatMap.mpr ⟨p, hmem, hcm⟩⟩

/-- **Two patterns of a leaf without destructors that the check does not equate have two values**
under the construction's valuation, where its names are faithful (`OpenNamesFaithful`): their
encodings differ (`openEq` compares their normal forms), and the
valuation is their encodings with the names put back in, a renaming of atoms that keeps them
apart (`GTerm.eq_of_substFresh_eq`). -/
theorem eval_ne_of_not_equated {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hsh : Passes ShapeTest.scope ctx)
    (hfaith : OpenNamesFaithful registry ctx)
    (hdefs : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      PatWithin (openBase registry ctx) (usedNames registry ctx) a ∧
        PatWithin (openBase registry ctx) (usedNames registry ctx) b)
    {a b : Sig.GTermPattern} (ha : a.constructorOnly = true) (hb : b.constructorOnly = true)
    (haw : PatWithin (openBase registry ctx) (usedNames registry ctx) a)
    (hbw : PatWithin (openBase registry ctx) (usedNames registry ctx) b)
    (h : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) a b = false) :
    a.eval (valuation registry ctx) ≠ b.eval (valuation registry ctx) := by
  rw [eval_valuation, eval_valuation]
  set defs := ctxDefs registry.theory ctx
  set a' := resolveN defs (defs.length + 1) a
  set b' := resolveN defs (defs.length + 1) b
  have hwd := patWithin_ctxDefs registry.theory hdefs
  have ha' : PatWithin (openBase registry ctx) (usedNames registry ctx) a' :=
    patWithin_resolveN hwd _ a haw
  have hb' : PatWithin (openBase registry ctx) (usedNames registry ctx) b' :=
    patWithin_resolveN hwd _ b hbw
  have hac : a'.constructorOnly = true := hsh.resolveN_constructorOnly registry.theory _ ha
  have hbc : b'.constructorOnly = true := hsh.resolveN_constructorOnly registry.theory _ hb
  -- the encodings differ
  simp only [equated, openEq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    at h
  set off := max a'.freshCeil b'.freshCeil
  have henc : a'.encodeMetas off ≠ b'.encodeMetas off := by
    intro he
    apply h.2
    rw [he]
  -- the replacement of the encoding's atoms by the names
  set θ := openNames registry ctx
  set σ : Nat → Sig.GTerm := fun n => if off ≤ n then θ ⟨n - off⟩ else .fresh n
  have hoff : off ≤ openBase registry ctx := Nat.max_le.mpr ⟨ha'.1, hb'.1⟩
  have hea := GTermPattern.encodeMetas_substFresh off θ a'
    (GTermPattern.freshBelow_of_freshCeil_le a' (Nat.le_max_left _ _))
  have heb := GTermPattern.encodeMetas_substFresh off θ b'
    (GTermPattern.freshBelow_of_freshCeil_le b' (Nat.le_max_right _ _))
  intro hv
  apply henc
  refine GTerm.eq_of_substFresh_eq (σ := σ) ?_ ?_ _ _ ?_ (by rw [hea, heb, hv])
  · -- the replacement is injective
    intro k k' hk
    simp only [σ] at hk
    by_cases h1 : off ≤ k <;> by_cases h2 : off ≤ k' <;> simp only [h1, h2, ↓reduceIte] at hk
    · have := hfaith.1 _ _ hk
      simp only [TermMetaId.mk.injEq] at this
      omega
    · rcases openNames_cases registry ctx ⟨k - off⟩ with ⟨c, hc⟩ | hc <;>
        simp only [θ, hc] at hk <;> cases hk
      simp only at *; omega
    · rcases openNames_cases registry ctx ⟨k' - off⟩ with ⟨c, hc⟩ | hc <;>
        simp only [θ, hc] at hk <;> cases hk
      simp only at *; omega
    · cases hk; rfl
  · intro k
    simp only [σ]
    split
    · rcases openNames_cases registry ctx ⟨k - off⟩ with ⟨c, hc⟩ | hc
      · exact .inr ⟨c, hc⟩
      · exact .inl ⟨_, hc⟩
    · exact .inl ⟨k, rfl⟩
  · intro k c hk
    simp only [σ] at hk
    split at hk
    · have hnot := hfaith.2 _ c hk
      rw [termConsts_encodeMetas, termConsts_encodeMetas]
      exact ⟨fun hm => hnot (ha'.2 c hm), fun hm => hnot (hb'.2 c hm)⟩
    · cases hk

section Disequations

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
variable {X : Ctx Sig} {cert : Certificate Sig} {gs : List (Group Sig)} {s : Built Sig}

/-- **The construction's valuation gives a variable a term without destructors**: what the
leaf's definitions resolve it to, under names. -/
theorem valuation_constructorOnly (hsh : Passes ShapeTest.scope X) (m : TermMetaId) :
    (valuation registry X m).constructorOnly = true := by
  refine GTermPattern.eval_constructorOnly (fun m' => ?_) _
    (hsh.resolveN_constructorOnly registry.theory _ (p := .metaVar m) rfl)
  rcases openNames_cases registry X m' with ⟨c, hc⟩ | hc <;> rw [hc] <;> rfl

/-- **Two patterns of a leaf without destructors that the construction's valuation gives one
value are equal as open terms after the definitions**, where its names are faithful: else the
check would not equate them, and they would have two values (`eval_ne_of_not_equated`). -/
theorem openEq_of_valuation_eq {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hsh : Passes ShapeTest.scope ctx) (hfaith : OpenNamesFaithful registry ctx)
    (hdefs : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      PatWithin (openBase registry ctx) (usedNames registry ctx) a ∧
        PatWithin (openBase registry ctx) (usedNames registry ctx) b)
    {a b : Sig.GTermPattern} (ha : a.constructorOnly = true) (hb : b.constructorOnly = true)
    (haw : PatWithin (openBase registry ctx) (usedNames registry ctx) a)
    (hbw : PatWithin (openBase registry ctx) (usedNames registry ctx) b)
    (h : a.eval (valuation registry ctx) = b.eval (valuation registry ctx)) :
    openEq registry.theory (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) a) (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) b) = true := by
  by_contra hne
  simp only [Bool.not_eq_true] at hne
  have heq : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) a b = false := by
    simp only [equated, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨fun h' => ?_, hne⟩
    rw [h'] at hne
    simp [openEq] at hne
  exact eval_ne_of_not_equated hsh hfaith hdefs ha hb haw hbw heq h

/-- **Two actions of a leaf without destructors of one value under the construction's valuation
are equal as open actions after the definitions** (`actOpenEq`), over a structural carrier and
where its names are faithful: argument by argument (`openEq_of_valuation_eq`). -/
theorem actOpenEq_of_evalT_eq {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx) (hfaith : OpenNamesFaithful registry ctx)
    (hdefs : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      PatWithin (openBase registry ctx) (usedNames registry ctx) a ∧
        PatWithin (openBase registry ctx) (usedNames registry ctx) b)
    {A B : GActionPattern Sig} (hA : A.constructorOnly = true) (hB : B.constructorOnly = true)
    (hAw : ∀ p ∈ actionArgs A, PatWithin (openBase registry ctx) (usedNames registry ctx) p)
    (hBw : ∀ p ∈ actionArgs B, PatWithin (openBase registry ctx) (usedNames registry ctx) p)
    (h : A.evalT registry.theory (valuation registry ctx) =
      B.evalT registry.theory (valuation registry ctx)) :
    actOpenEq registry.theory (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) A B = true := by
  have hval := valuation_constructorOnly (registry := registry) hsh
  have hnorm : ∀ p : Sig.GTermPattern, p.constructorOnly = true →
      registry.theory.normTerm (p.eval (valuation registry ctx)) =
        p.eval (valuation registry ctx) := fun p hp =>
    normTerm_eq_of_constructorOnly hT _ (GTermPattern.eval_constructorOnly hval p hp)
  have hone : ∀ a b : Sig.GTermPattern, a.constructorOnly = true → b.constructorOnly = true →
      PatWithin (openBase registry ctx) (usedNames registry ctx) a →
      PatWithin (openBase registry ctx) (usedNames registry ctx) b →
      registry.theory.normTerm (a.eval (valuation registry ctx)) =
        registry.theory.normTerm (b.eval (valuation registry ctx)) →
      openEq registry.theory (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) a) (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) b) = true := by
    intro a b ha hb haw hbw he
    rw [hnorm a ha, hnorm b hb] at he
    exact openEq_of_valuation_eq hsh hfaith hdefs ha hb haw hbw he
  unfold GActionPattern.evalT at h
  rw [registry.theory.normAction_eq, registry.theory.normAction_eq] at h
  cases A with
  | Fresh a =>
      cases B with
      | Fresh b =>
          simp only [GActionPattern.eval, GAction.mapTerms, GAction.Fresh.injEq] at h
          exact hone a b hA hB (hAw a (by simp [actionArgs])) (hBw b (by simp [actionArgs])) h
      | _ => simp [GActionPattern.eval, GAction.mapTerms] at h
  | K a =>
      cases B with
      | K b =>
          simp only [GActionPattern.eval, GAction.mapTerms, GAction.K.injEq] at h
          exact hone a b hA hB (hAw a (by simp [actionArgs])) (hBw b (by simp [actionArgs])) h
      | _ => simp [GActionPattern.eval, GAction.mapTerms] at h
  | KU a =>
      cases B with
      | KU b =>
          simp only [GActionPattern.eval, GAction.mapTerms, GAction.KU.injEq] at h
          exact hone a b hA hB (hAw a (by simp [actionArgs])) (hBw b (by simp [actionArgs])) h
      | _ => simp [GActionPattern.eval, GAction.mapTerms] at h
  | ProtoAction x as =>
      cases B with
      | ProtoAction y bs =>
          simp only [GActionPattern.eval, GAction.mapTerms, GAction.ProtoAction.injEq,
            List.map_map] at h
          obtain ⟨rfl, hmap⟩ := h
          simp only [GActionPattern.constructorOnly, List.all_eq_true] at hA hB
          simp only [actionArgs] at hAw hBw
          simp only [actOpenEq, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
            List.all_eq_true]
          have key : ∀ (xs ys : List Sig.GTermPattern), (∀ a ∈ xs, a ∈ as) → (∀ b ∈ ys, b ∈ bs) →
              xs.map ((registry.theory.normTerm ∘ fun p => p.eval (valuation registry ctx))) =
                ys.map ((registry.theory.normTerm ∘ fun p => p.eval (valuation registry ctx))) →
              xs.length = ys.length ∧ ∀ e ∈ xs.zip ys, openEq registry.theory
                (resolveN (ctxDefs registry.theory ctx)
                  ((ctxDefs registry.theory ctx).length + 1) e.1)
                (resolveN (ctxDefs registry.theory ctx)
                  ((ctxDefs registry.theory ctx).length + 1) e.2) = true := by
            intro xs
            induction xs with
            | nil => intro ys _ _ h; cases ys <;> simp_all
            | cons p xs ih =>
                intro ys hxs hys h
                cases ys with
                | nil => simp at h
                | cons q ys =>
                    simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at h
                    obtain ⟨hl, hz⟩ := ih ys (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
                      (fun b hb => hys b (List.mem_cons_of_mem _ hb)) h.2
                    have hpq := hone p q (hA p (hxs p List.mem_cons_self))
                      (hB q (hys q List.mem_cons_self)) (hAw p (hxs p List.mem_cons_self))
                      (hBw q (hys q List.mem_cons_self)) h.1
                    refine ⟨by simp [hl], fun e he => ?_⟩
                    simp only [List.zip_cons_cons, List.mem_cons] at he
                    rcases he with rfl | he
                    · exact hpq
                    · exact hz e he
          obtain ⟨hl, hz⟩ := key as bs (fun _ h => h) (fun _ h => h) hmap
          exact ⟨hl, hz⟩
      | _ => simp [GActionPattern.eval, GAction.mapTerms] at h


/-- **A disequation of a solved leaf holds on the built trace**, where the construction's names
are faithful (`OpenNamesFaithful`): the check finds its sides not `equated` (its condition on
equations), so the valuation gives them two values (`eval_ne_of_not_equated`), which a
structural carrier does not identify. -/
theorem SolvedBuilt.evalT_disequation (h : SolvedBuilt registry D X cert gs s)
    (hfaith : OpenNamesFaithful registry (readCtx X)) {a b : Sig.GTermPattern}
    (hc : Constraint.formula (.atom false (.mEq a b)) ∈ readCtx X) :
    (NNFFormula.atom false (.mEq a b)).evalT registry.theory (traceOfD registry s.steps.reverse)
      (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  have hX : Constraint.formula (.atom false (.mEq a b)) ∈ X := by
    rcases formula_of_mem_readCtx hc with hX | ⟨i, j, he⟩
    · exact hX
    · cases he
  -- the check does not equate the sides
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have hn := List.findSome?_eq_none_iff.mp hE _ hc
  have hne : equated registry (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) a b = false := by
    cases heq : equated registry (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) a b
    · rfl
    · simp only [leafView, View.of] at hn
      simp [heq] at hn
  have hsh := h.shape _ hX
  simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace,
    TraceFormula.passes, Bool.and_eq_true] at hsh
  have hw : ∀ c ∈ readCtx X, ∀ p ∈ constraintArgs c,
      PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) p :=
    fun c hc p hp => patWithin_of_constraintArgs registry hc hp
  have hv := eval_ne_of_not_equated h.shape.expand hfaith
    (fun a b hab => ⟨hw _ hab a (by simp [constraintArgs, formulaArgs]),
      hw _ hab b (by simp [constraintArgs, formulaArgs])⟩)
    (GTermPattern.constructorOnly_of_scope hsh.1) (GTermPattern.constructorOnly_of_scope hsh.2)
    (hw _ hc a (by simp [constraintArgs, formulaArgs]))
    (hw _ hc b (by simp [constraintArgs, formulaArgs])) hne
  -- the realization's values are the valuation's, normal forms
  have htv : ∀ m ∈ a.metas ++ b.metas, (leafRealization registry X s).tv m =
      valuation registry (readCtx X) m := fun m hm =>
    Built.realization_tv s X _ (List.mem_flatMap.mpr ⟨_, hX, by
      simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm⟩)
  have ha := GTermPattern.eval_congr a fun m hm => htv m (List.mem_append_left _ hm)
  have hb := GTermPattern.eval_congr b fun m hm => htv m (List.mem_append_right _ hm)
  have hval := valuation_constructorOnly (registry := registry) (X := readCtx X)
    h.shape.expand
  simp only [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq, ha, hb]
  rw [normTerm_eq_of_constructorOnly h.structural _
      (GTermPattern.eval_constructorOnly hval a (GTermPattern.constructorOnly_of_scope hsh.1)),
    normTerm_eq_of_constructorOnly h.structural _
      (GTermPattern.eval_constructorOnly hval b (GTermPattern.constructorOnly_of_scope hsh.2))]
  exact hv

/-- Two actions equal as open actions have one head. -/
theorem sameHead_of_actOpenEq {T : GTheory Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {A B : GActionPattern Sig} (h : actOpenEq T defs n A B = true) :
    sameHead A B = true := by
  cases A <;> cases B <;> simp_all [actOpenEq, sameHead]

/-- **A negated action of a solved leaf has another value than every action the leaf observes at
the negated action's class**, under the construction's valuation, where the construction's names
are faithful (`OpenNamesFaithful`): two actions of one value are equal as open actions after the
definitions (`actOpenEq_of_evalT_eq`), so the closer `openContra`, which the search tests first,
would close the leaf. -/
theorem SolvedBuilt.evalT_ne_of_notAction (h : SolvedBuilt registry D X cert gs s)
    (hfaith : OpenNamesFaithful registry (readCtx X))
    (hopen : openContra registry (readCtx X) = false)
    {A : GActionPattern Sig} {u : TimeMetaId}
    (hX : Constraint.formula (.atom false (.action A u)) ∈ X)
    {B : GActionPattern Sig} {t' : TimeMetaId} (hB : Constraint.observed B t' ∈ X)
    (hrep : classRep (slotClasses X) t'.val = classRep (slotClasses X) u.val) :
    B.evalT registry.theory (valuation registry (readCtx X)) ≠
      A.evalT registry.theory (valuation registry (readCtx X)) := by
  intro hBA
  have hc : Constraint.formula (.atom false (.action A u)) ∈ readCtx X :=
    Ctx.mem_expand_of_mem hX rfl
  -- so the two are equal as open actions, and `openContra` closes the leaf
  have hBr : Constraint.observed B t' ∈ readCtx X := Ctx.mem_expand_of_mem hB rfl
  have hBnd := Constraint.constructorOnly_of_scope (h.shape _ hB)
  have hAnd := Constraint.constructorOnly_of_scope (h.shape _ hX)
  simp only [Constraint.observed, Constraint.constructorOnly, NNFFormula.constructorOnly,
    FormulaAtom.toTrace, TraceFormula.constructorOnly] at hBnd hAnd
  have hw : ∀ c ∈ readCtx X, ∀ p ∈ constraintArgs c,
      PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) p :=
    fun c hc p hp => patWithin_of_constraintArgs registry hc hp
  have hact := actOpenEq_of_evalT_eq h.structural h.shape.expand hfaith
    (fun a b hab => ⟨hw _ hab a (by simp [constraintArgs, formulaArgs]),
      hw _ hab b (by simp [constraintArgs, formulaArgs])⟩) hBnd hAnd
    (fun p hp => hw _ hBr p (by simpa [Constraint.observed, constraintArgs, formulaArgs] using hp))
    (fun p hp => hw _ hc p (by simpa [constraintArgs, formulaArgs] using hp)) hBA
  have hob : (B, t') ∈ obsActions (readCtx X) := List.mem_filterMap.mpr ⟨_, hBr, rfl⟩
  have hng : (A, u) ∈ negActions (readCtx X) := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  have hsame : sameSlot (readCtx X) t' u = true := by
    simp [sameSlot, slotClasses_readCtx, hrep]
  have hclose : openContra registry (readCtx X) = true := by
    unfold openContra
    simp only [openCandidates, openContraWith, Bool.and_eq_true, Bool.or_eq_true,
      List.any_eq_true]
    exact ⟨.inl (.inr ⟨_, hob, _, hng, by simp [sameHead_of_actOpenEq hact, hsame]⟩),
      .inl (.inr ⟨_, hob, _, hng, by simp only [hsame]; exact ⟨trivial, hact⟩⟩)⟩
  rw [hopen] at hclose
  cases hclose

/-- **A negated action of a solved leaf at a class with a node holds on the built trace**, where
the construction's names are faithful (`OpenNamesFaithful`): the step at the class's time point
is the class's step (`SolvedBuilt.stepOf`), every action of which the leaf observes at the
node's slot (`actionsObserved_of_actionsUnified`, from the invariant of reached contexts); an
action of it with the negated action's value would be equal to the negated action as an open
action (`actOpenEq_of_evalT_eq`), so the closer `openContra`, which the search tests first, would
close the leaf. -/
theorem SolvedBuilt.evalT_notAction (h : SolvedBuilt registry D X cert gs s)
    (hfaith : OpenNamesFaithful registry (readCtx X))
    (hplaced : ∀ c ∈ X, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst)
    (hu : ActionsUnified X) (hopen : openContra registry (readCtx X) = false)
    {A : GActionPattern Sig} {u : TimeMetaId}
    (hc : Constraint.formula (.atom false (.action A u)) ∈ readCtx X)
    {t' : TimeMetaId} {m : Checker.Node Sig} (hm : Constraint.node t' m ∈ X)
    (hrep : classRep (slotClasses X) t'.val = classRep (slotClasses X) u.val) :
    (NNFFormula.atom false (.action A u)).evalT registry.theory (traceOfD registry s.steps.reverse)
      (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  have hX : Constraint.formula (.atom false (.action A u)) ∈ X := by
    rcases formula_of_mem_readCtx hc with hX | ⟨i, j, he⟩
    · exact hX
    · cases he
  -- the class has a time point, the node's slot's
  have ht' := hplaced _ hm rfl t' (by simp [Constraint.timeMetas])
  have hpt' := Built.realization_iv s X _ ht'
  have huX : u ∈ X.flatMap Constraint.timeMetas := List.mem_flatMap.mpr ⟨_, hX, by
    simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
      TraceFormula.timeMetas]⟩
  have hu' : u ∈ (leafRealization registry X s).times.map Prod.fst :=
    Built.mem_realization_times s X _ huX (List.any_eq_true.mpr ⟨_, hpt', by simp [hrep]⟩)
  have hp := Built.realization_iv s X _ hu'
  -- the class's step there
  have ha : (⟨t', m.rule, paramPatterns m.rule m.σ⟩ : Node Sig) ∈ (cert.withNodes X).nodes :=
    mem_withNodes_of_node hm
  have hst : (m.rule, (⟨t', m.rule, paramPatterns m.rule m.σ⟩ : Node Sig)) ∈
      (leafView registry X cert).stepsAt u := by
    simp only [View.stepsAt, List.mem_filterMap]
    refine ⟨_, View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X) ha, ?_⟩
    simp only [View.rep, View.of, slotClasses_readCtx, hrep, beq_self_eq_true, ↓reduceIte]
  obtain ⟨st, hst', hagree⟩ := h.stepOf hp hst
  intro hA
  simp only [FormulaAtom.evalT] at hA
  rw [TraceEval.actionAtIdx_iff, labelsOf_traceOfD] at hA
  obtain ⟨l, hl, hAl⟩ := hA
  have hL : (labelsD registry s.steps.reverse)[(leafRealization registry X s).iv u]? =
      some (stepView registry.theory m.rule st).label := by
    simp [labelsD, List.getElem?_map, getElem?_instances h.rules, hst', stepView]
  rw [hL] at hl
  cases hl
  obtain ⟨P, hP, hPA⟩ := List.mem_map.mp hAl
  -- the action of the step is the node's, which the leaf observes at the node's slot
  have hPm : ∀ x ∈ P.metas, x ∈ m.rule.rule.params := Checker.Node.mem_params_of_action hP
  have hev : P.evalT registry.theory st.valuation =
      (P.subst m.σ).evalT registry.theory (valuation registry (readCtx X)) := by
    rw [GActionPattern.evalT_congr_normal registry.theory P (ρ₁ := st.valuation)
      (ρ₂ := fun x => (m.σ x).eval (valuation registry (readCtx X))) (fun x hx => by
        have := hagree x (hPm x hx)
        rw [inst_of_paramPatterns (hPm x hx)] at this
        exact this.symm)]
    unfold GActionPattern.evalT
    rw [GActionPattern.eval_subst]
  obtain ⟨B, hB, hAB⟩ := actionsObserved_of_actionsUnified (cert := cert.withNodes X)
    h.structural h.shape h.noEquationFailure hu t' m hm _
    (List.mem_map.mpr ⟨P, hP, rfl⟩)
  have hPB : (P.subst m.σ).eval (valuation registry (readCtx X)) =
      B.eval (valuation registry (readCtx X)) := by
    rw [act_eval_valuation, act_eval_valuation]
    exact hAB _
  have hAv : A.evalT registry.theory (leafRealization registry X s).tv =
      A.evalT registry.theory (valuation registry (readCtx X)) :=
    GActionPattern.evalT_congr registry.theory A fun m hm => Built.realization_tv s X _
      (List.mem_flatMap.mpr ⟨_, hX, by
        simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
          FormulaAtom.toTrace, TraceFormula.termMetas] using hm⟩)
  have hBA : B.evalT registry.theory (valuation registry (readCtx X)) =
      A.evalT registry.theory (valuation registry (readCtx X)) := by
    rw [← hAv, ← hPA, hev]
    unfold GActionPattern.evalT
    rw [hPB]
  exact h.evalT_ne_of_notAction hfaith hopen hX hB hrep hBA

/-- **A step that logs a `KU` or a `K` logs that action alone**, where every rule of the registry
that logs one logs nothing else (`GRuleRegistry.attackerActionsAloneB`). -/
theorem label_eq_of_attackerActionsAlone {registry : GRuleRegistry Sig}
    (halone : registry.attackerActionsAloneB = true) {w : List (StepD Sig)} {k : Nat}
    {l : List (GAction Sig)} (hl : (labelsD registry w)[k]? = some l) {a : GAction Sig}
    (ha : a ∈ l) (hka : (∃ t, a = .KU t) ∨ (∃ t, a = .K t)) : l = [a] := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hl)
  obtain ⟨st, -, hst⟩ := List.mem_filterMap.mp hp
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hst
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp ha
  have hall := List.all_eq_true.mp (List.all_eq_true.mp halone r (List.mem_of_getElem? hr)) P hP
  have hlen : r.rule.actions.length = 1 := by
    cases P with
    | KU _ => simpa using hall
    | K _ => simpa using hall
    | Fresh _ | ProtoAction _ _ =>
        rcases hka with ⟨_, he⟩ | ⟨_, he⟩ <;>
          simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
            GAction.mapTerms] at he
  obtain ⟨Q, hQ⟩ := List.length_eq_one_iff.mp hlen
  rw [hQ] at hP ⊢
  rw [List.mem_singleton.mp hP]
  rfl

/-- **A negated action of a solved leaf at a class without a node holds on the built trace**,
where the construction's names are faithful (`OpenNamesFaithful`) and every rule that logs a `KU`
or a `K` logs nothing else (`GRuleRegistry.attackerActionsAloneB`).  The check finds an action
observed at the
class, which is a `KU` or a `K`, the class having no step; the step at the class's time point
logs it (`SolvedBuilt.evalT_action`), and so logs nothing else.  An action of that step with the
negated action's value would have the value of the observed one, which the closer `openContra`
refutes (`SolvedBuilt.evalT_ne_of_notAction`). -/
theorem SolvedBuilt.evalT_notAction_stepless (h : SolvedBuilt registry D X cert gs s)
    (hfaith : OpenNamesFaithful registry (readCtx X))
    (halone : registry.attackerActionsAloneB = true)
    (hplaced : ∀ c ∈ X, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst)
    (hopen : openContra registry (readCtx X) = false)
    {A : GActionPattern Sig} {u : TimeMetaId}
    (hc : Constraint.formula (.atom false (.action A u)) ∈ readCtx X)
    (hnone : ∀ t' n, Constraint.node t' n ∈ X →
      classRep (slotClasses X) t'.val ≠ classRep (slotClasses X) u.val) :
    (NNFFormula.atom false (.action A u)).evalT registry.theory (traceOfD registry s.steps.reverse)
      (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  have hX : Constraint.formula (.atom false (.action A u)) ∈ X := by
    rcases formula_of_mem_readCtx hc with hX | ⟨i, j, he⟩
    · exact hX
    · cases he
  have hsa : (leafView registry X cert).stepAt u = none := h.stepAt_none hnone
  -- the check finds an action observed at the class
  have hfail := h.noActionFailure
  rw [actionFailure_eq] at hfail
  rw [Option.map_eq_none_iff] at hfail
  have hneg := List.findSome?_eq_none_iff.mp hfail _ hc
  simp only [hsa] at hneg
  obtain ⟨B, hBl⟩ : ∃ B, B ∈ loggedAt (leafView registry X cert) (readCtx X) u := by
    cases hl : loggedAt (leafView registry X cert) (readCtx X) u with
    | nil => simp [hl] at hneg
    | cons B _ => exact ⟨B, List.mem_cons_self⟩
  simp only [loggedAt, List.mem_filterMap] at hBl
  obtain ⟨c, hcB, hcv⟩ := hBl
  obtain ⟨t, hcB', hrv⟩ : ∃ t, Constraint.formula (.atom true (.action B t)) ∈ readCtx X ∧
      (leafView registry X cert).rep t = (leafView registry X cert).rep u := by
    split at hcv
    · rename_i B' t
      split at hcv
      · rename_i hr
        cases hcv
        exact ⟨t, hcB, by simpa using hr⟩
      · cases hcv
    · cases hcv
  -- which is a `KU` or a `K`, the class having no step
  have hst : (leafView registry X cert).stepAt t = none := by
    unfold View.stepAt at hsa ⊢
    rw [hrv]
    exact hsa
  have hobs := List.findSome?_eq_none_iff.mp hfail _ hcB'
  simp only [hst] at hobs
  have hBk : (∃ p, B = .KU p) ∨ (∃ p, B = .K p) := by
    cases B with
    | KU p => exact .inl ⟨p, rfl⟩
    | K p => exact .inr ⟨p, rfl⟩
    | Fresh _ | ProtoAction _ _ => simp at hobs
  have hrep : classRep (slotClasses X) t.val = classRep (slotClasses X) u.val := by
    simpa [View.rep, View.of, slotClasses_readCtx] using hrv
  -- the step at the class's time point logs it
  have hBt := h.evalT_action hplaced hcB'
  simp only [NNFFormula.evalT, FormulaAtom.evalT] at hBt
  rw [TraceEval.actionAtIdx_iff, labelsOf_traceOfD] at hBt
  obtain ⟨l, hl, hBl⟩ := hBt
  have hiv : (leafRealization registry X s).iv t = (leafRealization registry X s).iv u :=
    Built.realization_iv_eq_of_classRep s X _
      (slot_mem_of_mem_readCtx hcB' (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]))
      (slot_mem_of_mem_readCtx hc (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])) hrep
  have hB1 := label_eq_of_attackerActionsAlone halone hl hBl (by
    rcases hBk with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact .inl ⟨_, by simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
        GAction.mapTerms]; rfl⟩
    · exact .inr ⟨_, by simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
        GAction.mapTerms]; rfl⟩)
  -- so a step logging the negated action's value logs the observed one's
  intro hA
  simp only [FormulaAtom.evalT] at hA
  rw [TraceEval.actionAtIdx_iff, labelsOf_traceOfD, ← hiv, hl] at hA
  obtain ⟨l', hl', hAl⟩ := hA
  cases hl'
  rw [hB1, List.mem_singleton] at hAl
  have htv : ∀ (P : GActionPattern Sig) (c : Constraint Sig), c ∈ X →
      (∀ m ∈ P.metas, m ∈ c.termMetas) →
      P.evalT registry.theory (leafRealization registry X s).tv =
        P.evalT registry.theory (valuation registry (readCtx X)) :=
    fun P c hcX hm => GActionPattern.evalT_congr registry.theory P fun m hm' =>
      Built.realization_tv s X _ (List.mem_flatMap.mpr ⟨c, hcX, hm m hm'⟩)
  have hBX : Constraint.observed B t ∈ X := by
    rcases formula_of_mem_readCtx hcB' with hBX | ⟨i, j, he⟩
    · exact hBX
    · cases he
  refine h.evalT_ne_of_notAction hfaith hopen hX hBX hrep ?_
  rw [← htv B _ hBX (fun m hm => by simpa [Constraint.observed, Constraint.termMetas,
      NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas]
      using hm),
    ← htv A _ hX (fun m hm => by simpa [Constraint.termMetas, NNFFormula.termMetas,
      NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hm), hAl]

end Disequations

/-! ## The formulas of a solved leaf -/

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

/-- **A statement of a context that no step lies between two slots holds** where no time point
lies strictly between theirs (`adjEdges`, which reads it). -/
theorem evalT_of_isAdjacency {T : GTheory Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig} {ψ : NNFFormula Sig}
    (ha : isAdjacency ψ = true) (hψ : Constraint.formula ψ ∈ ctx)
    (hadj : ∀ e ∈ adjEdges ctx, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2)) : ψ.evalT T dt tv iv := by
  unfold isAdjacency at ha
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (by simpa using ha)
  simp only [adjEdges, List.mem_filterMap, List.mem_singleton] at he
  obtain ⟨c, hc, hce⟩ := he
  split at hce
  · rename_i k₀ a k' k'' b
    split_ifs at hce with hg
    obtain ⟨rfl, rfl, hak, hbk⟩ := hg
    cases hce
    simp only [Constraint.formula.injEq] at hc
    subst hc
    have he : (a, b) ∈ adjEdges ctx := List.mem_filterMap.mpr ⟨_, hψ, by simp [hak, hbk]⟩
    intro k
    simp only [NNFFormula.evalT, FormulaAtom.evalT, TimeValuation.set, hak, hbk, ↓reduceIte]
    by_contra hcon
    simp only [not_or, Classical.not_not] at hcon
    exact hadj _ he k hcon
  · cases hce

/-- **The orderings of a solved leaf's expansion hold on the built trace**: the leaf's own, and
those an edge or a chain adds; the construction gives their slots time points (`needsTimePoint`),
and keeps the orderings with the time points it records (`SolvedBuilt.lt_of_tLt`). -/
theorem SolvedBuilt.lt_of_tLt_readCtx (h : SolvedBuilt registry D X cert gs s)
    (htimed : ∀ c ∈ X, needsTimePoint c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst) :
    ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ readCtx X →
      (leafRealization registry X s).iv a < (leafRealization registry X s).iv b := by
  intro a b hc
  -- the ordering is the leaf's, or one an edge or a chain of it adds: its slots have time points
  have hab : a ∈ (leafRealization registry X s).times.map Prod.fst ∧
      b ∈ (leafRealization registry X s).times.map Prod.fst := by
    rcases Ctx.mem_expand hc with hc' | ⟨s', n, -, hn⟩ | ⟨s', k, t, l, he, hce⟩
    · have ht := htimed _ hc' rfl
      exact ⟨ht a (by simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas]), ht b (by simp [Constraint.timeMetas,
        NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.timeMetas])⟩
    · simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
        List.mem_map, false_or] at hn
      rcases hn with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
      · cases F <;> simp [Node.recordPremise] at hF
      · cases hF
    · simp only [Constraint.ltIdx, Constraint.formula.injEq, NNFFormula.atom.injEq,
        FormulaAtom.tLt.injEq, true_and] at hce
      obtain ⟨rfl, rfl⟩ := hce
      rcases he with he | he
      · have ht := htimed _ he rfl
        exact ⟨ht _ (by simp [Constraint.timeMetas]), ht _ (by simp [Constraint.timeMetas])⟩
      · have ht := htimed _ he rfl
        exact ⟨ht _ (by simp [Constraint.timeMetas]), ht _ (by simp [Constraint.timeMetas])⟩
  exact h.lt_of_tLt hc hab.1 hab.2

/-- **The formulas of a solved leaf hold on the built trace** under the realization, where the
seeded lemmas the leaf has do, its statements that no step lies between two slots
(`SolvedBuilt.adjacent`), and each of its other universals where its less nested formulas do
(`SolvedBuilt.evalT_universal`, in `UniversalsHold.lean`).  The leaf `X` passes the check's conditions on
formulas and on the layout, the closers `orderClash` and `openContra` do not close it, its nodes'
actions are observed at their slots (`ActionsUnified`), the construction gives a time point to
every slot of its constraints that needs one (`needsTimePoint`: its steps, facts, observed
actions, orderings, negated time equalities, edges and chains), and no name of the leaf and none
of the registry's rules has a prime (`Ctx.unprimedNamesB`, `GRuleRegistry.unprimedNamesB`), so
that the construction's names are faithful (`openNamesFaithful_of_unprimedNamesB`), and every
rule that logs a `KU` or a `K` logs nothing else (`GRuleRegistry.attackerActionsAloneB`).

By induction on the nesting of the formula: an atom by its kind (`SolvedBuilt.evalT_action`,
`SolvedBuilt.evalT_equation`, `SolvedBuilt.eq_of_tEq`, `SolvedBuilt.lt_of_tLt`,
`SolvedBuilt.ne_of_notTEq`, `not_lt_of_notBefore`, `SolvedBuilt.evalT_disequation`,
`SolvedBuilt.evalT_notAction`, `SolvedBuilt.evalT_notAction_stepless`, the last three with the
construction's names faithful), a negated ordering from the leaf's orderings, time equalities
and adjacencies; a conjunction, a disjunction and an existential of a time point over a
conjunction of atoms from the parts and the instance the check finds in the leaf (`openedIn`);
another existential from an instance the leaf has at a capture-free substitution
(`evalT_exT_of_instance`, `evalT_exM_of_instance`); a statement that no step lies between two
slots where no time point lies between theirs (`evalT_of_isAdjacency`); another universal by the
hypothesis, with the less nested formulas. -/
theorem SolvedBuilt.evalT_formulas (h : SolvedBuilt registry D X cert gs s)
    {lemmas : List (NNFFormula Sig)} {next : Supply}
    (hform : formulaFailure registry lemmas (readCtx X) next = none)
    (hlay : ∀ i j, Constraint.formula (.atom false (.tLt i j)) ∈ readCtx X →
      classRep (slotClasses (readCtx X)) i.val = classRep (slotClasses (readCtx X)) j.val ∨
        before (readCtx X) j i = true ∨ before (readCtx X) i j = true)
    (hclash : orderClash (readCtx X) = false)
    (hopen : openContra registry (readCtx X) = false) (hu : ActionsUnified X)
    (htimed : ∀ c ∈ X, needsTimePoint c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst)
    (hnames : registry.unprimedNamesB = true) (hnx : (readCtx X).unprimedNamesB = true)
    (halone : registry.attackerActionsAloneB = true)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv)
    (hadjacent : ∀ e ∈ adjEdges (readCtx X), ∀ k, ¬ ((leafRealization registry X s).iv e.1 < k ∧
      k < (leafRealization registry X s).iv e.2))
    (huniv : ∀ ψ, Constraint.formula ψ ∈ readCtx X → lemmas.contains ψ = false →
      isUniversal ψ = true → isAdjacency ψ = false →
      (∀ φ, φ.nesting < ψ.nesting → Constraint.formula φ ∈ readCtx X →
        φ.evalT registry.theory (traceOfD registry s.steps.reverse)
          (leafRealization registry X s).tv (leafRealization registry X s).iv) →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv) :
    ∀ ψ, Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory (traceOfD registry s.steps.reverse)
        (leafRealization registry X s).tv (leafRealization registry X s).iv := by
  have hplaced : ∀ c ∈ X, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ (leafRealization registry X s).times.map Prod.fst :=
    fun c hc hk => htimed c hc (by simp [needsTimePoint, hk])
  -- the orderings, time equalities and adjacencies of the leaf hold
  have hlt := h.lt_of_tLt_readCtx htimed
  have heq : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ readCtx X →
      (leafRealization registry X s).iv a = (leafRealization registry X s).iv b :=
    fun a b hc => SolvedBuilt.eq_of_tEq hc
  have hadj := hadjacent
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
              | action A t =>
                  have hf := openNamesFaithful_of_unprimedNamesB hnames hnx
                  by_cases hn : ∃ t' m, Constraint.node t' m ∈ X ∧
                      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val
                  · obtain ⟨t', m, hm, hrep⟩ := hn
                    exact h.evalT_notAction hf hplaced hu hopen hψ hm hrep
                  · exact h.evalT_notAction_stepless hf halone hplaced hopen hψ
                      fun t' m hm hr => hn ⟨t', m, hm, hr⟩
              | mEq p q =>
                  exact h.evalT_disequation (openNamesFaithful_of_unprimedNamesB hnames hnx) hψ
              | tEq i j =>
                  -- a negated time equality is the leaf's: its slots have time points
                  rcases formula_of_mem_readCtx hψ with hX | ⟨_, _, he⟩
                  · have ht := htimed _ hX rfl
                    exact h.ne_of_notTEq hψ
                      (ht i (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
                        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]))
                      (ht j (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
                        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]))
                  · cases he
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
      | allM so x body =>
          cases ha : isAdjacency (NNFFormula.allM so x body)
          · exact huniv _ hψ hl rfl ha fun φ hφn hφ => ih φ (by omega) hφ
          · exact evalT_of_isAdjacency ha hψ hadj
      | allT i body =>
          cases ha : isAdjacency (NNFFormula.allT i body)
          · exact huniv _ hψ hl rfl ha fun φ hφn hφ => ih φ (by omega) hφ
          · exact evalT_of_isAdjacency ha hψ hadj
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
              -- the check finds an instance at a capture-free renaming
              simp only [openedIn, hca, List.any_eq_true, Bool.and_eq_true,
                List.contains_iff_mem] at hop
              obtain ⟨p, -, hp, hcf⟩ := hop
              exact evalT_exT_of_instance hcf (ih _ (by rw [NNFFormula.nesting_subst]; omega) hp)
      | exM so x body =>
          simp only [NNFFormula.nesting] at hn
          simp only [openedIn, Bool.or_eq_true] at hop
          rcases hop with hop | hop
          · -- the check finds an instance at a capture-free substitution, with its sort
            -- conditions
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
              List.contains_iff_mem] at hop
            obtain ⟨k, -, ⟨hk, hsort⟩, hcf⟩ := hop
            exact evalT_exM_of_instance hcf (h.sort_ok hsort)
              (ih _ (by rw [NNFFormula.nesting_subst]; omega) hk)
          · -- an existential of a message, at a side of one of the leaf's equations
            cases so with
            | msg =>
                simp only [List.any_eq_true] at hop
                obtain ⟨c, -, hc⟩ := hop
                split at hc
                · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                    Bool.and_eq_true, List.contains_iff_mem] at hc
                  rcases hc with ⟨hk, hcf⟩ | ⟨hk, hcf⟩ <;>
                    exact evalT_exM_of_term_instance hcf
                      (ih _ (by rw [NNFFormula.nesting_subst]; omega) hk)
                · cases hc
            | fresh | pub => cases hop

end Formulas

end Tamalean.Core.Refutation.SolvedForm
