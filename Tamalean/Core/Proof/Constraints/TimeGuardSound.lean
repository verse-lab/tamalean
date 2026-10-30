module

public import Tamalean.Engine.Proof.Constraints.TimeGuard
public import Tamalean.Core.Proof.Constraints.AtomDistinctSound

/-!
# The ordering of time points, read off a context: the proofs

The soundness of `before`, which the instantiation of a universal reads to drop a disjunct the
context's ordering refutes (`refutedIn`).  The closers on time points of `TimeGuard.lean` are the
search's judgement, and no proof reads them: a leaf they close is closed in Lean's context, where
`omega` decides its time points.  The code is in `TimeGuard.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Ordering, read off the context -/

theorem reachStep_sound {lts eqs les : List (TimeMetaId × TimeMetaId)} {iv : TimeValuation}
    {s : TimeMetaId}
    (hlt : ∀ e ∈ lts, iv e.1 < iv e.2) (heq : ∀ e ∈ eqs, iv e.1 = iv e.2)
    (hles : ∀ e ∈ les, iv e.1 ≤ iv e.2)
    {le lt : List TimeMetaId} (hle : ∀ x ∈ le, iv s ≤ iv x) (hlt' : ∀ x ∈ lt, iv s < iv x) :
    (∀ x ∈ (reachStep lts eqs les le lt).1, iv s ≤ iv x) ∧
      (∀ x ∈ (reachStep lts eqs les le lt).2, iv s < iv x) := by
  constructor
  · intro x hx
    simp only [reachStep, List.mem_append, List.mem_filter, List.mem_filterMap] at hx
    rcases hx with hx | ⟨((⟨e, he, hex⟩ | ⟨e, he, hex⟩) | ⟨e, he, hex⟩), -⟩
    · exact hle x hx
    · split at hex
      · rename_i hc; cases hex
        have := hle e.1 (List.contains_iff_mem.mp hc); rw [← heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        have := hle e.2 (List.contains_iff_mem.mp hc); rw [heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        exact Nat.le_trans (hle e.1 (List.contains_iff_mem.mp hc)) (hles e he)
      · simp at hex
  · intro x hx
    simp only [reachStep, List.mem_append, List.mem_filter, List.mem_filterMap] at hx
    rcases hx with hx | ⟨(((⟨e, he, hex⟩ | ⟨e, he, hex⟩) | ⟨e, he, hex⟩) | ⟨e, he, hex⟩), -⟩
    · exact hlt' x hx
    · split at hex
      · rename_i hc; cases hex
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
        rcases hc with hc | hc
        · exact Nat.lt_of_le_of_lt (hle e.1 hc) (hlt e he)
        · exact Nat.lt_trans (hlt' e.1 hc) (hlt e he)
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        have := hlt' e.1 (List.contains_iff_mem.mp hc); rw [← heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        have := hlt' e.2 (List.contains_iff_mem.mp hc); rw [heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        exact Nat.lt_of_lt_of_le (hlt' e.1 (List.contains_iff_mem.mp hc)) (hles e he)
      · simp at hex

theorem reachN_sound {lts eqs les : List (TimeMetaId × TimeMetaId)} {iv : TimeValuation}
    {s : TimeMetaId}
    (hlt : ∀ e ∈ lts, iv e.1 < iv e.2) (heq : ∀ e ∈ eqs, iv e.1 = iv e.2)
    (hles : ∀ e ∈ les, iv e.1 ≤ iv e.2) :
    ∀ n (st : List TimeMetaId × List TimeMetaId),
      (∀ x ∈ st.1, iv s ≤ iv x) → (∀ x ∈ st.2, iv s < iv x) →
      (∀ x ∈ (reachN lts eqs les n st).1, iv s ≤ iv x) ∧
        (∀ x ∈ (reachN lts eqs les n st).2, iv s < iv x) := by
  intro n
  induction n with
  | zero => intro st hle hlt'; exact ⟨hle, hlt'⟩
  | succ n ih =>
      intro st hle hlt'
      simp only [reachN]
      split
      · exact ⟨hle, hlt'⟩
      · obtain ⟨h1, h2⟩ := reachStep_sound hlt heq hles hle hlt'
        exact ih _ h1 h2

theorem ltEdges_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : ∀ e ∈ ltEdges ctx, iv e.1 < iv e.2 := by
  intro e he
  simp only [ltEdges, List.mem_filterMap] at he
  obtain ⟨c, hc, hce⟩ := he
  split at hce
  · cases hce
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hc
  · simp at hce

theorem adjEdges_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ e ∈ adjEdges ctx, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2) := by
  intro e he k hk
  simp only [adjEdges, List.mem_filterMap] at he
  obtain ⟨c, hc, hce⟩ := he
  split at hce
  · rename_i k₀ a k' k'' b
    split_ifs at hce with hg
    obtain ⟨rfl, rfl, hak, hbk⟩ := hg
    cases hce
    have hholds := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hholds
    have := hholds k
    simp only [TimeValuation.set, hak, hbk, ↓reduceIte] at this
    simp only at hk
    omega
  · simp at hce

theorem leEdges_sound {lts adjs : List (TimeMetaId × TimeMetaId)} {iv : TimeValuation}
    (hlt : ∀ e ∈ lts, iv e.1 < iv e.2) (hadj : ∀ e ∈ adjs, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2)) :
    ∀ e ∈ leEdges lts adjs, iv e.1 ≤ iv e.2 := by
  intro e he
  simp only [leEdges, List.mem_flatMap, List.mem_append, List.mem_filterMap] at he
  obtain ⟨⟨a, b⟩, hab, (⟨⟨x, y⟩, hxy, hsome⟩ | ⟨⟨x, y⟩, hxy, hsome⟩)⟩ := he
  · split_ifs at hsome with hg
    cases hsome
    obtain ⟨rfl, -⟩ := hg
    have h1 := hlt _ hxy
    have h2 := hadj _ hab (iv x)
    simp only at h1 h2 ⊢
    omega
  · split_ifs at hsome with hg
    cases hsome
    obtain ⟨rfl, -⟩ := hg
    have h1 := hlt _ hxy
    have h2 := hadj _ hab (iv y)
    simp only at h1 h2 ⊢
    omega

/-- **Soundness of `before`.** -/
theorem before_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s i : TimeMetaId}
    (h : before ctx s i = true) : iv s < iv i := by
  have heq : ∀ e ∈ eqEdges ctx, iv e.1 = iv e.2 := by
    intro e he
    simp only [eqEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · cases hce
      simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hc
    · simp at hce
  simp only [before, List.contains_iff_mem] at h
  have hlt := ltEdges_sound registry henv
  exact (reachN_sound hlt heq (leEdges_sound hlt (adjEdges_sound registry henv)) _ _
    (by simp) (by simp)).2 i h

end Tamalean.Core.Refutation.Checker
