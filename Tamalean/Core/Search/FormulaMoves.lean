import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.Invariant.GuardedUniversals

/-!
# The formula condition of the solved check, at a leaf of the search

The solved check tests the formulas of a leaf last of its goals (`SolvedForm.formulaFailure`): a
conjunction, a disjunction or an existential not opened, or `⊥` (`unopened`); a universal guarded
by `KU` or by the built-in `Fresh` (`unrecordedGuard`); a guarded universal with a new instance
(`uninstantiated`).  The completeness statements ask, of each, that a move answers it at an open
leaf the search reaches, or that no such leaf fails so (`Completeness.lean`, `GoalMoves`).

* **A failure of the formula condition is the check's on the leaf's expansion**
  (`firstFailure_eq_formula`): no other condition reports one.
* **No leaf whose universals the check decides has a universal guarded by `KU` or `Fresh`**
  (`leafFailure_ne_unrecordedGuard`): the invariant of reached contexts says every universal is
  one the check decides (`GuardedUniversals`), and the check reports the failure only at a
  universal it does not decide.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-! ## The formula condition of the check -/

private theorem orElse_some {α : Type} {o : Option α} {f : Unit → Option α} {a : α}
    (h : o.orElse f = some a) : o = some a ∨ f () = some a := by
  cases o with
  | none => exact .inr h
  | some b => exact .inl h

private theorem firstOf_some {α : Type} :
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a → ∃ t ∈ ts, t () = some a
  | [], _, h => by simp [firstOf] at h
  | t :: ts, a, h => by
      simp only [firstOf] at h
      split at h
      · rename_i b hb
        cases h
        exact ⟨t, List.mem_cons_self, hb⟩
      · obtain ⟨t', ht', h'⟩ := firstOf_some h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- **A failure of the formula condition is the formula condition's**, on the context's
expansion: no other condition of the check reports one. -/
theorem firstFailure_eq_formula {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : FormulaFailure Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.goal (.formula f))) :
    formulaFailure registry lemmas (readCtx ctx) next = some (.goal (.formula f)) := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [equationFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [classFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
    cases c with
    | formula φ =>
        cases φ with
        | atom b a => cases b <;> cases a <;> simp only at hcv <;> (try split at hcv) <;> cases hcv
        | _ => cases hcv
    | _ => cases hcv
  · simp only [instanceFailure] at htv
    rcases orElse_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [explainedFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · exact htv
  · obtain ⟨t', ht', htv'⟩ := firstOf_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · unfold pairingFailure at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · unfold orderFailure at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

/-- **A failure the check reports at a leaf of the search is the formula condition's**, on the
leaf's expansion, with the certificate its path gives. -/
theorem leafFailure_eq_formula {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {f : FormulaFailure Sig}
    (h : leafFailure registry refs D lemmas l = .ok (some (.goal (.formula f)))) :
    formulaFailure registry lemmas (readCtx l.ctx) l.next = some (.goal (.formula f)) := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact firstFailure_eq_formula h

/-- The formulas the check reads: the context's, without the seeded lemmas. -/
theorem mem_of_mem_own {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {c : Constraint Sig}
    (h : c ∈ ctx.filter fun c => match c with
      | .formula φ => !lemmas.contains φ
      | _ => true) : c ∈ ctx :=
  (List.mem_filter.mp h).1

/-- **A formula of a context's expansion is one of the context**, or the ordering of the two
ends of an edge or a chain: the record of a node has no formula. -/
theorem formula_mem_of_mem_readCtx {ctx : Ctx Sig} {φ : NNFFormula Sig}
    (h : Constraint.formula φ ∈ readCtx ctx) :
    Constraint.formula φ ∈ ctx ∨ ∃ s t, φ = .atom true (.tLt s t) := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, h⟩ | ⟨s, k, t, l, -, he⟩
  · exact .inl h
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      reduceCtorEq, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · simp only [Constraint.ltIdx, Constraint.formula.injEq] at he
    exact .inr ⟨s, t, he⟩

/-! ## No universal guarded by `KU` or `Fresh` -/

/-- **The check reports a universal guarded by `KU` or `Fresh` only at one of the formulas it
reads**, a universal whose guards (`guardedOf`) have such an action. -/
theorem formulaFailure_unrecordedGuard {registry : GRuleRegistry Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {next : Supply} {φ : NNFFormula Sig}
    (h : formulaFailure registry lemmas ctx next = some (.goal (.formula (.unrecordedGuard φ)))) :
    Constraint.formula φ ∈ ctx ∧ isUniversal φ = true ∧ ∃ g, guardedOf φ = some g ∧
      (g.guards.any fun (G, _) => match G with
        | .KU _ | .Fresh _ => true
        | _ => false) = true := by
  unfold formulaFailure at h
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h
  cases hfe
  rcases orElse_some hf with h1 | h2
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | formula ψ => simp only at hcv; split at hcv <;> cases hcv
    | _ => cases hcv
  · rcases orElse_some h2 with h2 | h3
    · obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some h2
      cases c with
      | formula ψ =>
          simp only at hcv
          split at hcv
          · cases hcv
          · rename_i hu
            split at hcv
            · rename_i g hg
              split at hcv
              · rename_i hany
                cases hcv
                exact ⟨mem_of_mem_own hc, by simpa using hu, g, hg, hany⟩
              · cases hcv
            · cases hcv
      | _ => cases hcv
    · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp h3; cases h'

/-- **No leaf whose universals the check decides fails with a universal guarded by `KU` or
`Fresh`**: such a universal is one of the leaf's formulas (its expansion adds none but orderings,
which are atoms), and every universal of the leaf is guarded by other actions
(`GuardedUniversals`, which every context the checker reaches from a seed of the scope has:
`Reached.guardedUniversals`). -/
theorem leafFailure_ne_unrecordedGuard {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} (hg : GuardedUniversals l.ctx)
    (φ : NNFFormula Sig) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.goal (.formula (.unrecordedGuard φ)))) := by
  intro hf
  obtain ⟨hmem, hu, g, hgφ, hany⟩ := formulaFailure_unrecordedGuard (leafFailure_eq_formula hf)
  rcases formula_mem_of_mem_readCtx hmem with hmem | ⟨s, t, rfl⟩
  · have hd : universalsDecided false φ = true := by
      have := List.all_eq_true.mp hg _ hmem
      simpa using this
    have hdec : universalDecided φ = true := by
      cases φ <;> simp_all [isUniversal, universalsDecided]
    simp only [universalDecided, hgφ] at hdec
    obtain ⟨⟨G, i⟩, hm, hG⟩ := List.any_eq_true.mp hany
    have := List.all_eq_true.mp hdec _ hm
    cases G <;> simp_all
  · simp [isUniversal] at hu

end Tamalean.Core.Refutation.Search
