module

public import Tamalean.Engine.Proof.Checker.GroupMoves
public import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Proof.Checker.SolveForSound
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Theory.GroupsSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# The naming of a sorted group term: the proofs

The soundness of `Reduction.nameTerm`, in the form that extends the valuation, as `solveFor`'s
(`solveFor_extends`): the valuation is extended at the new `?k` by the normal form of the term,
which then has the sort the context gives the term (`sortOn_evalT`, `nameTerm_extends`).

The code they are about is in `GroupMoves.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The valuation extended at the supply's next metavariable agrees with it below the supply. -/
theorem set_next_term_agree (next : Supply) (tv : Sig.TermValuation) (v : Sig.GTerm) :
    ∀ m : TermMetaId, m.val < next.term → TermValuation.set tv ⟨next.term⟩ v m = tv m := by
  intro m hm
  have hmk : m ≠ ⟨next.term⟩ := fun h => by
    rw [h] at hm
    exact Nat.lt_irrefl _ hm
  simp [TermValuation.set, hmk]

/-- **`nameTerm`, extending the valuation**: at the new `?k`, the normal form of the term. -/
theorem nameTerm_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {c : GTermCondition Sig.toGTermSignature} {cases : List (Supply × Ctx Sig)}
    (hred : checkNameTermReduction registry next ctx c = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    ∃ d ∈ cases, CaseExtends registry dt π next tv iv d := by
  simp only [checkNameTermReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  subst hred
  simp only [Bool.and_eq_true] at h
  have hc : Constraint.termCondition c ∈ ctx := List.contains_iff_mem.mp h.1
  set T := registry.theory
  set v := T.normTerm ((condPattern c).eval tv)
  set tv' := TermValuation.set tv ⟨next.term⟩ v
  have ht : (condPattern c).eval tv' = (condPattern c).eval tv :=
    GTermPattern.eval_congr _ fun m hm =>
      set_next_term_agree next tv v m (hnext.term_lt hc (by
        cases c <;> simpa [Constraint.termMetas, GTermCondition.metas, condPattern] using hm))
  have hk : T.normTerm ((GTermPattern.metaVar ⟨next.term⟩ : Sig.GTermPattern).eval tv') = v := by
    simp [tv', TermValuation.set, v, T.normTerm_idempotent]
  have hctx : ∀ d ∈ ctx, d.holds registry dt tv' iv π := fun d hd =>
    holds_of_agree hnext (set_next_term_agree next tv v) (fun _ _ => rfl) hd (henv d hd)
  refine ⟨_, List.mem_singleton_self _,
    .append_agree (hnext.of_subset fun _ h => (List.mem_filter.mp h).1)
      (fun d hd => henv d (List.mem_filter.mp hd).1) (set_next_term_agree next tv v)
      (fun _ _ => rfl) fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact (sortOn_evalT T c (by rw [hk, ht])).mpr (hctx _ hc)
  · rw [eqTerm_holds_iff, hk, ht]

end Tamalean.Core.Refutation.Checker
