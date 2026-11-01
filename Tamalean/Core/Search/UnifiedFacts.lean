module

import Tamalean.Core.Search.GraphProgress
public import Tamalean.Core.Search.Invariant.Unifiers
public import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Core.Search.SolvedFormSound

/-!
# Facts every solution of a leaf's equations makes one are one after its definitions

At a leaf that passes the solved check's condition on equations, two facts that every solution of
the leaf's equations makes one (`Search.FactsUnified`) have one value after the definitions, under
every valuation (`SolvedForm.unifies_resolve`), and so are one pattern after them
(`SolvedForm.resFact_eq_of_factsUnified`).  Two patterns with one value under every valuation
are one pattern (`GTermPattern.eq_of_eval_eq`): a closed term has one spelling, the pattern of its
names and applications (`GTerm.toPattern`).
-/

public section
namespace Tamalean.Core

/-! ## Patterns with one value under every valuation -/

namespace GTermPattern

variable {TSig : GTermSignature}

/-- A ground term and a valuation's value of a metavariable differ for some valuation. -/
theorem exists_eval_ne_toPattern (m : TermMetaId) (t : GTerm TSig) :
    ∃ θ : TermValuation TSig, (metaVar m).eval θ ≠ t.toPattern.eval θ := by
  by_cases ht : t = .fresh 0
  · exact ⟨fun _ => .fresh 1, by simp [ht]⟩
  · exact ⟨fun _ => .fresh 0, by simpa using fun h => ht h.symm⟩

/-- **Two patterns with one value under every valuation are one pattern.**  A metavariable has a
value of each valuation's choice, so it is no other metavariable, no name and no application; a
name is no other name and no application; and two applications are of one symbol, with arguments
of one value each. -/
theorem eq_of_eval_eq : ∀ p q : GTermPattern TSig, (∀ θ, p.eval θ = q.eval θ) → p = q := by
  intro p
  induction p using inductionOn with
  | metaVar m =>
      intro q h
      cases q with
      | metaVar m' =>
          by_contra hne
          have := h fun x => if x = m then .fresh 0 else .fresh 1
          have hne' : m' ≠ m := fun e => hne (e ▸ rfl)
          simp [hne'] at this
      | fresh n =>
          obtain ⟨θ, hθ⟩ := exists_eval_ne_toPattern m (.fresh n)
          exact absurd (h θ) hθ
      | const c =>
          obtain ⟨θ, hθ⟩ := exists_eval_ne_toPattern m (.const c)
          exact absurd (h θ) hθ
      | func g bs =>
          have := h fun _ => .fresh 0
          simp at this
  | fresh n =>
      intro q h
      have h₀ := h fun _ => .fresh 0
      cases q with
      | metaVar m' =>
          obtain ⟨θ, hθ⟩ := exists_eval_ne_toPattern m' (.fresh n)
          exact absurd (h θ).symm hθ
      | fresh n' => simp only [eval_fresh, GTerm.fresh.injEq] at h₀; rw [h₀]
      | const _ | func _ _ => simp at h₀
  | const c =>
      intro q h
      have h₀ := h fun _ => .fresh 0
      cases q with
      | metaVar m' =>
          obtain ⟨θ, hθ⟩ := exists_eval_ne_toPattern m' (.const c)
          exact absurd (h θ).symm hθ
      | const c' => simp only [eval_const, GTerm.const.injEq] at h₀; rw [h₀]
      | fresh _ | func _ _ => simp at h₀
  | func f args ih =>
      intro q h
      cases q with
      | metaVar m' =>
          have := h fun _ => .fresh 0
          simp at this
      | fresh _ | const _ =>
          have := h fun _ => .fresh 0
          simp at this
      | func g bs =>
          have hfg : f = g := by
            have := h fun _ => .fresh 0
            simp only [eval_func, GTerm.func.injEq] at this
            exact this.1
          subst hfg
          have hmap : ∀ θ : TermValuation TSig, args.map (eval · θ) = bs.map (eval · θ) :=
            fun θ => by
              have := h θ
              simp only [eval_func, GTerm.func.injEq, true_and] at this
              exact this
          congr 1
          -- the arguments, pairwise, by the hypothesis of induction
          have key : ∀ xs ys : List (GTermPattern TSig), (∀ x ∈ xs, x ∈ args) →
              (∀ θ : TermValuation TSig, xs.map (eval · θ) = ys.map (eval · θ)) → xs = ys := by
            intro xs
            induction xs with
            | nil =>
                intro ys _ hm
                cases ys with
                | nil => rfl
                | cons b bs => have := hm fun _ => .fresh 0; simp at this
            | cons a as iha =>
                intro ys hsub hm
                cases ys with
                | nil => have := hm fun _ => .fresh 0; simp at this
                | cons b bs =>
                    have hab : ∀ θ : TermValuation TSig, a.eval θ = b.eval θ := fun θ => by
                      have := hm θ
                      simp only [List.map_cons, List.cons.injEq] at this
                      exact this.1
                    have hrest : ∀ θ : TermValuation TSig,
                        as.map (eval · θ) = bs.map (eval · θ) := fun θ => by
                      have := hm θ
                      simp only [List.map_cons, List.cons.injEq] at this
                      exact this.2
                    rw [ih a (hsub a List.mem_cons_self) b hab,
                      iha bs (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest]
          exact key args bs (fun _ hx => hx) hmap

/-- **Two lists of patterns with one value under every valuation are one list**
(`eq_of_eval_eq`). -/
theorem eq_of_map_eval_eq : ∀ (args bs : List (GTermPattern TSig)),
    (∀ θ, args.map (eval · θ) = bs.map (eval · θ)) → args = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by have := h fun _ => .fresh 0; simp at this
  | _ :: _, [], h => by have := h fun _ => .fresh 0; simp at this
  | a :: as, b :: bs, h => by
      have hab : ∀ θ : TermValuation TSig, a.eval θ = b.eval θ := fun θ => by
        have := h θ
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.1
      have hrest : ∀ θ : TermValuation TSig, as.map (eval · θ) = bs.map (eval · θ) := fun θ => by
        have := h θ
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.2
      rw [eq_of_eval_eq a b hab, eq_of_map_eval_eq as bs hrest]

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature}

/-- **Two facts with one value under every valuation are one fact**
(`GTermPattern.eq_of_eval_eq`). -/
theorem eq_of_eval_eq (F G : GFactPattern Sig) (h : ∀ θ, F.eval θ = G.eval θ) : F = G := by
  have hθ₀ := h fun _ => .fresh 0
  cases F <;> cases G <;> simp only [eval, reduceCtorEq] at hθ₀
  case ProtoFact.ProtoFact s args s' bs =>
    simp only [GFact.ProtoFact.injEq] at hθ₀
    obtain ⟨rfl, -⟩ := hθ₀
    refine congrArg _ (GTermPattern.eq_of_map_eval_eq args bs fun θ => ?_)
    have := h θ
    simp only [eval, GFact.ProtoFact.injEq, true_and] at this
    exact this
  all_goals
    rename_i t u
    exact congrArg _ (GTermPattern.eq_of_eval_eq t u fun θ => by
      have := h θ
      simp only [eval] at this
      injection this)

end GFactPattern

end Tamalean.Core

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-! ## The facts of a leaf, after its definitions -/

/-- **At a leaf that passes the condition on equations, two facts that every solution of the
leaf's equations makes one are one after the leaf's definitions**: they have one value under
every valuation (`unifies_resolve`), and two facts with that are one
(`GFactPattern.eq_of_eval_eq`). -/
theorem resFact_eq_of_factsUnified {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx)
    (heq : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    {F G : GFactPattern Sig} (hu : FactsUnified ctx F G) :
    (View.of registry (readCtx ctx) cert).resFact F =
      (View.of registry (readCtx ctx) cert).resFact G :=
  GFactPattern.eq_of_eval_eq _ _ fun θ => by
    simp only [View.resFact, resolveFact, GFactPattern.eval_subst]
    exact hu _ (unifies_resolve hT hsh heq θ)

end Tamalean.Core.Refutation.SolvedForm
