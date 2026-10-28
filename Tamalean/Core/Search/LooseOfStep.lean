import Tamalean.Core.Search.GraphProgress
import Tamalean.Core.Search.Invariant.LooseTied

/-!
# The facts a solved leaf records loosely are its steps'

The solved check does not read the facts a leaf records loosely, next to a node: a premise, a
fresh name taken, a fact in a state, a conclusion.  The realization of a solved leaf reads them as
facts of the instances of its steps (`SolvedForm.LooseOfStep`, `RealizationSound.lean`), and this
module proves that they are, at a leaf the search reaches that passes the condition on equations
(`SolvedForm.looseOfStep_of_looseTied`): by the invariant of reached contexts, each is a fact of
a node at its slot under every solution of the equations (`Search.LooseTied`), and the node's
instance is a step of the slot's class.

**Values and patterns.**  The invariant ties a fact to its node under every solution of the
equations, so at a leaf that passes the condition on equations the two have one value after the
definitions, under every valuation (`SolvedForm.unifies_resolve`).  The realization compares them
as patterns (`List.contains`).  Two patterns with one value under every valuation are one pattern
(`GTermPattern.eq_of_eval_eq`): a closed term has one spelling, the pattern of its names and
applications (`GTerm.toPattern`).
-/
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

/-- **A premise of a node at `#s` that every solution makes one with `F` is, after the leaf's
definitions, a premise of the instance of a step of the class of `#s`**, as the check reads it,
at a leaf that passes the condition on equations: the node's instance is such a step
(`mem_stepsAt_of_node`). -/
theorem premise_of_premiseOfNode {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx)
    (heq : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none)
    {F : GFactPattern Sig} {s : TimeMetaId} (h : PremiseOfNode ctx F s) :
    ∃ R n, (R, n) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepsAt s ∧
      ((View.of registry (readCtx ctx) (cert.withNodes ctx)).premises R n).contains
        ((View.of registry (readCtx ctx) (cert.withNodes ctx)).resFact F) = true := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  refine ⟨_, _, mem_stepsAt_of_node (cert := cert) hn, ?_⟩
  rw [resFact_eq_of_factsUnified hT hsh heq hu]
  exact premises_contains_of_node hP₀

/-- **A conclusion of a node at `#s` that every solution makes one with `F` is, after the leaf's
definitions, a conclusion of the instance of a step of the class of `#s`**, as the check reads
it, at a leaf that passes the condition on equations. -/
theorem conclusion_of_conclusionOfNode {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx)
    (heq : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none)
    {F : GFactPattern Sig} {s : TimeMetaId} (h : ConclusionOfNode ctx F s) :
    ∃ R n, (R, n) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepsAt s ∧
      ((View.of registry (readCtx ctx) (cert.withNodes ctx)).conclusions R n).contains
        ((View.of registry (readCtx ctx) (cert.withNodes ctx)).resFact F) = true := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  refine ⟨_, _, mem_stepsAt_of_node (cert := cert) hn, ?_⟩
  rw [resFact_eq_of_factsUnified hT hsh heq hu]
  exact conclusions_contains_of_node hP₀

/-- **The facts a leaf the search reaches records loosely are facts of the instances of its
steps**, as the realization reads them (`LooseOfStep`), at a leaf that passes the condition on
equations: each is a fact of a node at its slot (`LooseTied`), whose instance is a step of the
slot's class (`premise_of_premiseOfNode`, `conclusion_of_conclusionOfNode`). -/
theorem looseOfStep_of_looseTied {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx)
    (heq : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none) (htied : LooseTied ctx) :
    LooseOfStep (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) := by
  refine ⟨fun F s hm => ?_, fun t s hm => ?_, fun F s hm => ?_, fun F s hm => ?_⟩
  · obtain ⟨R, n, hx, hc⟩ := premise_of_premiseOfNode hT hsh heq (htied.premiseAt_expand hm)
    exact ⟨(R, n), hx, hc⟩
  · obtain ⟨R, n, hx, hc⟩ := premise_of_premiseOfNode hT hsh heq (htied.frPremise_expand hm)
    exact ⟨(R, n), hx, hc⟩
  · obtain ⟨R, n, hx, hc⟩ := premise_of_premiseOfNode hT hsh heq (htied.factInState_expand hm)
    exact ⟨(R, n), hx, hc⟩
  · obtain ⟨R, n, hx, hc⟩ := conclusion_of_conclusionOfNode hT hsh heq
      (htied.conclusionAt_expand hm)
    exact ⟨(R, n), hx, hc⟩

end Tamalean.Core.Refutation.SolvedForm
