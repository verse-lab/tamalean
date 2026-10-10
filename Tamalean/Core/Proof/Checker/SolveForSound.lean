import Tamalean.Engine.Proof.Checker.SolveFor
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Theory.GroupsSound

/-!
# Solving an equation in a group for a metavariable: the proofs

The soundness of `Reduction.solveFor` (`checkSolveForReduction_sound`), for every carrier and
every group it records with its law.

Take a valuation of the context.  The certificate's comparison holds under it, as under every
valuation (`openEq_sound`): `?x · t⁻¹` and `l · r⁻¹` have one normal form.  The context's equation
makes `l · r⁻¹` the unit (`SymbolGroup.Law.div_eq_unit`), so `?x · t⁻¹` is the unit, and `?x` and
`t` have one normal form (`SymbolGroup.Law.eq_of_div_eq_unit`): the definition of the case holds.
The other constraints of the case are the context's.  Back, the definition makes `l · r⁻¹` the
unit in the same way, and the equation holds: the case says exactly what the context says
(`checkSolveForReduction_iff`).

The case is in the form that extends the valuation under a hypothesis (`solveFor_extends`).  It
holds under the context's valuations and has the context's slots, but not always its
metavariables: the equation it drops may be the only constraint with one, which cancels in
`l · r⁻¹` and so is not in the definition either.  From `?0·?9 = ?1·?9` the case is `?0 = ?1`.  A
later reduction takes its new metavariables from the case's ceiling, and may take `?9` again; so
the hypothesis is that the case has the context's term ceiling at least.

The code they are about is in `SolveFor.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **What the reduction checks**: an equation the context has, a definition without `?x` on
the right, and one normal form of `?x · t⁻¹` and `l · r⁻¹` under every valuation, in a group the
carrier has the law for. -/
theorem checkSolveForReduction_cases {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern} {ctxs : List (Ctx Sig)}
    (hred : checkSolveForReduction registry ctx l r x t = some ctxs) :
    ctxs = [Constraint.eqTerm (.metaVar x) t :: ctx.filter (fun c => !isEquationOf l r c)] ∧
      (∃ c ∈ ctx, isEquationOf l r c = true) ∧
      ∃ G ∈ registry.theory.groups, ∀ tv : Sig.TermValuation,
        registry.theory.normTerm (G.mulT (tv x) (G.invT (t.eval tv))) =
          registry.theory.normTerm (G.mulT (l.eval tv) (G.invT (r.eval tv))) := by
  simp only [checkSolveForReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, heq⟩, hs⟩, hG⟩ := h
  refine ⟨hred.symm, List.any_eq_true.mp heq, ?_⟩
  obtain ⟨G, hG, hcmp⟩ := List.any_eq_true.mp hG
  refine ⟨G, hG, fun tv => ?_⟩
  have := openEq_sound registry.theory hs hcmp tv
  rwa [SymbolGroup.divP_eval, SymbolGroup.divP_eval] at this

/-- The equation `l = r`, in either orientation, holds when its sides have one normal form. -/
theorem isEquationOf_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} (iv : TimeValuation) {l r : Sig.GTermPattern} {c : Constraint Sig}
    (hc : isEquationOf l r c = true) :
    c.holds registry dt tv iv π ↔
      registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) := by
  simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | rfl
  · exact eqTerm_holds_iff registry dt tv iv l r
  · rw [eqTerm_holds_iff registry dt tv iv r l]
    exact eq_comm

/-- **The case of `solveFor l r x t` says what the context says**: a valuation realizes it
exactly when it realizes the context, with the same provider assignment.  The definition implies
the equation it replaces. -/
theorem checkSolveForReduction_iff (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    {ctxs : List (Ctx Sig)} (hred : checkSolveForReduction registry ctx l r x t = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∃ ctx', ctxs = [ctx'] ∧
      ((∀ c ∈ ctx', c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
  obtain ⟨rfl, ⟨c₀, hc₀, he₀⟩, G, hG, hcmp⟩ := checkSolveForReduction_cases hred
  have hlaw := registry.theory.groups_sound G hG
  have hc : SymbolGroup.Congruence registry.theory.normTerm := registry.theory.normFunc_congr
  -- the definition and the equation, each from the other
  have hdef : registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) ↔
      registry.theory.normTerm ((GTermPattern.metaVar x).eval tv) =
        registry.theory.normTerm (t.eval tv) := by
    constructor
    · intro h
      exact hlaw.eq_of_div_eq_unit hc ((hcmp tv).trans (hlaw.div_eq_unit hc h))
    · intro h
      exact hlaw.eq_of_div_eq_unit hc ((hcmp tv).symm.trans (hlaw.div_eq_unit hc h))
  refine ⟨_, rfl, fun hall c hc' => ?_, fun hall c hc' => ?_⟩
  · have hx := (eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ List.mem_cons_self)
    by_cases he : isEquationOf l r c = true
    · exact (isEquationOf_holds registry dt iv he).mpr (hdef.mpr hx)
    · exact hall c (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc', by simpa using he⟩))
  · rcases List.mem_cons.mp hc' with rfl | hc'
    · exact (eqTerm_holds_iff registry dt tv iv _ _).mpr
        (hdef.mp ((isEquationOf_holds registry dt iv he₀).mp (hall c₀ hc₀)))
    · exact hall c (List.mem_filter.mp hc').1

/-- **`solveFor`, extending the valuation**: its one case holds under the context's valuations
(`checkSolveForReduction_iff`), and has the context's slots: the constraints it drops are
equations.  It drops the equation it solves, and with it a metavariable that occurs in no other
constraint and not in the definition: the case is in the extending form when it has the
context's term ceiling at least. -/
theorem solveFor_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    {ctxs : List (Ctx Sig)} (hred : checkSolveForReduction registry ctx l r x t = some ctxs)
    (hceil : ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx')
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  obtain ⟨ctx', hctxs, hiff⟩ := checkSolveForReduction_iff (π := π) (dt := dt) registry hred tv iv
  have hctx' := (checkSolveForReduction_cases hred).1.symm.trans hctxs
  rw [List.cons.injEq] at hctx'
  subst hctxs
  refine ⟨ctx', List.mem_singleton_self _, hceil _ (List.mem_singleton_self _),
    ctxSlotCeil_le_of fun c hc y hy => ?_, extends_of_holds (hiff.mpr henv)⟩
  rw [← hctx'.1]
  by_cases he : isEquationOf l r c = true
  · -- an equation has no slot
    simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at he
    rcases he with rfl | rfl <;>
      simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
  · exact slot_lt_ctxSlotCeil
      (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, by simpa using he⟩)) hy

/-- **`solveFor` soundness**: the valuations that realize the context realize its one case, with
the same provider assignment.  Not through `solveFor_extends`, whose hypothesis on the term
ceiling a refutation does not need. -/
theorem checkSolveForReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (l r : Sig.GTermPattern) (x : TermMetaId) (t : Sig.GTermPattern)
    (ctxs : List (Ctx Sig)) (hred : checkSolveForReduction registry ctx l r x t = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨ctx', rfl, hiff⟩ := checkSolveForReduction_iff (π := π) registry hred tv iv
  exact ⟨ctx', List.mem_singleton_self _, tv, iv, π, hπ, hiff.mpr henv⟩

end Tamalean.Core.Refutation.Checker
