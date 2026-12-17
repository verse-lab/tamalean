module

public import Tamalean.Engine.Proof.Checker.SolveFor
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Theory.GroupsSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound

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

The case is in the form that extends the valuation (`solveFor_extends`): it holds under the
context's valuations, and its supply is the context's, raised above the names of the definition.
The case does not have every metavariable of the context: the equation it drops may be the only
constraint with one, which cancels in `l · r⁻¹` and so is not in the definition either.  From
`?0·?9 = ?1·?9` the case is `?0 = ?1`.  The supply does not come down with it: a later reduction
takes its new metavariables from the supply, above `?9`, and not from the case's ceiling.

The code they are about is in `SolveFor.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **What the reduction checks**: an equation the context has, a definition without `?x` on
the right, and one normal form of `?x · t⁻¹` and `l · r⁻¹` under every valuation, in a group the
carrier has the law for. -/
theorem checkSolveForReduction_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkSolveForReduction registry next ctx l r x t = some cases) :
    cases = [next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
        (ctx.filter (fun c => !isEquationOf l r c))] ∧
      (∃ c ∈ ctx, isEquationOf l r c = true) ∧
      ∃ G ∈ registry.theory.groups, ∀ tv : Sig.TermValuation,
        registry.theory.normTerm (G.mulT (tv x) (G.invT (t.eval tv))) =
          registry.theory.normTerm (G.mulT (l.eval tv) (G.invT (r.eval tv))) := by
  simp only [checkSolveForReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, heq⟩, hG⟩ := h
  refine ⟨hred.symm, List.any_eq_true.mp heq, ?_⟩
  obtain ⟨G, hG, hcmp⟩ := List.any_eq_true.mp hG
  refine ⟨G, hG, fun tv => ?_⟩
  have := openEq_sound registry.theory hcmp tv
  rwa [SymbolGroup.divP_eval, SymbolGroup.divP_eval] at this

/-- The equation `l = r`, in either orientation, holds when its sides have one normal form. -/
theorem isEquationOf_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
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
theorem checkSolveForReduction_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {l r : Sig.GTermPattern} {x : TermMetaId}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkSolveForReduction registry next ctx l r x t = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∃ c', cases = [c'] ∧
      ((∀ c ∈ c'.2, c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
  obtain ⟨rfl, ⟨c₀, hc₀, he₀⟩, G, hG, hcmp⟩ := checkSolveForReduction_cases hred
  have hlaw := (registry.theory.groups_sound G hG).1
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
  · have hx := (eqTerm_holds_iff registry dt tv iv _ _).mp
      ((Constraint.holds_toNormal registry dt tv iv _).mp (hall _ List.mem_cons_self))
    by_cases he : isEquationOf l r c = true
    · exact (isEquationOf_holds registry dt iv he).mpr (hdef.mpr hx)
    · exact hall c (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc', by simpa using he⟩))
  · rcases List.mem_cons.mp hc' with rfl | hc'
    · exact (Constraint.holds_toNormal registry dt tv iv _).mpr
        ((eqTerm_holds_iff registry dt tv iv _ _).mpr
          (hdef.mp ((isEquationOf_holds registry dt iv he₀).mp (hall c₀ hc₀))))
    · exact hall c (List.mem_filter.mp hc').1

/-- **`solveFor`, extending the valuation**: its one case holds under the context's valuations
(`checkSolveForReduction_iff`).  Its supply is the context's, raised above the names of the
definition, and bounds it: the rest of the case is constraints of the context.  The equation it
drops, and a metavariable that occurs in no other constraint and not in the definition, stay
below the supply. -/
theorem solveFor_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {l r : Sig.GTermPattern}
    {x : TermMetaId} {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkSolveForReduction registry next ctx l r x t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨c', hcases, hiff⟩ := checkSolveForReduction_iff (π := π) (dt := dt) registry hred tv iv
  have hc' := (checkSolveForReduction_cases hred).1.symm.trans hcases
  rw [List.cons.injEq] at hc'
  obtain ⟨rfl, -⟩ := hc'
  have hall := hiff.mpr henv
  exact ⟨_, hcases ▸ List.mem_singleton_self _,
    .of_agree (new := [Constraint.eqTerm (.metaVar x) t])
      (hnext.of_subset fun _ hc => (List.mem_filter.mp hc).1)
      ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (Constraint.holds_toNormal registry dt tv iv _).mp (hall _ List.mem_cons_self)
        · exact hall y (List.mem_cons_of_mem _ hy)⟩⟩

/-- **`solveFor` soundness**: the valuations that realize the context realize its one case, with
the same provider assignment (`solveFor_extends`). -/
theorem checkSolveForReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} (ctx : Ctx Sig) (hnext : next.Bounds ctx) (l r : Sig.GTermPattern)
    (x : TermMetaId) (t : Sig.GTermPattern) (cases : List (Supply × Ctx Sig))
    (hred : checkSolveForReduction registry next ctx l r x t = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (solveFor_extends registry hnext hred henv)

end Tamalean.Metatheory.Refutation.Checker
