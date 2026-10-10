import Tamalean.Core.Proof.Checker.LeafPlanCheckerSound
import Tamalean.Core.Proof.Checker.RedundancyCheckerExtends

/-!
# The plan checker in the extending form

`checkLeafPlan` returns the leaves of a plan that are left to Lean's context (`LeafHint.lean`): a
plan run on a goal with such leaves is a **checked partial plan**, whose leaves are the cases of
the goal.  In the form that **extends the valuation**: on a valid trace the criteria keep, from
valuations under which the root holds, with a provider assignment of the trace, valuations under
which one of the leaves holds, with the same provider assignment, that agree with them below the
root's ceilings (`checkLeafPlan_extends`); over every trace with the data of no criteria
(`checkLeafPlan_extends_all`).  A leaf a named closer closes is realized by no valuation.

Each reduction has a case in the extending form, with its ceilings at least its context's
(`checkReductionR_caseExtends`), so the agreements compose along the plan; the leaf has the
root's ceilings at least (`checkLeafPlan_caseExtends`).

One reduction may lower a ceiling: `solveFor`, whose case drops the equation it solves, and with
it a metavariable that occurs nowhere else.  A reduction after it would take that metavariable
for a new one, and a leaf would not hold under valuations that agree with the root's.  So the
theorems here are about the plans with no `solveFor` (`LeafPlan.noSolveFor`).
-/

namespace Tamalean.Core.Refutation

variable {Sig : GProtocolSignature}

/-- The reduction is a `solveFor`. -/
def Reduction.isSolveFor : Reduction Sig → Bool
  | .solveFor _ _ _ _ => true
  | _ => false

mutual
/-- **No reduction of the plan is a `solveFor`**, the one reduction whose case may have a lower
term ceiling than its context (`Checker.solveFor_extends`). -/
def LeafPlan.noSolveFor : LeafPlan Sig → Bool
  | .leaf _ => true
  | .reduce r cases => !r.isSolveFor && LeafPlan.noSolveForList cases
/-- Companion of `LeafPlan.noSolveFor`: none of the sub-plans has a `solveFor`. -/
def LeafPlan.noSolveForList : List (LeafPlan Sig) → Bool
  | [] => true
  | plan :: plans => plan.noSolveFor && LeafPlan.noSolveForList plans
end

end Tamalean.Core.Refutation

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **Two extensions compose**: a case in the extending form of a context whose ceilings are at
least the root's, under valuations that agree with the root's below the root's ceilings, is in
the extending form of the root. -/
theorem CaseExtends.trans {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx ctx' ctx'' : Ctx Sig} {tv tv₁ : Sig.TermValuation} {iv iv₁ : TimeValuation}
    (hT : ctxTermCeil ctx ≤ ctxTermCeil ctx') (hS : ctxSlotCeil ctx ≤ ctxSlotCeil ctx')
    (htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv₁ m = tv m)
    (hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv₁ x = iv x)
    (h : CaseExtends registry dt π ctx' tv₁ iv₁ ctx'') :
    CaseExtends registry dt π ctx tv iv ctx'' := by
  obtain ⟨hT', hS', tv₂, iv₂, htv₂, hiv₂, hholds⟩ := h
  exact ⟨Nat.le_trans hT hT', Nat.le_trans hS hS', tv₂, iv₂,
    fun m hm => (htv₂ m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
    fun x hx => (hiv₂ x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), hholds⟩

section Extends

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry) (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
  (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
  [ReductionEvidence R] [ReductionEvidenceSound R]

include hrefs hext

-- the companion theorem uses `hrefs` and `hext` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **A checked partial plan has a leaf in the extending form**: if `checkLeafPlan` accepts a
plan with no `solveFor` in a context, with the leaves `leaves`, then on a valid trace the criteria
keep, from valuations under which the context holds with a provider assignment of the trace, one
of the leaves has the context's ceilings at least, and holds under valuations that agree with
them below the context's ceilings (`CaseExtends`). -/
theorem checkLeafPlan_caseExtends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) :
    ∀ (plan : LeafPlan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkLeafPlan registry refs R.checkerData ctx plan = some leaves →
      plan.noSolveFor = true →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ctx, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, CaseExtends registry dt π ctx tv iv leaf
  | .leaf .lean, ctx, leaves, hchk, _, _, _, henv => by
      simp only [checkLeafPlan, Option.some.injEq] at hchk
      subst hchk
      exact ⟨ctx, List.mem_singleton_self _, .of_holds (fun _ hc => hc) henv⟩
  | .leaf (.closer c), ctx, leaves, hchk, _, tv, iv, henv => by
      simp only [checkLeafPlan] at hchk
      split at hchk
      · rename_i hc
        exact (NamedCloser.check_sound hv hn hc ⟨tv, iv, π, hπ, henv⟩).elim
      · exact absurd hchk (by simp)
  | .reduce r cases, ctx, leaves, hchk, hplan, tv, iv, henv => by
      simp only [checkLeafPlan] at hchk
      simp only [LeafPlan.noSolveFor, Bool.and_eq_true, Bool.not_eq_true'] at hplan
      cases hred : checkReductionR registry refs R.checkerData ctx r with
      | none => rw [hred] at hchk; exact absurd hchk (by simp)
      | some ctxs =>
          rw [hred] at hchk
          obtain ⟨ctx', hmem, hT, hS, tv₁, iv₁, htv, hiv, henv'⟩ :=
            checkReductionR_caseExtends registry refs R hrefs hext hv hn hπ hred
              (fun _ _ _ _ h => by simp [h, Reduction.isSolveFor] at hplan) henv
          obtain ⟨leaf, hleaf, h⟩ :=
            checkLeafPlanList_caseExtends hv hn hπ ctxs cases leaves hchk hplan.2 ctx' hmem henv'
          exact ⟨leaf, hleaf, .trans hT hS htv hiv h⟩
/-- Companion of `checkLeafPlan_caseExtends`: a case that holds has a leaf among the collected
ones. -/
theorem checkLeafPlanList_caseExtends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      checkLeafPlanList registry refs R.checkerData ctxs cases = some leaves →
      LeafPlan.noSolveForList cases = true →
      ∀ ctx ∈ ctxs, ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ctx, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, CaseExtends registry dt π ctx tv iv leaf
  | ctx₀ :: rest, plan :: plans, leaves, hchk, hplans, ctx, hmem, tv, iv, henv => by
      simp only [checkLeafPlanList] at hchk
      simp only [LeafPlan.noSolveForList, Bool.and_eq_true] at hplans
      cases h₁ : checkLeafPlan registry refs R.checkerData ctx₀ plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkLeafPlanList registry refs R.checkerData rest plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          rcases List.mem_cons.mp hmem with rfl | hmem
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkLeafPlan_caseExtends hv hn hπ plan ctx l₁ h₁ hplans.1 henv
            exact ⟨leaf, List.mem_append_left _ hleaf, h⟩
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkLeafPlanList_caseExtends hv hn hπ rest plans l₂ h₂ hplans.2 ctx hmem henv
            exact ⟨leaf, List.mem_append_right _ hleaf, h⟩
  | [], [], _, _, _, _, hmem, _, _, _ => by simp at hmem
  | [], _ :: _, _, hchk, _, _, _, _, _, _ => by simp [checkLeafPlanList] at hchk
  | _ :: _, [], _, hchk, _, _, _, _, _, _ => by simp [checkLeafPlanList] at hchk
end

/-- **The plan checker in the extending form**: if `checkLeafPlan` accepts a plan with no
`solveFor` in a context, with the leaves `leaves`, then on a valid trace the criteria keep,
valuations under which the context holds, with a provider assignment of the trace, extend to
valuations under which one of the leaves holds, with the same provider assignment; the two agree
below the context's ceilings. -/
theorem checkLeafPlan_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {plan : LeafPlan Sig} {ctx : Ctx Sig}
    {leaves : List (Ctx Sig)}
    (hchk : checkLeafPlan registry refs R.checkerData ctx plan = some leaves)
    (hplan : plan.noSolveFor = true)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ leaf ∈ leaves, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ leaf, x.holds registry dt tv' iv' π :=
  let ⟨leaf, hleaf, _, _, h⟩ :=
    checkLeafPlan_caseExtends registry refs R hrefs hext hv hn hπ plan ctx leaves hchk hplan henv
  ⟨leaf, hleaf, h⟩

end Extends

/-- **The plan checker over every trace in the extending form**: with the data of no criteria,
for sources certified over every trace, in the extending form over every trace too,
`checkLeafPlan_extends` on every valid trace. -/
theorem checkLeafPlan_extends_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    (hext : ∀ r ∈ refs, r.ExtendsOn fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hπ : Providers dt π)
    {plan : LeafPlan Sig} {ctx : Ctx Sig} {leaves : List (Ctx Sig)}
    (hchk : checkLeafPlan registry refs
      (RedundancyCriteria.none (registry := registry)).checkerData ctx plan = some leaves)
    (hplan : plan.noSolveFor = true)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ leaf ∈ leaves, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ leaf, x.holds registry dt tv' iv' π :=
  checkLeafPlan_extends registry refs RedundancyCriteria.none
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) hext hv trivial hπ hchk hplan henv

end Tamalean.Core.Refutation.Checker
