import Tamalean.Engine.Proof.Checker.LeafPlanChecker
import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
import Tamalean.Core.Proof.Leaves.Lemmas
import Tamalean.Core.Proof.Constraints.ClashCloserSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Normalized.NodeSound

/-!
# The plan checker: the proofs

A named reflected closer is sound on the valid traces the criteria keep
(`NamedCloser.check_sound`), on the context's expansion, which a realized context realizes
(`CtxRealized.expand`): a comparison modulo the theory by `clashEquation_sound`,
`openContra_sound` or `atomDistinctClash_sound`, a forbidden pattern by its own certificate.  A
reduction is checked as over non-redundant traces
(`checkReductionR_sound`).  So `checkLeafPlan` is sound: if it accepts a plan in a context and
every obligation it returns is contradictory on a valid trace the criteria keep, so is the
context (`checkLeafPlan_sound`).  With the data of no criteria the same holds on every valid trace,
for sources certified over every trace (`checkLeafPlan_sound_all`).  A step tactic applies one
reduction and keeps every case (`checkReductionR_step`).  The obligations are where Lean's own
automation works (`Leaf.closeLeaf`).

A plan run on a goal, with leaves left to Lean's context, is also a **checked partial plan**,
whose leaves are the cases of the goal.  In the form that **extends the valuation**
(`Extending.lean`): on a valid trace the criteria keep, from valuations under which the root
holds, with a provider assignment of the trace, valuations under which one of the leaves holds,
with the same provider assignment, that agree with them below the root's ceilings
(`checkLeafPlan_extends`); over every trace with the data of no criteria
(`checkLeafPlan_extends_all`).  Each reduction has a case in that form, with its ceilings at least
its context's (`checkReductionR_caseExtends`), so the agreements compose along the plan, and the
leaf has the root's ceilings at least (`checkLeafPlan_caseExtends`).

`checkLeafPlan_sound` is not a corollary of that theorem, and keeps its induction.  The extending
form asks more: of the sources, that their refinements are certified in it
(`SourceRefinement.ExtendsOn`); and of the plan, that it has no `solveFor`
(`LeafPlan.noSolveFor`).  The case of `solveFor` drops the equation it solves, and with it a
metavariable that occurs nowhere else; a reduction after it takes its new metavariables from the
case's ceiling and may take that one again, and a leaf would not hold under valuations that agree
with the root's.

The module imports the leaf tactics' lemma set (`Leaves/Lemmas.lean`): a file that can state a
proof by `checkLeafPlan_sound` has what the tactics close its obligations with.  The code it is
about is in `LeafPlanChecker.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A named reflected closer is sound** on the valid traces the criteria keep, read on the
context's expansion, which a context realized on a valid trace realizes: the comparisons modulo
the theory on every valid trace, a forbidden pattern on the traces the criteria that forbid it
keep. -/
theorem _root_.Tamalean.Core.Refutation.NamedCloser.check_sound {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} [ReductionEvidence R] {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {ctx : Ctx Sig} {c : NamedCloser}
    (h : c.check registry R.checkerData ctx = true) (hreal : CtxRealized registry dt ctx) :
    False := by
  cases c with
  | clashEquation =>
      exact clashEquation_sound registry ctx.expand h (CtxRealized.expand hv.1 hreal)
  | openContra => exact openContra_sound registry ctx.expand h (CtxRealized.expand hv.1 hreal)
  | atomDistinct =>
      exact atomDistinctClash_sound registry ctx.expand h (CtxRealized.expand hv.1 hreal)
  | pattern k =>
      simp only [NamedCloser.check] at h
      split at h
      · rename_i p hp
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hp)
        exact q.sound hv hn ctx.expand h (CtxRealized.expand hv.1 hreal)
      · exact absurd h (by simp)

section Sound

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry) (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
  [ReductionEvidence R] [ReductionEvidenceSound R]

include hrefs

-- the companion theorem uses `hrefs` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **The checker of plans with explicit, hinted leaves is sound** over non-redundant traces, for
sources certified over the traces the criteria keep: if `checkLeafPlan` accepts a plan in a
context, with the obligations `leaves`, and no valuation realizes an obligation on a valid trace
the criteria keep, then none realizes the context. -/
theorem checkLeafPlan_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (plan : LeafPlan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkLeafPlan registry refs R.checkerData ctx plan = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      CtxRealized registry dt ctx → False
  | .leaf .lean, ctx, leaves, hchk, hleaves, hreal => by
      simp only [checkLeafPlan, Option.some.injEq] at hchk
      subst hchk
      exact hleaves ctx (List.mem_singleton.mpr rfl) hreal
  | .leaf (.closer c), ctx, leaves, hchk, _, hreal => by
      simp only [checkLeafPlan] at hchk
      split at hchk
      · rename_i hc
        exact NamedCloser.check_sound hv hn hc hreal
      · exact absurd hchk (by simp)
  | .reduce r cases, ctx, leaves, hchk, hleaves, hreal => by
      simp only [checkLeafPlan] at hchk
      cases hred : checkReductionR registry refs R.checkerData ctx r with
      | none => rw [hred] at hchk; exact absurd hchk (by simp)
      | some ctxs =>
          rw [hred] at hchk
          exact checkLeafPlanList_sound hv hn ctxs cases leaves hchk hleaves
            (checkReductionR_sound registry refs R hrefs hv hn ctx r ctxs hred hreal)
/-- Companion induction for `checkLeafPlan_sound`: the realized case's obligations are among
the collected ones. -/
theorem checkLeafPlanList_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      checkLeafPlanList registry refs R.checkerData ctxs cases = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, leaves, hchk, hleaves, hex => by
      simp only [checkLeafPlanList] at hchk
      cases h₁ : checkLeafPlan registry refs R.checkerData ctx plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkLeafPlanList registry refs R.checkerData rest plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          obtain ⟨ctx', hmem, hreal'⟩ := hex
          rcases List.mem_cons.mp hmem with h | h
          · exact checkLeafPlan_sound hv hn plan ctx l₁ h₁
              (fun l hl => hleaves l (List.mem_append.mpr (.inl hl))) (h ▸ hreal')
          · exact checkLeafPlanList_sound hv hn rest plans l₂ h₂
              (fun l hl => hleaves l (List.mem_append.mpr (.inr hl))) ⟨ctx', h, hreal'⟩
  | [], [], _, _, _, hex => by
      obtain ⟨_, hmem, _⟩ := hex
      exact absurd hmem (by simp)
  | [], _ :: _, _, hchk, _, _ => by simp [checkLeafPlanList] at hchk
  | _ :: _, [], _, hchk, _, _ => by simp [checkLeafPlanList] at hchk
end

/-- **One reduction, every case** (the step tactics): if the reduction applies to a context realized
on a valid trace the criteria keep, and no case is realized, neither is the context. -/
theorem checkReductionR_step {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionR registry refs R.checkerData ctx r = some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False := fun hreal =>
  let ⟨ctx', hmem, hreal'⟩ :=
    checkReductionR_sound registry refs R hrefs hv hn ctx r ctxs hred hreal
  hcases ctx' hmem hreal'

end Sound

/-- **The checker over every trace**: with the data of no criteria (`RedundancyCriteria.none`,
which keeps every trace), for sources certified over every trace, `checkLeafPlan` is sound on
every valid trace.  `certify_all_traces` proves its lemmas so. -/
theorem checkLeafPlan_sound_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (plan : LeafPlan Sig) (ctx : Ctx Sig)
    (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry refs (RedundancyCriteria.none (registry := registry)).checkerData
      ctx plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlan_sound registry refs RedundancyCriteria.none
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) hv trivial plan ctx leaves hchk
    hleaves

end Tamalean.Core.Refutation.Checker

/-! ## The plan checker in the extending form -/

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
