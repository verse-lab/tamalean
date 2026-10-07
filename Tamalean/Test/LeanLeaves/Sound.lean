import Tamalean.Test.LeanLeaves.Checker

/-!
# Experiment: soundness of the checker with some closers switched off

A masked closer closes only what the full one closes (`synM_le`, `closerM_le`), so
`checkPlanLeavesM` is sound exactly as `checkPlanLeavesR` is: if the spine checks and every
collected leaf is contradictory, so is the root (`checkPlanLeavesM_sound`).  The leaves are
where Lean's own automation works.
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem synM_le (m : CloserSet) (fs cs : Bool) (ctx : Ctx Sig)
    (h : synM m fs cs ctx = true) : checkCloserF fs ctx .contra cs = true := by
  unfold synM at h
  split at h
  · exact h
  · rw [← synAll_eq]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    tauto

theorem closerM_le (m : CloserSet) (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) (h : closerM m registry D ctx = true) :
    checkCloserR registry D ctx = true := by
  simp only [closerM, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [checkCloserR, checkCloserT, Bool.or_eq_true]
  have hs := synM_le m registry.theory.freshSafe registry.theory.constructorStructural ctx
  tauto

section Sound

variable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
  (hrefs : ∀ r ∈ refs, r.Sound) (R : RedundancyCriteria registry) [ReductionEvidence R]
  [ReductionEvidenceSound R]

include hrefs

-- the companion theorem uses `hrefs` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **The masked checker is sound over non-redundant traces.**  If the spine checks and every
collected leaf's realization is contradictory, a realized root is contradictory. -/
theorem checkPlanLeavesM_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (pm lm : CloserSet) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkPlanLeavesM registry refs R.checkerData pm lm ctx plan = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      CtxRealized registry dt ctx → False
  | .close .contra, ctx, leaves, hchk, hleaves, hreal => by
    simp only [checkPlanLeavesM] at hchk
    by_cases hc : closerM lm registry R.checkerData ctx = true
    · exact checkCloserR_sound registry R hn ctx (closerM_le lm registry _ ctx hc) hreal
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      exact hleaves ctx (List.mem_singleton.mpr rfl) hreal
  | .reduce r cases, ctx, leaves, hchk, hleaves, hreal => by
    simp only [checkPlanLeavesM] at hchk
    cases hred : checkReductionR registry refs R.checkerData ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      obtain ⟨ctx', hmem, hreal'⟩ :=
        checkReductionR_sound registry refs hrefs R hv hn ctx r ctxs hred hreal
      refine checkPlanLeavesListM_sound hv hn pm lm _ cases leaves hchk hleaves
        ⟨ctx', List.mem_filter.mpr ⟨hmem, ?_⟩, hreal'⟩
      by_contra hcl
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hcl
      exact checkCloserF_contra_sound registry ctx' (synM_le pm _ _ ctx' hcl) hreal'
/-- Companion induction for `checkPlanLeavesM_sound`. -/
theorem checkPlanLeavesListM_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (pm lm : CloserSet) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)) (leaves : List (Ctx Sig)),
      checkPlanLeavesListM registry refs R.checkerData pm lm ctxs cases = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, leaves, hchk, hleaves, hex => by
    simp only [checkPlanLeavesListM] at hchk
    cases h₁ : checkPlanLeavesM registry refs R.checkerData pm lm ctx plan with
    | none => rw [h₁] at hchk; simp at hchk
    | some l₁ =>
      cases h₂ : checkPlanLeavesListM registry refs R.checkerData pm lm rest plans with
      | none => rw [h₁, h₂] at hchk; simp at hchk
      | some l₂ =>
        rw [h₁, h₂] at hchk
        simp only [Option.some.injEq] at hchk
        subst hchk
        obtain ⟨ctx', hmem, hreal'⟩ := hex
        rcases List.mem_cons.mp hmem with h | h
        · exact checkPlanLeavesM_sound hv hn pm lm plan ctx l₁ h₁
            (fun l hl => hleaves l (List.mem_append.mpr (.inl hl))) (h ▸ hreal')
        · exact checkPlanLeavesListM_sound hv hn pm lm rest plans l₂ h₂
            (fun l hl => hleaves l (List.mem_append.mpr (.inr hl))) ⟨ctx', h, hreal'⟩
  | [], [], _, _, _, hex => by
    obtain ⟨_, hmem, _⟩ := hex
    exact absurd hmem (by simp)
  | [], _ :: _, _, hchk, _, _ => by simp [checkPlanLeavesListM] at hchk
  | _ :: _, [], _, hchk, _, _ => by simp [checkPlanLeavesListM] at hchk
end

end Sound

/-- **Over every trace**: the same checker with the data of no criteria, which every trace
meets. -/
theorem checkPlanLeavesM_sound_all (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (pm lm : CloserSet)
    (plan : Plan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : checkPlanLeavesM registry refs
      (RedundancyCriteria.none (registry := registry)).checkerData pm lm ctx plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkPlanLeavesM_sound registry refs hrefs RedundancyCriteria.none hv trivial pm lm plan ctx
    leaves hchk hleaves

end Tamalean.Test.LeanLeaves
