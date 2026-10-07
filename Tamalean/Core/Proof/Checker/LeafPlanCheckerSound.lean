import Tamalean.Engine.Proof.Checker.LeafPlanChecker
import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
import Tamalean.Core.Proof.Leaves.Lemmas

/-!
# The checker of plans with explicit, hinted leaves: the proofs

A named closer is one disjunct of the leaf closer over non-redundant traces
(`NamedCloser.check_sound`), so a leaf it closes is closed (`checkCloserR_sound`); a reduction is
checked as by `checkPlanR`, unpruned (`checkReductionR_sound`).  So `checkLeafPlan` is sound: if it
accepts a plan in a context and every obligation it returns is contradictory on a valid trace the
criteria keep, so is the context (`checkLeafPlan_sound`).  The obligations are where Lean's own
automation works (`certify`, `Leaf.closeLeaf`).

The module imports the leaf tactics' lemma set (`Leaves/Lemmas.lean`): a file that can state a
proof by `checkLeafPlan_sound` has what the tactics close its obligations with.  The code it is
about is in `LeafPlanChecker.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A named closer is a disjunct of the leaf closer**: what it closes, `checkCloserR` closes. -/
theorem _root_.Tamalean.Core.Refutation.NamedCloser.check_sound {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {c : NamedCloser} (h : c.check registry D ctx = true) :
    checkCloserR registry D ctx = true := by
  cases c with
  | pattern k =>
      simp only [NamedCloser.check] at h
      split at h
      · rename_i p hp
        simp only [checkCloserR, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p, List.mem_of_getElem? hp, h⟩
      · exact absurd h (by simp)
  | _ =>
      simp only [NamedCloser.check] at h
      simp only [checkCloserR, checkCloserT, h, Bool.true_or, Bool.or_true]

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
        exact checkCloserR_sound registry R hn ctx (NamedCloser.check_sound hc) hreal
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

end Sound

end Tamalean.Core.Refutation.Checker
