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
