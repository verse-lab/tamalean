module

public import Tamalean.Engine.Proof.Checker.LeafPlanParent
public import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound

/-!
# The plan checker with the node's context given to its leaves: the proofs

`checkLeafPlanFromP` is sound in the extending form, as `checkLeafPlanFrom` is
(`checkLeafPlanFrom_extends`): from valuations under which the context and the node's context
above it (`parent`) hold, a leaf holds under valuations that agree with them below the context's
supply.  The case of a reduction holds under valuations that agree with the node's below the
node's supply (`checkReductionFromG_caseExtends`), and the node's constraints mention nothing
above it (`holds_of_agree`), so the node's context holds under the case's valuations: that is
what a closer reading both needs (`Ctx.pickP`).  The code is in `LeafPlanParent.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A constraint `Ctx.pickP` keeps is one of the case's or of the node's. -/
theorem Ctx.mem_of_mem_pickP {parent ctx : Ctx Sig} {keep : List Nat} {c : Constraint Sig}
    (h : c ∈ Ctx.pickP parent ctx keep) : c ∈ ctx ∨ c ∈ parent := by
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp h
  split at hp
  · exact .inl (List.mem_of_getElem? hp)
  · exact .inr (List.mem_of_getElem? hp)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

section Extends

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
  (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)

include hsources

set_option linter.unusedSectionVars false in
mutual
/-- **The plan checker with the node's context given to the leaves has a leaf in the extending
form**: if `checkLeafPlanFromP` accepts a plan in a context that its supply bounds, then on a
valid trace the criteria keep, from valuations under which the context and `parent` hold, one of
the leaves holds under valuations that agree with them below the context's supply. -/
theorem checkLeafPlanFromP_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) :
    ∀ (plan : LeafPlan Sig) (parent : Ctx Sig) (next : Supply) (ctx : Ctx Sig)
      (leaves : List (Ctx Sig)),
      checkLeafPlanFromP registry (R.checkerData.withGraphSources S) parent next ctx plan =
        some leaves →
      next.Bounds ctx →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ctx, x.holds registry dt tv iv π) →
        (∀ x ∈ parent, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
          ∀ x ∈ leaf, x.holds registry dt tv' iv' π
  | .leaf .lean, _, _, ctx, leaves, hchk, _, tv, iv, henv, _ => by
      simp only [checkLeafPlanFromP, Option.some.injEq] at hchk
      subst hchk
      exact ⟨ctx, List.mem_singleton_self _, tv, iv, fun _ _ => rfl, fun _ _ => rfl, henv⟩
  | .leaf (.closer c keep), parent, _, ctx, leaves, hchk, _, tv, iv, henv, hpar => by
      simp only [checkLeafPlanFromP] at hchk
      split at hchk
      · rename_i hc
        rw [NamedCloser.check_withGraphSources] at hc
        refine (NamedCloser.check_sound hv hn hc ⟨tv, iv, π, hπ, fun x hx => ?_⟩).elim
        rcases Ctx.mem_of_mem_pickP hx with hx | hx
        · exact henv x hx
        · exact hpar x hx
      · exact absurd hchk (by simp)
  | .reduce r plans, _, next, ctx, leaves, hchk, hnext, tv, iv, henv, _ => by
      simp only [checkLeafPlanFromP] at hchk
      cases hred : checkReductionFromG registry (R.checkerData.withGraphSources S) next ctx r with
      | none => rw [hred] at hchk; exact absurd hchk (by simp)
      | some cases =>
          rw [hred] at hchk
          obtain ⟨c, hmem, hT, hS, hbounds, tv₁, iv₁, htv, hiv, henv'⟩ :=
            checkReductionFromG_caseExtends registry R S hsources hv hn hπ hnext hred henv
          have hpar' : ∀ x ∈ ctx, x.holds registry dt tv₁ iv₁ π :=
            fun x hx => holds_of_agree hnext htv hiv hx (henv x hx)
          obtain ⟨leaf, hleaf, tv', iv', htv', hiv', h⟩ :=
            checkLeafPlanListFromP_extends hv hn hπ ctx cases plans leaves
              (LeafPlan.unguard hchk) c hmem hbounds henv' hpar'
          exact ⟨leaf, hleaf, tv', iv',
            fun m hm => (htv' m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
            fun x hx => (hiv' x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), h⟩
/-- Companion of `checkLeafPlanFromP_extends`: a case that holds, and that its supply bounds, has
a leaf among the collected ones, where the node's context holds under the case's valuations. -/
theorem checkLeafPlanListFromP_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) (parent : Ctx Sig) :
    ∀ (cases : List (Supply × Ctx Sig)) (plans : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      checkLeafPlanListFromP registry (R.checkerData.withGraphSources S) parent cases plans =
        some leaves →
      ∀ c ∈ cases, c.1.Bounds c.2 → ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ c.2, x.holds registry dt tv iv π) →
        (∀ x ∈ parent, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < c.1.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < c.1.slot → iv' x = iv x) ∧
          ∀ x ∈ leaf, x.holds registry dt tv' iv' π
  | c₀ :: rest, plan :: plans, leaves, hchk, c, hmem, hbounds, tv, iv, henv, hpar => by
      simp only [checkLeafPlanListFromP] at hchk
      cases h₁ : checkLeafPlanFromP registry (R.checkerData.withGraphSources S) parent c₀.1 c₀.2
          plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkLeafPlanListFromP registry (R.checkerData.withGraphSources S) parent
            rest plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          rcases List.mem_cons.mp hmem with rfl | hmem
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkLeafPlanFromP_extends hv hn hπ plan parent c.1 c.2 l₁ h₁ hbounds henv hpar
            exact ⟨leaf, List.mem_append_left _ hleaf, h⟩
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkLeafPlanListFromP_extends hv hn hπ parent rest plans l₂ h₂ c hmem hbounds
                henv hpar
            exact ⟨leaf, List.mem_append_right _ hleaf, h⟩
  | [], [], _, _, c, hmem, _, _, _, _, _ => absurd hmem (by simp)
  | [], _ :: _, _, hchk, _, _, _, _, _, _, _ => by simp [checkLeafPlanListFromP] at hchk
  | _ :: _, [], _, hchk, _, _, _, _, _, _, _ => by simp [checkLeafPlanListFromP] at hchk
end

/-- **The plan checker with the node's context given to the leaves is sound**: from the root,
with no node above it, a realized context has a realized leaf. -/
theorem checkLeafPlanFromP_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig)
    (leaves : List (Ctx Sig))
    (hchk : checkLeafPlanFromP registry (R.checkerData.withGraphSources S) [] next ctx plan =
      some leaves)
    (hnext : next.Bounds ctx) (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨leaf, hleaf, tv', iv', -, -, h⟩ :=
    checkLeafPlanFromP_extends registry R S hsources hv hn hπ plan [] next ctx leaves hchk hnext
      henv (by simp)
  exact hleaves leaf hleaf ⟨tv', iv', π, hπ, h⟩

end Extends

end Tamalean.Metatheory.Refutation.Checker
