module

public import Tamalean.Engine.Proof.Checker.Rename
import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
import Tamalean.Metatheory.Normalized.FormulaInstSound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound

/-!
# Renaming a leaf at a use: the proofs

**The substitution lemma** (`Constraint.rename_holds`): a renamed constraint holds under `tv`,
`iv` exactly when the constraint holds under the composed valuations, `σ`'s patterns evaluated
under `tv` and `iv` after `ρ`, where the renaming is safe (`Constraint.renameSafe`).  A
metavariable of a normal-form condition, strict or up to the arrangement of AC factors, is safe
when its substitute has a normal-form instance:
by its shape (`evalNormal`), or because the caller knows it, which a normal-form condition on a
pattern of which the substitute is a part says (`Irreducible.of_subst_meta`, the carrier's
subterm law).

**The renaming lemma** (`leaf_rename_holds`): a leaf that holds under valuations that give each
metavariable of the goal (`goalMetas`) the value of the use's pattern for it and each slot of the
goal the time point of the use's slot for it, renamed at the use (`useSubst`, `useSlots`), holds
together with the using context, under valuations that agree with the using context's below the
supply that every other metavariable and each local slot move above.  A metavariable the goal
does not have keeps the leaf's value for it there, whatever that is: the leaf says nothing of
the using context's name of the same number.  With the plan checker in the extending form
(`checkTreeFrom_extends`)
this is the covering of a checked partial plan at a use (`checkLeafPlan_rename`): if the goal
holds at the use, some leaf, renamed, holds together with the using context.  The code they are
about is in `Rename.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A normal-form condition substituted by `σ` holds under `tv` exactly when it does under `σ`'s
patterns' values, when the substitute of each of its metavariables has a normal-form instance
under the normal forms of `tv`'s values. -/
theorem irreducible_subst_iff (T : GTheory Sig) {σ : TermMetaId → Sig.GTermPattern}
    {p : Sig.GTermPattern} {tv : Sig.TermValuation}
    (hn : ∀ m ∈ p.metas, Irreducible T (σ m) tv) :
    Irreducible T (p.subst σ) tv ↔ Irreducible T p (fun m => (σ m).eval tv) := by
  have hval : ∀ m ∈ p.metas,
      (σ m).eval (normVal T tv) = T.normTerm ((σ m).eval tv) := fun m hm => by
    rw [← normTerm_eval_normVal T tv (σ m)]
    exact (hn m hm).symm
  unfold Irreducible
  rw [GTermPattern.eval_subst, GTermPattern.eval_congr p (tv₁ := fun m => (σ m).eval
    (fun x => T.normTerm (tv x))) (tv₂ := fun m => T.normTerm ((σ m).eval tv)) hval]

/-- The condition up to the arrangement of AC factors, substituted by `σ`, holds under `tv`
exactly when it does under `σ`'s patterns' values, on the same terms as `irreducible_subst_iff`:
both sides read the same instance. -/
theorem irreducibleAC_subst_iff (T : GTheory Sig) {σ : TermMetaId → Sig.GTermPattern}
    {p : Sig.GTermPattern} {tv : Sig.TermValuation}
    (hn : ∀ m ∈ p.metas, Irreducible T (σ m) tv) :
    IrreducibleAC T (p.subst σ) tv ↔ IrreducibleAC T p (fun m => (σ m).eval tv) := by
  have hval : ∀ m ∈ p.metas,
      (σ m).eval (normVal T tv) = T.normTerm ((σ m).eval tv) := fun m hm => by
    rw [← normTerm_eval_normVal T tv (σ m)]
    exact (hn m hm).symm
  unfold IrreducibleAC
  rw [GTermPattern.eval_subst, GTermPattern.eval_congr p (tv₁ := fun m => (σ m).eval
    (fun x => T.normTerm (tv x))) (tv₂ := fun m => T.normTerm ((σ m).eval tv)) hval]

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The substitution lemma**: a constraint with its metavariables substituted by `σ` and its
slots renamed by `ρ` holds under `tv`, `iv` exactly when the constraint holds under `σ`'s
patterns' values and `iv` after `ρ`, where the renaming is safe, with the metavariables `known`
whose substitutes have normal-form instances under `tv`. -/
theorem Constraint.rename_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} (tv : Sig.TermValuation)
    (iv : TimeValuation) {c : Constraint Sig} {known : List TermMetaId}
    (hknown : ∀ m ∈ known, Irreducible registry.theory (σ m) tv)
    (hsafe : c.renameSafe registry.theory σ ρ known = true) :
    (c.rename σ ρ).holds registry dt tv iv π ↔
      c.holds registry dt (fun m => (σ m).eval tv) (fun x => iv (ρ x)) π := by
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.renameSafe] at hsafe
      show (φ.subst σ ρ).evalT registry.theory dt tv iv ↔ _
      rw [NNFFormula.evalT_subst registry.theory dt φ σ ρ tv iv hsafe]
      exact (NNFFormula.evalT_normalizeTv registry.theory dt φ _ _).symm
  | termCondition cond =>
      simp only [Constraint.rename, Constraint.holds]
      exact GTermCondition.evalT_subst registry.theory σ cond tv
  | node s n =>
      simp only [Constraint.rename, Constraint.holds]
      refine exists_congr fun _ => and_congr Iff.rfl (forall₂_congr fun x hx => ?_)
      rw [Node.ofSubst_σ (lr := n.rule) hx, GTermPattern.eval_subst]
  | edge s k t l => exact Iff.rfl
  | chain s k t l => exact Iff.rfl
  | last s => exact Iff.rfl
  | irreducible p =>
      simp only [Constraint.renameSafe, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem] at hsafe
      exact irreducible_subst_iff registry.theory fun m hm => (hsafe m hm).elim (hknown m)
        fun h => Irreducible.of_evalNormal registry.theory h tv
  | irreducibleAC p =>
      simp only [Constraint.renameSafe, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem] at hsafe
      exact irreducibleAC_subst_iff registry.theory fun m hm => (hsafe m hm).elim (hknown m)
        fun h => Irreducible.of_evalNormal registry.theory h tv

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The goal's free metavariables -/

/-- **A free metavariable of a formula is one of its metavariables.** -/
theorem _root_.Tamalean.Engine.NNFFormula.mem_termMetas_of_mem_freeTermMetas :
    ∀ (φ : NNFFormula Sig) {m : TermMetaId}, m ∈ φ.freeTermMetas → m ∈ φ.termMetas
  | .tt, _, h | .ff, _, h => by simp [NNFFormula.freeTermMetas] at h
  | .atom b a, _, h => by
      cases b <;> simpa [NNFFormula.freeTermMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using h
  | .and l r, _, h | .or l r, _, h => by
      simp only [NNFFormula.freeTermMetas, List.mem_append] at h
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append]
      exact h.imp (l.mem_termMetas_of_mem_freeTermMetas) (r.mem_termMetas_of_mem_freeTermMetas)
  | .allM _ _ b, _, h | .exM _ _ b, _, h => by
      simp only [NNFFormula.freeTermMetas, List.mem_filter] at h
      simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using
        b.mem_termMetas_of_mem_freeTermMetas h.1
  | .allT _ b, _, h | .exT _ b, _, h => by
      simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using
        b.mem_termMetas_of_mem_freeTermMetas (by simpa [NNFFormula.freeTermMetas] using h)

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A free metavariable of a constraint is one of its metavariables.** -/
theorem Constraint.mem_termMetas_of_mem_freeMetas {c : Constraint Sig} {m : TermMetaId}
    (h : m ∈ c.freeMetas) : m ∈ c.termMetas := by
  cases c with
  | formula φ | solved φ => exact φ.mem_termMetas_of_mem_freeTermMetas h
  | _ => exact h

/-- **A free metavariable of a constraint other than a normal-form condition is one a use renames
in it**: a parameter of a node's rule is below its parameter ceiling. -/
theorem Constraint.mem_renamedMetas_of_mem_freeMetas {c : Constraint Sig} {m : TermMetaId}
    (hc : ∀ q, c ≠ .irreducible q) (h : m ∈ c.freeMetas) : m ∈ c.renamedMetas := by
  cases c with
  | node s n =>
      simp only [Constraint.freeMetas, Constraint.termMetas, Node.metas, List.mem_flatMap] at h
      obtain ⟨x, hx, hm⟩ := h
      simp only [Constraint.renamedMetas, List.mem_flatMap, List.mem_range]
      exact ⟨x.val, Node.lt_paramCeil hx, hm⟩
  | irreducible q => exact absurd rfl (hc q)
  | _ => exact h

/-- **A metavariable a use renames in a constraint other than a node is one it has free**, outside
a normal-form condition. -/
theorem Constraint.mem_freeMetas_of_mem_renamedMetas {c : Constraint Sig} {m : TermMetaId}
    (hn : c.isNode = false) (h : m ∈ c.renamedMetas) :
    m ∈ c.freeMetas ∧ ∀ q, c ≠ .irreducible q := by
  cases c with
  | node => cases hn
  | irreducible => simp [Constraint.renamedMetas] at h
  | _ => exact ⟨h, fun _ h => by cases h⟩

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem mem_goalMetas {goal : Ctx Sig} {m : TermMetaId} :
    m ∈ goalMetas goal ↔ (∃ c ∈ goal, m ∈ c.renamedMetas) ∧ m.val < ctxTermCeil goal := by
  simp [goalMetas]

/-- **A metavariable of the goal is below its ceiling.** -/
theorem lt_ctxTermCeil_of_mem_goalMetas {goal : Ctx Sig} {m : TermMetaId}
    (h : m ∈ goalMetas goal) : m.val < ctxTermCeil goal :=
  (mem_goalMetas.mp h).2

/-- **A metavariable a constraint of the goal other than a normal-form condition has free is one of
the goal's.** -/
theorem mem_goalMetas_of_free {goal : Ctx Sig} {c : Constraint Sig} (hc : c ∈ goal)
    (hirr : ∀ q, c ≠ .irreducible q) {m : TermMetaId} (hm : m ∈ c.freeMetas) :
    m ∈ goalMetas goal :=
  mem_goalMetas.mpr ⟨⟨c, hc, Constraint.mem_renamedMetas_of_mem_freeMetas hirr hm⟩,
    le_ctxTermCeil_of_mem hc (Constraint.mem_termMetas_of_mem_freeMetas hm)⟩

/-- **A metavariable of the goal is the use's pattern** at a use. -/
theorem useSubst_of_mem {θ : TermMetaId → Sig.GTermPattern} {goal : List TermMetaId} {cU : Nat}
    {m : TermMetaId} (h : m ∈ goal) : useSubst θ goal cU m = θ m := ite_eq_left h

/-- **Any other metavariable moves up by the supply** at a use. -/
theorem useSubst_of_not_mem {θ : TermMetaId → Sig.GTermPattern} {goal : List TermMetaId}
    {cU : Nat} {m : TermMetaId} (h : m ∉ goal) : useSubst θ goal cU m = .metaVar ⟨m.val + cU⟩ :=
  ite_eq_right h

/-- **The renaming lemma**: a leaf that holds under `tv'`, `iv'`, which give each metavariable of
the goal (one of `goal`) the value of the use's pattern `θ` for it under `tvU` and each slot of
the goal (below `b`) the time point of the use's slot `ς` for it under `ivU`, renamed at the use
with its other metavariables moved up by `cU` and its local slots above `sU`, holds together with
the using context, under valuations that agree with `tvU`, `ivU` below `cU`, `sU`.  The use's
patterns and slots are below `cU` and `sU`, which are at least the using context's ceilings; the
renaming is safe, with metavariables `known` of the goal whose patterns have normal-form
instances under `tvU`. -/
theorem leaf_rename_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {use leaf : Ctx Sig} {goal : List TermMetaId} {b cU sU : Nat}
    {θ : TermMetaId → Sig.GTermPattern}
    {ς : TimeMetaId → TimeMetaId} {tvU tv' : Sig.TermValuation} {ivU iv' : TimeValuation}
    (huse : ∀ c ∈ use, c.holds registry dt tvU ivU π)
    (hcU : ctxTermCeil use ≤ cU) (hsU : ctxSlotCeil use ≤ sU)
    (hθ : ∀ m ∈ goal, ∀ y ∈ (θ m).metas, y.val < cU)
    (hς : ∀ x : TimeMetaId, x.val < b → (ς x).val < sU)
    (htv : ∀ m ∈ goal, tv' m = (θ m).eval tvU)
    (hiv : ∀ x : TimeMetaId, x.val < b → iv' x = ivU (ς x))
    (hleaf : ∀ c ∈ leaf, c.holds registry dt tv' iv' π) {known : List TermMetaId}
    (hknown : ∀ m ∈ known, m ∈ goal → Irreducible registry.theory (θ m) tvU)
    (hsafe : ∀ c ∈ leaf,
      c.renameSafe registry.theory (useSubst θ goal cU) (useSlots ς b sU) known = true) :
    ∃ tvU' ivU', (∀ m : TermMetaId, m.val < cU → tvU' m = tvU m) ∧
      (∀ x : TimeMetaId, x.val < sU → ivU' x = ivU x) ∧
      ∀ c ∈ leaf.map (Constraint.rename (useSubst θ goal cU) (useSlots ς b sU)) ++ use,
        c.holds registry dt tvU' ivU' π := by
  -- the using context's valuations, with the leaf's values of its other names above `cU`
  let tvU' : Sig.TermValuation := fun m => if m.val < cU then tvU m else tv' ⟨m.val - cU⟩
  let ivU' : TimeValuation := fun x => if x.val < sU then ivU x else iv' ⟨x.val - sU + b⟩
  have htvU : ∀ m : TermMetaId, m.val < cU → tvU' m = tvU m := fun m hm => by
    simp only [tvU', hm, ↓reduceIte]
  have hivU : ∀ x : TimeMetaId, x.val < sU → ivU' x = ivU x := fun x hx => by
    simp only [ivU', hx, ↓reduceIte]
  -- the composed valuations are the leaf's
  have hcomp : (fun m => (useSubst θ goal cU m).eval tvU') = tv' := by
    funext m
    unfold useSubst
    by_cases hm : m ∈ goal
    · rw [ite_eq_left hm, htv m hm]
      exact GTermPattern.eval_congr _ fun y hy => htvU y (hθ m hm y hy)
    · rw [ite_eq_right hm, GTermPattern.eval_metaVar]
      have h₁ : ¬ m.val + cU < cU := by omega
      have h₂ : m.val + cU - cU = m.val := by omega
      simp only [tvU', h₁, ↓reduceIte, h₂]
  have hcompT : (fun x => ivU' (useSlots ς b sU x)) = iv' := by
    funext x
    unfold useSlots
    by_cases hx : x.val < b
    · rw [ite_eq_left hx, hiv x hx]
      exact hivU _ (hς x hx)
    · rw [ite_eq_right hx]
      have h₁ : ¬ x.val - b + sU < sU := by omega
      have h₂ : x.val - b + sU - sU + b = x.val := by omega
      simp only [ivU', h₁, ↓reduceIte, h₂]
  -- the known metavariables' patterns keep their normal-form instances under `tvU'`; one that is
  -- no metavariable of the goal moves to a metavariable, which has one by its shape
  have hknown' : ∀ m ∈ known, Irreducible registry.theory (useSubst θ goal cU m) tvU' := by
    intro m hm
    unfold useSubst
    by_cases hma : m ∈ goal
    · rw [ite_eq_left hma]
      exact (Irreducible.congr_norm registry.theory (θ m)
        fun y hy => by rw [htvU y (hθ m hma y hy)]).mpr (hknown m hm hma)
    · rw [ite_eq_right hma]
      exact Irreducible.of_evalNormal registry.theory rfl tvU'
  refine ⟨tvU', ivU', htvU, hivU, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    rw [Constraint.rename_holds registry dt tvU' ivU' hknown' (hsafe c₀ hc₀), hcomp, hcompT]
    exact hleaf c₀ hc₀
  · exact holds_of_agree (next := ⟨cU, sU⟩) ⟨hcU, hsU⟩ htvU hivU hc (huse c hc)

/-- **A checked partial plan covers its goal at a use**: if `checkLeafPlan` accepts a plan on the
goal `goal`, with the leaves `leaves`, then on a valid trace the criteria keep, where the using
context holds under `tvU`, `ivU` with a provider assignment of the trace, and the goal holds
under the use's patterns `θ` and slots `ς` for its metavariables and slots, some leaf,
renamed at the use, the goal's names to the use's and the others above `cU` and `sU` (at least
the using context's ceilings), holds together
with the using context, under valuations that agree with `tvU`, `ivU` below `cU`, `sU`.  The plan
checker in the extending form (`checkTreeFrom_extends`), then the renaming lemma
(`leaf_rename_holds`). -/
theorem checkLeafPlan_rename (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hπ : Providers dt π) {plan : LeafPlan Sig} {goal : Ctx Sig} {leaves : List (Ctx Sig)}
    (hchk : checkLeafPlan registry R.checkerData goal plan = some leaves)
    {use : Ctx Sig} {cU sU : Nat} {θ : TermMetaId → Sig.GTermPattern}
    {ς : TimeMetaId → TimeMetaId} {tvU : Sig.TermValuation} {ivU : TimeValuation}
    (huse : ∀ c ∈ use, c.holds registry dt tvU ivU π)
    (hgoal : ∀ c ∈ goal, c.holds registry dt (fun m => (θ m).eval tvU) (fun x => ivU (ς x)) π)
    (hcU : ctxTermCeil use ≤ cU) (hsU : ctxSlotCeil use ≤ sU)
    (hθ : ∀ m : TermMetaId, m.val < ctxTermCeil goal → ∀ y ∈ (θ m).metas, y.val < cU)
    (hς : ∀ x : TimeMetaId, x.val < ctxSlotCeil goal → (ς x).val < sU) {known : List TermMetaId}
    (hknown : ∀ m ∈ known, Irreducible registry.theory (θ m) tvU)
    (hsafe : ∀ leaf ∈ leaves, ∀ c ∈ leaf, c.renameSafe registry.theory
      (useSubst θ (goalMetas goal) cU) (useSlots ς (ctxSlotCeil goal) sU) known = true) :
    ∃ leaf ∈ leaves, ∃ tvU' ivU', (∀ m : TermMetaId, m.val < cU → tvU' m = tvU m) ∧
      (∀ x : TimeMetaId, x.val < sU → ivU' x = ivU x) ∧
      ∀ c ∈ leaf.map (Constraint.rename (useSubst θ (goalMetas goal) cU)
          (useSlots ς (ctxSlotCeil goal) sU)) ++ use,
        c.holds registry dt tvU' ivU' π := by
  obtain ⟨leaf, hleaf, tv', iv', htv, hiv, hholds⟩ :=
    checkTreeFrom_extends registry R [] (extendsOn_nil registry R.NonRedundant) hv hn hn hπ _ _ _
      _ _ hchk (Supply.ofCtx_bounds _) hgoal
  exact ⟨leaf, hleaf,
    leaf_rename_holds huse hcU hsU (fun m hm => hθ m (lt_ctxTermCeil_of_mem_goalMetas hm)) hς
      (fun m hm => htv m (lt_ctxTermCeil_of_mem_goalMetas hm)) hiv hholds
      (fun m hm _ => hknown m hm)
      (hsafe leaf hleaf)⟩

end Tamalean.Metatheory.Refutation.Checker
