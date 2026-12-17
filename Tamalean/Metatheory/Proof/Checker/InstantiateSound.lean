module

public import Tamalean.Engine.Proof.Checker.Instantiate
public import Tamalean.Metatheory.Normalized.FormulaInstSound
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Proof.Constraints.LastSound
import Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
import Tamalean.Metatheory.Proof.Matching.UnifySound

/-!
# Instantiating a universal of the context: the proofs

The soundness of an instantiation step: the instance holds wherever the universal does.  The code
they are about is in `Instantiate.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The shift above a context -/

theorem shiftM_injective (off : Nat) : Function.Injective (shiftM off) := by
  intro a b h
  cases a; cases b
  simp only [shiftM, TermMetaId.mk.injEq] at h
  congr 1
  omega

theorem shiftT_injective (off : Nat) : Function.Injective (shiftT off) := by
  intro a b h
  cases a; cases b
  simp only [shiftT, TimeMetaId.mk.injEq] at h
  congr 1
  omega

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A closed formula means the same after a shift. -/
theorem NNFFormula.evalT_shift_closed (T : GTheory Sig) (dt : GDetailedTrace Sig)
    {φ : NNFFormula Sig} (hc : φ.closed = true) (offM offT : Nat)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (φ.mapVars (shiftM offM) (shiftT offT)).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  rw [NNFFormula.evalT_mapVars T dt (shiftM_injective offM) (shiftT_injective offT)]
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc
  exact NNFFormula.evalT_congr_free T dt φ (by simp [hc.1]) (by simp [hc.2])

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Renaming binders apart -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem GTermPattern.mem_metas_rename {f : TermMetaId → TermMetaId} {y : TermMetaId}
    (p : Sig.GTermPattern) (h : y ∈ (p.subst fun m => .metaVar (f m)).metas) :
    ∃ x ∈ p.metas, y = f x := by
  obtain ⟨m, hm, hy⟩ := Refutation.Checker.GTermPattern.mem_metas_subst_of _ p h
  exact ⟨m, hm, by simpa using hy⟩

theorem GActionPattern.mem_metas_rename {f : TermMetaId → TermMetaId} {y : TermMetaId}
    (A : GActionPattern Sig) (h : y ∈ (A.subst fun m => .metaVar (f m)).metas) :
    ∃ x ∈ A.metas, y = f x := by
  obtain ⟨m, hm, hy⟩ := Refutation.Checker.GActionPattern.mem_metas_subst_of _ A h
  exact ⟨m, hm, by simpa using hy⟩

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A variable of a renamed formula is the renaming of one of its own. -/
theorem NNFFormula.mem_termMetas_mapVars {f : TermMetaId → TermMetaId}
    {g : TimeMetaId → TimeMetaId} {y : TermMetaId} :
    ∀ φ : NNFFormula Sig, y ∈ (φ.mapVars f g).termMetas → ∃ x ∈ φ.termMetas, y = f x := by
  intro φ
  induction φ with
  | tt | ff => simp [NNFFormula.mapVars, NNFFormula.termMetas, NNFFormula.toTrace,
      TraceFormula.termMetas]
  | atom b a =>
      intro h
      cases b <;> cases a <;>
        simp only [NNFFormula.mapVars, FormulaAtom.mapVars, NNFFormula.termMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append,
          List.not_mem_nil] at h ⊢ <;>
        first
          | exact GActionPattern.mem_metas_rename _ h
          | (rcases h with h | h
             · obtain ⟨x, hx, rfl⟩ := GTermPattern.mem_metas_rename _ h; exact ⟨x, .inl hx, rfl⟩
             · obtain ⟨x, hx, rfl⟩ := GTermPattern.mem_metas_rename _ h; exact ⟨x, .inr hx, rfl⟩)
  | and l r ihl ihr | or l r ihl ihr =>
      simp only [NNFFormula.mapVars, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas, List.mem_append] at ihl ihr ⊢
      rintro (h | h)
      · obtain ⟨x, hx, rfl⟩ := ihl h; exact ⟨x, .inl hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := ihr h; exact ⟨x, .inr hx, rfl⟩
  | allM s x b ih | exM s x b ih | allT x b ih | exT x b ih =>
      simpa only [NNFFormula.mapVars, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using ih

/-- A slot of a renamed formula is the renaming of one of its own. -/
theorem NNFFormula.mem_timeMetas_mapVars {f : TermMetaId → TermMetaId}
    {g : TimeMetaId → TimeMetaId} {j : TimeMetaId} :
    ∀ φ : NNFFormula Sig, j ∈ (φ.mapVars f g).timeMetas → ∃ i ∈ φ.timeMetas, j = g i := by
  intro φ
  induction φ with
  | tt | ff => simp [NNFFormula.mapVars, NNFFormula.timeMetas, NNFFormula.toTrace,
      TraceFormula.timeMetas]
  | atom b a =>
      cases b <;> cases a <;>
        simp [NNFFormula.mapVars, FormulaAtom.mapVars, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | and l r ihl ihr | or l r ihl ihr =>
      simp only [NNFFormula.mapVars, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas, List.mem_append] at ihl ihr ⊢
      rintro (h | h)
      · obtain ⟨x, hx, rfl⟩ := ihl h; exact ⟨x, .inl hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := ihr h; exact ⟨x, .inr hx, rfl⟩
  | allM s x b ih | exM s x b ih | allT x b ih | exT x b ih =>
      simpa only [NNFFormula.mapVars, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] using ih

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem GTermPattern.metas_rename (f : TermMetaId → TermMetaId) (p : Sig.GTermPattern) :
    (p.subst fun m => .metaVar (f m)).metas = p.metas.map f := by
  induction p using GTermPattern.inductionOn with
  | metaVar m => simp
  | fresh _ | const _ => simp
  | func g args ih =>
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.flatMap_map,
        List.map_flatMap]
      exact List.flatMap_congr ih

theorem GActionPattern.metas_rename (f : TermMetaId → TermMetaId) (A : GActionPattern Sig) :
    (A.subst fun m => .metaVar (f m)).metas = A.metas.map f := by
  cases A with
  | Fresh p | K p | KU p => exact GTermPattern.metas_rename f p
  | ProtoAction a args =>
      simp only [GAction.subst, GActionPattern.metas_ProtoAction, List.flatMap_map,
        List.map_flatMap]
      exact List.flatMap_congr fun p _ => GTermPattern.metas_rename f p

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem filter_ne_map {α : Type} [DecidableEq α] {f : α → α} (hf : Function.Injective f)
    (l : List α) (x : α) : (l.map f).filter (· ≠ f x) = (l.filter (· ≠ x)).map f := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun y _ => by simp [Function.comp, hf.ne_iff]

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The free variables of a formula renamed by an injective map are the renamed free
variables.** -/
theorem NNFFormula.freeTermMetas_mapVars {f : TermMetaId → TermMetaId}
    (hf : Function.Injective f) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).freeTermMetas = φ.freeTermMetas.map f
  | .tt | .ff => rfl
  | .atom b a => by
      cases a <;> simp [NNFFormula.mapVars, FormulaAtom.mapVars, NNFFormula.freeTermMetas,
        FormulaAtom.toTrace, TraceFormula.termMetas, GActionPattern.metas_rename,
        GTermPattern.metas_rename]
  | .and l r | .or l r => by
      simp [NNFFormula.mapVars, NNFFormula.freeTermMetas, freeTermMetas_mapVars hf g l,
        freeTermMetas_mapVars hf g r]
  | .allM _ x b | .exM _ x b => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTermMetas, freeTermMetas_mapVars hf g b]
      exact filter_ne_map hf _ x
  | .allT _ b | .exT _ b => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTermMetas, freeTermMetas_mapVars hf g b]

/-- **The free slots of a formula renamed by an injective map are the renamed free slots.** -/
theorem NNFFormula.freeTimeMetas_mapVars (f : TermMetaId → TermMetaId)
    {g : TimeMetaId → TimeMetaId} (hg : Function.Injective g) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).freeTimeMetas = φ.freeTimeMetas.map g
  | .tt | .ff => rfl
  | .atom b a => by
      cases a <;> simp [NNFFormula.mapVars, FormulaAtom.mapVars, NNFFormula.freeTimeMetas,
        FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .and l r | .or l r => by
      simp [NNFFormula.mapVars, NNFFormula.freeTimeMetas, freeTimeMetas_mapVars f hg l,
        freeTimeMetas_mapVars f hg r]
  | .allM _ _ b | .exM _ _ b => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTimeMetas, freeTimeMetas_mapVars f hg b]
  | .allT i b | .exT i b => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTimeMetas, freeTimeMetas_mapVars f hg b]
      exact filter_ne_map hg _ i

/-- Renaming an atom is substituting the renamed variables. -/
theorem FormulaAtom.mapVars_eq_subst (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId)
    (a : FormulaAtom Sig) : a.mapVars f g = a.subst (fun m => .metaVar (f m)) g := by
  cases a <;> rfl

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem shiftM_val (off : Nat) (x : TermMetaId) : (shiftM off x).val = x.val + off := rfl

theorem shiftT_val (off : Nat) (i : TimeMetaId) : (shiftT off i).val = i.val + off := rfl

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A formula shifted above everything a substitution puts for its variables captures
nothing**: its binders are from the shifts up, and what the substitution puts for each of its
variables is below the shifts, or the variable itself. -/
theorem NNFFormula.captureFree_mapVars_shift {offM offT : Nat} (φ : NNFFormula Sig) :
    ∀ {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId},
      (∀ y ∈ φ.termMetas, ∀ z ∈ (σ (shiftM offM y)).metas, z.val < offM ∨ z = shiftM offM y) →
      (∀ j ∈ φ.timeMetas, (ρ (shiftT offT j)).val < offT ∨ ρ (shiftT offT j) = shiftT offT j) →
      (φ.mapVars (shiftM offM) (shiftT offT)).captureFree σ ρ = true := by
  induction φ with
  | tt | ff | atom => intros; rfl
  | and l r ihl ihr | or l r ihl ihr =>
      intro σ ρ hM hT
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.timeMetas, TraceFormula.timeMetas, List.mem_append] at hM hT
      simp only [NNFFormula.mapVars, NNFFormula.captureFree, Bool.and_eq_true]
      exact ⟨ihl (fun y hy => hM y (.inl hy)) (fun j hj => hT j (.inl hj)),
        ihr (fun y hy => hM y (.inr hy)) (fun j hj => hT j (.inr hj))⟩
  | allM s x b ih | exM s x b ih =>
      intro σ ρ hM hT
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.timeMetas, TraceFormula.timeMetas] at hM hT
      simp only [NNFFormula.mapVars, NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨fun y hy => ?_, ih (fun y hy z hz => ?_) hT⟩
      · obtain ⟨y0, hy0, rfl⟩ := NNFFormula.mem_termMetas_mapVars _
          (NNFFormula.mem_termMetas_of_free _ hy)
        by_cases hx : shiftM offM x ∈ (σ (shiftM offM y0)).metas
        · rcases hM y0 hy0 _ hx with h | h
          · rw [shiftM_val] at h; omega
          · exact .inl h.symm
        · exact .inr (by simpa using hx)
      · unfold shadowT at hz
        split at hz
        · rename_i h; simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz
          exact .inr (hz.trans h.symm)
        · exact hM y hy z hz
  | allT i b ih | exT i b ih =>
      intro σ ρ hM hT
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.timeMetas, TraceFormula.timeMetas] at hM hT
      simp only [NNFFormula.mapVars, NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨fun j hj => ?_, ih hM (fun j hj => ?_)⟩
      · obtain ⟨j0, hj0, rfl⟩ := NNFFormula.mem_timeMetas_mapVars _
          (NNFFormula.mem_timeMetas_of_free _ hj)
        rcases hT j0 hj0 with h | h
        · refine .inr fun e => ?_
          rw [e, shiftT_val] at h; omega
        · by_cases e : shiftT offT j0 = shiftT offT i
          · exact .inl e
          · exact .inr (by rw [h]; exact e)
      · unfold shadowI
        split
        · rename_i h; exact .inr h.symm
        · exact hT j hj

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem slotCeil_gt {is : List TimeMetaId} {i : TimeMetaId} (h : i ∈ is) :
    i.val < slotCeil is := by
  induction is with
  | nil => simp at h
  | cons a as ih =>
    have he : slotCeil (a :: as) = max (a.val + 1) (slotCeil as) := rfl
    rw [he]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h') (Nat.le_max_right _ _)

theorem unshiftSubst_shiftM (off : Nat) (σ : TermMetaId → Sig.GTermPattern) (y : TermMetaId) :
    unshiftSubst off σ (shiftM off y) = σ y := by
  simp [unshiftSubst, shiftM]

theorem unshiftSlots_shiftT (off : Nat) (ρ : TimeMetaId → TimeMetaId) (j : TimeMetaId) :
    unshiftSlots off ρ (shiftT off j) = ρ j := by
  simp [unshiftSlots, shiftT]

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The renamed formula captures nothing**: the shifts are above every variable of the formula
and of what the substitution puts for them. -/
theorem NNFFormula.captureFree_substApart (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig) :
    (φ.mapVars (shiftM (metaCeil (φ.termMetas ++ φ.termMetas.flatMap fun y => (σ y).metas)))
        (shiftT (slotCeil (φ.timeMetas ++ φ.timeMetas.map ρ)))).captureFree
      (unshiftSubst (metaCeil (φ.termMetas ++ φ.termMetas.flatMap fun y => (σ y).metas)) σ)
      (unshiftSlots (slotCeil (φ.timeMetas ++ φ.timeMetas.map ρ)) ρ) = true := by
  refine NNFFormula.captureFree_mapVars_shift φ (fun y hy z hz => .inl ?_) (fun j hj => .inl ?_)
  · rw [unshiftSubst_shiftM] at hz
    exact metaCeil_gt (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y, hy, hz⟩))
  · rw [unshiftSlots_shiftT]
    exact slotCeil_gt (List.mem_append_right _ (List.mem_map_of_mem hj))

/-- **Substitution with the binders renamed apart means the substitution**: a binder renamed to a
name not free in its body is the same quantifier. -/
theorem NNFFormula.evalT_substApart (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (φ.substApart σ ρ).evalT T dt tv iv ↔
      φ.evalT T dt (fun y => T.normTerm ((σ y).eval tv)) (fun j => iv (ρ j)) := by
  unfold NNFFormula.substApart
  split
  · rename_i hc
    exact NNFFormula.evalT_subst T dt φ σ ρ tv iv hc
  · dsimp only
    rw [NNFFormula.evalT_subst T dt _ _ _ tv iv (NNFFormula.captureFree_substApart σ ρ φ),
      NNFFormula.evalT_mapVars T dt (shiftM_injective _) (shiftT_injective _)]
    exact Iff.of_eq (congrArg₂ _ (funext fun y => by simp [unshiftSubst_shiftM])
      (funext fun j => by simp [unshiftSlots_shiftT]))

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Substituting every metavariable by itself changes nothing. -/
theorem GTermPattern.subst_metaVar_self {TSig : GTermSignature} :
    ∀ p : GTermPattern TSig, p.subst .metaVar = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [GTermPattern.subst_func]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun q hq => ih q hq

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Renaming by the identities changes nothing. -/
theorem NNFFormula.mapVars_id : ∀ φ : NNFFormula Sig, φ.mapVars id id = φ
  | .tt | .ff => rfl
  | .atom b a => by
      have hp : ∀ p : Sig.GTermPattern, (p.subst fun m => .metaVar m) = p :=
        GTermPattern.subst_metaVar_self
      cases a with
      | action A i =>
          cases A <;> simp [NNFFormula.mapVars, FormulaAtom.mapVars, GAction.subst, hp]
      | mEq p q => simp [NNFFormula.mapVars, FormulaAtom.mapVars, hp]
      | tLt | tEq => rfl
  | .and l r | .or l r => by simp only [NNFFormula.mapVars, mapVars_id l, mapVars_id r]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.mapVars, mapVars_id b]; rfl

/-- **A free slot of a substituted formula is the image of a free slot of the formula.** -/
theorem NNFFormula.mem_freeTimeMetas_subst :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) {y : TimeMetaId}, y ∈ (φ.subst σ ρ).freeTimeMetas →
    ∃ a ∈ φ.freeTimeMetas, ρ a = y
  | .tt, _, _, _, h | .ff, _, _, _, h => by simp [NNFFormula.subst, NNFFormula.freeTimeMetas] at h
  | .atom b a, σ, ρ, y, h => by
      cases a with
      | action A i =>
          simp only [NNFFormula.subst, NNFFormula.freeTimeMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_singleton] at h ⊢
          exact ⟨i, rfl, h.symm⟩
      | tLt i j | tEq i j =>
          simp only [NNFFormula.subst, NNFFormula.freeTimeMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil,
            or_false] at h ⊢
          rcases h with h | h
          · exact ⟨i, .inl rfl, h.symm⟩
          · exact ⟨j, .inr rfl, h.symm⟩
      | mEq _ _ =>
          simp [NNFFormula.subst, NNFFormula.freeTimeMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.timeMetas] at h
  | .and l r, σ, ρ, y, h | .or l r, σ, ρ, y, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTimeMetas, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨a, ha, hay⟩ := mem_freeTimeMetas_subst l σ ρ h
        exact ⟨a, .inl ha, hay⟩
      · obtain ⟨a, ha, hay⟩ := mem_freeTimeMetas_subst r σ ρ h
        exact ⟨a, .inr ha, hay⟩
  | .allM _ x b, σ, ρ, y, h | .exM _ x b, σ, ρ, y, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTimeMetas] at h ⊢
      exact mem_freeTimeMetas_subst b _ ρ h
  | .allT i b, σ, ρ, y, h | .exT i b, σ, ρ, y, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTimeMetas, List.mem_filter,
        decide_eq_true_eq] at h ⊢
      obtain ⟨a, ha, hay⟩ := mem_freeTimeMetas_subst b σ _ h.1
      by_cases hai : a = i
      · subst hai
        simp only [shadowI, ite_true] at hay
        exact absurd hay.symm h.2
      · simp only [shadowI, hai, ite_false] at hay
        exact ⟨a, ⟨ha, hai⟩, hay⟩

/-- **What a substitution with the binders renamed apart is**: a capture-free substitution of the
formula renamed by injective maps.  It gives each renamed variable what the substitution gives the
variable it was, and it puts for any variable what the substitution puts for some variable, or the
variable itself. -/
theorem NNFFormula.substApart_eq (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig) :
    ∃ (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId)
      (τ : TermMetaId → Sig.GTermPattern) (ρ' : TimeMetaId → TimeMetaId),
      Function.Injective f ∧ Function.Injective g ∧
      φ.substApart σ ρ = (φ.mapVars f g).subst τ ρ' ∧
      (φ.mapVars f g).captureFree τ ρ' = true ∧
      (∀ y, τ (f y) = σ y) ∧ (∀ j, ρ' (g j) = ρ j) ∧
      (∀ z, τ z = .metaVar z ∨ ∃ y, τ z = σ y) ∧ (∀ j, ρ' j = j ∨ ∃ i, ρ' j = ρ i) := by
  unfold NNFFormula.substApart
  split
  · rename_i hc
    refine ⟨id, id, σ, ρ, Function.injective_id, Function.injective_id, by rw [mapVars_id],
      by rw [mapVars_id]; exact hc, fun _ => rfl, fun _ => rfl, fun z => .inr ⟨z, rfl⟩,
      fun j => .inr ⟨j, rfl⟩⟩
  · refine ⟨_, _, _, _, shiftM_injective _, shiftT_injective _, rfl,
      NNFFormula.captureFree_substApart σ ρ φ, unshiftSubst_shiftM _ σ,
      unshiftSlots_shiftT _ ρ, fun z => ?_, fun j => ?_⟩
    · unfold unshiftSubst; split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · unfold unshiftSlots; split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl

/-- **A free slot of a formula with its binders renamed apart and substituted is the image of a
free slot of the formula.** -/
theorem NNFFormula.mem_freeTimeMetas_substApart (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig) {y : TimeMetaId}
    (h : y ∈ (φ.substApart σ ρ).freeTimeMetas) : ∃ a ∈ φ.freeTimeMetas, ρ a = y := by
  obtain ⟨f, g, τ, ρ', -, hg, he, -, -, hρ', -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he] at h
  obtain ⟨a', ha', rfl⟩ := NNFFormula.mem_freeTimeMetas_subst _ τ ρ' h
  rw [NNFFormula.freeTimeMetas_mapVars f hg] at ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, (hρ' a).symm⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The instantiation step -/

namespace Refutation.Checker
open Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

theorem resolveAct_evalT (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    (A : GActionPattern Sig) : (resolveAct defs n A).evalT T tv = A.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;>
    simp [resolveAct, GAction.eval, GAction.mapTerms, List.map_map, Function.comp_def,
      resolveN_sound T tv hdefs]

theorem atomEquiv_sound (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) :
    ∀ {a b : FormulaAtom Sig}, atomEquiv T defs n a b = true →
      (a.evalT T dt tv iv ↔ b.evalT T dt tv iv) := by
  intro a b h
  cases a <;> cases b <;> simp only [atomEquiv, Bool.false_eq_true] at h
  case tEq.tEq i j k l =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [FormulaAtom.evalT]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact ⟨Eq.symm, Eq.symm⟩
  case tLt.tLt i j k l =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Iff.rfl
  case action.action A i B j =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, (h | h) | ⟨_, hact⟩⟩ := h
    · subst h; exact Iff.rfl
    · simp only [FormulaAtom.evalT]
      rw [← resolveAct_evalT T tv hdefs n A, ← resolveAct_evalT T tv hdefs n B, h]
    · simp only [FormulaAtom.evalT]
      rw [actOpenEq_sound T tv hdefs hact]
  case mEq.mEq p q p' q' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [FormulaAtom.evalT, GTheory.TermEq]
    rcases h with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) |
        ⟨hp, hq⟩)
    · exact Iff.rfl
    · exact ⟨Eq.symm, Eq.symm⟩
    · have hp' := congrArg (fun r => T.normTerm (r.eval tv)) hp
      have hq' := congrArg (fun r => T.normTerm (r.eval tv)) hq
      simp only [resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
    · have hp' := congrArg (fun r => T.normTerm (r.eval tv)) hp
      have hq' := congrArg (fun r => T.normTerm (r.eval tv)) hq
      simp only [resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
      exact ⟨Eq.symm, Eq.symm⟩
    · have hp' := openEq_sound T hp tv
      have hq' := openEq_sound T hq tv
      rw [resolveN_sound T tv hdefs, resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
    · have hp' := openEq_sound T hp tv
      have hq' := openEq_sound T hq tv
      rw [resolveN_sound T tv hdefs, resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
      exact ⟨Eq.symm, Eq.symm⟩

theorem theoryClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : theoryClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  simp only [theoryClash, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact clashEquation_sound registry ctx h hreal
  · exact openContra_sound registry ctx h hreal
  · exact sortedClash_sound registry ctx h hreal
  · exact atomDistinctClash_sound registry ctx h hreal

theorem refutedIn_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {ctx : Ctx Sig}
    (hdefs : ∀ d ∈ defs,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (hπ : Providers dt π) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ {d : NNFFormula Sig}, refutedIn registry defs n ctx d = true →
      ¬ d.evalT registry.theory dt tv iv := by
  intro d h
  cases d with
  | ff => simp [NNFFormula.evalT]
  | atom b a =>
      simp only [refutedIn, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with h | ⟨c, hc, hca⟩
      · cases b <;> cases a <;> simp only [Bool.false_eq_true] at h
        · rename_i i j
          simp only [Bool.or_eq_true] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT, Classical.not_not]
          rcases h with h | h
          · exact before_sound registry henv h
          · exact lastBefore_sound registry henv h
        · rename_i i j
          simp only [NNFFormula.evalT, FormulaAtom.evalT, Classical.not_not]
          exact sameSlot_sound registry henv h
        · rename_i p q
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq, Classical.not_not]
          rcases h with (rfl | hpq) | hpq
          · rfl
          · have := congrArg (fun r => registry.theory.normTerm (r.eval tv)) hpq
            simpa only [resolveN_sound registry.theory tv hdefs] using this
          · have := openEq_sound registry.theory hpq tv
            rwa [resolveN_sound registry.theory tv hdefs,
              resolveN_sound registry.theory tv hdefs] at this
        · rename_i i j
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT]
          rcases h with (rfl | h) | h
          · exact Nat.lt_irrefl _
          · have := before_sound registry henv h; omega
          · exact lastNotBefore_sound registry henv h
        · rename_i i j
          simp only [Bool.or_eq_true] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT]
          rcases h with h | h
          · have := before_sound registry henv h; omega
          · have := before_sound registry henv h; omega
        · rename_i p q
          intro hpq
          refine theoryClash_sound registry (dt := dt) _ h ⟨tv, iv, π, hπ, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hpq
          · exact henv c hc
      · cases c with
        | formula ψ =>
            cases ψ with
            | atom b' a' =>
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hca
                obtain ⟨hb, he⟩ := hca
                have hiff := atomEquiv_sound registry.theory dt tv iv hdefs (a := a) (b := a') he
                have hc' := henv _ hc
                simp only [Constraint.holds] at hc'
                cases b <;> cases b' <;> simp_all [NNFFormula.evalT]
            | _ => simp at hca
        | _ => simp at hca
  | _ => simp [refutedIn] at h

theorem canonTEq_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) (φ : NNFFormula Sig) :
    (canonTEq φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  cases φ with
  | atom b a =>
      cases a with
      | tEq i j =>
          simp only [canonTEq]
          split
          · cases b <;> simp [NNFFormula.evalT, FormulaAtom.evalT, eq_comm]
          · exact Iff.rfl
      | _ => exact Iff.rfl
  | _ => exact Iff.rfl

theorem canonTEqAll_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      (canonTEqAll φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv
  | .tt, _, _ => Iff.rfl
  | .ff, _, _ => Iff.rfl
  | .atom b a, tv, iv => canonTEq_evalT T dt tv iv (.atom b a)
  | .and a b, tv, iv =>
      and_congr (canonTEqAll_evalT T dt a tv iv) (canonTEqAll_evalT T dt b tv iv)
  | .or a b, tv, iv =>
      or_congr (canonTEqAll_evalT T dt a tv iv) (canonTEqAll_evalT T dt b tv iv)
  | .allM s x b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact forall_congr' fun t => imp_congr_right fun _ => canonTEqAll_evalT T dt b _ iv
  | .exM s x b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact exists_congr fun t => and_congr_right fun _ => canonTEqAll_evalT T dt b _ iv
  | .allT i b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact forall_congr' fun k => canonTEqAll_evalT T dt b tv _
  | .exT i b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact exists_congr fun k => canonTEqAll_evalT T dt b tv _

theorem mem_freeTimeMetas_canonTEqAll : ∀ {φ : NNFFormula Sig} {y : TimeMetaId},
    y ∈ (canonTEqAll φ).freeTimeMetas → y ∈ φ.freeTimeMetas
  | .atom b a, y, h => by
      cases a with
      | tEq i j =>
          simp only [canonTEqAll, canonTEq] at h
          split at h <;>
            simp only [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas,
              List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;>
            rcases h with rfl | rfl <;> simp
      | _ => exact h
  | .and l r, y, h | .or l r, y, h => by
      simp only [canonTEqAll, NNFFormula.freeTimeMetas, List.mem_append] at h ⊢
      exact h.imp mem_freeTimeMetas_canonTEqAll mem_freeTimeMetas_canonTEqAll
  | .allM _ _ b, y, h | .exM _ _ b, y, h => by
      simp only [canonTEqAll, NNFFormula.freeTimeMetas] at h ⊢
      exact mem_freeTimeMetas_canonTEqAll h
  | .allT _ b, y, h | .exT _ b, y, h => by
      simp only [canonTEqAll, NNFFormula.freeTimeMetas, List.mem_filter] at h ⊢
      exact ⟨mem_freeTimeMetas_canonTEqAll h.1, h.2⟩
  | .tt, _, h | .ff, _, h => h

/-- **The checker gives every instance a residual.** -/
theorem instantiateE_isSome (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (ctx : Ctx Sig) (φ : NNFFormula Sig)
    (σb : Bindings Sig) (ρb : List (TimeMetaId × TimeMetaId)) :
    ∃ ψ, instantiateE registry defs n ctx φ σb ρb = some ψ :=
  ⟨_, rfl⟩

/-- **Soundness of an instantiation**: where the context and `φ` hold, so does the residual,
under the same valuations. -/
theorem instantiateE_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hdefs : ∀ d ∈ defs,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (hπ : Providers dt π) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hφ : φ.evalT registry.theory dt tv iv) : ψ.evalT registry.theory dt tv iv := by
  set T := registry.theory
  simp only [instantiateE, Option.some.injEq] at h
  subst h
  set xs := φ.peelAll.1
  set is := φ.peelAll.2.1
  set body := φ.peelAll.2.2
  set σ := instSubst xs σb
  set ρ := instSlots is ρb
  -- the body holds at the instantiated valuations
  have hN := (NNFFormula.evalT_normalizeTv T dt φ tv iv).mp hφ
  have hb := NNFFormula.peelAllAux_inst T dt (fun y => (σ y).eval tv) (fun j => iv (ρ j))
    (fun id => T.normTerm (tv id)) iv φ [] []
    (by
      have e1 : overM ([] : List TermMetaId) (fun x => T.normTerm ((σ x).eval tv))
          (fun id => T.normTerm (tv id)) = fun id => T.normTerm (tv id) := by
        funext y; simp [overM]
      have e2 : overT ([] : List TimeMetaId) (fun j => iv (ρ j)) iv = iv := by
        funext j; simp [overT]
      rw [e1, e2]; exact hN)
  have eM : overM (φ.peelAllAux [] []).1 (fun x => T.normTerm ((σ x).eval tv))
      (fun id => T.normTerm (tv id)) = fun y => T.normTerm ((σ y).eval tv) := by
    funext y
    simp only [overM]
    split
    · rfl
    · rename_i hy
      have : σ y = .metaVar y := by
        simp only [σ, instSubst]
        rw [ite_eq_right (by simpa [xs, NNFFormula.peelAll] using hy)]
      rw [this]; rfl
  have eT : overT (φ.peelAllAux [] []).2.1 (fun j => iv (ρ j)) iv = fun j => iv (ρ j) := by
    funext j
    simp only [overT]
    split
    · rfl
    · rename_i hj
      have : ρ j = j := by
        simp only [ρ, instSlots]
        rw [ite_eq_right (by simpa [is, NNFFormula.peelAll] using hj)]
      rw [this]
  rw [eM, eT] at hb
  obtain ⟨d, hd, hdv⟩ := NNFFormula.exists_disjunct T dt _ _ body hb
  -- a refuted disjunct is false, so `d` was kept
  have hkept : refutedIn registry defs n ctx (d.subst σ ρ) = false := by
    cases hr : refutedIn registry defs n ctx (d.subst σ ρ)
    · rfl
    · exfalso
      apply refutedIn_sound registry dt tv iv hdefs hπ henv hr
      have hdc : d.captureFree σ ρ = true := by
        cases d <;> simp_all [refutedIn, NNFFormula.subst, NNFFormula.captureFree]
      exact (NNFFormula.evalT_subst T dt d σ ρ tv iv hdc).mpr hdv
  have hmem : d ∈ body.disjuncts.filter fun d => !refutedIn registry defs n ctx (d.subst σ ρ) :=
    List.mem_filter.mpr ⟨hd, by simp [hkept]⟩
  apply orList_evalT
  refine ⟨canonTEqAll (d.substApart σ ρ), List.mem_map.mpr ⟨d, hmem, rfl⟩, ?_⟩
  exact (canonTEqAll_evalT T dt _ tv iv).mpr
    ((NNFFormula.evalT_substApart T dt d σ ρ tv iv).mpr hdv)

/-! ## Opening a time existential -/

/-- **Opening a time existential whole, extending the valuation**: its body, with the bound slot
renamed to the new one, which takes the witness. -/
theorem openExistsGeneral_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {bound : TimeMetaId} {body : NNFFormula Sig}
    {cases : List (Supply × Ctx Sig)}
    (hm : Constraint.formula (.exT bound body) ∈ ctx)
    (hnext : next.Bounds ctx)
    (h : openExistsGeneral registry.theory next ctx bound body = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  set T := registry.theory
  simp only [openExistsGeneral] at h
  split_ifs at h with hcap
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨k, hk⟩ : ∃ k, body.evalT T dt tv (iv.set bound k) := henv _ hm
  set p : TimeMetaId := ⟨next.slot⟩
  set ρ : TimeMetaId → TimeMetaId := fun j => if j = bound then p else j
  have hfresh : ∀ c ∈ ctx, ∀ u ∈ c.timeMetas, u ≠ p := by
    intro c hc u hu hup
    have := hnext.slot_lt hc hu
    rw [hup] at this
    exact Nat.lt_irrefl _ this
  refine ⟨_, List.mem_singleton_self _, CaseExtends.add_solved (new := [_]) hnext hm
    (.cons_agree hnext henv (fun _ _ => rfl) (set_next_agree next iv k) ?_)⟩
  show (body.subst (fun y => .metaVar y) ρ).evalT T dt tv (iv.set p k)
  rw [NNFFormula.evalT_subst T dt body _ ρ tv (iv.set p k) hcap]
  rw [NNFFormula.evalT_normalizeTv] at hk
  refine (NNFFormula.evalT_congr_free T dt body (fun _ _ => rfl) ?_).mpr hk
  intro j hj
  by_cases hjb : j = bound
  · subst hjb
    simp [ρ, TimeValuation.set]
  · have hfree : j ∈ (NNFFormula.exT bound body).freeTimeMetas := by
      simp [NNFFormula.freeTimeMetas, hj, hjb]
    have hjp := hfresh _ hm j (NNFFormula.mem_timeMetas_of_free _ hfree)
    simp [ρ, TimeValuation.set, hjb, hjp]

end Refutation.Checker

end Tamalean.Metatheory
