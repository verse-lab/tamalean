module

public import Tamalean.Engine.Theory.FreshSubst
import Tamalean.Core.Theory.NormalizationSpecSound
public import Tamalean.Engine.Theory.NormalizationSpec

/-!
# Substituting fresh atoms: the proofs

That equality modulo `E` is closed under replacing fresh atoms, and the law that makes open terms
comparable.  The code they are about is in `FreshSubst.lean`.
-/

public section

namespace Tamalean.Core

variable {TSig : GTermSignature}

namespace GTerm

@[simp] theorem substFreshList_eq (σ : Nat → GTerm TSig) (ts : List (GTerm TSig)) :
    substFreshList σ ts = ts.map (substFresh σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [substFreshList, ih]

@[simp] theorem substFresh_fresh (σ : Nat → GTerm TSig) (n : Nat) :
    (GTerm.fresh n : GTerm TSig).substFresh σ = σ n := rfl

@[simp] theorem substFresh_const (σ : Nat → GTerm TSig) (s : String) :
    (GTerm.const s : GTerm TSig).substFresh σ = .const s := rfl

@[simp] theorem substFresh_func (σ : Nat → GTerm TSig) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    (GTerm.func f args).substFresh σ = .func f (args.map (substFresh σ)) := by
  rw [show (GTerm.func f args).substFresh σ = .func f (substFreshList σ args) from rfl,
    substFreshList_eq]

/-- Two replacements in a row are one. -/
theorem substFresh_substFresh (σ τ : Nat → GTerm TSig) :
    ∀ t : GTerm TSig,
      (t.substFresh σ).substFresh τ = t.substFresh (fun n => (σ n).substFresh τ) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      simp only [substFresh_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha)

@[simp] theorem freshFreeList_eq (ts : List (GTerm TSig)) :
    freshFreeList ts = ts.all freshFree := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [freshFreeList, ih]

@[simp] theorem freshFree_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).freshFree = args.all freshFree := by
  rw [show (GTerm.func f args).freshFree = freshFreeList args from rfl, freshFreeList_eq]

@[simp] theorem freshBelowList_eq (bound : Nat) (ts : List (GTerm TSig)) :
    freshBelowList bound ts = ts.all (freshBelow bound) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [freshBelowList, ih]

@[simp] theorem freshBelow_func (bound : Nat) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).freshBelow bound = args.all (freshBelow bound) := by
  rw [show (GTerm.func f args).freshBelow bound = freshBelowList bound args from rfl,
    freshBelowList_eq]

theorem freshCeil_le_of_mem {t : GTerm TSig} :
    ∀ {ts : List (GTerm TSig)}, t ∈ ts → t.freshCeil ≤ freshCeilList ts
  | [], h => by simp at h
  | u :: us, h => by
      simp only [freshCeilList]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (freshCeil_le_of_mem h) (Nat.le_max_right _ _)

end GTerm

namespace GTermPattern

@[simp] theorem freshFreeList_eq (ps : List (GTermPattern TSig)) :
    freshFreeList ps = ps.all freshFree := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [freshFreeList, ih]

@[simp] theorem freshFree_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).freshFree = args.all freshFree := by
  rw [show (GTermPattern.func f args).freshFree = freshFreeList args from rfl,
    freshFreeList_eq]

/-- Replacing fresh atoms commutes with evaluating a pattern that has none: the replacement
then only reaches the valuation's values. -/
theorem eval_substFresh (σ : Nat → GTerm TSig) (tv : TermValuation TSig) :
    ∀ p : GTermPattern TSig, p.freshFree = true →
      (p.eval tv).substFresh σ = p.eval (fun id => (tv id).substFresh σ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | fresh n => intro h; simp [freshFree] at h
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshFree_func, List.all_eq_true] at h
      simp only [eval_func, GTerm.substFresh_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha (h a ha))

@[simp] theorem encodeMetasList_eq (off : Nat) (ps : List (GTermPattern TSig)) :
    encodeMetasList off ps = ps.map (encodeMetas off) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [encodeMetasList, ih]

@[simp] theorem encodeMetas_func (off : Nat) (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    encodeMetas off (.func f args) = .func f (args.map (encodeMetas off)) := by
  rw [show encodeMetas off (.func f args) = .func f (encodeMetasList off args) from rfl,
    encodeMetasList_eq]

@[simp] theorem freshBelowList_eq (bound : Nat) (ps : List (GTermPattern TSig)) :
    freshBelowList bound ps = ps.all (freshBelow bound) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [freshBelowList, ih]

@[simp] theorem freshBelow_func (bound : Nat) (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).freshBelow bound = args.all (freshBelow bound) := by
  rw [show (GTermPattern.func f args).freshBelow bound = freshBelowList bound args from rfl,
    freshBelowList_eq]

theorem freshCeil_le_of_mem {p : GTermPattern TSig} :
    ∀ {ps : List (GTermPattern TSig)}, p ∈ ps → p.freshCeil ≤ freshCeilList ps
  | [], h => by simp at h
  | q :: qs, h => by
      simp only [freshCeilList]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (freshCeil_le_of_mem h) (Nat.le_max_right _ _)

/-- Every fresh atom of the pattern lies below the ceiling. -/
theorem freshBelow_of_freshCeil_le {bound : Nat} :
    ∀ p : GTermPattern TSig, p.freshCeil ≤ bound → p.freshBelow bound = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | fresh n =>
      intro h
      simp only [freshCeil] at h
      simp only [freshBelow, decide_eq_true_eq]
      omega
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true]
      intro a ha
      exact ih a ha (Nat.le_trans (freshCeil_le_of_mem ha) h)

/-- Putting the valuation back in for the encoding atoms recovers the evaluation. -/
theorem encodeMetas_substFresh (off : Nat) (tv : TermValuation TSig) :
    ∀ p : GTermPattern TSig, p.freshBelow off = true →
      (encodeMetas off p).substFresh
          (fun n => if off ≤ n then tv ⟨n - off⟩ else .fresh n) = p.eval tv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro _
      simp only [encodeMetas, GTerm.substFresh_fresh, eval_metaVar, Nat.le_add_right,
        ↓reduceIte, Nat.add_sub_cancel_left]
  | fresh n =>
      intro h
      simp only [freshBelow, decide_eq_true_eq] at h
      simp only [encodeMetas, GTerm.substFresh_fresh, eval_fresh, show ¬off ≤ n by omega,
        ↓reduceIte]
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true] at h
      simp only [encodeMetas_func, GTerm.substFresh_func, eval_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha (h a ha))

/-- The encoding of a pattern's metavariables as fresh atoms is its value under them. -/
theorem encodeMetas_eq_eval (off : Nat) :
    ∀ p : GTermPattern TSig, p.encodeMetas off = p.eval fun m => .fresh (off + m.val) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [encodeMetas_func, eval_func]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq

@[simp] theorem decodeMetasList_eq (off : Nat) (ts : List (GTerm TSig)) :
    decodeMetasList off ts = ts.map (decodeMetas off) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [decodeMetasList, ih]

@[simp] theorem decodeMetas_func (off : Nat) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    decodeMetas off (.func f args) = .func f (args.map (decodeMetas off)) := by
  rw [show decodeMetas off (.func f args) = .func f (decodeMetasList off args) from rfl,
    decodeMetasList_eq]

/-- **Reading a term back and putting the valuation in is putting the valuation in for the
encoding atoms**: an atom at or above `off` stands for the metavariable it encodes, any other for
itself. -/
theorem decodeMetas_eval (off : Nat) (tv : TermValuation TSig) :
    ∀ t : GTerm TSig, (decodeMetas off t).eval tv =
      t.substFresh (fun n => if off ≤ n then tv ⟨n - off⟩ else .fresh n) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh k =>
      simp only [decodeMetas, GTerm.substFresh_fresh]
      split <;> rfl
  | const c => rfl
  | func f args ih =>
      simp only [decodeMetas_func, eval_func, GTerm.substFresh_func, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha

/-- **Reading an encoding back gives the pattern**, whose fresh atoms are below the offset. -/
theorem decodeMetas_encodeMetas (off : Nat) :
    ∀ p : GTermPattern TSig, p.freshBelow off = true → decodeMetas off (p.encodeMetas off) = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro _
      simp only [encodeMetas, decodeMetas, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  | fresh n =>
      intro h
      simp only [freshBelow, decide_eq_true_eq] at h
      simp only [encodeMetas, decodeMetas, show ¬off ≤ n by omega, ↓reduceIte]
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true] at h
      simp only [encodeMetas_func, decodeMetas_func, List.map_map]
      congr 1
      exact (List.map_congr_left fun a ha => ih a ha (h a ha)).trans (List.map_id' _)

end GTermPattern

namespace Normalization

/-- **Equality modulo `E` is closed under replacing fresh atoms** that `E` does not
mention: an equation instance at valuation `tv` becomes the instance at the replaced
valuation, and the closure rules are congruences. -/
theorem EquationalEq.substFresh {E : Equations TSig} (hE : Equations.freshFree E = true)
    (σ : Nat → GTerm TSig) {s t : GTerm TSig} (h : EquationalEq E s t) :
    EquationalEq E (s.substFresh σ) (t.substFresh σ) := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ =>
      EquationalEqList E (as.map (GTerm.substFresh σ)) (bs.map (GTerm.substFresh σ))) with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih =>
      rw [GTerm.substFresh_func, GTerm.substFresh_func]
      exact .congr ih
  | equation hmem tv =>
      have hfree := (List.all_eq_true.mp hE) _ hmem
      simp only [Bool.and_eq_true] at hfree
      rw [GTermPattern.eval_substFresh σ tv _ hfree.1,
        GTermPattern.eval_substFresh σ tv _ hfree.2]
      exact .equation hmem _
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

/-- A faithful normalizer for fresh-free equations satisfies the law. -/
theorem IsNormalizingFor.freshSubstStable {E : Equations TSig} {N : GTerm TSig → GTerm TSig}
    (h : IsNormalizingFor E N) (hE : Equations.freshFree E = true) : FreshSubstStable N :=
  fun σ s t hst => (h _ _).mp (EquationalEq.substFresh hE σ ((h s t).mpr hst))

theorem Equations.freshFree_append (E E' : Equations TSig) :
    (E ++ E').freshFree = (E.freshFree && E'.freshFree) := by
  simp [Equations.freshFree, List.all_append]

end Normalization

end Tamalean.Core
