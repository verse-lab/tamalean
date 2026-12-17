module

public import Tamalean.Engine.Theory.TermOrder
public import Mathlib.Data.List.Basic

/-!
# The term order: the proofs

That the order on ground terms is a total order: `cmp` is antisymmetric, transitive and decides
equality.  The code they are about is in `TermOrder.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.TermOrder
open Tamalean.Engine Tamalean.Engine.TermOrder


variable {TSig : GTermSignature}

/-! ## `funIdx` is injective -/

/-- A symbol's position in the (complete) enumeration determines the symbol. -/
theorem funIdx_inj {f g : TSig.FunSym} (h : funIdx TSig f = funIdx TSig g) : f = g :=
  (List.idxOf_inj (l := TSig.funSymbols) (TSig.funSymbols_complete f)).mp h

/-! ## `cmp` identifies exactly the equal terms -/

theorem cmpList_eq_iff_aux (as : List (GTerm TSig))
    (h : ∀ a ∈ as, ∀ b, cmp a b = .eq ↔ a = b) :
    ∀ bs, cmpList as bs = .eq ↔ as = bs := by
  induction as with
  | nil => intro bs; cases bs <;> simp [cmpList]
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => simp [cmpList]
    | cons b bs =>
      have hab := h a (by simp) b
      have ih' := ih (fun x hx => h x (by simp [hx])) bs
      simp only [cmpList, List.cons.injEq]
      cases hc : cmp a b with
      | lt => simp [Ordering.then]; intro hh; exact absurd (hab.mpr hh) (by simp [hc])
      | gt => simp [Ordering.then]; intro hh; exact absurd (hab.mpr hh) (by simp [hc])
      | eq => simp [Ordering.then, ih', hab.mp hc]

/-- `cmp` returns `.eq` exactly on equal terms. -/
theorem cmp_eq_iff (a : GTerm TSig) : ∀ b, cmp a b = .eq ↔ a = b := by
  induction a using GTerm.inductionOn with
  | fresh n => intro b; cases b <;> simp [cmp, Std.LawfulEqCmp.compare_eq_iff_eq]
  | const s => intro b; cases b <;> simp [cmp, Std.LawfulEqCmp.compare_eq_iff_eq]
  | func f args ih =>
    intro b
    cases b with
    | metaVar e => exact e.elim
    | fresh m => simp [cmp]
    | const s => simp [cmp]
    | func g bs =>
      have hl := cmpList_eq_iff_aux args ih bs
      simp only [cmp, GTerm.func.injEq]
      cases hc : compare (funIdx TSig f) (funIdx TSig g) with
      | lt => simp [Ordering.then]; rintro rfl _; simp at hc
      | gt => simp [Ordering.then]; rintro rfl _; simp at hc
      | eq =>
        have : f = g := funIdx_inj (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc)
        simp [Ordering.then, hl, this]

/-- The list companion of `cmp_eq_iff`. -/
theorem cmpList_eq_iff (as bs : List (GTerm TSig)) : cmpList as bs = .eq ↔ as = bs :=
  cmpList_eq_iff_aux as (fun a _ => cmp_eq_iff a) bs

/-! ## `cmp` is antisymmetric: swapping the arguments swaps the verdict -/

theorem then_swap (o₁ o₂ : Ordering) :
    (o₁.then o₂).swap = o₁.swap.then o₂.swap := by cases o₁ <;> rfl

theorem cmpList_swap_aux (as : List (GTerm TSig))
    (h : ∀ a ∈ as, ∀ b, cmp b a = (cmp a b).swap) :
    ∀ bs, cmpList bs as = (cmpList as bs).swap := by
  induction as with
  | nil => intro bs; cases bs <;> simp [cmpList]
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => simp [cmpList]
    | cons b bs =>
      have hab := h a (by simp) b
      have ih' := ih (fun x hx => h x (by simp [hx])) bs
      simp only [cmpList, hab, ih', then_swap]

theorem cmp_swap (a : GTerm TSig) : ∀ b, cmp b a = (cmp a b).swap := by
  induction a using GTerm.inductionOn with
  | fresh n =>
    intro b
    cases b with
    | metaVar e => exact e.elim
    | fresh m => simp only [cmp]; exact Std.OrientedCmp.eq_swap
    | const s => simp [cmp]
    | func g bs => simp [cmp]
  | const s =>
    intro b
    cases b with
    | metaVar e => exact e.elim
    | fresh m => simp [cmp]
    | const s' => simp only [cmp]; exact Std.OrientedCmp.eq_swap
    | func g bs => simp [cmp]
  | func f args ih =>
    intro b
    cases b with
    | metaVar e => exact e.elim
    | fresh m => simp [cmp]
    | const s => simp [cmp]
    | func g bs =>
      simp only [cmp]
      rw [cmpList_swap_aux args ih bs, then_swap,
        Std.OrientedCmp.eq_swap (cmp := compare (α := Nat))
          (a := funIdx TSig g) (b := funIdx TSig f)]

theorem cmpList_swap (as bs : List (GTerm TSig)) : cmpList bs as = (cmpList as bs).swap :=
  cmpList_swap_aux as (fun a _ => cmp_swap a) bs

/-! ## `cmp` is transitive -/

theorem cmpList_lt_trans_aux (as : List (GTerm TSig))
    (h : ∀ x ∈ as, ∀ b c, cmp x b = .lt → cmp b c = .lt → cmp x c = .lt) :
    ∀ bs cs, cmpList as bs = .lt → cmpList bs cs = .lt → cmpList as cs = .lt := by
  induction as with
  | nil =>
    intro bs cs h₁ h₂
    cases bs with
    | nil => simp [cmpList] at h₁
    | cons b bs =>
      cases cs with
      | nil => simp [cmpList] at h₂
      | cons c cs => simp [cmpList]
  | cons a as ih =>
    intro bs cs h₁ h₂
    cases bs with
    | nil => simp [cmpList] at h₁
    | cons b bs =>
      cases cs with
      | nil => simp [cmpList] at h₂
      | cons c cs =>
        simp only [cmpList] at h₁ h₂ ⊢
        have hhd := h a (by simp)
        have ih' := ih (fun x hx => h x (by simp [hx]))
        cases hab : cmp a b with
        | gt => rw [hab] at h₁; simp [Ordering.then] at h₁
        | lt =>
          have hac : cmp a c = .lt := by
            cases hbc : cmp b c with
            | lt => exact hhd b c hab hbc
            | eq => rw [← (cmp_eq_iff b c).mp hbc]; exact hab
            | gt => rw [hbc] at h₂; simp [Ordering.then] at h₂
          simp [hac, Ordering.then]
        | eq =>
          have hab' : a = b := (cmp_eq_iff a b).mp hab
          subst hab'
          rw [hab] at h₁; simp only [Ordering.then] at h₁
          cases hbc : cmp a c with
          | lt => simp [Ordering.then]
          | gt => rw [hbc] at h₂; simp [Ordering.then] at h₂
          | eq =>
            have : a = c := (cmp_eq_iff a c).mp hbc
            subst this
            rw [hbc] at h₂; simp only [Ordering.then] at h₂
            simp only [Ordering.then]
            exact ih' _ _ h₁ h₂

/-- `cmp` is transitive on the strict part. -/
theorem cmp_lt_trans (a : GTerm TSig) :
    ∀ b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt := by
  induction a using GTerm.inductionOn with
  | fresh n =>
    intro b c h₁ h₂
    cases c with
    | metaVar e => exact e.elim
    | const s => simp [cmp]
    | func g cs => simp [cmp]
    | fresh k =>
      cases b with
      | metaVar e => exact e.elim
      | fresh m =>
        simp only [cmp] at h₁ h₂ ⊢
        exact Std.TransCmp.lt_trans h₁ h₂
      | const s => simp [cmp] at h₂
      | func g bs => simp [cmp] at h₂
  | const s =>
    intro b c h₁ h₂
    cases c with
    | metaVar e => exact e.elim
    | func g cs => simp [cmp]
    | fresh k =>
      cases b with
      | metaVar e => exact e.elim
      | fresh m => simp [cmp] at h₁
      | const s' => simp [cmp] at h₂
      | func g bs => simp [cmp] at h₂
    | const s'' =>
      cases b with
      | metaVar e => exact e.elim
      | fresh m => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
      | const s' =>
        simp only [cmp] at h₁ h₂ ⊢
        exact Std.TransCmp.lt_trans h₁ h₂
  | func f args ih =>
    intro b c h₁ h₂
    cases c with
    | metaVar e => exact e.elim
    | fresh k =>
      cases b with
      | metaVar e => exact e.elim
      | fresh m => simp [cmp] at h₁
      | const s => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
    | const s =>
      cases b with
      | metaVar e => exact e.elim
      | fresh m => simp [cmp] at h₁
      | const s' => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
    | func h cs =>
      cases b with
      | metaVar e => exact e.elim
      | fresh m => simp [cmp] at h₁
      | const s => simp [cmp] at h₁
      | func g bs =>
        simp only [cmp] at h₁ h₂ ⊢
        cases hfg : compare (funIdx TSig f) (funIdx TSig g) with
        | gt => rw [hfg] at h₁; simp [Ordering.then] at h₁
        | lt =>
          cases hgh : compare (funIdx TSig g) (funIdx TSig h) with
          | gt => rw [hgh] at h₂; simp [Ordering.then] at h₂
          | lt =>
            rw [Std.TransCmp.lt_trans hfg hgh]; simp [Ordering.then]
          | eq =>
            have : funIdx TSig g = funIdx TSig h := Std.LawfulEqCmp.compare_eq_iff_eq.mp hgh
            rw [← this, hfg]; simp [Ordering.then]
        | eq =>
          have hfg' : funIdx TSig f = funIdx TSig g := Std.LawfulEqCmp.compare_eq_iff_eq.mp hfg
          rw [hfg] at h₁; simp only [Ordering.then] at h₁
          cases hgh : compare (funIdx TSig g) (funIdx TSig h) with
          | gt => rw [hgh] at h₂; simp [Ordering.then] at h₂
          | lt => rw [hfg', hgh]; simp [Ordering.then]
          | eq =>
            rw [hfg', hgh]; simp only [Ordering.then]
            rw [hgh] at h₂; simp only [Ordering.then] at h₂
            exact cmpList_lt_trans_aux args ih bs cs h₁ h₂

/-- The list companion of `cmp_lt_trans`. -/
theorem cmpList_lt_trans (as bs cs : List (GTerm TSig))
    (h₁ : cmpList as bs = .lt) (h₂ : cmpList bs cs = .lt) : cmpList as cs = .lt :=
  cmpList_lt_trans_aux as (fun a _ => cmp_lt_trans a) bs cs h₁ h₂

/-! ## `le` is a total order -/

/-- `le` is reflexive. -/
theorem le_refl (a : GTerm TSig) : le a a = true := by
  simp [le, (cmp_eq_iff a a).mpr rfl]

/-- `le` is total: any two ground terms are comparable. -/
theorem le_total (a b : GTerm TSig) : le a b = true ∨ le b a = true := by
  have h := cmp_swap a b
  cases hc : cmp a b with
  | lt => exact Or.inl (by simp [le, hc])
  | eq => exact Or.inl (by simp [le, hc])
  | gt => rw [hc] at h; exact Or.inr (by simp [le, h])

/-- `le` is antisymmetric.  This is where `funIdx_inj` matters: without it two distinct
symbols could compare `.eq` and two distinct terms would be mutually `le`. -/
theorem le_antisymm {a b : GTerm TSig} (h₁ : le a b = true) (h₂ : le b a = true) : a = b := by
  have h := cmp_swap a b
  cases hc : cmp a b with
  | eq => exact (cmp_eq_iff a b).mp hc
  | lt => rw [hc] at h; simp [le, h] at h₂
  | gt => simp [le, hc] at h₁

/-- `le` is transitive. -/
theorem le_trans {a b c : GTerm TSig} (h₁ : le a b = true) (h₂ : le b c = true) :
    le a c = true := by
  simp only [le, bne_iff_ne, ne_eq] at h₁ h₂ ⊢
  cases hab : cmp a b with
  | gt => exact absurd hab h₁
  | eq => rw [(cmp_eq_iff a b).mp hab]; exact h₂
  | lt =>
    cases hbc : cmp b c with
    | gt => exact absurd hbc h₂
    | eq => rw [← (cmp_eq_iff b c).mp hbc, hab]; simp
    | lt => rw [cmp_lt_trans a b c hab hbc]; simp

/-- `le_trans`, with the terms explicit. -/
theorem le_trans' : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true :=
  fun _ _ _ h₁ h₂ => le_trans h₁ h₂

end Tamalean.Metatheory.TermOrder
