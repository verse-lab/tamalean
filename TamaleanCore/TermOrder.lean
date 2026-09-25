import Mathlib.Data.List.Basic
import TamaleanCore.Term

/-!
# A total order on ground terms

The structural term order `cmp`/`le`, proved to be a genuine decidable linear order
(`cmp_eq_iff`, `cmp_swap`, `cmp_lt_trans`; `le_refl`/`le_total`/`le_antisymm`/`le_trans`).

This is the order every *canonical* argument list is sorted by — the exponent list of
a DH tower today, the element bag of an AC symbol next.  It was born inside the DH
normalizer (now in the separate theory library) but has no
DH content at all: nothing here mentions a designated symbol.  It lives here so the
generic engine (`SortedInsert`, `Spine`, `SpineSpec`) can import it without importing
DH; the DH instance (in the separate theory library) re-exports
every name, so `DH.cmp`, `DH.le`, `DH.le_antisymm`, … are these very constants.

Any total order works; we use a structural one, comparing function heads by their
position in the signature's own enumeration, so no `Ord` instance on `FunSym` is
required.  Not by `funName`: nothing requires display names to be injective, and two
symbols sharing one would compare `.eq` while being distinct — which is not a total
order, and would give E-equal towers *different* normal forms depending on insertion
order.  `funSymbols_complete` is what makes `funIdx` injective (`funIdx_inj`), and
`funIdx_inj` is what makes `cmp_eq_iff`'s forward direction go through in the
`func`/`func` case, hence `le_antisymm` — the part a `funName` comparison could not
supply.
-/

namespace TamaleanCore.TermOrder

open TamaleanCore

variable {TSig : GTermSignature}

/-! ## A total order on ground terms (to canonicalize exponent order)

Any total order works; we use a structural one, comparing function heads by their
position in the signature's own enumeration, so no `Ord` instance on `FunSym` is
required.

Not by `funName`: nothing requires display names to be injective, and two symbols
sharing one would compare `.eq` while being distinct — which is not a total order, and
would give E-equal towers *different* normal forms depending on insertion order.
`funSymbols_complete` is what makes `funIdx` injective. -/

/-- A symbol's position in `TSig.funSymbols`.  Injective, because the enumeration is
complete (`funIdx_inj`, proved in the DH theory library). -/
def funIdx (TSig : GTermSignature) (f : TSig.FunSym) : Nat := TSig.funSymbols.idxOf f

mutual
def cmp : GTerm TSig → GTerm TSig → Ordering
  | .fresh n, .fresh m => compare n m
  | .const s, .const s' => compare s s'
  | .func f as, .func g bs => (compare (funIdx TSig f) (funIdx TSig g)).then (cmpList as bs)
  | .fresh _, _ => .lt
  | _, .fresh _ => .gt
  | .const _, _ => .lt
  | _, .const _ => .gt
def cmpList : List (GTerm TSig) → List (GTerm TSig) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (cmp a b).then (cmpList as bs)
end

/-- `a ≤ b` for the structural order. -/
def le (a b : GTerm TSig) : Bool := cmp a b != .gt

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
    | fresh m => simp only [cmp]; exact Std.OrientedCmp.eq_swap
    | const s => simp [cmp]
    | func g bs => simp [cmp]
  | const s =>
    intro b
    cases b with
    | fresh m => simp [cmp]
    | const s' => simp only [cmp]; exact Std.OrientedCmp.eq_swap
    | func g bs => simp [cmp]
  | func f args ih =>
    intro b
    cases b with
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
    | const s => simp [cmp]
    | func g cs => simp [cmp]
    | fresh k =>
      cases b with
      | fresh m =>
        simp only [cmp] at h₁ h₂ ⊢
        exact Std.TransCmp.lt_trans h₁ h₂
      | const s => simp [cmp] at h₂
      | func g bs => simp [cmp] at h₂
  | const s =>
    intro b c h₁ h₂
    cases c with
    | func g cs => simp [cmp]
    | fresh k =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s' => simp [cmp] at h₂
      | func g bs => simp [cmp] at h₂
    | const s'' =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
      | const s' =>
        simp only [cmp] at h₁ h₂ ⊢
        exact Std.TransCmp.lt_trans h₁ h₂
  | func f args ih =>
    intro b c h₁ h₂
    cases c with
    | fresh k =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
    | const s =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s' => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
    | func h cs =>
      cases b with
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

/-- `le_antisymm`, with the terms explicit — the form the sorted-list lemmas take as a
hypothesis. -/
theorem le_antisymm' : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b :=
  fun _ _ h₁ h₂ => le_antisymm h₁ h₂

/-- `le_trans`, with the terms explicit. -/
theorem le_trans' : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true :=
  fun _ _ _ h₁ h₂ => le_trans h₁ h₂

end TamaleanCore.TermOrder
