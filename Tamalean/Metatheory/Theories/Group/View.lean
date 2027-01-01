module

public import Tamalean.Metatheory.Theories.Group.Carrier
import Mathlib.Tactic.Linarith

/-!
# What a group's closures read: coefficients and tests

The group's closure and order closure (`Closure.lean`, `Order.lean`) read a carrier through
integer coefficients (`GroupView`): they add in a product, change sign in an inverse, are zero at
the unit and determine a normal form.  They read the tests through `GroupTests`: a product is
normal when neither factor is the unit and `noCancel` holds; an atom's inverse is normal; the
product's deconstruction at its first argument is admitted where the key does not `noCancel` and
`keeps` a coefficient, and the inverse's at a term that is no atom.  An atom cancels nothing against
the rest of a product where its coefficient at an atom of the product has the product's sign
(`atom_noCancel`).

A carrier with a group (`GroupCarrier`) is one such view, with the atoms as indices
(`GroupCarrier.view`, `plainTests`); a group with a merge, whose atoms with one key merge, is
another.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The sign of a signed term. -/
def sgn (b : Bool) : Int := if b then 1 else -1

/-- The value of a signed term: the term, or its inverse. -/
def value (T : GTheory Sig) (i : Sig.FunSym) (e : Bool × Sig.GTerm) : Sig.GTerm :=
  if e.1 then e.2 else T.normTerm (.func i [e.2])

theorem value_normal {T : GTheory Sig} {i : Sig.FunSym} {e : Bool × Sig.GTerm}
    (he : T.normTerm e.2 = e.2) : T.normTerm (value T i e) = value T i e := by
  unfold value
  split
  · exact he
  · exact T.normTerm_idempotent _

/-- The product of the values of a list of signed terms, in normal form. -/
def gprod (T : GTheory Sig) (op i u : Sig.FunSym) : List (Bool × Sig.GTerm) → Sig.GTerm
  | [] => .func u []
  | e :: es => T.normTerm (.func op [value T i e, gprod T op i u es])

/-- **A carrier's group, as its closures read it**: integer coefficients at indices `ι`, which
add in a product, change sign in an inverse, are zero at the unit and determine a normal form;
the indices where a term's coefficient is not zero (`supp`); and two tests on a product of two
terms, `noCancel` and `keeps`. -/
structure GroupView (T : GTheory Sig) (op i u : Sig.FunSym) where
  ι : Type
  coef : ι → Sig.GTerm → Int
  supp : Sig.GTerm → List ι
  noCancel : Sig.GTerm → Sig.GTerm → Bool
  keeps : Sig.GTerm → Sig.GTerm → Bool
  one : T.normTerm (.func u []) = .func u []
  coef_mul : ∀ {a b : Sig.GTerm}, T.normTerm a = a → T.normTerm b = b → ∀ x,
    coef x (T.normTerm (.func op [a, b])) = coef x a + coef x b
  coef_inv : ∀ {a : Sig.GTerm}, T.normTerm a = a → ∀ x,
    coef x (T.normTerm (.func i [a])) = - coef x a
  coef_one : ∀ x, coef x (.func u []) = 0
  ext : ∀ {s t : Sig.GTerm}, T.normTerm s = s → T.normTerm t = t →
    (∀ x, coef x s = coef x t) → s = t
  mem_supp : ∀ {s : Sig.GTerm} {x : ι}, coef x s ≠ 0 → x ∈ supp s
  coef_ne_zero : ∀ {s : Sig.GTerm} {x : ι}, T.normTerm s = s → x ∈ supp s → coef x s ≠ 0
  noCancel_comm : ∀ {a b : Sig.GTerm}, T.normTerm a = a → T.normTerm b = b →
    noCancel a b = noCancel b a
  noCancel_inv : ∀ {a b : Sig.GTerm}, T.normTerm a = a → T.normTerm b = b →
    noCancel (T.normTerm (.func i [a])) (T.normTerm (.func i [b])) = noCancel a b
  /-- an atom whose coefficient at an index of the product has the product's sign cancels
  nothing against the rest -/
  atom_noCancel : ∀ {ℓ v w : Sig.GTerm} {b : Bool} {σ : ι}, IsGAtom op i u ℓ →
    T.normTerm ℓ = ℓ → T.normTerm v = v → T.normTerm w = w →
    (∀ x, coef x w = coef x v + sgn b * coef x ℓ) → 0 < sgn b * coef σ ℓ * coef σ w →
    noCancel v (value T i (b, ℓ)) = true
  keeps_of : ∀ {t k : Sig.GTerm} {σ : ι}, T.normTerm t = t → T.normTerm k = k →
    0 < coef σ t * (coef σ t + coef σ k) → keeps t k = true

/-- **What the closures read of the tests `D₀` at the group's symbols**, through the view: the
three symbols are the tests'; a product is normal where neither factor is the unit and nothing
cancels, an atom's inverse is normal; the product's deconstruction is admitted at its first
argument where the key cancels and keeps, the inverse's at a term that is no atom; none of the
tests' symbols is in a pair that does not follow.  At the tests' other symbols, a normal application concludes an atom
and no deconstruction is admitted. -/
structure GroupTests {T : GTheory Sig} {op i u : Sig.FunSym} (V : GroupView T op i u)
    (D₀ : TheoryDeduction Sig) : Prop where
  inT : ∀ g, groupSymbols op i u g = true → D₀.inT g = true
  normalApp_op : ∀ {a b : Sig.GTerm}, T.normTerm a = a → T.normTerm b = b →
    (D₀.normalApp op [a, b] = true ↔
      a ≠ .func u [] ∧ b ≠ .func u [] ∧ V.noCancel a b = true)
  normalApp_inv : ∀ {a : Sig.GTerm}, IsGAtom op i u a → D₀.normalApp i [a] = true
  normalApp_one : D₀.normalApp u [] = true
  admits_op : ∀ (idx : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm), D₀.admits op idx t keys =
    (idx == 0 && match keys with
      | [k] => !V.noCancel t k && V.keeps t k
      | _ => false)
  admits_inv : ∀ (idx : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm),
    D₀.admits i idx t keys = (idx == 0 && !isAtom op i u t)
  notFollows : D₀.notFollows = []
  other : ∀ g (args : List Sig.GTerm), D₀.inT g = true → groupSymbols op i u g = false →
    args.length = Sig.funArity g → (∀ a ∈ args, T.normTerm a = a) →
    D₀.normalApp g args = true → IsGAtom op i u (T.normTerm (.func g args))
  otherAdmits : ∀ g idx t keys, D₀.inT g = true → groupSymbols op i u g = false →
    D₀.admits g idx t keys = false

namespace GroupView

variable {T : GTheory Sig} {op i u : Sig.FunSym} (V : GroupView T op i u)

theorem eq_one {s : Sig.GTerm} (hs : T.normTerm s = s) (hc : ∀ x, V.coef x s = 0) :
    s = .func u [] :=
  V.ext hs V.one fun x => by rw [hc, V.coef_one]

theorem supp_ne_nil {s : Sig.GTerm} (hs : T.normTerm s = s) (hne : s ≠ .func u []) :
    V.supp s ≠ [] := by
  intro hn
  apply hne
  refine V.eq_one hs fun x => ?_
  by_contra h
  have := V.mem_supp h
  rw [hn] at this
  cases this

/-! ## Signed products -/

/-- The signed sum of the coefficients at `x` of a list of signed terms. -/
def wcoef (x : V.ι) (L : List (Bool × Sig.GTerm)) : Int :=
  (L.map fun e => sgn e.1 * V.coef x e.2).sum

theorem wcoef_nil (x : V.ι) : V.wcoef x [] = 0 := rfl

theorem wcoef_cons (x : V.ι) (e : Bool × Sig.GTerm) (L : List (Bool × Sig.GTerm)) :
    V.wcoef x (e :: L) = sgn e.1 * V.coef x e.2 + V.wcoef x L := by
  simp [wcoef]

theorem wcoef_append (x : V.ι) (L M : List (Bool × Sig.GTerm)) :
    V.wcoef x (L ++ M) = V.wcoef x L + V.wcoef x M := by
  simp [wcoef]

end GroupView

/-- The signs changed. -/
def negL (L : List (Bool × Sig.GTerm)) : List (Bool × Sig.GTerm) := L.map fun e => (!e.1, e.2)

namespace GroupView

variable {T : GTheory Sig} {op i u : Sig.FunSym} (V : GroupView T op i u)

theorem wcoef_negL (x : V.ι) (L : List (Bool × Sig.GTerm)) :
    V.wcoef x (negL L) = - V.wcoef x L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      simp only [negL, List.map_cons] at ih ⊢
      rw [wcoef_cons, wcoef_cons, ih]
      cases e.1 <;> simp [sgn] <;> omega

theorem wcoef_perm (x : V.ι) {L M : List (Bool × Sig.GTerm)} (h : L.Perm M) :
    V.wcoef x L = V.wcoef x M := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [wcoef_cons, wcoef_cons, ih]
  | swap e e' L => rw [wcoef_cons, wcoef_cons, wcoef_cons, wcoef_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A nonzero signed sum has a term of its sign.** -/
theorem exists_sign {x : V.ι} {L : List (Bool × Sig.GTerm)} {c : Int} (hc : V.wcoef x L = c)
    (h0 : c ≠ 0) : ∃ e ∈ L, 0 < sgn e.1 * V.coef x e.2 * c := by
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have : V.wcoef x L * c ≤ 0 := by
    clear hc
    induction L with
    | nil => simp [wcoef]
    | cons e L ih =>
        rw [wcoef_cons, Int.add_mul]
        have h1 := hno e (by simp)
        have h2 := ih fun e' he' => hno e' (by simp [he'])
        omega
  rw [hc] at this
  rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith

theorem coef_value {e : Bool × Sig.GTerm} (he : T.normTerm e.2 = e.2) (x : V.ι) :
    V.coef x (value T i e) = sgn e.1 * V.coef x e.2 := by
  unfold value sgn
  split
  · simp
  · rw [V.coef_inv he]; simp

include V in
theorem gprod_normal :
    ∀ L : List (Bool × Sig.GTerm), T.normTerm (gprod T op i u L) = gprod T op i u L
  | [] => V.one
  | _ :: _ => T.normTerm_idempotent _

/-- **The coefficients of a signed product** are the signed sums of the terms'. -/
theorem coef_gprod : ∀ {L : List (Bool × Sig.GTerm)}, (∀ e ∈ L, T.normTerm e.2 = e.2) →
    ∀ x, V.coef x (gprod T op i u L) = V.wcoef x L
  | [], _, x => by simp [gprod, wcoef, V.coef_one]
  | e :: L, hL, x => by
      rw [gprod, V.coef_mul (value_normal (hL e (by simp))) (V.gprod_normal L),
        V.coef_value (hL e (by simp)), coef_gprod (fun e' he' => hL e' (by simp [he'])) x,
        wcoef_cons]

end GroupView

/-! ## The plain group -/

namespace GroupCarrier

variable {T : GTheory Sig} {op i u : Sig.FunSym}

/-- An atom of the product keeps a coefficient. -/
def keepsAt (op i u : Sig.FunSym) (t k : Sig.GTerm) : Bool :=
  (gatoms op i u t).any fun y =>
    decide (0 < gcoefT op i u y t * (gcoefT op i u y t + gcoefT op i u y k))

/-- **The view of a carrier with a group**: the atoms as indices. -/
def view (h : GroupCarrier T op i u) : GroupView T op i u where
  ι := Sig.GTerm
  coef := coef op i u
  supp := gatoms op i u
  noCancel := noCancel op i u
  keeps := keepsAt op i u
  one := h.one
  coef_mul ha hb x := h.coef_mul ha hb x
  coef_inv ha x := h.coef_inv ha x
  coef_one := coef_one
  ext := h.ext
  mem_supp hc := h.mem_gatoms hc
  coef_ne_zero hs hx := h.coef_ne_zero hs hx
  noCancel_comm {a b} ha hb := by
    have key : ∀ {a b : Sig.GTerm}, T.normTerm a = a → noCancel op i u a b = true →
        ∀ x, 0 ≤ coef op i u x a * coef op i u x b := fun {a b} ha hn x => by
      by_cases hx : coef op i u x a = 0
      · simp [hx]
      · exact of_decide_eq_true (List.all_eq_true.mp hn x (h.mem_gatoms hx))
    have back : ∀ {a b : Sig.GTerm}, (∀ x, 0 ≤ coef op i u x a * coef op i u x b) →
        noCancel op i u a b = true := fun hall =>
      List.all_eq_true.mpr fun x _ => decide_eq_true (hall x)
    cases h1 : noCancel op i u a b <;> cases h2 : noCancel op i u b a <;> try rfl
    · exact absurd (back fun x => by rw [Int.mul_comm]; exact key hb h2 x) (by simp [h1])
    · exact absurd (back fun x => by rw [Int.mul_comm]; exact key ha h1 x) (by simp [h2])
  noCancel_inv {a b} ha hb := by
    have hia := T.normTerm_idempotent (.func i [a])
    have hall : ∀ {a b : Sig.GTerm}, noCancel op i u a b = true ↔
        ∀ x ∈ gatoms op i u a, 0 ≤ coef op i u x a * coef op i u x b := by
      intro a b
      simp only [noCancel, List.all_eq_true, gcoefT_eq]
      exact ⟨fun H x hx => of_decide_eq_true (H x hx), fun H x hx => decide_eq_true (H x hx)⟩
    have hmem : ∀ x, x ∈ gatoms op i u (T.normTerm (.func i [a])) ↔ x ∈ gatoms op i u a := by
      intro x
      constructor
      · intro hx
        have := h.coef_ne_zero hia hx
        rw [h.coef_inv ha] at this
        exact h.mem_gatoms (by omega)
      · intro hx
        have := h.coef_ne_zero ha hx
        exact h.mem_gatoms (by rw [h.coef_inv ha]; omega)
    rw [Bool.eq_iff_iff, hall, hall]
    constructor
    · intro H x hx
      have := H x ((hmem x).mpr hx)
      rw [h.coef_inv ha, h.coef_inv hb] at this
      linarith
    · intro H x hx
      have := H x ((hmem x).mp hx)
      rw [h.coef_inv ha, h.coef_inv hb]
      linarith
  atom_noCancel {ℓ v w b σ} hat hℓ hv hw hcount hpe := by
    have hc := coef_atom hat
    have hcm : ∀ y, coef op i u y (value T i (b, ℓ)) = sgn b * coef op i u y ℓ := fun y => by
      unfold value sgn
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h.coef_inv hℓ]; simp
      · simp
    refine List.all_eq_true.mpr fun x _ => ?_
    simp only [gcoefT_eq, decide_eq_true_eq, hcm]
    by_contra hxc
    simp only [not_le] at hxc
    have hxe : x = ℓ := by
      by_contra hne
      rw [hc x, ite_eq_right hne] at hxc
      simp at hxc
    have hσe : σ = ℓ := by
      by_contra hne
      rw [hc σ, ite_eq_right hne] at hpe
      simp at hpe
    have h1 := hcount ℓ
    rw [hxe, hc ℓ, ite_eq_left rfl] at hxc
    rw [hσe, hc ℓ, ite_eq_left rfl] at hpe
    rw [hc ℓ, ite_eq_left rfl] at h1
    cases b <;> simp [sgn] at hxc hpe h1 <;> omega
  keeps_of {t k σ} ht hk hs := by
    simp only [keepsAt, List.any_eq_true, gcoefT_eq]
    have h0 : coef op i u σ t ≠ 0 := fun h0 => by rw [h0, Int.zero_mul] at hs; omega
    exact ⟨σ, h.mem_gatoms h0, decide_eq_true hs⟩

theorem admitsKey_eq (t k : Sig.GTerm) :
    admitsKey op i u t k = (!noCancel op i u t k && keepsAt op i u t k) := by
  simp only [admitsKey, noCancel, keepsAt]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq,
    not_le]

/-- **The plain group's tests, through its view.** -/
theorem plainTests (h : GroupCarrier T op i u) (hio : i ≠ op) :
    GroupTests h.view (deduction op i u) where
  inT _ hg := hg
  normalApp_op {a b} _ _ := by
    simp only [deduction, normalApp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, view]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  normalApp_inv {a} hat := by
    simp [deduction, normalApp, positive, gflat_atom hat]
  normalApp_one := rfl
  admits_op idx t keys := by
    simp only [deduction, admits, ↓reduceIte, view]
    rcases keys with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp [admitsKey_eq]
  admits_inv idx t keys := by simp [deduction, admits, hio]
  notFollows := rfl
  other g _ hg hgX := absurd hg (by simp [deduction, hgX])
  otherAdmits g _ _ _ hg hgX := absurd hg (by simp [deduction, hgX])

end GroupCarrier

end Tamalean.Metatheory.Theories.Group
