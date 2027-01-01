module

public import Tamalean.Metatheory.Theories.Group.View
public import Tamalean.Engine.Theory.MergedGroupShapes
import Mathlib.Tactic.Linarith

/-!
# A group whose atoms merge, as its closures read it

A carrier with an abelian group `op`, `i`, `u` whose atoms `C(…v…)` with one key merge at the sum
of their values by another group `h`, `hi`, `e` (`MergedCarrier`): its normal forms are Lankford
forms of reduced signed bags with no atom with a key in the denominator and at most one per key,
whose values are normal for `h` and not `e`; its coefficients (`coefM`, `MergedShapes.lean`) add in
a product and change sign in an inverse.  Then:

* the coefficients determine a normal form (`ext`): the atoms without a key by their integer
  coefficients, an atom with a key by its key and the coefficients of its value;
* nothing cancels (`noCancelM`) exactly when the atoms without a key have coefficients of one sign
  and the atoms with one key do not cancel to `e` (`noCancelM_iff`);
* so the merged group is a view of the carrier (`MergedCarrier.view`), whose tests at `op`, `i`,
  `u` and `C` read it (`MergedCarrier.tests`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Reduced bags -/

theorem reduced_gcoef_ne_zero {TSig : GTermSignature} {X : SBag TSig} (hX : Reduced X)
    {x : GTerm TSig} (hx : x ∈ X.1 ++ X.2) : gcoef x X ≠ 0 := by
  have hd := hX.disjoint x
  simp only [List.mem_append] at hx
  simp only [gcoef]
  rcases hx with hx | hx <;> rcases hd with hd | hd
  · exact absurd hd (List.count_pos_iff.mpr hx).ne'
  · have := List.count_pos_iff.mpr hx; omega
  · have := List.count_pos_iff.mpr hx; omega
  · exact absurd hd (List.count_pos_iff.mpr hx).ne'

/-- A term in normal form for the group `h`, `hi`, `e`: the Lankford form of a reduced bag. -/
def LowerCanon {TSig : GTermSignature} (h hi e : TSig.FunSym) (v : GTerm TSig) : Prop :=
  Reduced (gflat h hi e v) ∧ genc h hi e (gflat h hi e v).1 (gflat h hi e v).2 = v

theorem LowerCanon.ext {TSig : GTermSignature} {h hi e : TSig.FunSym} {v v' : GTerm TSig}
    (hv : LowerCanon h hi e v) (hv' : LowerCanon h hi e v')
    (hc : ∀ y, coef h hi e y v = coef h hi e y v') : v = v' := by
  rw [← hv.2, ← hv'.2, hv.1.ext hv'.1 hc]

theorem LowerCanon.eq_one {TSig : GTermSignature} {h hi e : TSig.FunSym} {v : GTerm TSig}
    (hv : LowerCanon h hi e v) (hc : ∀ y, coef h hi e y v = 0) : v = .func e [] := by
  have hr : Reduced (([], []) : SBag TSig) :=
    ⟨List.Pairwise.nil, List.Pairwise.nil, fun _ => by simp⟩
  have := hv.1.ext hr fun y => by rw [← coef, hc]; rfl
  rw [← hv.2, this]
  rfl

theorem LowerCanon.coef_ne_zero {TSig : GTermSignature} {h hi e : TSig.FunSym} {v y : GTerm TSig}
    (hv : LowerCanon h hi e v) (hy : y ∈ gatoms h hi e v) : coef h hi e y v ≠ 0 :=
  reduced_gcoef_ne_zero hv.1 hy

/-- `argSplit` and `argPut` are inverse. -/
theorem argPut_of_argSplit' {α : Type} : ∀ (i : Nat) (l : List α) {k : List α} {v : α},
    argSplit i l = some (k, v) → l = argPut i v k
  | _, [], _, _, h => by simp [argSplit] at h
  | 0, a :: as, k, v, h => by
      simp only [argSplit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | i + 1, a :: as, k, v, h => by
      simp only [argSplit] at h
      obtain ⟨⟨k', v'⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [argPut_of_argSplit' i as hs]
      rfl

theorem gSplit_eq {TSig : GTermSignature} {g : TSig.FunSym} {n i : Nat} :
    ∀ {t : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig},
    gSplit g n i t = some (k, v) → t = .func g (argPut i v k)
  | .func g' args, k, v, hs => by
      simp only [gSplit] at hs
      split at hs
      · rename_i hc
        obtain ⟨rfl, -⟩ := hc
        rw [← argPut_of_argSplit' i args hs]
      · cases hs
  | .fresh _, _, _, hs => by simp [gSplit] at hs
  | .const _, _, _, hs => by simp [gSplit] at hs

/-! ## The carrier -/

section Carrier

variable (T : GTheory Sig) (op i u C : Sig.FunSym) (n j : Nat) (h hi e : Sig.FunSym)

/-- **A carrier with a group whose atoms merge**: normal forms are Lankford forms of reduced
bags with no atom with a key in the denominator and at most one per key in the numerator, whose
values are normal for `h` and not `e`; coefficients add in a product and change sign in an
inverse; `C` normalizes to itself where its value is not `e`, and to the unit where it is; the
arguments of a normal form are normal. -/
structure MergedCarrier : Prop where
  one : T.normTerm (.func u []) = .func u []
  canon : ∀ {t : Sig.GTerm}, T.normTerm t = t →
    Reduced (gflat op i u t) ∧ genc op i u (gflat op i u t).1 (gflat op i u t).2 = t
  denom : ∀ {t : Sig.GTerm}, T.normTerm t = t → ∀ v ∈ (gflat op i u t).2, keyOf C n j v = none
  oneKey : ∀ {t : Sig.GTerm}, T.normTerm t = t → ∀ k,
    ((gflat op i u t).1.filter fun w => keyOf C n j w == some k).length ≤ 1
  keyed : ∀ {t : Sig.GTerm}, T.normTerm t = t → ∀ w ∈ (gflat op i u t).1, ∀ k,
    keyOf C n j w = some k → LowerCanon h hi e (valOf C n j w) ∧ valOf C n j w ≠ .func e []
  coef_mul : ∀ {a b : Sig.GTerm}, T.normTerm a = a → T.normTerm b = b → ∀ x,
    coefM op i u C n j h hi e x (T.normTerm (.func op [a, b])) =
      coefM op i u C n j h hi e x a + coefM op i u C n j h hi e x b
  coef_inv : ∀ {a : Sig.GTerm}, T.normTerm a = a → ∀ x,
    coefM op i u C n j h hi e x (T.normTerm (.func i [a])) = - coefM op i u C n j h hi e x a
  app : ∀ args : List Sig.GTerm, args.length = n → (∀ a ∈ args, T.normTerm a = a) →
    args[j]? ≠ some (.func e []) → T.normTerm (.func C args) = .func C args
  unit : ∀ args : List Sig.GTerm, args.length = n → (∀ a ∈ args, T.normTerm a = a) →
    args[j]? = some (.func e []) → T.normTerm (.func C args) = .func u []
  sub : ∀ (f : Sig.FunSym) (args : List Sig.GTerm), T.normTerm (.func f args) = .func f args →
    ∀ a ∈ args, T.normTerm a = a

end Carrier

namespace MergedCarrier

variable {T : GTheory Sig} {op i u C : Sig.FunSym} {n j : Nat} {h hi e : Sig.FunSym}
  (hM : MergedCarrier T op i u C n j h hi e)
include hM

theorem coefM_inl (x t : Sig.GTerm) :
    coefM op i u C n j h hi e (.inl x) t =
      if (keyOf C n j x).isNone then coef op i u x t else 0 := rfl

/-- In a normal form, the atom with a key `k` is the one in the numerator with that key. -/
theorem atomAt_eq {t w : Sig.GTerm} (ht : T.normTerm t = t) (hw : w ∈ (gflat op i u t).1)
    {k : List Sig.GTerm} (hk : keyOf C n j w = some k) : atomAt op i u C n j k t = some w := by
  have hle := hM.oneKey ht k
  have hmem : w ∈ (gflat op i u t).1.filter fun w => keyOf C n j w == some k :=
    List.mem_filter.mpr ⟨hw, by simp [hk]⟩
  have hfl : ((gflat op i u t).1.filter fun w => keyOf C n j w == some k) = [w] := by
    match hl : ((gflat op i u t).1.filter fun w => keyOf C n j w == some k), hmem with
    | [x], hm => rw [List.mem_singleton.mp hm]
    | [], hm => cases hm
    | _ :: _ :: _, _ => rw [hl] at hle; simp at hle
  unfold atomAt
  rw [← List.head?_filter, hfl]
  rfl

theorem atomAt_some {t w : Sig.GTerm} {k : List Sig.GTerm} (h' : atomAt op i u C n j k t = some w) :
    w ∈ (gflat op i u t).1 ∧ keyOf C n j w = some k := by
  unfold atomAt at h'
  refine ⟨List.mem_of_find?_eq_some h', ?_⟩
  simpa using List.find?_some h'

/-- An atom with a key has coefficient one in a normal form where it is the atom with its key, and
zero elsewhere. -/
theorem gcoef_keyed {t x : Sig.GTerm} (ht : T.normTerm t = t) {k : List Sig.GTerm}
    (hx : keyOf C n j x = some k) :
    gcoef x (gflat op i u t) = if atomAt op i u C n j k t = some x then 1 else 0 := by
  have h2 : (gflat op i u t).2.count x = 0 := List.count_eq_zero.mpr fun hm => by
    rw [hM.denom ht x hm] at hx; cases hx
  have hle := hM.oneKey ht k
  have hc : (gflat op i u t).1.count x ≤ 1 := by
    have := List.count_le_length (a := x)
      (l := (gflat op i u t).1.filter fun w => keyOf C n j w == some k)
    rw [List.count_filter (by simp [hx])] at this
    exact this.trans hle
  simp only [gcoef, h2]
  split
  · rename_i ha
    have := List.count_pos_iff.mpr (hM.atomAt_some ha).1
    omega
  · rename_i ha
    have : (gflat op i u t).1.count x = 0 := List.count_eq_zero.mpr fun hm =>
      ha (hM.atomAt_eq ht hm hx)
    omega

/-- An atom with a key is the application of `C` at its key and value. -/
theorem eq_of_key {w : Sig.GTerm} {k : List Sig.GTerm} (hk : keyOf C n j w = some k) :
    w = .func C (argPut j (valOf C n j w) k) := by
  unfold keyOf at hk
  obtain ⟨⟨k', v⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hk
  have hv : valOf C n j w = v := by simp [valOf, hs]
  rw [hv]
  exact gSplit_eq hs

/-- **The coefficients determine a normal form.** -/
theorem ext {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hc : ∀ x, coefM op i u C n j h hi e x s = coefM op i u C n j h hi e x t) : s = t := by
  obtain ⟨hrs, hes⟩ := hM.canon hs
  obtain ⟨hrt, het⟩ := hM.canon ht
  -- the atom with a key `k`, read off the coefficients
  have hat : ∀ k, atomAt op i u C n j k s = atomAt op i u C n j k t := by
    intro k
    have hck : ∀ y, coefM op i u C n j h hi e (.inr (k, y)) s =
        coefM op i u C n j h hi e (.inr (k, y)) t := fun y => hc _
    simp only [coefM] at hck
    cases has : atomAt op i u C n j k s with
    | none =>
        cases hat : atomAt op i u C n j k t with
        | none => rfl
        | some w' =>
            exfalso
            obtain ⟨hw', hk'⟩ := hM.atomAt_some hat
            obtain ⟨hl, hne⟩ := hM.keyed ht w' hw' k hk'
            refine hne (hl.eq_one fun y => ?_)
            have := hck y
            rw [has, hat] at this
            simp only [gcoefT_eq] at this
            exact this.symm
    | some w =>
        obtain ⟨hw, hk⟩ := hM.atomAt_some has
        obtain ⟨hl, hne⟩ := hM.keyed hs w hw k hk
        cases hat : atomAt op i u C n j k t with
        | none =>
            exfalso
            refine hne (hl.eq_one fun y => ?_)
            have := hck y
            rw [has, hat] at this
            simpa [gcoefT_eq] using this
        | some w' =>
            obtain ⟨hw', hk'⟩ := hM.atomAt_some hat
            obtain ⟨hl', -⟩ := hM.keyed ht w' hw' k hk'
            have hv : valOf C n j w = valOf C n j w' := hl.ext hl' fun y => by
              have := hck y
              rw [has, hat] at this
              simpa [gcoefT_eq] using this
            rw [hM.eq_of_key hk, hM.eq_of_key hk', hv]
  have hg : ∀ x, gcoef x (gflat op i u s) = gcoef x (gflat op i u t) := by
    intro x
    cases hx : keyOf C n j x with
    | none =>
        have := hc (.inl x)
        simpa [coefM, hx, gcoefT_eq, coef] using this
    | some k => rw [hM.gcoef_keyed hs hx, hM.gcoef_keyed ht hx, hat k]
  rw [← hes, ← het, hrs.ext hrt hg]

theorem mem_suppM {s : Sig.GTerm} {x : MIdx Sig.toGTermSignature}
    (hx : coefM op i u C n j h hi e x s ≠ 0) : x ∈ suppM op i u C n j h hi e s := by
  unfold suppM
  rcases x with x | ⟨k, y⟩
  · simp only [coefM] at hx
    split at hx
    · rename_i hn
      refine List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨?_, hn⟩, rfl⟩)
      simp only [gatoms, List.mem_append]
      by_contra hno
      simp only [not_or] at hno
      apply hx
      simp [gcoefT, List.count_eq_zero.mpr hno.1, List.count_eq_zero.mpr hno.2]
    · exact absurd rfl hx
  · simp only [coefM] at hx
    split at hx
    · rename_i w hw
      refine List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(k, w), ?_, List.mem_map.mpr ⟨y, ?_, rfl⟩⟩)
      · obtain ⟨hwm, hk⟩ := (show w ∈ (gflat op i u s).1 ∧ keyOf C n j w = some k from by
          unfold atomAt at hw
          exact ⟨List.mem_of_find?_eq_some hw, by simpa using List.find?_some hw⟩)
        exact List.mem_filterMap.mpr ⟨w, hwm, by simp [hk]⟩
      · simp only [gatoms, List.mem_append]
        by_contra hno
        simp only [not_or] at hno
        apply hx
        simp [gcoefT, List.count_eq_zero.mpr hno.1, List.count_eq_zero.mpr hno.2]
    · exact absurd rfl hx

theorem coefM_ne_zero {s : Sig.GTerm} (hs : T.normTerm s = s) {x : MIdx Sig.toGTermSignature}
    (hx : x ∈ suppM op i u C n j h hi e s) : coefM op i u C n j h hi e x s ≠ 0 := by
  unfold suppM at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy, hn⟩ := List.mem_filter.mp hy
    simp only [coefM, hn, ↓reduceIte, gcoefT_eq]
    exact reduced_gcoef_ne_zero (hM.canon hs).1 hy
  · obtain ⟨⟨k, w⟩, hp, hy⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_map] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨w', hw', hkw⟩ := List.mem_filterMap.mp hp
    cases hk : keyOf C n j w' with
    | none => rw [hk] at hkw; cases hkw
    | some k' =>
        rw [hk] at hkw
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkw
        obtain ⟨hk1, hw1⟩ := hkw
        subst hk1 hw1
        simp only [coefM, hM.atomAt_eq hs hw' hk, gcoefT_eq]
        exact (hM.keyed hs w' hw' k' hk).1.coef_ne_zero hy

/-! ## The test, read -/

/-- **What `noCancelM` says**, of normal forms: an atom without a key has coefficients of one
sign, and a key of `a` keeps a coefficient in the product. -/
theorem noCancelM_iff {a b : Sig.GTerm} (ha : T.normTerm a = a) :
    noCancelM op i u C n j h hi e a b = true ↔
      (∀ x, 0 ≤ coefM op i u C n j h hi e (.inl x) a * coefM op i u C n j h hi e (.inl x) b) ∧
      ∀ k y, coefM op i u C n j h hi e (.inr (k, y)) a ≠ 0 →
        ∃ y', coefM op i u C n j h hi e (.inr (k, y')) a +
          coefM op i u C n j h hi e (.inr (k, y')) b ≠ 0 := by
  constructor
  · intro H
    refine ⟨fun x => ?_, fun k y hy => ?_⟩
    · by_cases hx : coefM op i u C n j h hi e (.inl x) a = 0
      · simp [hx]
      · exact of_decide_eq_true (List.all_eq_true.mp H _ (hM.mem_suppM hx))
    · have hb := List.all_eq_true.mp H _ (hM.mem_suppM hy)
      simp only [blockNZ, List.any_eq_true] at hb
      obtain ⟨σ, -, hσ⟩ := hb
      rcases σ with _ | ⟨k', y'⟩
      · cases hσ
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hσ
        obtain ⟨rfl, hs⟩ := hσ
        exact ⟨y', hs⟩
  · rintro ⟨H₁, H₂⟩
    refine List.all_eq_true.mpr fun σ hσ => ?_
    rcases σ with x | ⟨k, y⟩
    · exact decide_eq_true (H₁ x)
    · obtain ⟨y', hy'⟩ := H₂ k y (hM.coefM_ne_zero ha hσ)
      simp only [blockNZ, List.any_eq_true]
      refine ⟨.inr (k, y'), ?_, by simp [hy']⟩
      by_cases h0 : coefM op i u C n j h hi e (.inr (k, y')) a = 0
      · rw [h0, Int.zero_add] at hy'
        exact List.mem_append_right _ (hM.mem_suppM hy')
      · exact List.mem_append_left _ (hM.mem_suppM h0)

/-- **Nothing cancels**, symmetrically: an atom without a key has coefficients of one sign, and a
key of both keeps a coefficient in the product. -/
theorem noCancelM_iff' {a b : Sig.GTerm} (ha : T.normTerm a = a) :
    noCancelM op i u C n j h hi e a b = true ↔
      (∀ x, 0 ≤ coefM op i u C n j h hi e (.inl x) a * coefM op i u C n j h hi e (.inl x) b) ∧
      ∀ k, (∃ y, coefM op i u C n j h hi e (.inr (k, y)) a ≠ 0) →
        (∃ y, coefM op i u C n j h hi e (.inr (k, y)) b ≠ 0) →
        ∃ y', coefM op i u C n j h hi e (.inr (k, y')) a +
          coefM op i u C n j h hi e (.inr (k, y')) b ≠ 0 := by
  rw [hM.noCancelM_iff ha]
  constructor
  · rintro ⟨H₁, H₂⟩
    exact ⟨H₁, fun k ⟨y, hy⟩ _ => H₂ k y hy⟩
  · rintro ⟨H₁, H₂⟩
    refine ⟨H₁, fun k y hy => ?_⟩
    by_cases hb : ∃ y, coefM op i u C n j h hi e (.inr (k, y)) b ≠ 0
    · exact H₂ k ⟨y, hy⟩ hb
    · simp only [not_exists, not_not] at hb
      exact ⟨y, by rw [hb y, Int.add_zero]; exact hy⟩

/-- **A normal form whose coefficients are all at one key is the atom with it.** -/
theorem eq_atom_of_block {a : Sig.GTerm} (ha : T.normTerm a = a) (hau : a ≠ .func u [])
    {k : List Sig.GTerm}
    (hblk : ∀ x, coefM op i u C n j h hi e x a ≠ 0 → ∃ y, x = .inr (k, y)) :
    keyOf C n j a = some k := by
  obtain ⟨hred, henc⟩ := hM.canon ha
  -- no atom without a key, and no denominator
  have hunk : ∀ v, InBag v (gflat op i u a) → keyOf C n j v ≠ none := by
    intro v hv hk
    have hne : coefM op i u C n j h hi e (.inl v) a ≠ 0 := by
      simp only [coefM, hk, Option.isNone_none, ↓reduceIte, gcoefT_eq]
      exact reduced_gcoef_ne_zero hred (by
        rcases hv with hv | hv
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ hv)
    obtain ⟨y, hy⟩ := hblk _ hne
    cases hy
  have h2 : (gflat op i u a).2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv =>
    hunk v (.inr hv) (hM.denom ha v hv)
  -- every atom has the key `k`
  have hkey : ∀ w ∈ (gflat op i u a).1, keyOf C n j w = some k := by
    intro w hw
    obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp (hunk w (.inl hw))
    obtain ⟨hl, hne⟩ := hM.keyed ha w hw k' hk'
    obtain ⟨y, hy⟩ : ∃ y, coef h hi e y (valOf C n j w) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      exact hne (hl.eq_one hno)
    have hc : coefM op i u C n j h hi e (.inr (k', y)) a ≠ 0 := by
      simp only [coefM, hM.atomAt_eq ha hw hk', gcoefT_eq]
      exact hy
    obtain ⟨y', hy'⟩ := hblk _ hc
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hy'
    rw [hk', hy'.1]
  -- so one atom, which is `a`
  have hone := hM.oneKey ha k
  rw [List.filter_eq_self.mpr fun w hw => by simp [hkey w hw]] at hone
  match h1 : (gflat op i u a).1, hone with
  | [], _ =>
      exfalso
      apply hau
      rw [← henc, h1, h2]
      rfl
  | [w], _ =>
      have : a = w := by
        rw [← henc, h1, h2]
        rfl
      rw [this]
      exact hkey w (by rw [h1]; exact List.mem_singleton_self w)
  | _ :: _ :: _, hle => simp at hle

theorem coefM_one (x : MIdx Sig.toGTermSignature) :
    coefM op i u C n j h hi e x (.func u []) = 0 := by
  rcases x with x | ⟨k, y⟩
  · simp [coefM, gcoefT, gflat]
  · simp [coefM, atomAt, gflat]

/-- The coefficients of an atom without a key: one at itself. -/
theorem coefM_atom_unkeyed {ℓ : Sig.GTerm} (hat : IsGAtom op i u ℓ)
    (hk : keyOf C n j ℓ = none) (x : MIdx Sig.toGTermSignature) :
    coefM op i u C n j h hi e x ℓ = if x = .inl ℓ then 1 else 0 := by
  rcases x with x | ⟨k, y⟩
  · simp only [coefM, gcoefT_eq, coef_atom hat, Sum.inl.injEq]
    by_cases hx : x = ℓ
    · subst hx; simp [hk]
    · simp [hx]
  · simp [coefM, atomAt, gflat_atom hat, hk]

/-- The coefficients of an atom with the key `k₀`: its value's, at `k₀`. -/
theorem coefM_atom_keyed {ℓ : Sig.GTerm} (hat : IsGAtom op i u ℓ) {k₀ : List Sig.GTerm}
    (hk : keyOf C n j ℓ = some k₀) (x : MIdx Sig.toGTermSignature) :
    coefM op i u C n j h hi e x ℓ =
      match x with
      | .inl _ => 0
      | .inr (k, y) => if k = k₀ then coef h hi e y (valOf C n j ℓ) else 0 := by
  rcases x with x | ⟨k, y⟩
  · simp only [coefM, gcoefT_eq, coef_atom hat]
    by_cases hx : keyOf C n j x = none
    · have : x ≠ ℓ := fun h' => by rw [h', hk] at hx; cases hx
      simp [hx, this]
    · simp [hx]
  · by_cases hkk : k = k₀
    · subst hkk; simp [coefM, atomAt, gflat_atom hat, hk, gcoefT_eq]
    · have : (keyOf C n j ℓ == some k) = false := by simp [hk, Ne.symm hkk]
      simp [coefM, atomAt, gflat_atom hat, this, hkk]

end MergedCarrier

/-! ## The view -/

namespace MergedCarrier

variable {T : GTheory Sig} {op i u C : Sig.FunSym} {n j : Nat} {h hi e : Sig.FunSym}

/-- **The merged group's view of the carrier.** -/
def view (hM : MergedCarrier T op i u C n j h hi e) : GroupView T op i u where
  ι := MIdx Sig.toGTermSignature
  coef := coefM op i u C n j h hi e
  supp := suppM op i u C n j h hi e
  noCancel := noCancelM op i u C n j h hi e
  keeps := keepsM op i u C n j h hi e
  one := hM.one
  coef_mul := hM.coef_mul
  coef_inv := hM.coef_inv
  coef_one := hM.coefM_one
  ext := hM.ext
  mem_supp := hM.mem_suppM
  coef_ne_zero hs hx := hM.coefM_ne_zero hs hx
  noCancel_comm {a b} ha hb := by
    rw [Bool.eq_iff_iff, hM.noCancelM_iff' ha, hM.noCancelM_iff' hb]
    constructor
    · rintro ⟨H₁, H₂⟩
      exact ⟨fun x => by rw [Int.mul_comm]; exact H₁ x, fun k hb ha => by
        obtain ⟨y, hy⟩ := H₂ k ha hb
        exact ⟨y, by rw [Int.add_comm]; exact hy⟩⟩
    · rintro ⟨H₁, H₂⟩
      exact ⟨fun x => by rw [Int.mul_comm]; exact H₁ x, fun k ha hb => by
        obtain ⟨y, hy⟩ := H₂ k hb ha
        exact ⟨y, by rw [Int.add_comm]; exact hy⟩⟩
  noCancel_inv {a b} ha hb := by
    rw [Bool.eq_iff_iff, hM.noCancelM_iff' (T.normTerm_idempotent _), hM.noCancelM_iff' ha]
    simp only [hM.coef_inv ha, hM.coef_inv hb, Int.neg_mul_neg, ne_eq, Int.neg_eq_zero]
    constructor
    · rintro ⟨H₁, H₂⟩
      exact ⟨H₁, fun k ha hb => by
        obtain ⟨y, hy⟩ := H₂ k ha hb
        exact ⟨y, fun h0 => hy (by omega)⟩⟩
    · rintro ⟨H₁, H₂⟩
      exact ⟨H₁, fun k ha hb => by
        obtain ⟨y, hy⟩ := H₂ k ha hb
        exact ⟨y, fun h0 => hy (by omega)⟩⟩
  atom_noCancel {ℓ v w b σ} hat hℓ hv hw hcount hpe := by
    have hcm : ∀ x, coefM op i u C n j h hi e x (value T i (b, ℓ)) =
        sgn b * coefM op i u C n j h hi e x ℓ := fun x => by
      unfold value sgn
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hM.coef_inv hℓ]; simp
      · simp
    rw [hM.noCancelM_iff hv]
    have hsg : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
    cases hk : keyOf C n j ℓ with
    | none =>
        have hc := hM.coefM_atom_unkeyed hat hk
        refine ⟨fun x => ?_, fun k y hy => ⟨y, ?_⟩⟩
        · rw [hcm, hc]
          by_cases hx : Sum.inl x = (Sum.inl ℓ : MIdx Sig.toGTermSignature)
          · have hσ : σ = .inl ℓ := by
              by_contra hne
              rw [hc σ, ite_eq_right hne] at hpe
              simp at hpe
            rw [ite_eq_left hx]
            have h1 := hcount (.inl ℓ)
            rw [hc, ite_eq_left rfl] at h1
            rw [hσ, hc, ite_eq_left rfl] at hpe
            rw [hx]
            rcases hsg with hs | hs <;> rw [hs] at h1 hpe ⊢ <;> nlinarith
          · rw [ite_eq_right hx]; simp
        · rw [hcm, hc, ite_eq_right (by simp)]
          simpa using hy
    | some k₀ =>
        have hc := hM.coefM_atom_keyed hat hk
        refine ⟨fun x => by rw [hcm, hc]; simp, fun k y hy => ?_⟩
        by_cases hkk : k = k₀
        · subst hkk
          -- `σ` is an index at `k`, where the product keeps a coefficient
          rcases σ with x | ⟨k', y'⟩
          · rw [hc] at hpe; simp at hpe
          · have hk' : k' = k := by
              by_contra hne
              rw [hc] at hpe
              simp [hne] at hpe
            subst hk'
            refine ⟨y', ?_⟩
            rw [hcm, ← hcount]
            intro h0
            rw [h0] at hpe
            simp at hpe
        · refine ⟨y, ?_⟩
          rw [hcm, hc]
          simp only [hkk, ↓reduceIte, Int.mul_zero, Int.add_zero]
          exact hy
  keeps_of {t k σ} _ _ hs := by
    simp only [keepsM, List.any_eq_true]
    have h0 : coefM op i u C n j h hi e σ t ≠ 0 := fun h0 => by
      rw [h0, Int.zero_mul] at hs; omega
    exact ⟨σ, hM.mem_suppM h0, decide_eq_true hs⟩

/-- **The tests at a group whose atoms merge, and at `C`, through the merged view**, for four
distinct symbols and `C` of arity `n`. -/
theorem tests {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}
    {op i u C : Sig.FunSym} {n j : Nat} {h hi e : Sig.FunSym}
    (hM : MergedCarrier T op i u C n j h hi e) (hio : i ≠ op) (huo : u ≠ op) (hui : u ≠ i)
    (hCo : C ≠ op) (hCi : C ≠ i) (hCu : C ≠ u) (hCn : Sig.funArity C = n) :
    GroupTests hM.view (deductionM op i u C n j h hi e) where
  inT g hg := by simp [deductionM, mergedSymbols, hg]
  normalApp_op _ _ := by
    simp only [deductionM, normalAppM, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, view]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  normalApp_inv hat := by
    simp [deductionM, normalAppM, hio, positive, gflat_atom hat]
  normalApp_one := by simp [deductionM, normalAppM, huo, hui, hCu.symm]
  admits_op idx t keys := by
    simp only [deductionM, admitsM, ↓reduceIte]
    rcases keys with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> rfl
  admits_inv idx t keys := by simp [deductionM, admitsM, hio]
  notFollows := rfl
  other g args hg hgX hlen hargs hn := by
    have hgC : g = C := by
      simp only [deductionM, mergedSymbols, hgX, Bool.false_or, decide_eq_true_eq] at hg
      exact hg
    subst hgC
    simp only [deductionM, normalAppM, hCo, hCi, ↓reduceIte, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
    have hl := hlen.trans hCn
    rw [hM.app args hl hargs (hn.resolve_left (not_not.mpr hl))]
    refine ⟨fun ⟨a, b, hab⟩ => hCo (GTerm.func.inj hab).1, fun a ha => hCi (GTerm.func.inj ha).1,
      fun hu => hCu (GTerm.func.inj hu).1⟩
  otherAdmits g _ _ _ hg hgX := by
    have hgC : g = C := by
      simp only [deductionM, mergedSymbols, hgX, Bool.false_or, decide_eq_true_eq] at hg
      exact hg
    subst hgC
    simp [deductionM, admitsM, hCo, hCi]

end MergedCarrier

end Tamalean.Metatheory.Theories.Group
