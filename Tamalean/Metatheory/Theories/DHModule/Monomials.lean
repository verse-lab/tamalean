module

public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
public import Tamalean.Metatheory.Theories.DHGroup.Factors
public import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theory.DestructorMatchSound

/-!
# The module's normal forms, monomial by monomial

Lemmas about the monomials of terms (`monomials`), at the level of terms only: for an invariant on
the sums a run knows, and for building a term from its monomials.

* Monomials: `monomials`, `exists_inBag_of_mem`, `expo_mem_monomials`, `monomials_of_gatom`.
* Accessible positions in combs (`DHGroup.Accessible`): `accessible_of_mem_xflat`,
  `accessible_encode_cases`.
* Sub-sums: `SubSum`, `monomials_subSum`, `accessible_sum_cases`.
* The ring: `monomials_norm_add`, `monomials_norm_neg`, `monomials_norm_mult`,
  `normalApp_mult_monomials`, `sval_monomials`.
* The module: `atom_of_mem_monomials`, `accessible_norm_ring`, `accessible_norm_exp`,
  `accessible_norm_gmult`, `accessible_norm_layer`.

The sections before the module's hold for any ring of the exponent ring's shape in a carrier that
computes it (`NormalForm.RingCarrier`).  Importing this module puts Mathlib's `MvPolynomial`
notation in scope, as `ExpRing.Polynomial` does.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (gflat)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Engine.Theories.NormalForm (normalApp)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom InBag Accessible accArgs_of_ne
  accArgs_exp accArgs_subset accessible_func not_accessible_nullary accessible_of_inBag
  accessible_expTop inBag_gadd_left inBag_gadd_right)
open Tamalean.Metatheory.Theories.ExpRing (den expo monoD bagD IsPoly IsMono)

variable {TSig : GTermSignature}

/-! ## Monomials -/

section Monomials

variable (S : ExpRingSyms TSig)

/-- **The monomials of a term**: the exponent vectors with a nonzero coefficient in its
polynomial. -/
noncomputable def monomials (u : GTerm TSig) : Finset (GTerm TSig →₀ ℕ) := (den S u).support

variable {S} [Destructors TSig]

theorem mem_monomials {u : GTerm TSig} {e : GTerm TSig →₀ ℕ} :
    e ∈ monomials S u ↔ (den S u).coeff e ≠ 0 :=
  MvPolynomial.mem_support_iff

/-- The atoms of a monomial's exponent vector are its `mult`-atoms. -/
theorem mem_support_expo {m c : GTerm TSig} :
    c ∈ (expo S m).support ↔ c ∈ xflat S.mult S.one m := by
  simp [expo]

/-- A monomial of a term is the exponent vector of an atom of its signed bag. -/
theorem exists_inBag_of_mem {u : GTerm TSig} {e : GTerm TSig →₀ ℕ} (he : e ∈ monomials S u) :
    ∃ m, InBag m (gflat S.add S.neg S.zero u) ∧ expo S m = e := by
  by_contra hne
  have h0 : ∀ L : List (GTerm TSig), (∀ m ∈ L, InBag m (gflat S.add S.neg S.zero u)) →
      ((L.map (monoD S)).sum).coeff e = 0 := by
    intro L hL
    have hc : L.countP (fun n => decide (expo S n = e)) = 0 :=
      List.countP_eq_zero.mpr fun m hm hme => hne ⟨m, hL m hm, by simpa using hme⟩
    rw [ExpRing.coeff_sum_monoD, hc, Nat.cast_zero]
  have h1 := h0 _ fun m hm => Or.inl hm
  have h2 := h0 _ fun m hm => Or.inr hm
  refine mem_monomials.mp he ?_
  simp [den, bagD, h1, h2]

/-- Every atom of a polynomial normal form's signed bag gives a monomial. -/
theorem expo_mem_monomials {nm : NormConstructor TSig} {u m : GTerm TSig} (hu : IsPoly S nm u)
    (hm : InBag m (gflat S.add S.neg S.zero u)) : expo S m ∈ monomials S u := by
  obtain ⟨X, hr, hX, rfl⟩ := hu
  have hg : gflat S.add S.neg S.zero (DHGroup.genc S.add S.neg S.zero X.1 X.2) = X :=
    ExpRing.IsPoly.gflat_eq hX rfl
  rw [hg] at hm
  rw [mem_monomials, den, hg, ExpRing.coeff_bagD hX (hX m hm)]
  exact DHGroup.gcoef_ne_zero hr hm

/-- A polynomial normal form that is an atom of the sum is a monomial. -/
theorem isMono_of_gatom {nm : NormConstructor TSig} {t : GTerm TSig} (hp : IsPoly S nm t)
    (ha : IsGAtom S.add S.neg S.zero t) : IsMono S nm t :=
  hp.monos t (by rw [DHGroup.gflat_atom ha]; exact Or.inl (by simp))

/-- An atom of the sum has one monomial, its exponent vector. -/
theorem monomials_of_gatom {t : GTerm TSig} (ha : IsGAtom S.add S.neg S.zero t) :
    monomials S t = {expo S t} := by
  simp [monomials, den, bagD, monoD, DHGroup.gflat_atom ha, MvPolynomial.support_monomial]

end Monomials

/-! ## Accessible positions in combs -/

section Accessible

variable {exp : TSig.FunSym} [Destructors TSig]

theorem isSubterm_of_accessible {u t : GTerm TSig} (h : Accessible exp u t) : u.IsSubterm t := by
  induction h with
  | refl => exact .refl _
  | arg ha _ ih => exact .func (accArgs_subset ha) ih

/-- An atom of an `f`-comb, for `f` other than `exp`, is at an accessible position. -/
theorem accessible_of_mem_xflat {f one : TSig.FunSym} (hf : f ≠ exp) :
    ∀ {t v : GTerm TSig}, v ∈ xflat f one t → Accessible exp v t := by
  intro t
  induction t using ACU.atomInduction (op := f) (u := one) with
  | fresh n =>
      intro v hv
      rw [ACU.xflat_atom (ACU.isAtom_fresh n), List.mem_singleton] at hv
      exact hv ▸ .refl _
  | const s =>
      intro v hv
      rw [ACU.xflat_atom (ACU.isAtom_const s), List.mem_singleton] at hv
      exact hv ▸ .refl _
  | app a b iha ihb =>
      intro v hv
      rw [ACU.xflat_app] at hv
      rcases List.mem_append.mp hv with h | h
      · exact .arg (by rw [accArgs_of_ne hf]; simp) (iha h)
      · exact .arg (by rw [accArgs_of_ne hf]; simp) (ihb h)
  | unit => intro v hv; rw [ACU.xflat_unit] at hv; simp at hv
  | other g args _ hat =>
      intro v hv
      rw [ACU.xflat_atom hat, List.mem_singleton] at hv
      exact hv ▸ .refl _

/-- Below an `f`-comb, for `f` other than `exp`, a term that is no binary `f` is at an accessible
position of an element. -/
theorem accessible_rebuild_cases {f : TSig.FunSym} (hf : f ≠ exp) {u : GTerm TSig}
    (hu : ¬ Spine.IsApp f u) (c : GTerm TSig) :
    ∀ cs : List (GTerm TSig), Accessible exp u (Spine.rebuild f c cs) →
      ∃ v ∈ c :: cs, Accessible exp u v := by
  intro cs
  induction cs using Spine.snocRec with
  | nil => exact fun h => ⟨c, by simp, h⟩
  | snoc cs a ih =>
      intro h
      rw [Spine.rebuild_append_one] at h
      rcases accessible_func h with he | ⟨x, hx, hux⟩
      · exact absurd ⟨_, _, he⟩ hu
      rw [accArgs_of_ne hf] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨v, hv, huv⟩ := ih hux
        exact ⟨v, List.mem_cons.mpr ((List.mem_cons.mp hv).imp id (List.mem_append_left _)), huv⟩
      · exact ⟨x, by simp, hux⟩

/-- Below the `f`-comb of a list, a term that is neither a binary `f` nor `one` is at an
accessible position of an element. -/
theorem accessible_encode_cases {f one : TSig.FunSym} (hf : f ≠ exp) {u : GTerm TSig}
    (hu₁ : ¬ Spine.IsApp f u) (hu₂ : u ≠ .func one []) :
    ∀ {L : List (GTerm TSig)}, Accessible exp u (encode f one L) → ∃ v ∈ L, Accessible exp u v
  | [], h => absurd h (not_accessible_nullary hu₂)
  | c :: cs, h => accessible_rebuild_cases hf hu₁ c cs h

end Accessible

/-! ## Sub-sums -/

section SubSum

/-- A binary `add` or a unary `neg`. -/
def IsSumOrNeg (add neg : TSig.FunSym) (u : GTerm TSig) : Prop :=
  Spine.IsApp add u ∨ ∃ a, u = .func neg [a]

/-- **`u` is a sub-sum of `t`**: reached from `t` through `add` and `neg` nodes only. -/
inductive SubSum (add neg : TSig.FunSym) (u : GTerm TSig) : GTerm TSig → Prop
  | refl : SubSum add neg u u
  | addLeft {a : GTerm TSig} (b : GTerm TSig) : SubSum add neg u a →
      SubSum add neg u (.func add [a, b])
  | addRight (a : GTerm TSig) {b : GTerm TSig} : SubSum add neg u b →
      SubSum add neg u (.func add [a, b])
  | negArg {a : GTerm TSig} : SubSum add neg u a → SubSum add neg u (.func neg [a])

variable {add neg : TSig.FunSym} {u : GTerm TSig} [Destructors TSig]

theorem IsSumOrNeg.not_isApp {f : TSig.FunSym} (hu : IsSumOrNeg add neg u) (hf : f ≠ add) :
    ¬ Spine.IsApp f u := by
  rintro ⟨a, b, rfl⟩
  rcases hu with ⟨a', b', h⟩ | ⟨a', h⟩
  · exact hf (GTerm.func.inj h).1
  · simp at h

theorem IsSumOrNeg.ne_nullary {c : TSig.FunSym} (hu : IsSumOrNeg add neg u) : u ≠ .func c [] := by
  rintro rfl
  rcases hu with ⟨a, b, h⟩ | ⟨a, h⟩ <;> simp at h

theorem IsSumOrNeg.not_accessible_const {exp : TSig.FunSym} (hu : IsSumOrNeg add neg u)
    (s : String) : ¬ Accessible exp u (.const s) := by
  intro h
  cases h
  rcases hu with ⟨a, b, h⟩ | ⟨a, h⟩ <;> cases h

/-- The signed bag of a sub-sum is part of the whole's. -/
theorem inBag_of_subSum {zero : TSig.FunSym} {t v : GTerm TSig} (h : SubSum add neg u t)
    (hv : InBag v (gflat add neg zero u)) : InBag v (gflat add neg zero t) := by
  induction h with
  | refl => exact hv
  | addLeft b _ ih => rw [DHGroup.gflat_mult]; exact inBag_gadd_left ih _
  | addRight a _ ih => rw [DHGroup.gflat_mult]; exact inBag_gadd_right _ ih
  | negArg _ ih => rw [DHGroup.gflat_inv]; exact Or.symm ih

/-- **A sub-sum of a polynomial normal form has monomials among its own.** -/
theorem monomials_subSum {S : ExpRingSyms TSig} {nm : NormConstructor TSig} {u t : GTerm TSig}
    (h : SubSum S.add S.neg u t) (ht : IsPoly S nm t) : monomials S u ⊆ monomials S t := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := exists_inBag_of_mem he
  exact expo_mem_monomials ht (inBag_of_subSum h hm)

/-- A term at an accessible position is a sub-sum, or at an accessible position of an atom of the
signed bag. -/
theorem accessible_gflat_cases {exp zero : TSig.FunSym} (hadd : add ≠ exp) (hneg : neg ≠ exp) :
    ∀ {t : GTerm TSig}, Accessible exp u t →
      SubSum add neg u t ∨ ∃ v, InBag v (gflat add neg zero t) ∧ Accessible exp u v := by
  intro t
  induction t using DHGroup.gInduction (mult := add) (inv := neg) (one := zero) with
  | mul a b iha ihb =>
      intro h
      rcases accessible_func h with rfl | ⟨x, hx, hux⟩
      · exact .inl .refl
      rw [accArgs_of_ne hadd] at hx
      rw [DHGroup.gflat_mult]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rcases iha hux with hs | ⟨v, hv, huv⟩
        · exact .inl (.addLeft _ hs)
        · exact .inr ⟨v, inBag_gadd_left hv _, huv⟩
      · rcases ihb hux with hs | ⟨v, hv, huv⟩
        · exact .inl (.addRight _ hs)
        · exact .inr ⟨v, inBag_gadd_right _ hv, huv⟩
  | neg a iha =>
      intro h
      rcases accessible_func h with rfl | ⟨x, hx, hux⟩
      · exact .inl .refl
      rw [accArgs_of_ne hneg, List.mem_singleton] at hx
      subst hx
      rw [DHGroup.gflat_inv]
      rcases iha hux with hs | ⟨v, hv, huv⟩
      · exact .inl (.negArg hs)
      · exact .inr ⟨v, Or.symm hv, huv⟩
  | unit =>
      intro h
      rcases accessible_func h with rfl | ⟨x, hx, -⟩
      · exact .inl .refl
      · cases hx
  | atom t ht =>
      intro h
      exact .inr ⟨t, by rw [DHGroup.gflat_atom ht]; exact Or.inl (by simp), h⟩

/-- **A sum at an accessible position of a polynomial normal form** is a sub-sum, with monomials
among its own, or lies in an atom of one of its monomials. -/
theorem accessible_sum_cases {S : ExpRingSyms TSig} {exp : TSig.FunSym} (hadd : S.add ≠ exp)
    (hneg : S.neg ≠ exp) (hmult : S.mult ≠ exp) {nm : NormConstructor TSig} {u t : GTerm TSig}
    (ht : IsPoly S nm t) (hu : IsSumOrNeg S.add S.neg u) (h : Accessible exp u t) :
    SubSum S.add S.neg u t ∧ monomials S u ⊆ monomials S t ∨
      ∃ e ∈ monomials S t, ∃ c ∈ e.support, Accessible exp u c := by
  rcases accessible_gflat_cases (zero := S.zero) hadd hneg h with hs | ⟨v, hv, huv⟩
  · exact .inl ⟨hs, monomials_subSum hs ht⟩
  · refine .inr ⟨expo S v, expo_mem_monomials ht hv, ?_⟩
    obtain ⟨L, -, hL, rfl⟩ := ht.monos v hv
    obtain ⟨c, hc, huc⟩ :=
      accessible_encode_cases hmult (hu.not_isApp S.add_ne_mult.symm) hu.ne_nullary huv
    exact ⟨c, mem_support_expo.mpr (by rw [ExpRing.xflat_encode_rAtoms hL]; exact hc), huc⟩

end SubSum

/-! ## The ring -/

section Ring

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}
  {S : ExpRingSyms Sig.toGTermSignature}

/-- **The ring lemma at `add`.** -/
theorem monomials_norm_add (h : NormalForm.RingCarrier T S) (a b : Sig.GTerm) :
    monomials S (T.normTerm (.func S.add [a, b])) ⊆
      monomials S (T.normTerm a) ∪ monomials S (T.normTerm b) := by
  have hd : den S (T.normTerm (.func S.add [a, b])) =
      den S (T.normTerm a) + den S (T.normTerm b) := by
    rw [h.toGroup.normTerm_add]
    exact ExpRing.den_gmul _ _
  unfold monomials
  rw [hd]
  exact MvPolynomial.support_add

/-- **The ring lemma at `neg`.** -/
theorem monomials_norm_neg (h : NormalForm.RingCarrier T S) (a : Sig.GTerm) :
    monomials S (T.normTerm (.func S.neg [a])) = monomials S (T.normTerm a) := by
  have hd : den S (T.normTerm (.func S.neg [a])) = - den S (T.normTerm a) := by
    rw [h.toGroup.normTerm_neg]
    exact ExpRing.den_ginv _
  unfold monomials
  rw [hd, MvPolynomial.support_neg]

/-- **The ring lemma at `mult`.** -/
theorem monomials_norm_mult (h : NormalForm.RingCarrier T S) (a b : Sig.GTerm)
    {e : Sig.GTerm →₀ ℕ} (he : e ∈ monomials S (T.normTerm (.func S.mult [a, b]))) :
    ∃ e₁ ∈ monomials S (T.normTerm a), ∃ e₂ ∈ monomials S (T.normTerm b), e = e₁ + e₂ := by
  obtain ⟨R, hT, hR⟩ := h
  have hd : den S (T.normTerm (.func S.mult [a, b])) =
      den S (T.normTerm a) * den S (T.normTerm b) := by
    rw [NormalForm.RingCarrier.normTerm_eq ⟨R, hT, hR⟩ hT, List.map_cons, List.map_cons,
      List.map_nil, hR.mult]
    exact ExpRing.den_rmul
      (NormalForm.RingCarrier.isPoly ⟨R, hT, hR⟩ hT hR (T.normTerm_idempotent a))
      (NormalForm.RingCarrier.isPoly ⟨R, hT, hR⟩ hT hR (T.normTerm_idempotent b))
  unfold monomials at he ⊢
  rw [hd] at he
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
  exact ⟨e₁, h₁, e₂, h₂, rfl⟩

/-- An atom of a monomial of the normal form of a ring operation is an atom of a monomial of an
argument's. -/
theorem support_norm_ring (h : NormalForm.RingCarrier T S) {g : Sig.FunSym}
    {args : List Sig.GTerm}
    (hg : (g = S.add ∨ g = S.mult) ∧ args.length = 2 ∨ g = S.neg ∧ args.length = 1)
    {e : Sig.GTerm →₀ ℕ} (he : e ∈ monomials S (T.normTerm (.func g args))) {c : Sig.GTerm}
    (hc : c ∈ e.support) : ∃ x ∈ args, ∃ e' ∈ monomials S (T.normTerm x), c ∈ e'.support := by
  rcases hg with ⟨hg, hl⟩ | ⟨rfl, hl⟩
  · match args, hl with
    | [a, b], _ =>
        rcases hg with rfl | rfl
        · rcases Finset.mem_union.mp (monomials_norm_add h a b he) with h' | h'
          · exact ⟨a, by simp, e, h', hc⟩
          · exact ⟨b, by simp, e, h', hc⟩
        · obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := monomials_norm_mult h a b he
          rcases Finset.mem_union.mp (Finsupp.support_add hc) with h' | h'
          · exact ⟨a, by simp, e₁, h₁, h'⟩
          · exact ⟨b, by simp, e₂, h₂, h'⟩
  · match args, hl with
    | [a], _ =>
        rw [monomials_norm_neg h a] at he
        exact ⟨a, by simp, e, he, hc⟩

/-- The `mult`-spine of a monomial other than `one` is its list of atoms. -/
theorem bag_encode {nm : NormConstructor Sig.toGTermSignature} {L : List Sig.GTerm}
    (hL : ∀ v ∈ L, ExpRing.IsRAtom S nm v) (hne : L ≠ []) :
    AC.bag S.mult (encode S.mult S.one L) = L := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  show (Spine.spineOf S.mult (Spine.rebuild S.mult c cs)).1 ::
    (Spine.spineOf S.mult (Spine.rebuild S.mult c cs)).2 = c :: cs
  rw [Spine.spineOf_rebuild S.mult (hL c (by simp)).2.2.1 cs]

/-- **The product of two normal monomials** is the monomial of the sum of their exponent
vectors (`ExpRing.expo_mulN`). -/
theorem normTerm_mult_monomials (h : NormalForm.RingCarrier T S) {m₁ m₂ : Sig.GTerm}
    (h₁ : T.normTerm m₁ = m₁) (h₂ : T.normTerm m₂ = m₂)
    (ha₁ : IsGAtom S.add S.neg S.zero m₁) (ha₂ : IsGAtom S.add S.neg S.zero m₂) :
    T.normTerm (.func S.mult [m₁, m₂]) = mulN S.mult S.one m₁ m₂ := by
  obtain ⟨R, hT, hR⟩ := h
  rw [NormalForm.RingCarrier.normTerm_eq ⟨R, hT, hR⟩ hT, List.map_cons, List.map_cons,
    List.map_nil, h₁, h₂, hR.mult, ExpRing.rmul, DHGroup.gflat_atom ha₁, DHGroup.gflat_atom ha₂]
  have hbag : ExpRing.bagMul S.mult S.one ([m₁], []) ([m₂], []) =
      ([mulN S.mult S.one m₁ m₂], []) := by
    simp [ExpRing.bagMul, ExpRing.pairs]
  rw [hbag, DHGroup.gNF_of_reduced (DHGroup.reduced_of_sorted_nil (by simp [Sorted]))]
  rfl

/-- **The product of two normal monomials other than `one` is a normal application**, where
`mult` is associative-commutative: both sides are the comb of the sorted atoms. -/
theorem normalApp_mult_monomials (h : NormalForm.RingCarrier T S) (hm : S.mult ∈ T.commutative)
    {m₁ m₂ : Sig.GTerm} (h₁ : T.normTerm m₁ = m₁) (h₂ : T.normTerm m₂ = m₂)
    (ha₁ : IsGAtom S.add S.neg S.zero m₁) (ha₂ : IsGAtom S.add S.neg S.zero m₂)
    (hn₁ : m₁ ≠ .func S.one []) (hn₂ : m₂ ≠ .func S.one []) :
    normalApp T S.mult [m₁, m₂] = true := by
  have hprod := normTerm_mult_monomials h h₁ h₂ ha₁ ha₂
  have hc₁ := T.acCanon_law.normal m₁
  have hc₂ := T.acCanon_law.normal m₂
  rw [h₁] at hc₁
  rw [h₂] at hc₂
  obtain ⟨R, rfl, hR⟩ := h
  have hcomb : ∀ {m : Sig.GTerm}, (GTheory.ofRTheory R).normTerm m = m →
      IsGAtom S.add S.neg S.zero m → m ≠ .func S.one [] →
      ∃ L, L ≠ [] ∧ (∀ v ∈ L, ExpRing.IsRAtom S R.top v) ∧ m = encode S.mult S.one L := by
    intro m hm hat hne
    obtain ⟨L, -, hL, rfl⟩ :=
      isMono_of_gatom (NormalForm.RingCarrier.isPoly ⟨R, rfl, hR⟩ rfl hR hm) hat
    exact ⟨L, by rintro rfl; exact hne rfl, hL, rfl⟩
  obtain ⟨L₁, hne₁, hL₁, rfl⟩ := hcomb h₁ ha₁ hn₁
  obtain ⟨L₂, hne₂, hL₂, rfl⟩ := hcomb h₂ ha₂ hn₂
  have hm' : S.mult ∈ R.ac.decls.map (·.head) := hm
  obtain ⟨d, hd, hdh⟩ := List.mem_map.mp hm'
  have hdecl : R.ac.declFor S.mult = some d := by
    rw [← hdh]
    exact AC.declFor_of_mem R.ac hd
  obtain ⟨c, x, cs, hins, htop⟩ :=
    AC.acTop_ac R.ac hdecl (encode S.mult S.one L₁) (encode S.mult S.one L₂)
  rw [bag_encode hL₁ hne₁, bag_encode hL₂ hne₂] at hins
  have hc₁' : AC.acNorm R.ac (encode S.mult S.one L₁) = encode S.mult S.one L₁ := hc₁
  have hc₂' : AC.acNorm R.ac (encode S.mult S.one L₂) = encode S.mult S.one L₂ := hc₂
  simp only [normalApp, decide_eq_true_eq]
  rw [hprod]
  show _ = AC.acNorm R.ac _
  rw [AC.acNorm_func, List.map_cons, List.map_cons, List.map_nil, hc₁', hc₂', htop]
  unfold mulN
  rw [ExpRing.xflat_encode_rAtoms hL₁, ExpRing.xflat_encode_rAtoms hL₂, hins]
  rfl

/-- The signed list of the atoms of a signed bag of atoms of the sum has that bag. -/
theorem sbag_signed : ∀ (P Q : List Sig.GTerm), (∀ v ∈ P, IsGAtom S.add S.neg S.zero v) →
    (∀ v ∈ Q, IsGAtom S.add S.neg S.zero v) →
      sbag S (P.map (true, ·) ++ Q.map (false, ·)) = (P, Q)
  | [], [], _, _ => rfl
  | [], q :: Q, _, hQ => by
      have ih := sbag_signed [] Q (by simp) (fun v hv => hQ v (List.mem_cons_of_mem q hv))
      simp only [List.map_nil, List.nil_append] at ih
      simp only [List.map_nil, List.nil_append, List.map_cons, sbag, sflat, ih,
        DHGroup.gflat_atom (hQ q (by simp))]
      rfl
  | p :: P, Q, hP, hQ => by
      have ih := sbag_signed P Q (fun v hv => hP v (List.mem_cons_of_mem p hv)) hQ
      simp only [List.map_cons, List.cons_append, sbag, sflat, ih,
        DHGroup.gflat_atom (hP p (by simp))]
      rfl

/-- **A normal form is the sum of the signed list of its monomials**, normal atoms of the sum, as
the closure at `add` builds a list of atoms (`NormalForm.atomsCloses`). -/
theorem sval_monomials (h : NormalForm.RingCarrier T S) {c : Sig.GTerm}
    (hc : T.normTerm c = c) :
    ∃ L : List (Bool × Sig.GTerm), sval S L = c ∧ ∀ e ∈ L, T.normTerm e.2 = e.2 ∧
      IsGAtom S.add S.neg S.zero e.2 ∧ expo S e.2 ∈ monomials S c := by
  obtain ⟨R, hT, hR⟩ := h
  have hp := NormalForm.RingCarrier.isPoly ⟨R, hT, hR⟩ hT hR hc
  have hat : ∀ v, InBag v (gflat S.add S.neg S.zero c) →
      IsGAtom S.add S.neg S.zero v ∧ v.IsSubterm c :=
    fun v hv => DHGroup.gflat_atoms c v hv
  refine ⟨(gflat S.add S.neg S.zero c).1.map (true, ·) ++
    (gflat S.add S.neg S.zero c).2.map (false, ·), ?_, ?_⟩
  · rw [sval, sbag_signed _ _ (fun v hv => (hat v (Or.inl hv)).1)
      (fun v hv => (hat v (Or.inr hv)).1)]
    exact (NormalForm.RingCarrier.toGroup ⟨R, hT, hR⟩).gNF_gflat hc
  · intro e he
    have hin : InBag e.2 (gflat S.add S.neg S.zero c) := by
      rcases List.mem_append.mp he with he | he <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      · exact Or.inl hv
      · exact Or.inr hv
    exact ⟨T.subtermNormal _ _ hc (hat e.2 hin).2, (hat e.2 hin).1, expo_mem_monomials hp hin⟩

end Ring

/-! ## The module -/

section Module

variable [Destructors TSig]

private theorem add_ne_exp (S : Symbols TSig) : S.add ≠ S.exp :=
  (DHRing.Symbols.exp_ne_add S.toDHRing).symm

private theorem neg_ne_exp (S : Symbols TSig) : S.neg ≠ S.exp :=
  (DHRing.Symbols.exp_ne_neg S.toDHRing).symm

private theorem mult_ne_exp (S : Symbols TSig) : S.mult ≠ S.exp :=
  (DHRing.Symbols.exp_ne_mult S.toDHRing).symm

/-- Below a factor built on the base of `g`, a term that is no binary `exp` is at an accessible
position of `g`. -/
theorem accessible_mkF_fbase {exp one : TSig.FunSym} {u g s : GTerm TSig}
    (hu : ¬ Spine.IsApp exp u) (h : Accessible exp u (mkF exp one (fbase exp g) s)) :
    Accessible exp u g := by
  have hb : Accessible exp (fbase exp g) g := by
    by_cases hna : Spine.IsApp exp g
    · obtain ⟨b, p, rfl⟩ := hna
      rw [fbase_exp]
      exact .arg (by simp) (.refl b)
    · rw [fbase_of_not hna]
      exact .refl g
  unfold mkF at h
  split_ifs at h
  · exact h.trans hb
  · rcases accessible_func h with he | ⟨a, ha, hua⟩
    · exact absurd ⟨_, _, he⟩ hu
    · rw [accArgs_exp, List.mem_singleton] at ha
      exact (ha ▸ hua).trans hb

/-- An element of `ins S f L` is `f`, an element of `L`, or a factor over the base of one. -/
theorem mem_ins_cases {S : Symbols TSig} {f w : GTerm TSig} :
    ∀ {L : List (GTerm TSig)}, w ∈ ins S f L →
      w = f ∨ w ∈ L ∨ ∃ g ∈ L, ∃ s, w = mkF S.exp S.one (fbase S.exp g) s
  | [], h => by
      simp only [ins, List.mem_singleton] at h
      exact .inl h
  | g :: gs, h => by
      simp only [ins] at h
      split_ifs at h
      · exact .inr (.inl (List.mem_cons_of_mem g h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inr ⟨g, by simp, _, rfl⟩)
        · exact .inr (.inl (List.mem_cons_of_mem g h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inl (by simp))
        · rcases mem_ins_cases h with h | h | ⟨g', hg', s, hs⟩
          · exact .inl h
          · exact .inr (.inl (List.mem_cons_of_mem g h))
          · exact .inr (.inr ⟨g', List.mem_cons_of_mem g hg', s, hs⟩)

/-- A property that holds of every factor of two lists, and passes from a factor to every factor
over its base, holds of every factor of their merge. -/
theorem mem_foldr_ins {S : Symbols TSig} {P : GTerm TSig → Prop}
    (hmk : ∀ g s, P g → P (mkF S.exp S.one (fbase S.exp g) s)) {L : List (GTerm TSig)}
    (hL : ∀ w ∈ L, P w) :
    ∀ {M : List (GTerm TSig)}, (∀ w ∈ M, P w) → ∀ w ∈ M.foldr (ins S) L, P w
  | [], _ => hL
  | f :: M, hM => by
      have ih := mem_foldr_ins hmk hL (M := M) (fun w hw => hM w (List.mem_cons_of_mem f hw))
      intro w hw
      rw [List.foldr_cons] at hw
      rcases mem_ins_cases hw with rfl | hw | ⟨g, hg, s, rfl⟩
      · exact hM _ (by simp)
      · exact ih w hw
      · exact hmk g s (ih g hg)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}
  {S : Symbols Sig.toGTermSignature}

/-- **An atom of a monomial of a normal form** is a normal ring atom at an accessible position
of it. -/
theorem atom_of_mem_monomials (h : FullCarrier T S) {u : Sig.GTerm} (hu : T.normTerm u = u)
    {e : Sig.GTerm →₀ ℕ} (he : e ∈ monomials S.toRing u) {a : Sig.GTerm} (ha : a ∈ e.support) :
    T.normTerm a = a ∧ NormalForm.IsRingAtom S.toRing a ∧ Accessible S.exp a u := by
  obtain ⟨m, hm, rfl⟩ := exists_inBag_of_mem he
  have hx : a ∈ xflat S.toRing.mult S.toRing.one m := mem_support_expo.mp ha
  have hacc : Accessible S.exp a u :=
    (accessible_of_mem_xflat (mult_ne_exp S) hx).trans
      (accessible_of_inBag (add_ne_exp S) (neg_ne_exp S) hm)
  obtain ⟨L, -, hL, rfl⟩ := (h.isPoly hu).monos m hm
  rw [ExpRing.xflat_encode_rAtoms hL] at hx
  exact ⟨T.subtermNormal _ _ hu (isSubterm_of_accessible hacc), (hL a hx).2, hacc⟩

/-- **A sum at an accessible position of the normal form of a ring operation** is a sub-sum of
it, with monomials among its own, or lies in an atom of a monomial of an argument's normal
form. -/
theorem accessible_norm_ring (h : FullCarrier T S) {g : Sig.FunSym} {args : List Sig.GTerm}
    (hg : (g = S.add ∨ g = S.mult) ∧ args.length = 2 ∨ g = S.neg ∧ args.length = 1)
    {u : Sig.GTerm} (hu : IsSumOrNeg S.add S.neg u)
    (ha : Accessible S.exp u (T.normTerm (.func g args))) :
    SubSum S.add S.neg u (T.normTerm (.func g args)) ∧
        monomials S.toRing u ⊆ monomials S.toRing (T.normTerm (.func g args)) ∨
      ∃ x ∈ args, ∃ e ∈ monomials S.toRing (T.normTerm x), ∃ c ∈ e.support,
        Accessible S.exp u c := by
  rcases accessible_sum_cases (add_ne_exp S) (neg_ne_exp S) (mult_ne_exp S)
    (h.isPoly (T.normTerm_idempotent _)) hu ha with hs | ⟨e, he, c, hc, huc⟩
  · exact .inl hs
  · obtain ⟨x, hx, e', he', hc'⟩ := support_norm_ring h.toRing.ring hg he hc
    exact .inr ⟨x, hx, e', he', c, hc', huc⟩

/-- **A sum at an accessible position of the normal form of `exp(b, e)`** lies in `b`'s. -/
theorem accessible_norm_exp (h : FullCarrier T S) {b e u : Sig.GTerm}
    (hu : IsSumOrNeg S.add S.neg u) (ha : Accessible S.exp u (T.normTerm (.func S.exp [b, e]))) :
    Accessible S.exp u (T.normTerm b) := by
  have hn : T.normTerm (.func S.exp [b, e]) = expTop S (T.normTerm b) (T.normTerm e) := by
    rw [T.normFunc_congr S.exp [b, e] [T.normTerm b, T.normTerm e]
      (by simp [T.normTerm_idempotent]),
      h.normTerm_mod (.inr (.inl rfl)) (by simp [T.normTerm_idempotent]), top_exp]
  rw [hn, expTop] at ha
  split_ifs at ha with h0
  · exact absurd ha (not_accessible_nullary hu.ne_nullary)
  obtain ⟨c, hc, huc⟩ :=
    accessible_encode_cases S.gmult_ne_exp (hu.not_isApp S.gmult_ne_add) hu.ne_nullary ha
  have hc' : c ∈ (xflat S.gmult S.neutral (T.normTerm b)).map
      (fun c => DHRing.expTop S.toDHRing c (T.normTerm e)) := by
    simpa using mem_insertAll.mp hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
  rw [DHRing.expTop, ite_eq_right h0] at huc
  exact (accessible_expTop (hu.not_isApp (DHRing.Symbols.exp_ne_add S.toDHRing))
    hu.ne_nullary huc).trans (accessible_of_mem_xflat S.gmult_ne_exp hc₀)

/-- **A sum at an accessible position of the normal form of `gmult(a, b)`** lies in `a`'s or
`b`'s. -/
theorem accessible_norm_gmult (h : FullCarrier T S) {a b u : Sig.GTerm}
    (hu : IsSumOrNeg S.add S.neg u)
    (ha : Accessible S.exp u (T.normTerm (.func S.gmult [a, b]))) :
    Accessible S.exp u (T.normTerm a) ∨ Accessible S.exp u (T.normTerm b) := by
  have hn : T.normTerm (.func S.gmult [a, b]) = gmultTop S (T.normTerm a) (T.normTerm b) := by
    rw [T.normFunc_congr S.gmult [a, b] [T.normTerm a, T.normTerm b]
      (by simp [T.normTerm_idempotent]),
      h.normTerm_mod (.inr (.inr (.inr rfl))) (by simp [T.normTerm_idempotent]), top_gmult]
  rw [hn, gmultTop] at ha
  obtain ⟨c, hc, huc⟩ :=
    accessible_encode_cases S.gmult_ne_exp (hu.not_isApp S.gmult_ne_add) hu.ne_nullary ha
  have hc' : c ∈ (xflat S.gmult S.neutral (T.normTerm b)).foldr (ins S)
      (xflat S.gmult S.neutral (T.normTerm a)) := by
    simpa using mem_insertAll.mp hc
  refine mem_foldr_ins (P := fun w => Accessible S.exp u w →
      Accessible S.exp u (T.normTerm a) ∨ Accessible S.exp u (T.normTerm b))
    (fun g s hg hmk => hg (accessible_mkF_fbase
      (hu.not_isApp (DHRing.Symbols.exp_ne_add S.toDHRing)) hmk))
    (fun w hw huw => .inl (huw.trans (accessible_of_mem_xflat S.gmult_ne_exp hw)))
    (fun w hw huw => .inr (huw.trans (accessible_of_mem_xflat S.gmult_ne_exp hw))) c hc' huc

/-- **A sum at an accessible position of the normal form of an application of a symbol outside
the module** lies in an argument's, in the carrier of a model over the module: a destructor
returns a term at an accessible position of an argument's normal form, or a public constant. -/
theorem accessible_norm_layer {D : DestructorRules Sig.toGTermSignature}
    {hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)} {f : Sig.FunSym}
    (hf : ¬ ModSym S f) {args : List Sig.GTerm} {u : Sig.GTerm} (hu : IsSumOrNeg S.add S.neg u)
    (ha : Accessible S.exp u ((NormalizedEquationalTheory.carrier S D hd).normTerm (.func f args))) :
    ∃ x ∈ args, Accessible S.exp u ((NormalizedEquationalTheory.carrier S D hd).normTerm x) := by
  have hn : (NormalizedEquationalTheory.carrier S D hd).normTerm (.func f args) =
      destrTop (NormalizedEquationalTheory.rtheory S) D f
        (args.map (NormalizedEquationalTheory.carrier S D hd).normTerm) := by
    show norm (destrTop (NormalizedEquationalTheory.rtheory S) D) _ = _
    rw [norm_func]
    rfl
  rw [hn] at ha
  have hadd : f ≠ S.add := fun h => hf (.inl (.inl h))
  have hneg : f ≠ S.neg := fun h => hf (.inl (.inr (.inl h)))
  have hexp : f ≠ S.exp := fun h => hf (.inr (.inl h))
  have hkeep : ∀ bs, (NormalizedEquationalTheory.rtheory S).top f bs = .func f bs := by
    intro bs
    have hf' := hf
    simp only [ModSym, RingSym, not_or] at hf'
    exact (top_eq_off S f bs (fun h => hf'.2.2.2 h.1)).symm.trans
      (top_id S f bs (by tauto) (by tauto))
  have hfunc : Accessible S.exp u
      (.func f (args.map (NormalizedEquationalTheory.carrier S D hd).normTerm)) →
      ∃ x ∈ args, Accessible S.exp u ((NormalizedEquationalTheory.carrier S D hd).normTerm x) := by
    intro h
    rcases accessible_func h with he | ⟨y, hy, huy⟩
    · exfalso
      rcases hu with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · exact hadd (GTerm.func.inj he).1.symm
      · exact hneg (GTerm.func.inj he).1.symm
    · rw [accArgs_of_ne hexp] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨x, hx, huy⟩
  cases hr : D.ruleFor f with
  | none =>
      rw [destrTop_of_none _ D hr, hkeep] at ha
      exact hfunc ha
  | some r =>
      obtain ⟨hmem, -⟩ := D.ruleFor_some hr
      cases hm : dmatchList r.args (args.map (NormalizedEquationalTheory.carrier S D hd).normTerm)
        [] with
      | none =>
          rw [destrTop_of_nomatch _ D hr hm, hkeep] at ha
          exact hfunc ha
      | some σ =>
          rw [destrTop_of_match _ D hr hm] at ha
          rcases D.rhs_cases hmem with ⟨x, hrhs, p, hp, hx⟩ | hg
          · have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
            rw [hrhs, GTermPattern.eval_metaVar] at ha
            have hpm : p.eval (DBind.toVal σ) ∈
                args.map (NormalizedEquationalTheory.carrier S D hd).normTerm :=
              hargs ▸ List.mem_map_of_mem hp
            obtain ⟨y, hy, hye⟩ := List.mem_map.mp hpm
            have hop : (NormalizedEquationalTheory.rtheory S).isOpaque S.exp = false :=
              (table_overAll S).inTheory S.exp (.inr (.inl rfl))
            refine ⟨y, hy, ?_⟩
            rw [hye]
            exact ha.trans (DHGroup.accessible_eval_of_mem_metas hop _
              (patConstructorList_iff.mp (hd.args_constructor r hmem) p hp) hx)
          · rcases GRewriteRule.publicGround_cases hg with ⟨s, hs⟩ | ⟨c, hc⟩
            · rw [hs] at ha
              exact absurd ha (hu.not_accessible_const s)
            · rw [hc] at ha
              exact absurd ha (not_accessible_nullary hu.ne_nullary)

/-- `mult` is associative-commutative in the carrier of a model over the module. -/
theorem mult_mem_commutative (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)) :
    S.mult ∈ (NormalizedEquationalTheory.carrier S D hd).commutative := by
  show S.mult ∈ (acSpec S).decls.map (·.head)
  simp [acSpec]

end Module

end Tamalean.Metatheory.Theories.DHModule
