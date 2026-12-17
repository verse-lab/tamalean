module

public import Tamalean.Metatheory.Theories.ExpRing.Polynomial
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Combinatorics.Nullstellensatz
import Tamalean.Metatheory.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The exponent ring against `ZMod q`: sound in every commutative ring, faithful for primes

The exponent ring's terms read as values in a commutative ring `R`, and how that reading relates
to equality modulo the ring's equations (`eqs S`).

**The reading** (`interp S ρ t`).  `add`, `neg`, `zero`, `mult` and `one` are `+`, `-`, `0`, `*`
and `1` of `R`, at their arities (binary, unary, 0-ary).  Every other term is an **atom**, as for
the normalizer: a name, or an application of any other symbol, or of a ring symbol at another
arity.  An assignment `ρ : GTerm TSig → R` gives each atom a value, and an atom is read through its
normal form, `ρ (ringNorm S t)`: atoms equal modulo the ring, such as `h(x + y)` and `h(y + x)`,
get the same value.  Terms are untyped, so an atom may be a pair, a hash or a ring term under any
other symbol; it is a variable of the polynomial all the same.

A term's value is its normal form's polynomial (`den`, `Polynomial.lean`) evaluated at `ρ`
(`interp_eq_aeval`).  From that and `eqs_iff_den`:

* **Soundness** (`interp_eq_of_eqs`): terms equal modulo the ring have the same value in every
  commutative ring under every assignment, in particular in every `ZMod q`.
* **Faithfulness, for all primes** (`eqs_of_zmod_infinite`, `eqs_of_zmod_forall_prime`): terms
  with the same value in `ZMod q` under every assignment, for infinitely many primes `q` (for
  instance for all primes, or all primes above a bound), are equal modulo the ring.  Hence
  `eqs_iff_zmod`: equality modulo the ring is equality in `ZMod q` for every prime `q`.
* **Faithfulness for one prime, with a bound** (`eqs_of_zmod`, `eqs_of_zmod_of_le`,
  `eqs_of_zmod_of_bounded`): terms with the same value in `ZMod q` under every assignment are equal
  modulo the ring when their polynomials' coefficients are below `q/2` in absolute value and every
  atom's degree is below `q`.  `Bounded S q t` checks this bound on the normal form, so `decide`
  discharges it for a concrete term.  Both parts of the bound are needed: `q·x` and `zero` are
  equal in `ZMod q` (coefficient `q`), and so are `x^q` and `x` (Fermat, degree `q`), and neither
  pair is equal modulo the ring (`Tamalean/Test/Theories/ExpRingZMod.lean`).
* **Schwartz–Zippel** (`card_collide_le`): when the bound's coefficient part holds and the terms
  are not equal modulo the ring, a uniformly random assignment of `n` atoms that cover the terms'
  atoms gives them the same value with probability at most (total degree) / `q`.

The faithfulness proofs reduce the difference of the two polynomials modulo `q`: the coefficient
bound keeps it nonzero, and a nonzero polynomial over `ZMod q` whose degree in every variable is
below `q` has a non-root (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`, in Mathlib's
combinatorial Nullstellensatz).

**Not proved here.**  Group elements and exponentiation (`exp(g, p)` in a cyclic group of order
`q`) are not part of the exponent ring; their reading comes with the theory that adds them.  The
statements are about all terms, untyped, with atoms as variables; nothing here checks sorts.

Importing this module puts Mathlib's `MvPolynomial` notation in scope, among it the token `~r`
(`List.IsRotated`), which breaks a fresh name `~r…` in the embedded Tamarin syntax.  So the root
`Tamalean.Metatheory.Theories.ExpRing` imports this module privately, as `NormalizeSpec.lean` does
`Polynomial.lean`.
-/

namespace Tamalean.Metatheory.Theories.ExpRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing

open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Engine.Theories.DHGroup (SBag gflat)
open Tamalean.Metatheory.Theories.DHGroup (gcoef InBag IsGAtom)
open MvPolynomial

variable {TSig : GTermSignature}

/-! ## §1  The reading in a commutative ring -/

section Interp

variable (S : Symbols TSig) {R : Type*} [CommRing R]

/-- **The value of a term in a commutative ring `R`** under an assignment `ρ` of the atoms: the
five symbols at their arities are the ring operations, and every other term is an atom, which
reads as `ρ` of its normal form. -/
def interp (ρ : GTerm TSig → R) : GTerm TSig → R
  | .func f [a, b] =>
      if f = S.add then interp ρ a + interp ρ b
      else if f = S.mult then interp ρ a * interp ρ b
      else ρ (ringNorm S (.func f [a, b]))
  | .func f [a] => if f = S.neg then - interp ρ a else ρ (ringNorm S (.func f [a]))
  | .func f [] =>
      if f = S.zero then 0 else if f = S.one then 1 else ρ (ringNorm S (.func f []))
  | t => ρ (ringNorm S t)

/-- **The polynomial of a term**: the denotation of its normal form, an integer polynomial over
the normal forms' atoms. -/
noncomputable def poly (t : GTerm TSig) : MvPolynomial (GTerm TSig) ℤ := den S (ringNorm S t)

variable {S}

/-- An atom of both sums is its own polynomial, a variable. -/
theorem den_atom {v : GTerm TSig} (hg : IsGAtom S.add S.neg S.zero v)
    (ha : ACU.IsAtom S.mult S.one v) : den S v = X v := by
  simp [den, DHGroup.gflat_atom hg, bagD, monoD, expo, ACU.xflat_atom ha,
    Multiset.toFinsupp_singleton, X]

/-- Away from the five symbols at their arities, a normal form is a variable. -/
theorem poly_func_atom {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ ((f = S.add ∨ f = S.mult) ∧ args.length = 2)) (h₂ : ¬ (f = S.neg ∧ args.length = 1))
    (hz : ¬ (f = S.zero ∧ args = [])) (ho : ¬ (f = S.one ∧ args = [])) :
    poly S (.func f args) = X (ringNorm S (.func f args)) := by
  have hn : ringNorm S (.func f args) = .func f (args.map (norm (top S))) := by
    rw [ringNorm, norm_func, top_id S f _ (by simpa using h₁) (by simpa using h₂)]
  rw [poly, hn]
  refine den_atom (DHGroup.isGAtom_func ?_ (by simpa using h₂) (by simpa using hz))
    (ACU.isAtom_func ?_ (by simpa using ho))
  · simpa using fun h h' => h₁ ⟨Or.inl h, h'⟩
  · simpa using fun h h' => h₁ ⟨Or.inr h, h'⟩

theorem poly_fresh (n : Nat) : poly S (.fresh n : GTerm TSig) = X (.fresh n) :=
  den_atom (DHGroup.isGAtom_fresh n) (ACU.isAtom_fresh n)

theorem poly_const (s : String) : poly S (.const s : GTerm TSig) = X (.const s) :=
  den_atom (DHGroup.isGAtom_const s) (ACU.isAtom_const s)

@[simp] theorem interp_add (ρ : GTerm TSig → R) (a b : GTerm TSig) :
    interp S ρ (.func S.add [a, b]) = interp S ρ a + interp S ρ b := by
  simp [interp]

@[simp] theorem interp_mult (ρ : GTerm TSig → R) (a b : GTerm TSig) :
    interp S ρ (.func S.mult [a, b]) = interp S ρ a * interp S ρ b := by
  simp [interp, S.add_ne_mult.symm]

@[simp] theorem interp_neg (ρ : GTerm TSig → R) (a : GTerm TSig) :
    interp S ρ (.func S.neg [a]) = - interp S ρ a := by
  simp [interp]

@[simp] theorem interp_zero (ρ : GTerm TSig → R) : interp S ρ (.func S.zero []) = 0 := by
  simp [interp]

@[simp] theorem interp_one (ρ : GTerm TSig → R) : interp S ρ (.func S.one []) = 1 := by
  simp [interp, S.zero_ne_one.symm]

@[simp] theorem interp_fresh (ρ : GTerm TSig → R) (n : Nat) :
    interp S ρ (.fresh n) = ρ (.fresh n) := rfl

@[simp] theorem interp_const (ρ : GTerm TSig → R) (s : String) :
    interp S ρ (.const s) = ρ (.const s) := rfl

/-- **A term's value is its polynomial, evaluated at the assignment.** -/
theorem interp_eq_aeval (ρ : GTerm TSig → R) (t : GTerm TSig) :
    interp S ρ t = aeval ρ (poly S t) := by
  induction t using GTerm.inductionOn with
  | fresh n => simp [poly_fresh]
  | const s => simp [poly_const]
  | func f args ih =>
      match args, ih with
      | [], _ =>
          by_cases hz : f = S.zero
          · subst hz
            rw [interp_zero, poly, ringNorm, den_norm_zero, map_zero]
          by_cases ho : f = S.one
          · subst ho
            rw [interp_one, poly, ringNorm, den_norm_one, map_one]
          · rw [poly_func_atom (by simp) (by simp) (by simp [hz]) (by simp [ho])]
            simp [interp, hz, ho]
      | [a], ih =>
          by_cases hn : f = S.neg
          · subst hn
            rw [interp_neg, poly, ringNorm, den_norm_neg, map_neg, ih a (by simp)]
            rfl
          · rw [poly_func_atom (by simp) (by simp [hn]) (by simp) (by simp)]
            simp [interp, hn]
      | [a, b], ih =>
          by_cases hadd : f = S.add
          · subst hadd
            rw [interp_add, poly, ringNorm, den_norm_add, map_add, ih a (by simp),
              ih b (by simp)]
            rfl
          by_cases hmul : f = S.mult
          · subst hmul
            rw [interp_mult, poly, ringNorm, den_norm_mult, map_mul, ih a (by simp),
              ih b (by simp)]
            rfl
          · rw [poly_func_atom (by simp [hadd, hmul]) (by simp) (by simp) (by simp)]
            simp [interp, hadd, hmul]
      | a :: b :: c :: rest, _ =>
          rw [poly_func_atom (by simp) (by simp) (by simp) (by simp)]
          simp [interp]

/-- Two terms are equal modulo the ring exactly when their polynomials are equal. -/
theorem eqs_iff_poly (s t : GTerm TSig) : EquationalEq (eqs S) s t ↔ poly S s = poly S t :=
  eqs_iff_den S s t

end Interp

/-! ## §2  Soundness -/

section Sound

variable {S : Symbols TSig}

/-- **Soundness**: terms equal modulo the ring have the same value in every commutative ring,
under every assignment. -/
theorem interp_eq_of_eqs {s t : GTerm TSig} (h : EquationalEq (eqs S) s t) {R : Type*}
    [CommRing R] (ρ : GTerm TSig → R) : interp S ρ s = interp S ρ t := by
  rw [interp_eq_aeval, interp_eq_aeval, (eqs_iff_poly s t).mp h]

/-- **Soundness in `ZMod q`**, for every `q`. -/
theorem interp_zmod_eq_of_eqs {s t : GTerm TSig} (h : EquationalEq (eqs S) s t) (q : ℕ)
    (ρ : GTerm TSig → ZMod q) : interp S ρ s = interp S ρ t :=
  interp_eq_of_eqs h ρ

end Sound

/-! ## §3  Polynomials over `ZMod q` -/

section Zero

variable {σ : Type*}

/-- Reducing the coefficients does not raise the degree in a variable. -/
theorem degreeOf_map_le {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B)
    (P : MvPolynomial σ A) (i : σ) : (map φ P).degreeOf i ≤ P.degreeOf i := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le i degrees_map_le

/-- **A polynomial over a finite field that vanishes everywhere, with degree below the field's size
in every variable, is zero**: Mathlib's statement for finitely many variables, through a renaming
of the variables it uses. -/
theorem eq_zero_of_eval_eq_zero {K : Type*} [Field K] [Fintype K] {P : MvPolynomial σ K}
    (hd : ∀ i, P.degreeOf i < Fintype.card K) (h : ∀ x : σ → K, eval x P = 0) : P = 0 := by
  obtain ⟨n, f, hf, P, rfl⟩ := exists_fin_rename P
  suffices P = 0 by rw [this, map_zero]
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ) (fun i => ?_)
    (fun x _ => ?_)
  · rw [Finset.card_univ, ← degreeOf_rename_of_injective hf]
    exact hd (f i)
  · have hx := h (Function.extend f x 0)
    rwa [eval_rename, Function.extend_comp hf] at hx

/-- An integer polynomial with coefficients below `q` in absolute value is zero when it is zero
modulo `q`. -/
theorem eq_zero_of_map_eq_zero {q : ℕ} {P : MvPolynomial σ ℤ} (hc : ∀ e, |P.coeff e| < q)
    (h : map (Int.castRingHom (ZMod q)) P = 0) : P = 0 := by
  ext e
  have he := congrArg (fun p => p.coeff e) h
  simp only [coeff_map, eq_intCast] at he
  rw [show (0 : MvPolynomial σ (ZMod q)).coeff e = 0 from rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  simpa using Int.eq_zero_of_abs_lt_dvd he (hc e)

/-- An integer polynomial's value in `ZMod q` is its reduction's. -/
theorem aeval_eq_eval_map {q : ℕ} (P : MvPolynomial σ ℤ) (x : σ → ZMod q) :
    aeval x P = eval x (map (Int.castRingHom (ZMod q)) P) := by
  rw [eval_map, aeval_def]
  rfl

/-- **An integer polynomial that vanishes everywhere on `ZMod q`, `q` prime, is zero** when its
coefficients are below `q` in absolute value and its degree in every variable is below `q`. -/
theorem eq_zero_of_aeval_zmod {q : ℕ} (hq : q.Prime) {P : MvPolynomial σ ℤ}
    (hc : ∀ e, |P.coeff e| < q) (hd : ∀ i, P.degreeOf i < q)
    (h : ∀ x : σ → ZMod q, aeval x P = 0) : P = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  refine eq_zero_of_map_eq_zero hc (eq_zero_of_eval_eq_zero (fun i => ?_) (fun x => ?_))
  · rw [ZMod.card q]
    exact lt_of_le_of_lt (degreeOf_map_le _ P i) (hd i)
  · rw [← aeval_eq_eval_map, h x]

/-- **An integer polynomial that vanishes everywhere on `ZMod q`, for primes `q` above every
bound, is zero**: the primes above its largest coefficient and its total degree suffice. -/
theorem eq_zero_of_aeval_zmod_infinite {P : MvPolynomial σ ℤ}
    (h : ∀ N : ℕ, ∃ q, N ≤ q ∧ q.Prime ∧ ∀ x : σ → ZMod q, aeval x P = 0) : P = 0 := by
  obtain ⟨q, hN, hq, hx⟩ :=
    h (P.totalDegree + (P.support.sup fun e => (P.coeff e).natAbs) + 1)
  refine eq_zero_of_aeval_zmod hq (fun e => ?_) (fun i => ?_) hx
  · have hle : (P.coeff e).natAbs ≤ P.support.sup fun e => (P.coeff e).natAbs := by
      by_cases he : e ∈ P.support
      · exact Finset.le_sup (f := fun e => (P.coeff e).natAbs) he
      · rw [notMem_support_iff.mp he]
        simp
    rw [Int.abs_eq_natAbs]
    omega
  · have := degreeOf_le_totalDegree P i
    omega

/-- Reducing the coefficients does not raise the total degree. -/
theorem totalDegree_map_le {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B)
    (P : MvPolynomial σ A) : (map φ P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset φ P)

/-- An injective renaming of the variables keeps the total degree. -/
theorem totalDegree_rename_of_injective {A τ : Type*} [CommSemiring A] {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ A) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  simp only [totalDegree, support_rename_of_injective hf, Finset.sup_image]
  congr 1
  funext d
  simp [Finsupp.sum_mapDomain_index]

end Zero

/-! ## §4  Faithfulness -/

section Faithful

variable {S : Symbols TSig}

/-- **Faithfulness for one prime `q`**: terms with the same value in `ZMod q` under every
assignment are equal modulo the ring, when the difference of their polynomials has coefficients
below `q` in absolute value and degree below `q` in every atom. -/
theorem eqs_of_zmod {q : ℕ} (hq : q.Prime) {s t : GTerm TSig}
    (hc : ∀ e, |(poly S s - poly S t).coeff e| < q)
    (hd : ∀ i, (poly S s - poly S t).degreeOf i < q)
    (h : ∀ ρ : GTerm TSig → ZMod q, interp S ρ s = interp S ρ t) :
    EquationalEq (eqs S) s t := by
  rw [eqs_iff_poly, ← sub_eq_zero]
  refine eq_zero_of_aeval_zmod hq hc hd (fun x => ?_)
  rw [map_sub, ← interp_eq_aeval, ← interp_eq_aeval, h, sub_self]

/-- Coefficients below `q/2` in absolute value differ by less than `q`. -/
theorem coeff_sub_lt {q : ℕ} {P Q : MvPolynomial (GTerm TSig) ℤ} (hP : ∀ e, 2 * |P.coeff e| < q)
    (hQ : ∀ e, 2 * |Q.coeff e| < q) (e : GTerm TSig →₀ ℕ) : |(P - Q).coeff e| < q := by
  have h₁ := hP e
  have h₂ := hQ e
  rw [AddMonoidAlgebra.coeff_sub_apply]
  have := abs_sub (P.coeff e) (Q.coeff e)
  omega

/-- **Faithfulness for one prime `q`, with the bound on each term**: coefficients below `q/2` in
absolute value, degree below `q` in every atom. -/
theorem eqs_of_zmod_of_le {q : ℕ} (hq : q.Prime) {s t : GTerm TSig}
    (hcs : ∀ e, 2 * |(poly S s).coeff e| < q) (hct : ∀ e, 2 * |(poly S t).coeff e| < q)
    (hds : ∀ i, (poly S s).degreeOf i < q) (hdt : ∀ i, (poly S t).degreeOf i < q)
    (h : ∀ ρ : GTerm TSig → ZMod q, interp S ρ s = interp S ρ t) :
    EquationalEq (eqs S) s t := by
  refine eqs_of_zmod hq (coeff_sub_lt hcs hct) (fun i => ?_) h
  exact lt_of_le_of_lt (degreeOf_sub_le i _ _) (max_lt (hds i) (hdt i))

/-- **Faithfulness for infinitely many primes**: terms with the same value in `ZMod q` under every
assignment, for primes `q` above every bound, are equal modulo the ring.  The primes above the
largest coefficient and the total degree of the difference suffice. -/
theorem eqs_of_zmod_infinite {s t : GTerm TSig}
    (h : ∀ N : ℕ, ∃ q, N ≤ q ∧ q.Prime ∧
      ∀ ρ : GTerm TSig → ZMod q, interp S ρ s = interp S ρ t) :
    EquationalEq (eqs S) s t := by
  rw [eqs_iff_poly, ← sub_eq_zero]
  refine eq_zero_of_aeval_zmod_infinite fun N => ?_
  obtain ⟨q, hN, hq, hqst⟩ := h N
  exact ⟨q, hN, hq, fun x => by rw [map_sub, ← interp_eq_aeval, ← interp_eq_aeval, hqst, sub_self]⟩

/-- **Faithfulness for all primes from a bound on.** -/
theorem eqs_of_zmod_forall_prime (B : ℕ) {s t : GTerm TSig}
    (h : ∀ q, B ≤ q → q.Prime → ∀ ρ : GTerm TSig → ZMod q, interp S ρ s = interp S ρ t) :
    EquationalEq (eqs S) s t := by
  refine eqs_of_zmod_infinite (fun N => ?_)
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max N B)
  exact ⟨q, le_of_max_le_left hq, hp, h q (le_of_max_le_right hq) hp⟩

/-- **Equality modulo the ring is equality in `ZMod q`, for every prime `q`.** -/
theorem eqs_iff_zmod (s t : GTerm TSig) :
    EquationalEq (eqs S) s t ↔
      ∀ q, q.Prime → ∀ ρ : GTerm TSig → ZMod q, interp S ρ s = interp S ρ t :=
  ⟨fun h _ _ ρ => interp_eq_of_eqs h ρ, fun h => eqs_of_zmod_forall_prime 0 (fun q _ => h q)⟩

end Faithful

/-! ## §5  The bound, checked on the normal form -/

section Bounded

variable (S : Symbols TSig)

/-- The bound of `eqs_of_zmod_of_le` on a signed bag of monomials: every monomial's coefficient
`c` has `2|c| < q`, and every atom occurs fewer than `q` times in it. -/
def BagBounded (q : ℕ) (X : SBag TSig) : Prop :=
  ∀ m ∈ X.1 ++ X.2, 2 * (gcoef m X).natAbs < q ∧
    ∀ v ∈ xflat S.mult S.one m, (xflat S.mult S.one m).count v < q

instance (q : ℕ) (X : SBag TSig) : Decidable (BagBounded S q X) :=
  inferInstanceAs (Decidable (∀ m ∈ X.1 ++ X.2, _ ∧ _))

/-- **The bound of `eqs_of_zmod_of_le`, checked on the normal form** of `t`: on its signed bag of
monomials.  Decidable, so `decide` discharges it for a concrete term. -/
def Bounded (q : ℕ) (t : GTerm TSig) : Prop :=
  BagBounded S q (gflat S.add S.neg S.zero (ringNorm S t))

instance (q : ℕ) (t : GTerm TSig) : Decidable (Bounded S q t) :=
  inferInstanceAs (Decidable (BagBounded S q _))

variable {S}

theorem coeff_bagD_of_bounded {nm : NormConstructor TSig} {q : ℕ} (hq : 0 < q) {X : SBag TSig}
    (hX : ∀ m, InBag m X → IsMono S nm m) (hb : BagBounded S q X) (e : GTerm TSig →₀ ℕ) :
    2 * |(bagD S X).coeff e| < q := by
  by_cases he : ∃ m ∈ X.1 ++ X.2, expo S m = e
  · obtain ⟨m, hm, rfl⟩ := he
    rw [coeff_bagD hX (hX m (List.mem_append.mp hm)), Int.abs_eq_natAbs]
    have := (hb m hm).1
    omega
  · have h0 : ∀ L : List (GTerm TSig), (∀ m ∈ L, m ∈ X.1 ++ X.2) →
        L.countP (fun n => decide (expo S n = e)) = 0 := by
      intro L hL
      rw [List.countP_eq_zero]
      intro m hm
      simpa using fun h => he ⟨m, hL m hm, h⟩
    simp only [bagD, AddMonoidAlgebra.coeff_sub_apply, coeff_sum_monoD,
      h0 X.1 (fun m hm => List.mem_append_left _ hm),
      h0 X.2 (fun m hm => List.mem_append_right _ hm)]
    simpa using hq

theorem degreeOf_sum_monoD_lt {q : ℕ} (hq : 0 < q) (i : GTerm TSig) :
    ∀ L : List (GTerm TSig), (∀ m ∈ L, (monoD S m).degreeOf i < q) →
      ((L.map (monoD S)).sum).degreeOf i < q
  | [], _ => by simpa using hq
  | m :: L, hL => by
      rw [List.map_cons, List.sum_cons]
      exact lt_of_le_of_lt (degreeOf_add_le i _ _) (max_lt (hL m (by simp))
        (degreeOf_sum_monoD_lt hq i L (fun n hn => hL n (by simp [hn]))))

theorem degreeOf_bagD_of_bounded {q : ℕ} (hq : 0 < q) {X : SBag TSig} (hb : BagBounded S q X)
    (i : GTerm TSig) : (bagD S X).degreeOf i < q := by
  have hm : ∀ m ∈ X.1 ++ X.2, (monoD S m).degreeOf i < q := by
    intro m hm
    classical
    rw [monoD, degreeOf_monomial_eq _ _ one_ne_zero, expo, Multiset.toFinsupp_apply,
      Multiset.coe_count]
    by_cases hi : i ∈ xflat S.mult S.one m
    · exact (hb m hm).2 i hi
    · rw [List.count_eq_zero_of_not_mem hi]
      exact hq
  rw [bagD]
  exact lt_of_le_of_lt (degreeOf_sub_le i _ _)
    (max_lt (degreeOf_sum_monoD_lt hq i X.1 (fun m h => hm m (List.mem_append_left _ h)))
      (degreeOf_sum_monoD_lt hq i X.2 (fun m h => hm m (List.mem_append_right _ h))))

/-- The atoms of a signed bag's polynomial are atoms of its monomials. -/
theorem mem_vars_bagD {X : SBag TSig} {v : GTerm TSig} (hv : v ∈ (bagD S X).vars) :
    ∃ m ∈ X.1 ++ X.2, v ∈ xflat S.mult S.one m := by
  classical
  have hsum : ∀ L : List (GTerm TSig), v ∈ ((L.map (monoD S)).sum).vars →
      ∃ m ∈ L, v ∈ xflat S.mult S.one m := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih =>
        intro h
        rw [List.map_cons, List.sum_cons] at h
        rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h | h
        · rw [monoD, vars_monomial one_ne_zero, expo, Multiset.toFinsupp_support] at h
          exact ⟨m, by simp, by simpa using h⟩
        · obtain ⟨n, hn, hvn⟩ := ih h
          exact ⟨n, by simp [hn], hvn⟩
  rw [bagD] at hv
  rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h | h
  · obtain ⟨m, hm, hvm⟩ := hsum X.1 h
    exact ⟨m, List.mem_append_left _ hm, hvm⟩
  · obtain ⟨m, hm, hvm⟩ := hsum X.2 h
    exact ⟨m, List.mem_append_right _ hm, hvm⟩

/-- The atoms of a term's polynomial are atoms of its normal form's monomials. -/
theorem mem_vars_poly {t v : GTerm TSig} (hv : v ∈ (poly S t).vars) :
    ∃ m ∈ (gflat S.add S.neg S.zero (ringNorm S t)).1 ++
      (gflat S.add S.neg S.zero (ringNorm S t)).2, v ∈ xflat S.mult S.one m :=
  mem_vars_bagD hv

theorem coeff_poly_of_bounded {q : ℕ} (hq : 0 < q) {t : GTerm TSig} (hb : Bounded S q t)
    (e : GTerm TSig →₀ ℕ) : 2 * |(poly S t).coeff e| < q :=
  coeff_bagD_of_bounded hq (isPoly_norm t).monos hb e

theorem degreeOf_poly_of_bounded {q : ℕ} (hq : 0 < q) {t : GTerm TSig} (hb : Bounded S q t)
    (i : GTerm TSig) : (poly S t).degreeOf i < q :=
  degreeOf_bagD_of_bounded hq hb i

/-- **Faithfulness for one prime `q`, with the bound checked on the normal forms.** -/
theorem eqs_of_zmod_of_bounded {q : ℕ} (hq : q.Prime) {s t : GTerm TSig}
    (hs : Bounded S q s) (ht : Bounded S q t)
    (h : ∀ ρ : GTerm TSig → ZMod q, interp S ρ s = interp S ρ t) :
    EquationalEq (eqs S) s t :=
  eqs_of_zmod_of_le hq (coeff_poly_of_bounded hq.pos hs) (coeff_poly_of_bounded hq.pos ht)
    (degreeOf_poly_of_bounded hq.pos hs) (degreeOf_poly_of_bounded hq.pos ht) h

end Bounded

/-! ## §6  Schwartz–Zippel -/

section SchwartzZippel

variable {S : Symbols TSig}

/-- **Schwartz–Zippel**: terms not equal modulo the ring, whose polynomials' difference has
coefficients below `q` in absolute value, take the same value in `ZMod q` on at most a `d / q`
fraction of the assignments, `d` the total degree of the difference.  The assignments are those of
`n` distinct atoms `a` covering the difference's atoms, `x : Fin n → ZMod q`, read as `0` on every
other term. -/
theorem card_collide_le {q : ℕ} [Fact q.Prime] {s t : GTerm TSig}
    (hne : ¬ EquationalEq (eqs S) s t) (hc : ∀ e, |(poly S s - poly S t).coeff e| < q)
    {n : ℕ} (a : Fin n → GTerm TSig) (ha : Function.Injective a)
    (hv : ∀ v ∈ (poly S s - poly S t).vars, v ∈ Set.range a) :
    ((Finset.univ.filter fun x : Fin n → ZMod q =>
        interp S (Function.extend a x 0) s = interp S (Function.extend a x 0) t).card : ℚ≥0) /
        (q : ℚ≥0) ^ n ≤
      ((poly S s - poly S t).totalDegree : ℚ≥0) / q := by
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset_range
    (map (Int.castRingHom (ZMod q)) (poly S s - poly S t)) a ha
    (fun v hv' => hv v (vars_map _ _ hv'))
  have hne' : P' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP'
    exact hne ((eqs_iff_poly s t).mpr (sub_eq_zero.mp (eq_zero_of_map_eq_zero hc hP'.symm)))
  have hset : (Finset.univ.filter fun x : Fin n → ZMod q =>
      interp S (Function.extend a x 0) s = interp S (Function.extend a x 0) t) =
      (Fintype.piFinset fun _ => Finset.univ).filter fun x => eval x P' = 0 := by
    rw [Fintype.piFinset_univ]
    refine Finset.filter_congr (fun x _ => ?_)
    rw [← sub_eq_zero, interp_eq_aeval, interp_eq_aeval, ← map_sub, aeval_eq_eval_map, ← hP',
      eval_rename, Function.extend_comp ha]
  have hsz := schwartz_zippel_totalDegree hne' (Finset.univ : Finset (ZMod q))
  rw [Finset.card_univ, ZMod.card q] at hsz
  rw [hset]
  refine hsz.trans ?_
  have hdeg : P'.totalDegree ≤ (poly S s - poly S t).totalDegree := by
    rw [← totalDegree_rename_of_injective ha P', hP']
    exact totalDegree_map_le _ _
  gcongr

end SchwartzZippel

end Tamalean.Metatheory.Theories.ExpRing
