module

import Tamalean.Metatheory.Theories.ExpRing.ZMod
import all Tamalean.Test.Theories.ExpRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The exponent ring against `ZMod q`: each statement on a concrete pair

The terms and symbols of `Tamalean/Test/Theories/ExpRing.lean`, imported with their definitions
(`import all`); nothing here is exported.  The values are computed by `simp` and `ring`; the normal
forms, the bound (`Bounded`) and the non-identities by the kernel (`decide +kernel`).

* Soundness: `(x + y)(x + y)` and `x x + 2 x y + y y` are equal modulo the ring, so they take the
  same value in every commutative ring.
* Faithfulness, for all primes: the same identity, from the values in every `ZMod q`.
* Faithfulness for one prime: the same identity, from the values in `ZMod 5` and the bound.
* The bound is needed: `5·x` and `zero` take the same value in `ZMod 5` (coefficient 5), and so do
  `x^5` and `x` (degree 5); neither pair is equal modulo the ring, and neither meets the bound.
* Schwartz–Zippel: `x y` and `zero` collide on at most 2/5 of the assignments of `x` and `y` in
  `ZMod 5` (`x y = 0` exactly when `x = 0` or `y = 0`: 9 of the 25).
-/

open Tamalean.Spec

namespace Tamalean.Test.Theories.ExpRingZMod

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.ExpRing
  Tamalean.Engine.Theories.ExpRing
open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Test.Theories.ExpRing (T syms x y add mul zero square not_eqs_of_norm)
open Tamalean.Engine.Theories.DHGroup (gflat)
open Tamalean.Engine.Theories.Xor (xflat)

section Values

variable {R : Type*} [CommRing R] (ρ : T → R)

@[simp] theorem interp_add' (a b : T) :
    interp syms ρ (add a b) = interp syms ρ a + interp syms ρ b :=
  interp_add ρ a b

@[simp] theorem interp_mul' (a b : T) :
    interp syms ρ (mul a b) = interp syms ρ a * interp syms ρ b :=
  interp_mult ρ a b

@[simp] theorem interp_zero' : interp syms ρ zero = 0 := interp_zero ρ

@[simp] theorem interp_x : interp syms ρ x = ρ x := rfl

@[simp] theorem interp_y : interp syms ρ y = ρ y := rfl

end Values

/-- `(x + y)(x + y)`. -/
abbrev sqr : T := mul (add x y) (add x y)

/-- `x x + (x y + y x) + y y`. -/
abbrev expanded : T := add (add (mul x x) (add (mul x y) (mul y x))) (mul y y)

/-! ## Soundness -/

/-- **Soundness**: an identity modulo the ring holds in every commutative ring. -/
theorem sqr_values {R : Type*} [CommRing R] (ρ : T → R) :
    interp syms ρ sqr = interp syms ρ expanded :=
  interp_eq_of_eqs square ρ

/-- In particular in `ZMod 7`, at `x = 3`, `y = 5`: both sides are `64 = 1`. -/
example : interp syms (fun v => if v = x then (3 : ZMod 7) else 5) expanded = 1 := by
  rw [← sqr_values]
  simp [x, y]
  decide

/-! ## Faithfulness, for all primes -/

/-- **Faithfulness, for all primes**: the identity follows from the values in every `ZMod q`. -/
theorem sqr_of_all_primes : EquationalEq (eqs syms) sqr expanded :=
  eqs_of_zmod_forall_prime 0 fun _ _ _ ρ => by
    simp
    ring

/-! ## Faithfulness for one prime, with the bound -/

/-- Both sides meet the bound for `q = 5`: coefficients at most 2, degrees at most 2. -/
theorem sqr_bounded : Bounded syms 5 sqr ∧ Bounded syms 5 expanded := by decide +kernel

/-- **Faithfulness for one prime**: the identity follows from the values in `ZMod 5`. -/
theorem sqr_of_mod_five : EquationalEq (eqs syms) sqr expanded :=
  eqs_of_zmod_of_bounded Nat.prime_five sqr_bounded.1 sqr_bounded.2 fun ρ => by
    simp
    ring

/-! ## The bound is needed -/

/-- `5·x`, as five copies of `x`. -/
abbrev fiveX : T := add x (add x (add x (add x x)))

/-- `x^5`, as a product of five copies of `x`. -/
abbrev x5 : T := mul x (mul x (mul x (mul x x)))

/-- `5·x` and `zero` take the same value in `ZMod 5`. -/
theorem fiveX_mod_five (ρ : T → ZMod 5) : interp syms ρ fiveX = interp syms ρ zero := by
  have h5 : (5 : ZMod 5) = 0 := rfl
  simp
  linear_combination ρ x * h5

/-- `x^5` and `x` take the same value in `ZMod 5` (Fermat). -/
theorem x5_mod_five (ρ : T → ZMod 5) : interp syms ρ x5 = interp syms ρ x := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := ZMod.pow_card (ρ x)
  simp
  linear_combination h

theorem fiveX_ne : ¬ EquationalEq (eqs syms) fiveX zero := not_eqs_of_norm (by decide +kernel)

theorem x5_ne : ¬ EquationalEq (eqs syms) x5 x := not_eqs_of_norm (by decide +kernel)

/-- `5·x` breaks the coefficient bound, `x^5` the degree bound. -/
theorem not_bounded : ¬ Bounded syms 5 fiveX ∧ ¬ Bounded syms 5 x5 := by decide +kernel

/-- **Without the bound, the values in one `ZMod q` do not decide equality modulo the ring.** -/
theorem not_faithful_mod_five :
    ¬ ∀ s t : T, (∀ ρ : T → ZMod 5, interp syms ρ s = interp syms ρ t) →
      EquationalEq (eqs syms) s t :=
  fun h => fiveX_ne (h _ _ fiveX_mod_five)

/-! ## Schwartz–Zippel -/

/-- `x y`. -/
abbrev xy : T := mul x y

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Schwartz–Zippel**: `x y` and `zero` take the same value on at most 2/5 of the 25 assignments
of `x` and `y` in `ZMod 5`. -/
theorem xy_collide :
    ((Finset.univ.filter fun v : Fin 2 → ZMod 5 =>
        interp syms (Function.extend ![x, y] v 0) xy =
          interp syms (Function.extend ![x, y] v 0) zero).card : ℚ≥0) / (5 : ℚ≥0) ^ 2 ≤
      ((poly syms xy - poly syms zero).totalDegree : ℚ≥0) / 5 := by
  have hb : Bounded syms 5 xy ∧ Bounded syms 5 zero := by decide +kernel
  have hatoms : ∀ m ∈ (gflat syms.add syms.neg syms.zero (ringNorm syms xy)).1 ++
      (gflat syms.add syms.neg syms.zero (ringNorm syms xy)).2,
      ∀ v ∈ xflat syms.mult syms.one m, v = x ∨ v = y := by decide +kernel
  have hzero : poly syms zero = 0 := den_norm_zero
  refine card_collide_le (not_eqs_of_norm (by decide +kernel)) ?_ ![x, y] (by decide)
    (fun v hv => ?_)
  · exact coeff_sub_lt (coeff_poly_of_bounded (by decide) hb.1)
      (coeff_poly_of_bounded (by decide) hb.2)
  · rw [hzero, sub_zero] at hv
    obtain ⟨m, hm, hvm⟩ := mem_vars_poly hv
    rcases hatoms m hm v hvm with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The total degree of `x y` is 2. -/
example : (poly syms xy - poly syms zero).totalDegree = 2 := by
  have hzero : poly syms zero = 0 := den_norm_zero
  have hxy : poly syms xy = MvPolynomial.X x * MvPolynomial.X y := by
    rw [poly, ringNorm, show xy = .func syms.mult [x, y] from rfl, den_norm_mult]
    exact congrArg₂ (· * ·) (poly_fresh 0) (poly_fresh 1)
  rw [hzero, sub_zero, hxy, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    mul_one, MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_add_index' (fun _ => rfl)
      (fun _ _ _ => rfl)]
  simp

end Tamalean.Test.Theories.ExpRingZMod
