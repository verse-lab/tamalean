module

import Tamalean.Metatheory.Theories.DHModule.ZMod
import all Tamalean.Test.Theories.DHModule
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The module against `ZMod q`: each statement on a concrete pair

The terms and symbols of `Tamalean/Test/Theories/DHModule.lean`, imported with their definitions
(`import all`); nothing here is exported.  The values are computed by `simp`, `module` and `ring`;
the normal forms and the bound (`Bounded`) by the kernel (`decide +kernel`).

* Soundness: Schnorr's check `g^(r + x*c) = g^r · (g^x)^c` holds in every module over every
  commutative ring, and in particular in `ZMod 7`.
* Soundness, used to separate: `g^x · g^y` and `g^(x*y)` take different values in `ZMod 5`, so they
  are not equal modulo the theory.
* Faithfulness, for all primes: Schnorr's check, from its values in every `ZMod q`.
* Faithfulness for one prime: the same, from its values in `ZMod 5` and the bound.
* The bound is needed: `g^(x^5)` and `g^x` take the same value in `ZMod 5` (Fermat), are not equal
  modulo the theory, and break the bound.
-/

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleZMod

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.DHModule
  Tamalean.Engine.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Test.Theories.DHModule (T syms x y r c g add mul exp gm schnorr
  not_eqs_of_norm)

section Values

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : T → R) (β : T → M)

@[simp] theorem rval_add' (a b : T) : rval syms ρ (add a b) = rval syms ρ a + rval syms ρ b :=
  rval_add ρ a b

@[simp] theorem rval_mul' (a b : T) : rval syms ρ (mul a b) = rval syms ρ a * rval syms ρ b :=
  rval_mult ρ a b

@[simp] theorem gval_gm' (a b : T) :
    gval syms ρ β (gm a b) = gval syms ρ β a + gval syms ρ β b :=
  gval_gmult ρ β a b

@[simp] theorem gval_exp' (a b : T) :
    gval syms ρ β (exp a b) = rval syms ρ b • gval syms ρ β a :=
  gval_exp ρ β a b

@[simp] theorem rval_x : rval syms ρ x = ρ x := rval_fresh ρ 0
@[simp] theorem rval_y : rval syms ρ y = ρ y := rval_fresh ρ 1
@[simp] theorem rval_r : rval syms ρ r = ρ r := rval_fresh ρ 3
@[simp] theorem rval_c : rval syms ρ c = ρ c := rval_fresh ρ 4
@[simp] theorem gval_g : gval syms ρ β g = β g := gval_const ρ β "g"

end Values

/-- `g^(r + x*c)`, the left side of Schnorr's check. -/
abbrev schnorrL : T := exp g (add r (mul x c))

/-- `g^r · (g^x)^c`, its right side. -/
abbrev schnorrR : T := gm (exp g r) (exp (exp g x) c)

/-! ## Soundness -/

/-- **Soundness**: Schnorr's check holds in every module over every commutative ring. -/
theorem schnorr_values {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : T → R) (β : T → M) : gval syms ρ β schnorrL = gval syms ρ β schnorrR :=
  gval_eq_of_eqs schnorr ρ β

/-- Both sides are `(r + x c) • g`. -/
example {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (ρ : T → R)
    (β : T → M) : gval syms ρ β schnorrR = (ρ r + ρ x * ρ c) • β g := by
  rw [← schnorr_values]
  simp

/-- In the cyclic group `ZMod 7`, at `g = 3`, `r = 2`, `x = 4`, `c = 5`: both sides are
`(2 + 4·5)·3 = 66 = 3`. -/
example : gval syms (fun v => if v = r then (2 : ZMod 7) else if v = x then 4 else 5)
    (fun _ => (3 : ZMod 7)) schnorrR = 3 := by
  rw [← schnorr_values]
  simp [r, x, c]
  decide

/-- **`g^x · g^y` and `g^(x*y)` differ in `ZMod 5`**: at `x = y = 1` and `g = 1`, `2` and `1`. -/
theorem shares_values_ne :
    gval syms (fun _ => (1 : ZMod 5)) (fun _ => (1 : ZMod 5)) (gm (exp g x) (exp g y)) ≠
      gval syms (fun _ => (1 : ZMod 5)) (fun _ => (1 : ZMod 5)) (exp g (mul x y)) := by
  simp
  decide

/-- **So they are not equal modulo the theory**, by soundness; this agrees with the normal forms
(`shares_ne_key`). -/
theorem shares_ne : ¬ EquationalEq (EquationalTheory.equations syms) (gm (exp g x) (exp g y))
    (exp g (mul x y)) :=
  fun h => shares_values_ne (gval_eq_of_eqs h _ _)

/-! ## Faithfulness, for all primes -/

/-- **Faithfulness, for all primes**: Schnorr's check follows from its values in every cyclic
group `ZMod q`. -/
theorem schnorr_of_all_primes : EquationalEq (EquationalTheory.equations syms) schnorrL schnorrR :=
  eqs_of_zmod_forall_prime 0 fun _ _ _ ρ β => by
    simp
    ring

/-! ## Faithfulness for one prime, with the bound -/

/-- Both sides meet the bound for `q = 5`: every exponent has coefficients and degrees at most 2. -/
theorem schnorr_bounded : Bounded syms 5 schnorrL ∧ Bounded syms 5 schnorrR := by decide +kernel

/-- **Faithfulness for one prime**: Schnorr's check follows from its values in `ZMod 5`. -/
theorem schnorr_of_mod_five : EquationalEq (EquationalTheory.equations syms) schnorrL schnorrR :=
  eqs_of_zmod_of_bounded Nat.prime_five schnorr_bounded.1 schnorr_bounded.2 fun ρ β => by
    simp
    ring

/-! ## The bound is needed -/

/-- `g^(x^5)`, with `x^5` a product of five copies of `x`. -/
abbrev gx5 : T := exp g (mul x (mul x (mul x (mul x x))))

/-- `g^(x^5)` and `g^x` take the same value in `ZMod 5` (Fermat). -/
theorem gx5_mod_five (ρ β : T → ZMod 5) : gval syms ρ β gx5 = gval syms ρ β (exp g x) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := ZMod.pow_card (ρ x)
  simp only [gval_exp', rval_mul', rval_x, gval_g, smul_eq_mul]
  linear_combination β g * h

theorem gx5_ne : ¬ EquationalEq (EquationalTheory.equations syms) gx5 (exp g x) :=
  not_eqs_of_norm (by decide +kernel)

/-- `g^(x^5)` breaks the degree bound. -/
theorem gx5_not_bounded : ¬ Bounded syms 5 gx5 := by decide +kernel

/-- **Without the bound, the values in one `ZMod q` do not decide equality modulo the theory.** -/
theorem not_faithful_mod_five :
    ¬ ∀ s t : T, (∀ ρ β : T → ZMod 5, gval syms ρ β s = gval syms ρ β t) →
      EquationalEq (EquationalTheory.equations syms) s t :=
  fun h => gx5_ne (h _ _ gx5_mod_five)

end Tamalean.Test.Theories.DHModuleZMod
