module

public import Tamalean.Metatheory.Theories.ExpRing

/-!
# The exponent ring: identities and non-identities, checked by the kernel

Each statement is about equality modulo the axioms of a commutative ring (`ExpRing.eqs`).  It is
reduced to a comparison of normal forms by the certificate (`ExpRing.ringNorm_isNormalizingFor`),
and the kernel evaluates the normalizer (`decide +kernel`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.ExpRing

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.ExpRing
  Tamalean.Engine.Theories.ExpRing
open Tamalean.Spec.Theories.DHModule.ExpRing

/-- The five symbols of the exponent ring, and a hash. -/
inductive RingFun where
  | add | neg | zero | mult | one | h
  deriving DecidableEq

def ringSig : GTermSignature where
  FunSym := RingFun
  funArity := fun | .add => 2 | .neg => 1 | .zero => 0 | .mult => 2 | .one => 0 | .h => 1
  funName := fun
    | .add => "add" | .neg => "neg" | .zero => "zero" | .mult => "mult" | .one => "one"
    | .h => "h"
  funSymbols := [.add, .neg, .zero, .mult, .one, .h]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors ringSig := .none _

def syms : Symbols ringSig := ⟨.add, .neg, .zero, .mult, .one, by decide, by decide⟩

abbrev T : Type := GTerm ringSig

def x : T := .fresh 0
def y : T := .fresh 1
def z : T := .const "z"
def add (a b : T) : T := .func RingFun.add [a, b]
def mul (a b : T) : T := .func RingFun.mult [a, b]
def neg (a : T) : T := .func RingFun.neg [a]
def h (a : T) : T := .func RingFun.h [a]
def zero : T := .func RingFun.zero []
def one : T := .func RingFun.one []

/-- Equal normal forms give equality modulo the ring axioms. -/
theorem eqs_of_norm {s t : T} (hn : ringNorm syms s = ringNorm syms t) :
    EquationalEq (eqs syms) s t :=
  (ringNorm_isNormalizingFor syms s t).mpr hn

/-- Different normal forms rule it out. -/
theorem not_eqs_of_norm {s t : T} (hn : ringNorm syms s ≠ ringNorm syms t) :
    ¬ EquationalEq (eqs syms) s t :=
  fun he => hn ((ringNorm_isNormalizingFor syms s t).mp he)

/-! ## Identities -/

/-- `(x + y)(x + y) = x x + 2 x y + y y`, with the two middle terms in either order. -/
theorem square : EquationalEq (eqs syms) (mul (add x y) (add x y))
    (add (add (mul x x) (add (mul x y) (mul y x))) (mul y y)) :=
  eqs_of_norm (by decide +kernel)

/-- `x + neg(x) = zero`. -/
theorem add_neg_self : EquationalEq (eqs syms) (add x (neg x)) zero :=
  eqs_of_norm (by decide +kernel)

/-- `x * zero = zero`: a consequence of distributivity, not one of the equations. -/
theorem mul_zero : EquationalEq (eqs syms) (mul x zero) zero :=
  eqs_of_norm (by decide +kernel)

/-- `(x + neg(y))(x + y) = x x + neg(y y)`. -/
theorem difference_of_squares :
    EquationalEq (eqs syms) (mul (add x (neg y)) (add x y)) (add (mul x x) (neg (mul y y))) :=
  eqs_of_norm (by decide +kernel)

/-- Atoms are compared after normalizing their arguments: `h(x + y) * neg(one) = neg(h(y + x))`. -/
theorem alien_atom :
    EquationalEq (eqs syms) (mul (h (add x y)) (neg one)) (neg (h (add y x))) :=
  eqs_of_norm (by decide +kernel)

/-- The fourth power of `x + y + z`, bracketed two ways: fifteen monomials, coefficients up to
twelve. -/
theorem fourth_power :
    EquationalEq (eqs syms)
      (mul (mul (add (add x y) z) (add (add x y) z)) (mul (add (add x y) z) (add (add x y) z)))
      (mul (add x (add z y)) (mul (add x (add z y)) (mul (add x (add z y)) (add x (add z y))))) :=
  eqs_of_norm (by decide +kernel)

/-! ## A non-identity -/

/-- `(x + y)(x + y)` and `x x + y y` stay apart: the cross term `2 x y` does not vanish. -/
theorem square_ne : ¬ EquationalEq (eqs syms) (mul (add x y) (add x y)) (add (mul x x) (mul y y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- Integer coefficients: `x + x` and `zero` stay apart. -/
theorem two_ne_zero : ¬ EquationalEq (eqs syms) (add x x) zero :=
  not_eqs_of_norm (by decide +kernel)

/-! ## The shape of a normal form -/

/-- A coefficient is written as copies of the monomial, negative ones under the one `neg`. -/
example : ringNorm syms (mul (add x (neg y)) (add x y)) = add (neg (mul y y)) (mul x x) := by
  decide +kernel

example : ringNorm syms (add (add x x) (add x (neg (mul y one)))) =
    add (add (add x x) x) (neg y) := by
  decide +kernel

end Tamalean.Test.Theories.ExpRing
