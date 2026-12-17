module

public import Tamalean.Metatheory.Theories.DHRing

/-!
# Exponentiation over the exponent ring: identities and non-identities, checked by the kernel

Each statement is about equality modulo the theory (`DHRing.eqs`: the commutative ring of exponents
and the four equations of exponentiation).  It is reduced to a comparison of normal forms by the
certificate (`DHRing.dhrNorm_isNormalizingFor`), and the kernel evaluates the normalizer
(`decide +kernel`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHRing

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.DHRing Tamalean.Engine.Theories.DHRing
open Tamalean.Spec.Theories.DHModule.DHRing

/-- The seven symbols, and a hash. -/
inductive DHRFun where
  | add | neg | zero | mult | one | exp | neutral | h
  deriving DecidableEq

def dhrSig : GTermSignature where
  FunSym := DHRFun
  funArity := fun
    | .add => 2 | .neg => 1 | .zero => 0 | .mult => 2 | .one => 0 | .exp => 2 | .neutral => 0
    | .h => 1
  funName := fun
    | .add => "add" | .neg => "neg" | .zero => "zero" | .mult => "mult" | .one => "one"
    | .exp => "exp" | .neutral => "DH_neutral" | .h => "h"
  funSymbols := [.add, .neg, .zero, .mult, .one, .exp, .neutral, .h]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors dhrSig := .none _

def syms : Symbols dhrSig :=
  ⟨.add, .neg, .zero, .mult, .one, .exp, .neutral, by decide, by decide⟩

abbrev T : Type := GTerm dhrSig

def x : T := .fresh 0
def y : T := .fresh 1
def z : T := .fresh 2
def g : T := .const "g"
def add (a b : T) : T := .func DHRFun.add [a, b]
def mul (a b : T) : T := .func DHRFun.mult [a, b]
def neg (a : T) : T := .func DHRFun.neg [a]
def exp (a b : T) : T := .func DHRFun.exp [a, b]
def h (a : T) : T := .func DHRFun.h [a]
def zero : T := .func DHRFun.zero []
def one : T := .func DHRFun.one []
def neutral : T := .func DHRFun.neutral []

/-- Equal normal forms give equality modulo the theory. -/
theorem eqs_of_norm {s t : T} (hn : dhrNorm syms s = dhrNorm syms t) :
    EquationalEq (eqs syms) s t :=
  (dhrNorm_isNormalizingFor syms s t).mpr hn

/-- Different normal forms rule it out. -/
theorem not_eqs_of_norm {s t : T} (hn : dhrNorm syms s ≠ dhrNorm syms t) :
    ¬ EquationalEq (eqs syms) s t :=
  fun he => hn ((dhrNorm_isNormalizingFor syms s t).mp he)

/-! ## The tower law -/

/-- `(g^x)^y = g^(x*y)`. -/
theorem tower : EquationalEq (eqs syms) (exp (exp g x) y) (exp g (mul x y)) :=
  eqs_of_norm (by decide +kernel)

/-- The Diffie–Hellman key: `(g^x)^y = (g^y)^x`. -/
theorem dh_key : EquationalEq (eqs syms) (exp (exp g x) y) (exp (exp g y) x) :=
  eqs_of_norm (by decide +kernel)

/-- Sums in the exponent distribute through the tower: `(g^(x+y))^z = g^(x*z + y*z)`. -/
theorem tower_distrib :
    EquationalEq (eqs syms) (exp (exp g (add x y)) z) (exp g (add (mul x z) (mul y z))) :=
  eqs_of_norm (by decide +kernel)

/-- A tower whose product is `one` collapses: `(g^(-1))^(-1) = g`. -/
theorem tower_unit : EquationalEq (eqs syms) (exp (exp g (neg one)) (neg one)) g :=
  eqs_of_norm (by decide +kernel)

/-! ## `zero` in the exponent -/

/-- `g^(x*zero) = DH-neutral`: `x * zero = zero` follows from distributivity, and `g^zero` is the
group's unit. -/
theorem exp_mul_zero : EquationalEq (eqs syms) (exp g (mul x zero)) neutral :=
  eqs_of_norm (by decide +kernel)

/-- `g^(x + neg(x)) = DH-neutral`. -/
theorem exp_cancel : EquationalEq (eqs syms) (exp g (add x (neg x))) neutral :=
  eqs_of_norm (by decide +kernel)

/-- `(g^x)^(y + neg(y)) = DH-neutral`, and the tower over it stays there. -/
theorem tower_zero :
    EquationalEq (eqs syms) (exp (exp (exp g x) (add y (neg y))) z) neutral :=
  eqs_of_norm (by decide +kernel)

/-! ## `g^(x+y)` is not built from `g^x` and `g^y`

There is no product of group elements: without the exponents, combining `g^x` and `g^y` with the
theory's symbols never gives `g^(x+y)`.  A selection of such combinations, each apart from it. -/

/-- The ring's product of the two shares is a product of two ring atoms. -/
theorem sum_ne_mul : ¬ EquationalEq (eqs syms) (exp g (add x y)) (mul (exp g x) (exp g y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- …and their sum is a sum of two ring atoms. -/
theorem sum_ne_add : ¬ EquationalEq (eqs syms) (exp g (add x y)) (add (exp g x) (exp g y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- One share raised to the other is `g^(x * g^y)`. -/
theorem sum_ne_exp : ¬ EquationalEq (eqs syms) (exp g (add x y)) (exp (exp g x) (exp g y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- `g` raised to the sum of the shares is `g^(g^x + g^y)`. -/
theorem sum_ne_exp_add :
    ¬ EquationalEq (eqs syms) (exp g (add x y)) (exp g (add (exp g x) (exp g y))) :=
  not_eqs_of_norm (by decide +kernel)

/-- Squaring a share doubles its exponent, `(g^x)^(one + one) = g^(x + x)`, and that is still not
`g^(x+y)`. -/
theorem sum_ne_square :
    ¬ EquationalEq (eqs syms) (exp g (add x y)) (exp (exp g x) (add one one)) :=
  not_eqs_of_norm (by decide +kernel)

/-! ## Atoms -/

/-- Exponentiations and hashes are ring atoms, compared after normalizing their arguments:
`g^x * h(x + neg(x)) = h(zero) * g^x`. -/
theorem atoms : EquationalEq (eqs syms) (mul (exp g x) (h (add x (neg x)))) (mul (h zero) (exp g x)) :=
  eqs_of_norm (by decide +kernel)

/-- `DH-neutral` absorbs every exponent. -/
theorem neutral_absorbs : EquationalEq (eqs syms) (exp neutral (add x y)) neutral :=
  eqs_of_norm (by decide +kernel)

/-! ## The shape of a normal form -/

example : dhrNorm syms (exp (exp g (add x y)) z) = exp g (add (mul x z) (mul y z)) := by
  decide +kernel

example : dhrNorm syms (exp (exp g x) (neg one)) = exp g (neg x) := by
  decide +kernel

end Tamalean.Test.Theories.DHRing
