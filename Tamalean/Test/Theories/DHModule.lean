module

public import Tamalean.Metatheory.Theories.DHModule

/-!
# The module: identities and non-identities, checked by the kernel

Each statement is about equality modulo the theory (`EquationalTheory.equations syms`: the commutative
ring of exponents, the four equations of exponentiation and the module's three).  It is reduced to a
comparison of normal forms by the certificate (`DHModule.modNorm_isNormalizingFor`), and the kernel
evaluates the normalizer (`decide +kernel`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModule

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.DHModule
  Tamalean.Engine.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Engine.Theories.DHRing (dhrNorm)

/-- The eight symbols, and a hash. -/
inductive Fn where
  | add | neg | zero | mult | one | exp | neutral | gmult | hash
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := Fn
  funArity := fun
    | .add => 2 | .neg => 1 | .zero => 0 | .mult => 2 | .one => 0 | .exp => 2 | .neutral => 0
    | .gmult => 2 | .hash => 1
  funName := fun
    | .add => "add" | .neg => "neg" | .zero => "zero" | .mult => "mult" | .one => "one"
    | .exp => "exp" | .neutral => "DH_neutral" | .gmult => "gmult" | .hash => "h"
  funSymbols := [.add, .neg, .zero, .mult, .one, .exp, .neutral, .gmult, .hash]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig := .none _

def syms : Symbols sig :=
  ⟨.add, .neg, .zero, .mult, .one, .exp, .neutral, .gmult, by decide, by decide⟩

abbrev T : Type := GTerm sig

def x : T := .fresh 0
def y : T := .fresh 1
def z : T := .fresh 2
def r : T := .fresh 3
def c : T := .fresh 4
/-- Two public bases. -/
def g : T := .const "g"
def k : T := .const "k"
def add (a b : T) : T := .func Fn.add [a, b]
def mul (a b : T) : T := .func Fn.mult [a, b]
def neg (a : T) : T := .func Fn.neg [a]
def exp (a b : T) : T := .func Fn.exp [a, b]
def gm (a b : T) : T := .func Fn.gmult [a, b]
def hash (a : T) : T := .func Fn.hash [a]
def zero : T := .func Fn.zero []
def one : T := .func Fn.one []
def neutral : T := .func Fn.neutral []

/-- Equal normal forms give equality modulo the theory. -/
theorem eqs_of_norm {s t : T} (hn : modNorm syms s = modNorm syms t) :
    EquationalEq (EquationalTheory.equations syms) s t :=
  (modNorm_isNormalizingFor syms s t).mpr hn

/-- Different normal forms rule it out. -/
theorem not_eqs_of_norm {s t : T} (hn : modNorm syms s ≠ modNorm syms t) :
    ¬ EquationalEq (EquationalTheory.equations syms) s t :=
  fun he => hn ((modNorm_isNormalizingFor syms s t).mp he)

/-! ## The module's equations, and what follows -/

/-- Addition in the exponent is the product of group elements: `g^(x+y) = g^x · g^y`. -/
theorem exp_add : EquationalEq (EquationalTheory.equations syms) (exp g (add x y))
    (gm (exp g x) (exp g y)) :=
  eqs_of_norm (by decide +kernel)

/-- The exponent distributes over a product of two bases: `(g^x · k^y)^z = g^(x*z) · k^(y*z)`. -/
theorem exp_gmult :
    EquationalEq (EquationalTheory.equations syms) (exp (gm (exp g x) (exp k y)) z)
      (gm (exp g (mul x z)) (exp k (mul y z))) :=
  eqs_of_norm (by decide +kernel)

/-- The inverse of `g^x` is `g^(neg(x))`: `g^x · g^(neg(x)) = DH_neutral`. -/
theorem exp_inverse : EquationalEq (EquationalTheory.equations syms) (gm (exp g x) (exp g (neg x)))
    neutral :=
  eqs_of_norm (by decide +kernel)

/-- …and through the tower: `(g^x)^y · (g^y)^(neg(x)) = DH_neutral`. -/
theorem dh_inverse :
    EquationalEq (EquationalTheory.equations syms) (gm (exp (exp g x) y) (exp (exp g y) (neg x)))
      neutral :=
  eqs_of_norm (by decide +kernel)

/-- **Schnorr's verification equation**: with the response `s = r + x*c`, the commitment
`R = g^r` and the public key `X = g^x`, `g^s = R · X^c`. -/
theorem schnorr :
    EquationalEq (EquationalTheory.equations syms) (exp g (add r (mul x c)))
      (gm (exp g r) (exp (exp g x) c)) :=
  eqs_of_norm (by decide +kernel)

/-- There is no inverse symbol: the inverse of any term `a` is `exp(a, neg(one))`. -/
theorem inverse_of_hash :
    EquationalEq (EquationalTheory.equations syms) (gm (hash x) (exp (hash x) (neg one))) neutral :=
  eqs_of_norm (by decide +kernel)

/-- Factors over one base merge in any bracketing: `g · (k · g) = g^(one + one) · k`. -/
theorem merge_ac : EquationalEq (EquationalTheory.equations syms) (gm g (gm k g))
    (gm (exp g (add one one)) k) :=
  eqs_of_norm (by decide +kernel)

/-- A factor whose exponents cancel drops out: `(g · k) · g^(neg(one)) = k`. -/
theorem cancel_factor : EquationalEq (EquationalTheory.equations syms) (gm (gm g k) (exp g (neg one)))
    k :=
  eqs_of_norm (by decide +kernel)

/-- Bases are compared modulo the theory: `h(x + neg(x))` and `h(zero)` are one base. -/
theorem bases_modulo :
    EquationalEq (EquationalTheory.equations syms) (gm (hash (add x (neg x))) (hash zero))
      (exp (hash zero) (add one one)) :=
  eqs_of_norm (by decide +kernel)

/-! ## What stays apart -/

/-- Several bases stay apart: `g^x · k^y` is not `g^y · k^x`. -/
theorem bases_apart :
    ¬ EquationalEq (EquationalTheory.equations syms) (gm (exp g x) (exp k y))
      (gm (exp g y) (exp k x)) :=
  not_eqs_of_norm (by decide +kernel)

/-- The product of the shares is not the Diffie–Hellman key: `g^x · g^y` is not `g^(x*y)`. -/
theorem shares_ne_key : ¬ EquationalEq (EquationalTheory.equations syms) (gm (exp g x) (exp g y))
    (exp g (mul x y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- Ill-sorted terms are atoms where they stand: the ring's sum of two group elements is a sum of
two ring atoms, and not `g^(x+y)`. -/
theorem sum_ne_add : ¬ EquationalEq (EquationalTheory.equations syms) (exp g (add x y))
    (add (exp g x) (exp g y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- …and the ring's product of two group elements is not their product as group elements. -/
theorem mul_ne_gmult :
    ¬ EquationalEq (EquationalTheory.equations syms) (mul (exp g x) (exp g y))
      (gm (exp g x) (exp g y)) :=
  not_eqs_of_norm (by decide +kernel)

/-- A product of group elements is a ring atom in an exponent: `k^(g^x · g^y)` is `k^(g^(x+y))`,
and not `k^(g^x) · k^(g^y)`. -/
theorem gmult_exponent :
    EquationalEq (EquationalTheory.equations syms) (exp k (gm (exp g x) (exp g y)))
      (exp k (exp g (add x y))) ∧
      ¬ EquationalEq (EquationalTheory.equations syms) (exp k (gm (exp g x) (exp g y)))
        (gm (exp k (exp g x)) (exp k (exp g y))) :=
  ⟨eqs_of_norm (by decide +kernel), not_eqs_of_norm (by decide +kernel)⟩

/-! ## The shape of a normal form -/

example : modNorm syms (gm (exp g x) (exp g y)) = exp g (add x y) := by decide +kernel

example :
    modNorm syms (exp (gm (exp k y) (exp g x)) z) = gm (exp g (mul x z)) (exp k (mul y z)) := by
  decide +kernel

example : modNorm syms (gm g (exp g (neg one))) = neutral := by decide +kernel

/-! ## Without `gmult`, the normal forms of exponentiation over the ring -/

example : modNorm syms (exp (exp g x) y) = dhrNorm syms.toDHRing (exp (exp g x) y) := by
  decide +kernel

example : modNorm syms (exp (exp g (add x y)) (neg z)) =
    dhrNorm syms.toDHRing (exp (exp g (add x y)) (neg z)) := by
  decide +kernel

example : modNorm syms (mul (exp g x) (add (hash y) (exp neutral z))) =
    dhrNorm syms.toDHRing (mul (exp g x) (add (hash y) (exp neutral z))) := by
  decide +kernel

end Tamalean.Test.Theories.DHModule
