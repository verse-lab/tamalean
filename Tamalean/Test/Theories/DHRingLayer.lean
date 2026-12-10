module

public import Tamalean.Theories.DHRing.Theory
import Tamalean.Core

/-!
# Exponentiation over the exponent ring, with a model's destructor equation on top

The carrier a model gets is the layer of its destructor equations on the builtin's rewrite theory
(`RTheory.withDestructors`).  A tiny signature: the seven symbols, symmetric encryption and its
destructor `sdec(senc(x, y), y) = x`.

* The destructor rule is foreign to the theory, by `decide` (`D_disjoint`), and the theory is
  composable (`DHRing.rtheory_composable`), so the layer exists.
* Keys are matched modulo the theory: a ciphertext under `(g^x)^y` decrypts with `(g^y)^x`, one
  under `g^(x+y)` with `g^(y+x)`, one under `(g^(x+y))^z` with `g^(x*z + y*z)`.
* A key built from the shares without the exponents does not decrypt a ciphertext under
  `g^(x+y)`.
-/

public section

namespace Tamalean.Test.Theories.DHRingLayer

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Theories.DHRing

inductive Fn where
  | add | neg | zero | mult | one | exp | neutral | senc | sdec
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := Fn
  funArity := fun
    | .add => 2 | .neg => 1 | .zero => 0 | .mult => 2 | .one => 0 | .exp => 2 | .neutral => 0
    | .senc => 2 | .sdec => 2
  funName := fun
    | .add => "add" | .neg => "neg" | .zero => "zero" | .mult => "mult" | .one => "one"
    | .exp => "exp" | .neutral => "DH_neutral" | .senc => "senc" | .sdec => "sdec"
  funSymbols := [.add, .neg, .zero, .mult, .one, .exp, .neutral, .senc, .sdec]

def syms : Symbols sig := ⟨.add, .neg, .zero, .mult, .one, .exp, .neutral, by decide⟩

/-- `sdec(senc(x, y), y) = x`. -/
def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
    rhs := .metaVar ⟨0⟩ }

def D : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

/-- The destructor rule is foreign to the theory: its head is no symbol of the theory, and its
argument patterns and right-hand side are constructor patterns.  All three by `decide`. -/
theorem D_disjoint : D.DisjointFrom (rtheory syms) := ⟨by decide, by decide, by decide⟩

/-- **The model's theory**: the builtin's rewrite theory with the layer of the destructor
equation. -/
abbrev R : RTheory sig := RTheory.withDestructors (rtheory syms) D (rtheory_composable syms) D_disjoint

abbrev T : Type := GTerm sig

def x : T := .fresh 0
def y : T := .fresh 1
def z : T := .fresh 2
def m : T := .fresh 3
def g : T := .const "g"
def add (a b : T) : T := .func Fn.add [a, b]
def mul (a b : T) : T := .func Fn.mult [a, b]
def exp (a b : T) : T := .func Fn.exp [a, b]
def senc (a b : T) : T := .func Fn.senc [a, b]
def sdec (a b : T) : T := .func Fn.sdec [a, b]

/-- The Diffie–Hellman key decrypts: `sdec(senc(m, (g^x)^y), (g^y)^x) = m`. -/
example : R.rNorm (sdec (senc m (exp (exp g x) y)) (exp (exp g y) x)) = m := by decide +kernel

/-- A sum in the exponent is matched modulo commutativity. -/
example : R.rNorm (sdec (senc m (exp g (add x y))) (exp g (add y x))) = m := by decide +kernel

/-- …and modulo distributivity through the tower. -/
example :
    R.rNorm (sdec (senc m (exp (exp g (add x y)) z)) (exp g (add (mul x z) (mul y z)))) = m := by
  decide +kernel

/-- The ring's product of the shares is not the key `g^(x+y)`: the application stays. -/
example :
    R.rNorm (sdec (senc m (exp g (add x y))) (mul (exp g x) (exp g y))) =
      sdec (senc m (exp g (add x y))) (mul (exp g x) (exp g y)) := by
  decide +kernel

/-- **The layer is certified** for the theory's equations and the destructor equation. -/
theorem layer_isNormalizingFor : IsNormalizingFor R.equations R.rNorm :=
  R.rNorm_isNormalizingFor

end Tamalean.Test.Theories.DHRingLayer
