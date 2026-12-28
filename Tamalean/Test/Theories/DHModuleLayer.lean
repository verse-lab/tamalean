module

public import Tamalean.Metatheory.Theories.Builtins
import Tamalean.Metatheory

/-!
# The module, with a model's destructor equation on top

The carrier a model gets is the layer of its destructor equations on the builtin's rewrite theory
(`RTheory.withDestructors`).  A tiny signature: the eight symbols, symmetric encryption and its
destructor `sdec(senc(x, y), y) = x`.

* The destructor rule is foreign to the theory, by `decide` (`D_disjoint`), and the theory is
  composable (`NormalizedEquationalTheory.composable`), so the layer exists.
* Keys are matched modulo the theory: a ciphertext under `g^(x+y)` decrypts with `g^x · g^y`, one
  under `(g^x · k^y)^z` with `g^(x*z) · k^(y*z)`, one under `(g^x)^y` with `(g^y)^x`.
* The product of the shares is not the Diffie–Hellman key: `g^x · g^y` does not decrypt a
  ciphertext under `g^(x*y)`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleLayer

open Tamalean.Metatheory Tamalean.Metatheory.Theories Tamalean.Engine
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.DHModule
  Tamalean.Engine.Theories.DHModule
open Tamalean.Spec.Theories.DHModule

inductive Fn where
  | add | neg | zero | mult | one | exp | neutral | gmult | senc | sdec
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := Fn
  funArity := fun
    | .add => 2 | .neg => 1 | .zero => 0 | .mult => 2 | .one => 0 | .exp => 2 | .neutral => 0
    | .gmult => 2 | .senc => 2 | .sdec => 2
  funName := fun
    | .add => "add" | .neg => "neg" | .zero => "zero" | .mult => "mult" | .one => "one"
    | .exp => "exp" | .neutral => "DH_neutral" | .gmult => "gmult" | .senc => "senc"
    | .sdec => "sdec"
  funSymbols := [.add, .neg, .zero, .mult, .one, .exp, .neutral, .gmult, .senc, .sdec]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig := .none _

def syms : Symbols sig :=
  ⟨.add, .neg, .zero, .mult, .one, .exp, .neutral, .gmult, by decide, by decide⟩

/-- `sdec(senc(x, y), y) = x`. -/
def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
    rhs := .metaVar ⟨0⟩ }

@[instance_reducible] def D : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

/-- The destructor rule is foreign to the theory: its head is no symbol of the theory, and its
argument patterns and right-hand side are constructor patterns.  All three by `decide`. -/
theorem D_disjoint : D.DisjointFrom (NormalizedEquationalTheory.rtheory syms) :=
  ⟨by decide, by decide, by decide⟩

/-- **The model's theory**: the builtin's rewrite theory with the layer of the destructor
equation. -/
abbrev R : RTheory sig :=
  RTheory.withDestructors (NormalizedEquationalTheory.rtheory syms) D
    (NormalizedEquationalTheory.composable syms) D_disjoint

abbrev T : Type := GTerm sig

def x : T := .fresh 0
def y : T := .fresh 1
def z : T := .fresh 2
def m : T := .fresh 3
def g : T := .const "g"
def k : T := .const "k"
def add (a b : T) : T := .func Fn.add [a, b]
def mul (a b : T) : T := .func Fn.mult [a, b]
def exp (a b : T) : T := .func Fn.exp [a, b]
def gm (a b : T) : T := .func Fn.gmult [a, b]
def senc (a b : T) : T := .func Fn.senc [a, b]
def sdec (a b : T) : T := .func Fn.sdec [a, b]

/-- A key built two ways: `sdec(senc(m, g^(x+y)), g^x · g^y) = m`. -/
example : R.rNorm (sdec (senc m (exp g (add x y))) (gm (exp g x) (exp g y))) = m := by
  decide +kernel

/-- The exponent distributes over the product of two bases. -/
example :
    R.rNorm (sdec (senc m (exp (gm (exp g x) (exp k y)) z))
      (gm (exp k (mul y z)) (exp g (mul x z)))) = m := by
  decide +kernel

/-- The Diffie–Hellman key decrypts: `sdec(senc(m, (g^x)^y), (g^y)^x) = m`. -/
example : R.rNorm (sdec (senc m (exp (exp g x) y)) (exp (exp g y) x)) = m := by decide +kernel

/-- The product of the shares is not the key `g^(x*y)`: the application stays, with the product
written as `g^(x+y)`. -/
example :
    R.rNorm (sdec (senc m (exp g (mul x y))) (gm (exp g x) (exp g y))) =
      sdec (senc m (exp g (mul x y))) (exp g (add x y)) := by
  decide +kernel

/-- **The layer is certified** for the theory's equations and the destructor equation. -/
theorem layer_isNormalizingFor : IsNormalizingFor R.equations R.rNorm :=
  R.rNorm_isNormalizingFor

end Tamalean.Test.Theories.DHModuleLayer
