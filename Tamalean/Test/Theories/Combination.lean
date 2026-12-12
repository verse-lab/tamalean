module

public import Tamalean.Core.Theory.Join
public import Tamalean.Core.Theory.ACComposable
public import Tamalean.Theories.Xor.Composable
public import Tamalean.Theories.DHGroup.Composable

/-!
# PROTOTYPE: unions of two builtin theories, checked against Tamarin

Scratch branch `combinations-proto`.  Three pairs of Tamarin's builtins, each combined by the one
generic construction `joinTop` (`Core/Theory/Join.lean`), with its certificate from the generic
`Join.isNormalizingFor`:

* xor with multiset union;
* Diffie–Hellman with xor;
* Diffie–Hellman with multiset union.

The expected normal forms are Maude's, from the module Tamarin generates for the three builtins
(`~/NUS/.tamalean-tools/work/combinations/tamarin/msg.maude`, `red` commands; fresh names `f(i)`
are `.fresh i` here).  Maude's AC normal forms list AC arguments in Maude's order; here they are
compared up to the union's own normal form: the expected term is shown to be a normal form, and the
mixed term to normalize to it.
-/

@[expose] public section

namespace Tamalean.Test.Theories.Combination

open Tamalean.Core Tamalean.Core.Normalization

/-- xor, multiset union, the five Diffie–Hellman symbols, a hash and a pair. -/
inductive CFun where
  | xor | zero | mun | exp | mult | inv | one | neutral | h | pair
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := CFun
  funArity := fun
    | .xor => 2 | .zero => 0 | .mun => 2 | .exp => 2 | .mult => 2 | .inv => 1 | .one => 0
    | .neutral => 0 | .h => 1 | .pair => 2
  funName := fun
    | .xor => "xor" | .zero => "zero" | .mun => "mun" | .exp => "exp" | .mult => "mult"
    | .inv => "inv" | .one => "one" | .neutral => "DH_neutral" | .h => "h" | .pair => "pair"
  funSymbols := [.xor, .zero, .mun, .exp, .mult, .inv, .one, .neutral, .h, .pair]

def dh : Tamalean.Theories.DHGroup.Symbols sig :=
  ⟨CFun.exp, CFun.mult, CFun.inv, CFun.one, CFun.neutral, by decide⟩

/-! ## The three components, as they are today -/

abbrev X : RTheory sig := Tamalean.Theories.Xor.xorTheory (TSig := sig) CFun.xor CFun.zero
abbrev M : RTheory sig := RTheory.ofAC (AC.acSpec₁ (TSig := sig) CFun.mun)
abbrev D : RTheory sig := Tamalean.Theories.DHGroup.rtheory dh

theorem X_composable : X.Composable := Tamalean.Theories.Xor.xorTheory_composable _ _
theorem M_composable : M.Composable := AC.ofAC_composable _
theorem D_composable : D.Composable := Tamalean.Theories.DHGroup.rtheory_composable dh

/-! ## Disjointness, by evaluation -/

theorem XM_disjoint : X.Disjoint M := by intro f; cases f <;> decide
theorem DX_disjoint : D.Disjoint X := by intro f; cases f <;> decide
theorem DM_disjoint : D.Disjoint M := by intro f; cases f <;> decide

/-! ## The certificates, from the generic theorem -/

theorem XM_normalizing : IsNormalizingFor (X.equations ++ M.equations) (norm (joinTop X M)) :=
  Join.isNormalizingFor XM_disjoint X_composable M_composable
theorem DX_normalizing : IsNormalizingFor (D.equations ++ X.equations) (norm (joinTop D X)) :=
  Join.isNormalizingFor DX_disjoint D_composable X_composable
theorem DM_normalizing : IsNormalizingFor (D.equations ++ M.equations) (norm (joinTop D M)) :=
  Join.isNormalizingFor DM_disjoint D_composable M_composable

/-! ## Terms -/

abbrev T : Type := GTerm sig
def a : T := .fresh 1
def b : T := .fresh 2
def c : T := .fresh 3
def d : T := .fresh 4
def e : T := .fresh 5
def g : T := .const "g"
def xor (s t : T) : T := .func CFun.xor [s, t]
def zero : T := .func CFun.zero []
def mun (s t : T) : T := .func CFun.mun [s, t]
def exp (s t : T) : T := .func CFun.exp [s, t]
def mult (s t : T) : T := .func CFun.mult [s, t]
def inv (s : T) : T := .func CFun.inv [s]
def one : T := .func CFun.one []
def neutral : T := .func CFun.neutral []
def h (s : T) : T := .func CFun.h [s]

abbrev nXM : T → T := norm (joinTop X M)
abbrev nDX : T → T := norm (joinTop D X)
abbrev nDM : T → T := norm (joinTop D M)

/-! ## Mixed terms normalize as in Tamarin (Maude's `red` in Tamarin's module) -/

/-- `red xor(mun(f(1),f(2)), xor(f(3), mun(f(2),f(1))))` gives `f(3)`: the two multisets are
equal modulo AC, so they cancel. -/
example : nXM (xor (mun a b) (xor c (mun b a))) = c := by decide +kernel

/-- `red mun(xor(f(1), f(1)), h(f(3)))` gives `mun(zero, h(f(3)))` (here without the DH part). -/
example : nXM (mun (xor a a) (h c)) = nXM (mun zero (h c)) := by decide +kernel
example : nXM (mun zero (h c)) = mun zero (h c) ∨ nXM (mun zero (h c)) = mun (h c) zero := by
  decide +kernel

/-- `red exp(xor(mun(f(1),f(2)), mun(f(2),f(1))), f(5))` gives `exp(zero, f(5))` (DH with xor:
here the multisets are replaced by hashes, as the pair has no multiset). -/
example : nDX (exp (xor (h a) (h a)) e) = exp zero e := by decide +kernel

/-- `red xor(exp(f(1), f(5)), f(1))`-style collapse through the top: `exp(x, one) = x` turns an
`exp` node into a xor term, which then cancels with its sibling.
`red xor(exp(xor(f(1), f(2)), one), f(1))` gives `f(2)`. -/
example : nDX (xor (exp (xor a b) one) a) = b := by decide +kernel

/-- `red xor(exp(f(1), mult(f(2), f(3))), exp(exp(f(1), f(3)), f(2)))` gives `zero`. -/
example : nDX (xor (exp a (mult b c)) (exp (exp a c) b)) = zero := by decide +kernel

/-- `red exp(exp(xor(zero, f(1)), xor(f(2), f(2))), inv(zero))` gives `f(1)`. -/
example : nDX (exp (exp (xor zero a) (xor b b)) (inv zero)) = a := by decide +kernel

/-- `red mult(xor(f(1),f(2)), inv(xor(f(2),f(1))))` gives `one`: the inverse cancels an
xor-headed factor equal to it modulo xor's AC. -/
example : nDX (mult (xor a b) (inv (xor b a))) = one := by decide +kernel

/-- `red mun(mun(f(1), f(2)), exp(mun(f(1), f(2)), one))` gives `mun(f(1), f(1), f(2), f(2))`:
the `exp` node collapses to a multiset, which is flattened into the outer one. -/
example : nDM (mun (mun a b) (exp (mun a b) one)) = nDM (mun (mun a a) (mun b b)) := by
  decide +kernel

/-- `exp(mun(f(1),f(2)), mult(f(3), inv(f(3))))` gives `mun(f(1), f(2))`. -/
example : nDM (exp (mun a b) (mult c (inv c))) = nDM (mun a b) := by decide +kernel

/-! ## No cancellation across theories -/

example : nXM (xor (mun a b) (mun a c)) ≠ zero := by decide +kernel
example : nDX (mult (xor a b) (inv (xor a c))) ≠ one := by decide +kernel

/-! ## On a component's own terms, the union normalizes as the component -/

example : nXM (xor a (xor b a)) = norm X.top (xor a (xor b a)) := by decide +kernel
example : nXM (mun (mun c a) b) = norm M.top (mun (mun c a) b) := by decide +kernel
example : nDX (exp (exp g a) (mult b (inv a))) = norm D.top (exp (exp g a) (mult b (inv a))) := by
  decide +kernel
example : nDX (xor (h a) (xor zero (h a))) = norm X.top (xor (h a) (xor zero (h a))) := by
  decide +kernel
example : nDM (exp (exp g a) b) = norm D.top (exp (exp g a) b) := by decide +kernel

/-! ## Equalities modulo the union, through the generic certificate -/

/-- `x ⊕ x = 0` at an alien `x` that is itself a collapsed exponentiation. -/
theorem xor_of_collapsed :
    EquationalEq (D.equations ++ X.equations) (xor (exp (h a) one) (h a)) zero :=
  (DX_normalizing _ _).mpr (by decide +kernel)

theorem not_mun_xor :
    ¬ EquationalEq (X.equations ++ M.equations) (xor (mun a b) (mun a c)) zero :=
  fun hE => absurd ((XM_normalizing _ _).mp hE) (by decide +kernel)

end Tamalean.Test.Theories.Combination
