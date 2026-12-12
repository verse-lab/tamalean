module

public import Tamalean.Core.Theory.JoinSound
public import Tamalean.Core.Theory.ACComposable
public import Tamalean.Theories.Xor.Composable
public import Tamalean.Theories.DHGroup.Composable

/-!
# Unions of builtin theories, checked against Tamarin

Three of Tamarin's builtins: xor, multiset union and Diffie–Hellman, as today's rewrite theories
(`xorTheory`, `RTheory.ofAC (acSpec₁ mun)`, `DHGroup.rtheory`), unchanged.  Each pair is combined
by the one generic construction `joinTop` (`Engine/Theory/Join.lean`), with its certificate from
the generic `Join.isNormalizingFor` (`Core/Theory/JoinSound.lean`).  The three together, with a
destructor equation on top, form one rewrite theory (`R3`).

The expected normal forms come from Maude 3.5.1, reducing in the module Tamarin 1.12.0 generates
for `builtins: diffie-hellman, xor, multiset` (`ppTheory`, `lib/term/src/Term/Maude/Parser.hs`,
with the rules of `lib/term/src/Term/Builtin/Rules.hs`).  Each such row is quoted in a comment:
the `red` command and Maude's result.  Maude's fresh names `f(i)` are `.fresh i` here.  Maude
lists the arguments of an AC symbol in its own order; where the result has several arguments
under an AC symbol, the test compares the normal forms of the mixed term and of Maude's result.
-/

@[expose] public section

namespace Tamalean.Test.Theories.Combination

open Tamalean.Core Tamalean.Core.Normalization

/-- xor, multiset union, the five Diffie–Hellman symbols, a hash, a pair and symmetric
encryption. -/
inductive CFun where
  | xor | zero | mun | exp | mult | inv | one | neutral | h | pair | senc | sdec
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := CFun
  funArity := fun
    | .xor => 2 | .zero => 0 | .mun => 2 | .exp => 2 | .mult => 2 | .inv => 1 | .one => 0
    | .neutral => 0 | .h => 1 | .pair => 2 | .senc => 2 | .sdec => 2
  funName := fun
    | .xor => "xor" | .zero => "zero" | .mun => "mun" | .exp => "exp" | .mult => "mult"
    | .inv => "inv" | .one => "one" | .neutral => "DH_neutral" | .h => "h" | .pair => "pair"
    | .senc => "senc" | .sdec => "sdec"
  funSymbols := [.xor, .zero, .mun, .exp, .mult, .inv, .one, .neutral, .h, .pair, .senc, .sdec]

def dh : Tamalean.Theories.DHGroup.Symbols sig :=
  ⟨CFun.exp, CFun.mult, CFun.inv, CFun.one, CFun.neutral, by decide⟩

/-! ## The three components, as they are today -/

abbrev X : RTheory sig := Tamalean.Theories.Xor.xorTheory (TSig := sig) CFun.xor CFun.zero
abbrev M : RTheory sig := RTheory.ofAC (AC.acSpec₁ (TSig := sig) CFun.mun)
abbrev D : RTheory sig := Tamalean.Theories.DHGroup.rtheory dh

theorem X_composable : X.Composable := Tamalean.Theories.Xor.xorTheory_composable _ _
theorem M_composable : M.Composable := AC.ofAC_composable _
theorem D_composable : D.Composable := Tamalean.Theories.DHGroup.rtheory_composable dh

/-! ## The pairs: disjointness by evaluation, certificates from the generic theorem -/

theorem XM_disjoint : X.Disjoint M := by intro f; cases f <;> decide
theorem DX_disjoint : D.Disjoint X := by intro f; cases f <;> decide
theorem DM_disjoint : D.Disjoint M := by intro f; cases f <;> decide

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

/-! ## Mixed terms of two theories normalize as in Tamarin

Five of the eight rows involve two theories only; they are checked on the pair.  The other three
are checked on `R3` below. -/

/-- Maude 3.5.1, the module Tamarin 1.12.0 generates for `builtins: diffie-hellman, xor, multiset`:
`red xor(exp(xor(f(1), f(2)), one), f(1))` gives `f(2)`.  The unit exponent turns an `exp` node
into a xor term, which then cancels with its sibling. -/
example : nDX (xor (exp (xor a b) one) a) = b := by decide +kernel

/-- Maude 3.5.1, the same module: `red xor(exp(f(1), mult(f(2), f(3))),
exp(exp(f(1), f(3)), f(2)))` gives `zero`. -/
example : nDX (xor (exp a (mult b c)) (exp (exp a c) b)) = zero := by decide +kernel

/-- Maude 3.5.1, the same module: `red xor(mun(f(1),f(2)), xor(f(3), mun(f(2),f(1))))` gives
`f(3)`.  The two multisets are equal modulo AC, so they cancel. -/
example : nXM (xor (mun a b) (xor c (mun b a))) = c := by decide +kernel

/-- Maude 3.5.1, the same module: `red exp(exp(xor(f(1), zero), xor(f(2), f(2))), inv(zero))`
gives `f(1)`.  xor's `zero` is an atom for Diffie–Hellman. -/
example : nDX (exp (exp (xor a zero) (xor b b)) (inv zero)) = a := by decide +kernel

/-- Maude 3.5.1, the same module: `red mult(xor(f(1),f(2)), inv(xor(f(2),f(1))))` gives `one`.
The inverse cancels a xor-headed factor equal to it modulo xor's AC. -/
example : nDX (mult (xor a b) (inv (xor b a))) = one := by decide +kernel

/-! Pair versions of the three-theory rows below, with one theory replaced by a hash. -/

example : nXM (mun (xor a a) (h c)) = nXM (mun zero (h c)) := by decide +kernel
example : nDX (exp (xor (h a) (h a)) e) = exp zero e := by decide +kernel
example : nDM (mun (mun a b) (exp (mun a b) one)) = nDM (mun (mun a a) (mun b b)) := by
  decide +kernel
example : nDM (exp (mun a b) (mult c (inv c))) = nDM (mun a b) := by decide +kernel

/-! ## No cancellation across theories -/

example : nXM (xor (mun a b) (mun a c)) ≠ zero := by decide +kernel
example : nDX (mult (xor a b) (inv (xor a c))) ≠ one := by decide +kernel
example : nDM (mun (exp a b) (exp a c)) ≠ nDM (exp a (mult b c)) := by decide +kernel

/-! ## On a component's own terms, the union normalizes as the component -/

example : nXM (xor a (xor b a)) = norm X.top (xor a (xor b a)) := by decide +kernel
example : nXM (mun (mun c a) b) = norm M.top (mun (mun c a) b) := by decide +kernel
example : nDX (exp (exp g a) (mult b (inv a))) = norm D.top (exp (exp g a) (mult b (inv a))) := by
  decide +kernel
example : nDX (xor (h a) (xor zero (h a))) = norm X.top (xor (h a) (xor zero (h a))) := by
  decide +kernel
example : nDM (exp (exp g a) b) = norm D.top (exp (exp g a) b) := by decide +kernel

/-! ## Equalities modulo the union, through the generic certificate -/

/-- `x ⊕ x = 0` at an `x` that is itself a collapsed exponentiation. -/
theorem xor_of_collapsed :
    EquationalEq (D.equations ++ X.equations) (xor (exp (h a) one) (h a)) zero :=
  (DX_normalizing _ _).mpr (by decide +kernel)

/-- Two different multisets do not cancel under xor. -/
theorem not_mun_xor :
    ¬ EquationalEq (X.equations ++ M.equations) (xor (mun a b) (mun a c)) zero :=
  fun hE => absurd ((XM_normalizing _ _).mp hE) (by decide +kernel)

/-! ## Three builtins and a destructor equation

The union is itself a composable rewrite theory (`Join.join_composable`), so it iterates, and the model's destructor layer goes on
top of it as on a single builtin. -/

abbrev XM : RTheory sig := RTheory.join X M XM_disjoint X_composable M_composable

theorem XM_composable : XM.Composable :=
  Join.join_composable XM_disjoint X_composable M_composable

theorem D_XM_disjoint : D.Disjoint XM := by intro f; cases f <;> decide

/-- Diffie–Hellman, xor and multiset union. -/
abbrev DXM : RTheory sig := RTheory.join D XM D_XM_disjoint D_composable XM_composable

def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
    rhs := .metaVar ⟨0⟩ }

def Dsenc : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem Dsenc_disjoint : Dsenc.DisjointFrom DXM := ⟨by decide, by decide, by decide⟩

/-- **The model's theory** for `builtins: diffie-hellman, xor, multiset, symmetric-encryption`. -/
abbrev R3 : RTheory sig :=
  RTheory.withDestructors DXM Dsenc
    (Join.join_composable D_XM_disjoint D_composable XM_composable) Dsenc_disjoint

/-- **Its certificate**: the generic one of a rewrite theory, nothing per combination. -/
theorem R3_normalizing : IsNormalizingFor R3.equations R3.rNorm := R3.rNorm_isNormalizingFor

/-- The model's equations are the three builtins' and the destructor equation. -/
example : ∀ e, e ∈ R3.equations ↔
    e ∈ D.equations ∨ e ∈ X.equations ∨ e ∈ M.equations ∨ e ∈ Dsenc.equations := by
  intro e
  simp only [RTheory.equations, R3, DXM, XM, RTheory.withDestructors, RTheory.join,
    acJoin, AC.ACSpec.equations, List.flatMap_append, List.mem_append]
  tauto

def senc (s t : T) : T := .func CFun.senc [s, t]
def sdec (s t : T) : T := .func CFun.sdec [s, t]
def m : T := .fresh 9

/-- Maude 3.5.1, the module Tamarin 1.12.0 generates for `builtins: diffie-hellman, xor,
multiset`: `red mun(xor(f(1), f(1)), exp(h(f(3)), mult(f(4), inv(f(4)))))` gives
`mun(zero, h(f(3)))`. -/
example : R3.rNorm (mun (xor a a) (exp (h c) (mult d (inv d)))) = R3.rNorm (mun zero (h c)) := by
  decide +kernel

/-- Maude 3.5.1, the same module: `red exp(xor(mun(f(1),f(2)), mun(f(2),f(1))), f(5))` gives
`exp(zero, f(5))`. -/
example : R3.rNorm (exp (xor (mun a b) (mun b a)) e) = exp zero e := by decide +kernel

/-- Maude 3.5.1, the same module: `red mun(mun(f(1), xor(f(2), zero)), exp(mun(f(1), f(2)),
one))` gives `mun(f(1), f(1), f(2), f(2))`.  All three theories in one term. -/
example : R3.rNorm (mun (mun a (xor b zero)) (exp (mun a b) one)) =
    R3.rNorm (mun (mun a a) (mun b b)) := by decide +kernel

/-- On terms of xor and multiset only, `R3` normalizes as their union. -/
example : R3.rNorm (mun (xor a a) (h c)) = nXM (mun (xor a a) (h c)) := by decide +kernel

/-- A key built across the three theories decrypts. -/
example : R3.rNorm (sdec (senc m (xor (exp (h c) one) (mun a b))) (xor (mun b a) (h c))) = m := by
  decide +kernel

/-- A wrong key does not. -/
example : R3.rNorm (sdec (senc m (xor (h c) (mun a b))) (xor (mun a c) (h c))) ≠ m := by
  decide +kernel

/-- Decryption modulo the three theories, as an equality of the model's theory. -/
theorem sdec_across : EquationalEq R3.equations
    (sdec (senc m (xor (exp (h c) one) (mun a b))) (xor (mun b a) (h c))) m :=
  (R3_normalizing _ _).mpr (by decide +kernel)

end Tamalean.Test.Theories.Combination
