module

public import Tamalean.Spec.Syntax.Theories.ExpRing

/-!
# The equations of Diffie–Hellman over an exponent ring

The symbols of the theory (`Theories.DHRing.Symbols`) and its equations (`Theories.DHRing.eqs`).
-/

@[expose] public section

namespace Tamalean.Spec.Syntax.Theories.DHRing

open GTermPattern (x y z)

/-- The seven symbols: the exponent ring's five, exponentiation and `DH-neutral`, their
distinctness and their arities (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponent addition, binary, associative-commutative -/
  add : TSig.FunSym
  /-- the additive inverse, unary -/
  neg : TSig.FunSym
  /-- the unit of `add`, 0-ary -/
  zero : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- `DH-neutral`, the group's unit, 0-ary -/
  neutral : TSig.FunSym
  /-- the seven symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one, exp, neutral].Nodup
  /-- each symbol has its arity in the builtin `diffie-hellman-additive` -/
  arities : [add, neg, zero, mult, one, exp, neutral].map TSig.funArity = [2, 1, 0, 2, 0, 2, 0]

/-- The exponent ring's five symbols. -/
def Symbols.toRing {TSig : GTermSignature} (S : Symbols TSig) : ExpRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.exp, S.neutral])
  arities := by simpa using congrArg (List.take 5) S.arities

/-- The four rules of exponentiation. -/
def expRules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    (.func S.exp [x, .func S.one []], x),
    -- exp(DH-neutral, x) = DH-neutral
    (.func S.exp [.func S.neutral [], x], .func S.neutral []),
    -- exp(exp(x, y), z) = exp(x, y * z)
    (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    -- exp(x, zero) = DH-neutral
    (.func S.exp [x, .func S.zero []], .func S.neutral []) ]

/-- The rules besides AC: the ring's four, then exponentiation's four.
Only part of the theory: the theory, `DHRing.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  ExpRing.eqsWithoutAC S.toRing ++ expRules S

/-- **The theory**: AC for `add` and `mult`, then the eight rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.add ++ AC.equations S.mult ++ eqsWithoutAC S

end Tamalean.Spec.Syntax.Theories.DHRing
