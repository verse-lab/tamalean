module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of the exponent ring

The symbols of the theory (`Theories.ExpRing.Symbols`) and its equations (`Theories.ExpRing.eqs`).
-/

@[expose] public section

namespace Tamalean.Spec.Syntax.Theories.ExpRing

open GTermPattern (x y z)

/-- The five symbols of the exponent ring, their distinctness and their arities (`by decide` at
a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- addition, binary, associative-commutative -/
  add : TSig.FunSym
  /-- the additive inverse, unary -/
  neg : TSig.FunSym
  /-- the unit of `add`, 0-ary -/
  zero : TSig.FunSym
  /-- multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- the five symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one].Nodup
  /-- each symbol has its arity in the builtin `diffie-hellman-additive` -/
  arities : [add, neg, zero, mult, one].map TSig.funArity = [2, 1, 0, 2, 0]

/-- The four rules of a commutative ring besides AC.
Only part of the theory: the theory, `ExpRing.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- x + zero = x
    (.func S.add [x, .func S.zero []], x),
    -- x + neg(x) = zero
    (.func S.add [x, .func S.neg [x]], .func S.zero []),
    -- x * one = x
    (.func S.mult [x, .func S.one []], x),
    -- x * (y + z) = x * y + x * z
    (.func S.mult [x, .func S.add [y, z]], .func S.add [.func S.mult [x, y], .func S.mult [x, z]]) ]

/-- **The exponent ring theory**: AC for `add`, AC for `mult`, then the four rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.add ++ AC.equations S.mult ++ eqsWithoutAC S

end Tamalean.Spec.Syntax.Theories.ExpRing
