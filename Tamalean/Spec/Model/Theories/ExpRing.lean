module

public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of the exponent ring

The symbols of the theory (`Theories.ExpRing.Symbols`) and its rules besides AC
(`Theories.ExpRing.eqsWithoutAC`), which the Diffie–Hellman module's equations include.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.ExpRing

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
  /-- the arity per symbol -/
  arities : [add, neg, zero, mult, one].map TSig.funArity = [2, 1, 0, 2, 0]

/-- The four rules of a commutative ring besides AC.
Only part of a theory: the Diffie–Hellman module's (`DHModule.builtinTheory`) adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- x + zero = x
    (.func S.add [x, .func S.zero []], x),
    -- x + neg(x) = zero
    (.func S.add [x, .func S.neg [x]], .func S.zero []),
    -- x * one = x
    (.func S.mult [x, .func S.one []], x),
    -- x * (y + z) = x * y + x * z
    (.func S.mult [x, .func S.add [y, z]], .func S.add [.func S.mult [x, y], .func S.mult [x, z]]) ]

end Tamalean.Spec.Theories.ExpRing
