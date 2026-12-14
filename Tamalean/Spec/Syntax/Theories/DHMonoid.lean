module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of the Diffie–Hellman monoid

The symbols of the theory (`Theories.DHMonoid.Symbols`) and its equations
(`Theories.DHMonoid.eqs`).
-/

@[expose] public section

namespace Tamalean.Spec.Syntax.Theories.DHMonoid

open GTermPattern (x y z)

/-- The four symbols of the DH monoid, their distinctness and their arities (`by decide` at a
concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- `DH-neutral`, the absorbing base, 0-ary -/
  neutral : TSig.FunSym
  /-- the four symbols are pairwise distinct -/
  distinct : [exp, mult, one, neutral].Nodup
  /-- each symbol has its arity in Tamarin's builtin `diffie-hellman` -/
  arities : [exp, mult, one, neutral].map TSig.funArity = [2, 2, 0, 0]

/-- The four inverse-free rules of Tamarin's DH theory, read as equations.
Only part of the theory: the theory, `DHMonoid.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    (.func S.exp [x, .func S.one []], x),
    -- exp(DH-neutral, x) = DH-neutral
    (.func S.exp [.func S.neutral [], x], .func S.neutral []),
    -- exp(exp(x, y), z) = exp(x, mult(y, z))
    (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    -- mult(x, one) = x
    (.func S.mult [x, .func S.one []], x) ]

/-- **The DH monoid theory**: AC for `mult`, then the four rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.mult ++ eqsWithoutAC S

end Tamalean.Spec.Syntax.Theories.DHMonoid
