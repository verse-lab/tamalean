module

public import Tamalean.Spec.Model.Builtin
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of the Diffie–Hellman module

The symbols of the theory (`Theories.DHModule.Symbols`) and its equations
(`Theories.DHModule.builtinTheory`).

The module's equations are built in three layers, each with its symbols and its rules besides
AC: the commutative ring of exponents (`DHModule.ExpRing`), exponentiation over that ring
(`DHModule.DHRing`), and the module itself, with the product of group elements.  The first two
are not builtins of their own: they are here only for the module's equations.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHModule

open GTermPattern (x y z)

/-! ## The exponent ring -/

namespace ExpRing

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
Only part of a theory: the module's equations (`DHModule.builtinTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- x + zero = x
    (.func S.add [x, .func S.zero []], x),
    -- x + neg(x) = zero
    (.func S.add [x, .func S.neg [x]], .func S.zero []),
    -- x * one = x
    (.func S.mult [x, .func S.one []], x),
    -- x * (y + z) = x * y + x * z
    (.func S.mult [x, .func S.add [y, z]], .func S.add [.func S.mult [x, y], .func S.mult [x, z]]) ]

end ExpRing

/-! ## Diffie–Hellman over the exponent ring -/

namespace DHRing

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
  /-- the arity per symbol -/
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
Only part of a theory: the module's equations (`DHModule.builtinTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  ExpRing.eqsWithoutAC S.toRing ++ expRules S

end DHRing

/-! ## The module -/

/-- The eight symbols: exponentiation over the exponent ring's seven and the product of group
elements, their distinctness and their arities (`by decide` at a concrete signature). -/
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
  /-- `DH-neutral`, the unit of `gmult`, 0-ary -/
  neutral : TSig.FunSym
  /-- the product of group elements, binary, associative-commutative -/
  gmult : TSig.FunSym
  /-- the eight symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one, exp, neutral, gmult].Nodup
  /-- the arity per symbol -/
  arities : [add, neg, zero, mult, one, exp, neutral, gmult].map TSig.funArity =
    [2, 1, 0, 2, 0, 2, 0, 2]

/-- Exponentiation over the exponent ring: the seven symbols but `gmult`. -/
abbrev Symbols.toDHRing {TSig : GTermSignature} (S : Symbols TSig) : DHRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  exp := S.exp
  neutral := S.neutral
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.gmult])
  arities := by simpa using congrArg (List.take 7) S.arities

/-- The three rules of the module besides those of exponentiation over the ring. -/
def modRules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    (.func S.exp [.func S.gmult [x, y], z], .func S.gmult [.func S.exp [x, z], .func S.exp [y, z]]),
    -- gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    (.func S.gmult [.func S.exp [x, y], .func S.exp [x, z]], .func S.exp [x, .func S.add [y, z]]),
    -- gmult(x, DH-neutral) = x
    (.func S.gmult [x, .func S.neutral []], x) ]

/-- The rules besides AC: those of exponentiation over the ring, then the module's three.
Only part of the theory: the theory (`builtinTheory`) adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  DHRing.eqsWithoutAC S.toDHRing ++ modRules S

/-- **The builtin `diffie-hellman-additive`**: its eight symbols, its equations, and no attacker
rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .diffieHellmanAdditive
  symbols S := [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult]
  -- (x + y) + z = (x + z) + y and x + y = y + x (`AC.equations`),
  -- (x * y) * z = (x * z) * y and x * y = y * x,
  -- gmult(gmult(x, y), z) = gmult(gmult(x, z), y) and gmult(x, y) = gmult(y, x),
  -- then the ring's four rules, exponentiation's four and the module's three above
  equations S :=
    AC.equations S.add ++ AC.equations S.mult ++ AC.equations S.gmult ++ eqsWithoutAC S
  attackerRules _ := []

end Tamalean.Spec.Theories.DHModule
