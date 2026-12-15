module

public import Tamalean.Spec.Model.Builtin
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of the Diffie–Hellman group

The symbols of the theory (`Theories.DHGroup.Symbols`) and its equations
(`Theories.DHGroup.builtinTheory`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHGroup

open GTermPattern (x y z)

/-- The five symbols of the DH group, their distinctness and their arities (`by decide` at a
concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the group inverse, unary -/
  inv : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- `DH-neutral`, the absorbing base, 0-ary -/
  neutral : TSig.FunSym
  /-- the five symbols are pairwise distinct -/
  distinct : [exp, mult, inv, one, neutral].Nodup
  /-- the arity per symbol -/
  arities : [exp, mult, inv, one, neutral].map TSig.funArity = [2, 2, 1, 0, 0]

/-- Tamarin's thirteen DH rules, read as equations.
Only part of the theory: the theory (`builtinTheory`) adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- 1. exp(x, one) = x
    (.func S.exp [x, .func S.one []], x),
    -- 2. exp(DH-neutral, x) = DH-neutral
    (.func S.exp [.func S.neutral [], x], .func S.neutral []),
    -- 3. exp(exp(x, y), z) = exp(x, mult(y, z))
    (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    -- 4. inv(inv(x)) = x
    (.func S.inv [.func S.inv [x]], x),
    -- 5. inv(one) = one
    (.func S.inv [.func S.one []], .func S.one []),
    -- 6. inv(mult(x, inv(y))) = mult(y, inv(x))
    (.func S.inv [.func S.mult [x, .func S.inv [y]]], .func S.mult [y, .func S.inv [x]]),
    -- 7. mult(mult(x, y), inv(x)) = y
    (.func S.mult [.func S.mult [x, y], .func S.inv [x]], y),
    -- 8. mult(x, inv(x)) = one
    (.func S.mult [x, .func S.inv [x]], .func S.one []),
    -- 9. mult(x, one) = x
    (.func S.mult [x, .func S.one []], x),
    -- 10. mult(mult(x, y), inv(mult(x, z))) = mult(y, inv(z))
    (.func S.mult [.func S.mult [x, y], .func S.inv [.func S.mult [x, z]]],
      .func S.mult [y, .func S.inv [z]]),
    -- 11. mult(x, inv(mult(x, y))) = inv(y)
    (.func S.mult [x, .func S.inv [.func S.mult [x, y]]], .func S.inv [y]),
    -- 12. mult(mult(x, inv(y)), inv(z)) = mult(x, inv(mult(y, z)))
    (.func S.mult [.func S.mult [x, .func S.inv [y]], .func S.inv [z]],
      .func S.mult [x, .func S.inv [.func S.mult [y, z]]]),
    -- 13. mult(inv(x), inv(y)) = inv(mult(x, y))
    (.func S.mult [.func S.inv [x], .func S.inv [y]], .func S.inv [.func S.mult [x, y]]) ]

/-- **The builtin `diffie-hellman`**: its five symbols, its equations, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .diffieHellman
  symbols S := [S.exp, S.mult, S.inv, S.one, S.neutral]
  -- mult(mult(x, y), z) = mult(mult(x, z), y) and mult(x, y) = mult(y, x) (`AC.equations`),
  -- then the thirteen rules above
  equations S := AC.equations S.mult ++ eqsWithoutAC S
  attackerRules _ := []

end Tamalean.Spec.Theories.DHGroup
