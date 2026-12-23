module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of the Diffie–Hellman group

The equations of the theory (`Theories.DHGroup.equations`) and the theory
(`Theories.DHGroup.theory`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHGroup

open GTermPattern (x y z)

/-- The equations of Diffie–Hellman, for exponentiation `exp`, the product `mult` of exponents,
its inverse `inv` and unit `one`, and the absorbing base `neutral` (`DH-neutral`):
mult(mult(x, y), z) = mult(mult(x, z), y) and mult(x, y) = mult(y, x) (`AC.equations`), then
Tamarin's thirteen DH rules, read as equations. -/
def equations {TSig : GTermSignature} (exp mult inv one neutral : TSig.FunSym) : Equations TSig :=
  AC.equations mult ++
  [ -- 1. exp(x, one) = x
    (.func exp [x, .func one []], x),
    -- 2. exp(DH-neutral, x) = DH-neutral
    (.func exp [.func neutral [], x], .func neutral []),
    -- 3. exp(exp(x, y), z) = exp(x, mult(y, z))
    (.func exp [.func exp [x, y], z], .func exp [x, .func mult [y, z]]),
    -- 4. inv(inv(x)) = x
    (.func inv [.func inv [x]], x),
    -- 5. inv(one) = one
    (.func inv [.func one []], .func one []),
    -- 6. inv(mult(x, inv(y))) = mult(y, inv(x))
    (.func inv [.func mult [x, .func inv [y]]], .func mult [y, .func inv [x]]),
    -- 7. mult(mult(x, y), inv(x)) = y
    (.func mult [.func mult [x, y], .func inv [x]], y),
    -- 8. mult(x, inv(x)) = one
    (.func mult [x, .func inv [x]], .func one []),
    -- 9. mult(x, one) = x
    (.func mult [x, .func one []], x),
    -- 10. mult(mult(x, y), inv(mult(x, z))) = mult(y, inv(z))
    (.func mult [.func mult [x, y], .func inv [.func mult [x, z]]],
      .func mult [y, .func inv [z]]),
    -- 11. mult(x, inv(mult(x, y))) = inv(y)
    (.func mult [x, .func inv [.func mult [x, y]]], .func inv [y]),
    -- 12. mult(mult(x, inv(y)), inv(z)) = mult(x, inv(mult(y, z)))
    (.func mult [.func mult [x, .func inv [y]], .func inv [z]],
      .func mult [x, .func inv [.func mult [y, z]]]),
    -- 13. mult(inv(x), inv(y)) = inv(mult(x, y))
    (.func mult [.func inv [x], .func inv [y]], .func inv [.func mult [x, y]]) ]

/-- **The builtin `diffie-hellman`**: exponentiation `exp` (binary), the product `mult` of
exponents (binary, associative and commutative), its inverse `inv` (unary) and unit `one`
(0-ary), the absorbing base `neutral` (`DH-neutral`, 0-ary), their equations, and no attacker
rule. -/
def theory {Sig : GProtocolSignature} (exp mult inv one neutral : Sig.FunSym) : Theory Sig where
  symbols := [exp, mult, inv, one, neutral]
  equations := equations exp mult inv one neutral

end Tamalean.Spec.Theories.DHGroup
