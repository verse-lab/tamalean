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

/-- The equations of Diffie–Hellman as Tamarin's manual states them, for exponentiation `exp`,
the product `mult` of exponents, its inverse `inv` and unit `one`, and the absorbing base
`neutral` (`DH-neutral`): `mult` is associative and commutative (`AC.equations`), and five
axioms. -/
def equations {TSig : GTermSignature} (exp mult inv one neutral : TSig.FunSym) : Equations TSig :=
  AC.equations mult ++
  [ -- exp(exp(x, y), z) = exp(x, mult(y, z))
    (.func exp [.func exp [x, y], z], .func exp [x, .func mult [y, z]]),
    -- exp(x, one) = x
    (.func exp [x, .func one []], x),
    -- mult(x, one) = x
    (.func mult [x, .func one []], x),
    -- mult(x, inv(x)) = one
    (.func mult [x, .func inv [x]], .func one []),
    -- exp(DH-neutral, x) = DH-neutral
    (.func exp [.func neutral [], x], .func neutral []) ]

/-- **The builtin `diffie-hellman`**: exponentiation `exp` (binary), the product `mult` of
exponents (binary, associative and commutative), its inverse `inv` (unary) and unit `one`
(0-ary), the absorbing base `neutral` (`DH-neutral`, 0-ary), their equations, and no attacker
rule. -/
def theory {Sig : GProtocolSignature} (exp mult inv one neutral : Sig.FunSym) : Theory Sig where
  symbols := [exp, mult, inv, one, neutral]
  equations := equations exp mult inv one neutral

end Tamalean.Spec.Theories.DHGroup
