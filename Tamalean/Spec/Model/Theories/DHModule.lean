module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of the Diffie–Hellman module

The equations of the theory (`Theories.DHModule.equations`) and the theory
(`Theories.DHModule.theory`).

The module's equations come in three layers, each with its rules besides AC: the commutative
ring of exponents, exponentiation over that ring, and the module itself, with the product of
group elements.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHModule

open GTermPattern (x y z)

/-- The equations of the module, for exponent addition `add`, its inverse `neg` and unit `zero`,
exponent multiplication `mult` and its unit `one`, exponentiation `exp`, `DH-neutral`
(`neutral`) and the product `gmult` of group elements: AC of `add`, `mult` and `gmult`
(`AC.equations`), then the ring's four rules, exponentiation's four and the module's three. -/
def equations {TSig : GTermSignature} (add neg zero mult one exp neutral gmult : TSig.FunSym) :
    Equations TSig :=
  AC.equations add ++ AC.equations mult ++ AC.equations gmult ++
  [ -- the exponent ring: x + zero = x
    (.func add [x, .func zero []], x),
    -- x + neg(x) = zero
    (.func add [x, .func neg [x]], .func zero []),
    -- x * one = x
    (.func mult [x, .func one []], x),
    -- x * (y + z) = x * y + x * z
    (.func mult [x, .func add [y, z]], .func add [.func mult [x, y], .func mult [x, z]]),
    -- exponentiation over the ring: exp(x, one) = x
    (.func exp [x, .func one []], x),
    -- exp(DH-neutral, x) = DH-neutral
    (.func exp [.func neutral [], x], .func neutral []),
    -- exp(exp(x, y), z) = exp(x, y * z)
    (.func exp [.func exp [x, y], z], .func exp [x, .func mult [y, z]]),
    -- exp(x, zero) = DH-neutral
    (.func exp [x, .func zero []], .func neutral []),
    -- the module: exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    (.func exp [.func gmult [x, y], z], .func gmult [.func exp [x, z], .func exp [y, z]]),
    -- gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    (.func gmult [.func exp [x, y], .func exp [x, z]], .func exp [x, .func add [y, z]]),
    -- gmult(x, DH-neutral) = x
    (.func gmult [x, .func neutral []], x) ]

/-- **The builtin `diffie-hellman-additive`**: exponent addition `add` (binary, associative and
commutative), its inverse `neg` (unary) and unit `zero` (0-ary), exponent multiplication `mult`
(binary, associative and commutative) and its unit `one` (0-ary), exponentiation `exp`
(binary), `DH-neutral` (`neutral`, 0-ary), the product `gmult` of group elements (binary,
associative and commutative), their equations, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (add neg zero mult one exp neutral gmult : Sig.FunSym) :
    Theory Sig where
  symbols := [add, neg, zero, mult, one, exp, neutral, gmult]
  equations := equations add neg zero mult one exp neutral gmult

end Tamalean.Spec.Theories.DHModule
