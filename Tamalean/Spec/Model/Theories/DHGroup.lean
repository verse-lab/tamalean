module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# Diffie–Hellman

The builtin `diffie-hellman`: exponentiation `exp`, the product of exponents `mult` (associative
and commutative), its inverse `inv` and unit `one`, the absorbing base `DH_neutral`, and Tamarin's
thirteen rules read as equations.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHGroup

open GTermPattern (x y z)

/-- Exponentiation. -/
def exp : Decl := ⟨"exp", 2⟩
/-- The product of exponents. -/
def mult : Decl := ⟨"mult", 2⟩
/-- The inverse of an exponent. -/
def inv : Decl := ⟨"inv", 1⟩
/-- The unit of `mult`. -/
def one : Decl := ⟨"one", 0⟩
/-- `DH-neutral`, the absorbing base. -/
def neutral : Decl := ⟨"DH_neutral", 0⟩

/-- **The builtin `diffie-hellman`**: `mult(mult(x, y), z) = mult(mult(x, z), y)` and
`mult(x, y) = mult(y, x)` (`AC.equations`), then Tamarin's thirteen rules. -/
def theory : Theory where
  decls := [exp, mult, inv, one, neutral]
  equations :=
    AC.equations mult.sym ++
    [ -- 1. exp(x, one) = x
      (.func exp.sym [x, .func one.sym []], x),
      -- 2. exp(DH-neutral, x) = DH-neutral
      (.func exp.sym [.func neutral.sym [], x], .func neutral.sym []),
      -- 3. exp(exp(x, y), z) = exp(x, mult(y, z))
      (.func exp.sym [.func exp.sym [x, y], z], .func exp.sym [x, .func mult.sym [y, z]]),
      -- 4. inv(inv(x)) = x
      (.func inv.sym [.func inv.sym [x]], x),
      -- 5. inv(one) = one
      (.func inv.sym [.func one.sym []], .func one.sym []),
      -- 6. inv(mult(x, inv(y))) = mult(y, inv(x))
      (.func inv.sym [.func mult.sym [x, .func inv.sym [y]]],
        .func mult.sym [y, .func inv.sym [x]]),
      -- 7. mult(mult(x, y), inv(x)) = y
      (.func mult.sym [.func mult.sym [x, y], .func inv.sym [x]], y),
      -- 8. mult(x, inv(x)) = one
      (.func mult.sym [x, .func inv.sym [x]], .func one.sym []),
      -- 9. mult(x, one) = x
      (.func mult.sym [x, .func one.sym []], x),
      -- 10. mult(mult(x, y), inv(mult(x, z))) = mult(y, inv(z))
      (.func mult.sym [.func mult.sym [x, y], .func inv.sym [.func mult.sym [x, z]]],
        .func mult.sym [y, .func inv.sym [z]]),
      -- 11. mult(x, inv(mult(x, y))) = inv(y)
      (.func mult.sym [x, .func inv.sym [.func mult.sym [x, y]]], .func inv.sym [y]),
      -- 12. mult(mult(x, inv(y)), inv(z)) = mult(x, inv(mult(y, z)))
      (.func mult.sym [.func mult.sym [x, .func inv.sym [y]], .func inv.sym [z]],
        .func mult.sym [x, .func inv.sym [.func mult.sym [y, z]]]),
      -- 13. mult(inv(x), inv(y)) = inv(mult(x, y))
      (.func mult.sym [.func inv.sym [x], .func inv.sym [y]],
        .func inv.sym [.func mult.sym [x, y]]) ]

end Tamalean.Spec.Theories.DHGroup
