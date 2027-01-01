module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# Diffie–Hellman

The builtin `diffie-hellman`: exponentiation `exp`, the product of exponents `mult` (associative
and commutative), its inverse `inv` and unit `one`, the absorbing base `DH_neutral`, and five
axioms, as Tamarin's manual states them. Note that our engine uses other axioms, the same 13
that also Tamarin uses, which are proven to be equivalent to those stated here.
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
`mult(x, y) = mult(y, x)` (`AC.equations`), then five axioms. -/
def theory : Theory where
  decls := [exp, mult, inv, one, neutral]
  equations :=
    AC.equations mult.sym ++
    [ -- exp(exp(x, y), z) = exp(x, mult(y, z))
      (.func exp.sym [.func exp.sym [x, y], z], .func exp.sym [x, .func mult.sym [y, z]]),
      -- exp(x, one) = x
      (.func exp.sym [x, .func one.sym []], x),
      -- mult(x, one) = x
      (.func mult.sym [x, .func one.sym []], x),
      -- mult(x, inv(x)) = one
      (.func mult.sym [x, .func inv.sym [x]], .func one.sym []),
      -- exp(DH-neutral, x) = DH-neutral
      (.func exp.sym [.func neutral.sym [], x], .func neutral.sym []) ]

end Tamalean.Spec.Theories.DHGroup
