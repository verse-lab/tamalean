module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# The additive Diffie–Hellman module

The builtin `diffie-hellman-additive`: group elements over the commutative ring of exponents,
without inverses of exponents.  The ring has `add`, `neg`, `DH_zero`, `mult` and `one`;
exponentiation `exp` and the unit `DH_neutral` act on group elements, whose product is `gmult`.
The three binary operations are associative and commutative.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHModule

open GTermPattern (x y z)

/-- The sum of exponents. -/
def add : Decl := ⟨"add", 2⟩
/-- The additive inverse of an exponent. -/
def neg : Decl := ⟨"neg", 1⟩
/-- The unit of `add`. -/
def zero : Decl := ⟨"DH_zero", 0⟩
/-- The product of exponents. -/
def mult : Decl := ⟨"mult", 2⟩
/-- The unit of `mult`. -/
def one : Decl := ⟨"one", 0⟩
/-- Exponentiation. -/
def exp : Decl := ⟨"exp", 2⟩
/-- `DH-neutral`, the unit of `gmult`. -/
def neutral : Decl := ⟨"DH_neutral", 0⟩
/-- The product of group elements. -/
def gmult : Decl := ⟨"gmult", 2⟩

/-- **The builtin `diffie-hellman-additive`**: AC of `add`, `mult` and `gmult`
(`AC.equations`), the four rules of a commutative ring, the four of exponentiation and the three
of the module. -/
def theory : Theory where
  decls := [add, neg, zero, mult, one, exp, neutral, gmult]
  equations :=
    AC.equations add.sym ++ AC.equations mult.sym ++ AC.equations gmult.sym ++
    [ -- the ring: x + zero = x
      (.func add.sym [x, .func zero.sym []], x),
      -- x + neg(x) = zero
      (.func add.sym [x, .func neg.sym [x]], .func zero.sym []),
      -- x * one = x
      (.func mult.sym [x, .func one.sym []], x),
      -- x * (y + z) = x * y + x * z
      (.func mult.sym [x, .func add.sym [y, z]],
        .func add.sym [.func mult.sym [x, y], .func mult.sym [x, z]]),
      -- exponentiation: exp(x, one) = x
      (.func exp.sym [x, .func one.sym []], x),
      -- exp(DH-neutral, x) = DH-neutral
      (.func exp.sym [.func neutral.sym [], x], .func neutral.sym []),
      -- exp(exp(x, y), z) = exp(x, y * z)
      (.func exp.sym [.func exp.sym [x, y], z], .func exp.sym [x, .func mult.sym [y, z]]),
      -- exp(x, zero) = DH-neutral
      (.func exp.sym [x, .func zero.sym []], .func neutral.sym []),
      -- the module: exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
      (.func exp.sym [.func gmult.sym [x, y], z],
        .func gmult.sym [.func exp.sym [x, z], .func exp.sym [y, z]]),
      -- gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
      (.func gmult.sym [.func exp.sym [x, y], .func exp.sym [x, z]],
        .func exp.sym [x, .func add.sym [y, z]]),
      -- gmult(x, DH-neutral) = x
      (.func gmult.sym [x, .func neutral.sym []], x) ]

end Tamalean.Spec.Theories.DHModule
