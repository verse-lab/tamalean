module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# Exclusive or

The builtin `xor`: `xor`, associative and commutative, with its unit `zero` and `x ⊕ x = zero`.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Xor

open GTermPattern (x)

/-- Exclusive or. -/
def xor : Decl := ⟨"xor", 2⟩
/-- The unit of `xor`. -/
def zero : Decl := ⟨"zero", 0⟩

/-- **The builtin `xor`**: (x ⊕ y) ⊕ z = (x ⊕ z) ⊕ y and x ⊕ y = y ⊕ x (`AC.equations`),
`x ⊕ zero = x` and `x ⊕ x = zero`. -/
def theory : Theory where
  decls := [xor, zero]
  equations :=
    -- (x ⊕ y) ⊕ z = (x ⊕ z) ⊕ y and x ⊕ y = y ⊕ x
    AC.equations xor.sym ++
    [ -- x ⊕ zero = x
      (.func xor.sym [x, .func zero.sym []], x),
      -- x ⊕ x = zero
      (.func xor.sym [x, x], .func zero.sym []) ]

end Tamalean.Spec.Theories.Xor
