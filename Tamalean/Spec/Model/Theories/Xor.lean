module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of exclusive or

The equations of the theory (`Theories.Xor.equations`) and the theory (`Theories.Xor.theory`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Xor

open GTermPattern (x)

/-- The equations of exclusive or `xor` and its unit `zero`: (x ⊕ y) ⊕ z = (x ⊕ z) ⊕ y and
x ⊕ y = y ⊕ x (`AC.equations`), `x ⊕ 0 = x` and `x ⊕ x = 0`. -/
def equations {TSig : GTermSignature} (xor zero : TSig.FunSym) : Equations TSig :=
  AC.equations xor ++
  [ -- x ⊕ zero = x
    (.func xor [x, .func zero []], x),
    -- x ⊕ x = zero
    (.func xor [x, x], .func zero []) ]

/-- **The xor builtin**: exclusive or `xor` (binary, associative and commutative) and its unit
`zero` (0-ary), their equations, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (xor zero : Sig.FunSym) : Theory Sig where
  symbols := [xor, zero]
  equations := equations xor zero

end Tamalean.Spec.Theories.Xor
