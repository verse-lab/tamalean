module

public import Tamalean.Spec.Model.Builtin
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of exclusive or

The symbols of the theory (`Theories.Xor.Symbols`) and its equations (`Theories.Xor.builtinTheory`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Xor

open GTermPattern (x)

/-- The two symbols of xor: the binary `xor` and its unit `zero`, a 0-ary function symbol, and
their arities (`by decide` at a concrete signature).  A model names them in its xor builtin
(`Model.Builtin`). -/
structure Symbols (TSig : GTermSignature) where
  /-- exclusive or, binary, associative-commutative -/
  xor : TSig.FunSym
  /-- the unit of `xor`, 0-ary -/
  zero : TSig.FunSym
  /-- the arity per symbol -/
  arities : [xor, zero].map TSig.funArity = [2, 0]

/-- The xor equations besides AC: `x ⊕ 0 = x` and `x ⊕ x = 0`.
Only part of the theory: the theory (`builtinTheory`) adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- x ⊕ zero = x
    (.func S.xor [x, .func S.zero []], x),
    -- x ⊕ x = zero
    (.func S.xor [x, x], .func S.zero []) ]

/-- **The xor builtin**: its two symbols, its equations, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .xor
  symbols S := [S.xor, S.zero]
  -- (x ⊕ y) ⊕ z = (x ⊕ z) ⊕ y and x ⊕ y = y ⊕ x (`AC.equations`), then the two above
  equations S := AC.equations S.xor ++ eqsWithoutAC S
  attackerRules _ := []

end Tamalean.Spec.Theories.Xor
