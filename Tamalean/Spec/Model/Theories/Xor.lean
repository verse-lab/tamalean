module

public import Tamalean.Spec.Model.BuiltinTheory
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of exclusive or

The symbols of the theory (`Theories.Xor.Symbols`) and its equations (`Theories.Xor.eqs`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Xor

open GTermPattern (x)

/-- The two symbols of xor: the binary `xor` and its unit `zero`, a 0-ary function symbol, and
their arities (`by decide` at a concrete signature).  A model names them in its xor builtin
(`Model.Builtin.xor`). -/
structure Symbols (TSig : GTermSignature) where
  /-- exclusive or, binary, associative-commutative -/
  xor : TSig.FunSym
  /-- the unit of `xor`, 0-ary -/
  zero : TSig.FunSym
  /-- the arity per symbol -/
  arities : [xor, zero].map TSig.funArity = [2, 0]

/-- The xor equations besides AC: `x ⊕ 0 = x` and `x ⊕ x = 0`.
Only part of the theory: the theory, `Xor.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ (.func S.xor [x, .func S.zero []], x),
    (.func S.xor [x, x], .func S.zero []) ]

/-- **The xor theory**: AC for `xor`, then `x ⊕ 0 = x` and `x ⊕ x = 0`. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.xor ++ eqsWithoutAC S

/-- **The xor builtin**: its two symbols, its equations, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  symbols S := [S.xor, S.zero]
  equations := eqs
  attackerRules _ := []

end Tamalean.Spec.Theories.Xor
