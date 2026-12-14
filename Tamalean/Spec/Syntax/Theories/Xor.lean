module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of exclusive or

The symbols of the theory (`Theories.Xor.Symbols`) and its equations (`Theories.Xor.eqs`).
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Normalization

/-- The two symbols of xor: the binary `xor` and its unit `zero`, a 0-ary function symbol.  A
model names them in its xor builtin (`Model.Builtin.xor`). -/
structure Symbols (TSig : GTermSignature) where
  /-- exclusive or, binary, associative-commutative -/
  xor : TSig.FunSym
  /-- the unit of `xor`, 0-ary -/
  zero : TSig.FunSym

/-- The xor equations besides AC: `x ⊕ 0 = x` and `x ⊕ x = 0`.
Only part of the theory: the theory, `Xor.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [((.func S.xor [.metaVar ⟨0⟩, .func S.zero []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
   ((.func S.xor [.metaVar ⟨0⟩, .metaVar ⟨0⟩] : GTermPattern TSig),
      (.func S.zero [] : GTermPattern TSig))]

/-- **The xor theory**: AC for `xor`, then `x ⊕ 0 = x` and `x ⊕ x = 0`. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.xor ++ eqsWithoutAC S

end Tamalean.Theories.Xor
