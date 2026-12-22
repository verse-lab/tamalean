module

public import Tamalean.Engine.Theory.SymbolNormalizer

/-!
# xor, described per symbol

`perSymbol xr zr`: `xr` is associative and commutative with the unit `zr`, and two equal atoms
cancel (`MergeForm.cancel`); `zr` is kept.  Precompiled, so that the search reads the table as
native data.
-/

@[expose] public section

namespace Tamalean.Engine.Theories.Xor

variable {TSig : Spec.GTermSignature} (xr zr : TSig.FunSym)

/-- **xor, described per symbol.**  `zr` has an entry of its own unless it is `xr`. -/
def perSymbol : SymbolNormalizer TSig where
  entries := (xr, .ac zr (some .cancel)) :: if xr = zr then [] else [(zr, .kept)]
  nodup := by split <;> simp_all

end Tamalean.Engine.Theories.Xor
