module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.Theory

/-!
# Multiset union, described per symbol

`perSymbol mun`: `mun` is associative and commutative, with no unit and nothing else
(`SymbolNorm.acOnly`).  The facts per symbol (`laws`) are those of AC alone.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.Multiset

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.SymbolNormalizer

variable {TSig : GTermSignature} (mun : TSig.FunSym)

/-- **Multiset union, described per symbol.** -/
def perSymbol : SymbolNormalizer TSig where
  entries := [(mun, .acOnly)]
  nodup := by simp

theorem lookup_mun : (perSymbol mun).lookup mun = some .acOnly := by
  simp [SymbolNormalizer.lookup, perSymbol]

/-- **Multiset union's facts per symbol**: AC alone. -/
theorem laws :
    LawfulSymbolNormalizer (perSymbol mun) (Tamalean.Spec.Theories.AC.equations mun) := by
  symbol_normalizer_laws [perSymbol]

end Tamalean.Metatheory.Theories.Multiset
