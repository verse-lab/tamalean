module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.Theory

/-!
# Multiset union, described per symbol

`perSymbol mun`: `mun` is associative and commutative, with no unit and nothing else
(`SymbolNorm.acOnly`).  The facts per symbol (`laws`) are those of AC alone, and the rewrite
theory the engine runs is the table's (`rtheory`), at whose one symbol it is a union (`unionAt`).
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

/-- **Multiset union as a rewrite theory modulo AC**: its table's. -/
abbrev rtheory : RTheory TSig := SymbolNormalizer.rtheory (perSymbol mun) _ _ (laws mun)

/-- **Multiset union is composable**, from its table. -/
theorem rtheory_composable : (rtheory mun).Composable := SymbolNormalizer.composable (laws mun)

/-- **`mun` is a union of the multiset theory's rewrite theory**: its one entry is AC alone. -/
theorem unionAt [Destructors TSig] : (rtheory mun).UnionAt mun := unionAt_acOnly _ (lookup_mun mun)

end Tamalean.Metatheory.Theories.Multiset
