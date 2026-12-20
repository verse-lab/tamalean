module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.Theory

/-!
# Multiset union, described per symbol

`perSymbol mun`: `mun` is associative and commutative, with no unit and nothing else
(`SymbolNorm.acOnly`).  The facts per symbol (`laws`) are those of AC alone.  The rewrite theory
the frontend gives a model over multiset union, `RTheory.ofAC (AC.acSpec₁ mun)`, is the table's,
run by the engine's AC code (`ofAC_eq`).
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

theorem acSpec_eq : AC.acSpec₁ mun = (perSymbol mun).acSpec := rfl

theorem isOpaque_eq : (AC.acSpec₁ mun).undeclared = (perSymbol mun).isOpaque := by
  funext f
  by_cases hf : mun = f <;>
    simp [AC.ACSpec.undeclared, AC.declFor_acSpec₁, SymbolNormalizer.isOpaque, perSymbol, hf]

theorem shapeSafe_eq : constTrue = (perSymbol mun).shapeSafe := by
  funext f
  simp [constTrue, SymbolNormalizer.shapeSafe, perSymbol, SymbolNorm.keepsShape]

/-- **The engine's AC normalizer is the table's.** -/
theorem top_eq : AC.acTop (AC.acSpec₁ mun) = (perSymbol mun).top := by
  funext f args
  by_cases hf : f = mun
  · subst hf; rw [top_acOnly (lookup_mun f)]
  · rw [top_of_isOpaque (by rw [← isOpaque_eq]; simp [AC.ACSpec.undeclared, AC.declFor_acSpec₁,
      Ne.symm hf]) args]
    exact AC.acTop_none _ _ _ (by simp [AC.declFor_acSpec₁, Ne.symm hf])

/-- **Multiset union's facts per symbol**: AC alone. -/
theorem laws :
    LawfulSymbolNormalizer (perSymbol mun) (Tamalean.Spec.Theories.AC.equations mun) := by
  symbol_normalizer_laws [perSymbol]

/-- **Multiset union's rewrite theory is its table's**, with the engine's AC code. -/
theorem ofAC_eq [Destructors TSig] : RTheory.ofAC (AC.acSpec₁ mun) =
    SymbolNormalizer.rtheoryWith (laws mun) (AC.acSpec₁ mun) (acSpec_eq mun)
      (AC.acTop (AC.acSpec₁ mun))
      (top_eq mun) (AC.acSpec₁ mun).undeclared (isOpaque_eq mun) constTrue (shapeSafe_eq mun) :=
  rfl

end Tamalean.Metatheory.Theories.Multiset
