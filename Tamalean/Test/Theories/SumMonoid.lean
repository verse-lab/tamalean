module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts

/-!
# A sum that never cancels, as a theory a model supplies

A commutative monoid: `madd` is associative and commutative with the unit `mzero`, and no two
atoms merge.  Written as a table, `madd ↦ .ac mzero none` and a kept unit, which a model supplies
with `with_theories`; the search splits a sum at `madd` on its tables
(`SymbolNormalizer.acTable?`, `SymbolNormalizer.sortTable?`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SumMonoid

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open GTermPattern (x)

variable {TSig : GTermSignature}

/-- The two symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  madd : TSig.FunSym
  mzero : TSig.FunSym
  distinct : [madd, mzero].Nodup
  arities : [madd, mzero].map TSig.funArity = [2, 0]

def madd : Decl := ⟨"madd", 2⟩
def mzero : Decl := ⟨"mzero", 0⟩

/-- **The theory**: AC for `madd`, with the unit `mzero`. -/
def theory : Theory where
  decls := [madd, mzero]
  equations := Theories.AC.equations madd.sym ++ [(.func madd.sym [x, .func mzero.sym []], x)]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.madd ++ [(.func S.madd [x, .func S.mzero []], x)]

/-- In a model with the theory, its two declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ madd.sym, ρ mzero.sym, ι.nodup_map (l := [madd.sym, mzero.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.madd, .ac S.mzero none), (S.mzero, .kept)]
  nodup := S.distinct

theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol]

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: one theory, which cancels at most to an argument. -/
instance tableParts : TableParts theory where
  parts := [⟨[madd.sym, mzero.sym], some .nonCancelling⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end Tamalean.Test.Theories.SumMonoid
