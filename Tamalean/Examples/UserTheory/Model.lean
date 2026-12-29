module

public import Tamalean
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A theory of one's own, supplied to the model the reader reads

The theory (`Comb.theory`): one binary symbol `comb`, associative and commutative, and nothing
else; its normalizer is described per symbol (`Comb.perSymbol`).  Tamarin's development version
declares such a symbol with `functions: comb/2 [AC]`; release 1.12.0 cannot, and the reader does
not read `[AC]` yet.

`comb_key.spthy` declares `comb` as a free function.  `with_theories [Comb.theory]` makes it the
theory's symbol: the reader puts the theory among the model's theories, and the frontend emits for
it what it emits for a builtin.  The file's lemmas are then statements of that model
(`CombKey.Lemmas`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.UserTheory

namespace Comb

/-- The symbol of the theory and its arity (`rfl` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- the associative and commutative symbol -/
  comb : TSig.FunSym
  /-- the arity of `comb` -/
  arities : [comb].map TSig.funArity = [2]

/-- The associative and commutative symbol. -/
def comb : Decl := ⟨"comb", 2⟩

/-- **The theory**: one symbol, associative and commutative (`AC.equations`), with no attacker
rule. -/
def theory : Theory where
  decls := [comb]
  equations := Theories.AC.equations comb.sym

/-- The theory over its symbol, for the engine. -/
instance equationalTheory : Engine.EquationalTheory Symbols where
  equations S := Theories.AC.equations S.comb

/-- In a model with the theory, its declaration. -/
instance impl : Engine.TheoryImpl theory Symbols where
  symbolsIn ι := ⟨ι.fn comb.sym, by simp only [List.map, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

open Tamalean.Engine in
/-- **The theory, described per symbol**: `comb` is associative and commutative, with no unit and
nothing else (`SymbolNorm.acOnly`). -/
def perSymbol {TSig : GTermSignature} (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.comb, .acOnly)]
  nodup := by simp

open Tamalean.Metatheory.Theories in
/-- **The table's laws.** -/
theorem laws {TSig : GTermSignature} (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (equationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol, equationalTheory]

open Tamalean.Metatheory Tamalean.Metatheory.Theories.SymbolNormalizer in
/-- The theory with its table's normalizer and the laws the frontend reads, from the table's
(`NormalizedEquationalTheory.ofSymbolNormalizer`).  `comb` is a union, so the leaf tactics read
multiset union's facts at it. -/
instance normalized : Theories.NormalizedEquationalTheory Symbols :=
  { Theories.NormalizedEquationalTheory.ofSymbolNormalizer laws with
    toEquationalTheory := equationalTheory
    leafUnion? S := some S.comb
    leafUnion_unionAt S _ h := by
      cases h
      exact unionAt_acOnly _ (lookup_of_mem (P := perSymbol S) (by simp [perSymbol])) }

/-- **The theory's table**: its one entry is AC without a unit, which the kernel's check finds to
cancel at most to an argument, so a model over it gets the built-in criteria. -/
instance symbolNormalizerTheory : Tamalean.Metatheory.Theories.SymbolNormalizerTheory Symbols where
  table := perSymbol
  rules := (perSymbol · |>.equations)
  laws S := laws S
  rtheory_eq _ := rfl

end Comb

tamarin_theory_file "comb_key.spthy" with_theories [Comb.theory]

end Tamalean.Examples.UserTheory
