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

`comb_key.spthy` declares `comb` as a free function.  `with_theories [Comb.normalized]` makes it the
theory's symbol: the reader puts the theory among the model's builtins, and the frontend emits for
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

/-- **The theory**: one symbol, associative and commutative (`AC.equations`), with no attacker
rule. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.comb]
  equations S := Theories.AC.equations S.comb

open Tamalean.Engine in
/-- **The theory, described per symbol**: `comb` is associative and commutative, with no unit and
nothing else (`SymbolNorm.acOnly`). -/
def perSymbol {TSig : GTermSignature} (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.comb, .acOnly)]
  nodup := by simp

open Tamalean.Metatheory.Theories in
/-- **The table's laws.** -/
theorem laws {TSig : GTermSignature} (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol, theory]

open Tamalean.Metatheory Tamalean.Metatheory.Theories.SymbolNormalizer in
/-- The theory with its table's normalizer and the laws the frontend reads, from the table's
(`NormalizedEquationalTheory.ofSymbolNormalizer`); its data is `theory`, which the model's
statements read.  `comb` is a union, so the leaf tactics read multiset union's facts at it. -/
instance normalized : Theories.NormalizedEquationalTheory Symbols :=
  { Theories.NormalizedEquationalTheory.ofSymbolNormalizer laws with
    toEquationalTheory := theory
    leafUnion? S := some S.comb
    leafUnion_unionAt S _ h := by
      cases h
      exact unionAt_acOnly _ (lookup_of_mem (P := perSymbol S) (by simp [perSymbol])) }

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer in
/-- **The theory cancels at most to an argument**: its one entry is AC without a unit, which the
kernel's check accepts, so a model over it gets the built-in criteria. -/
instance nonCancelling : Tamalean.Metatheory.Theories.NonCancellingTheory Symbols :=
  have laws {TSig : GTermSignature} [Engine.Destructors TSig] (S : Symbols TSig) :
      LawfulSymbolNormalizer (perSymbol S) (theory.equations S) := by
    symbol_normalizer_laws [perSymbol, theory]
  .ofTable (T := normalized) laws
    (fun S => nonCancelling_of_check (laws S) (by
      have h := S.arities
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      simp [nonCancellingB, entryOkB, perSymbol, h]))
    fun _ => rfl

end Comb

tamarin_theory_file "comb_key.spthy" with_theories [Comb.normalized]

end Tamalean.Examples.UserTheory
