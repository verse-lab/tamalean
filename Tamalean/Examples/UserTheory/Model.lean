module

public import Tamalean
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A theory of one's own, supplied to the model the reader reads

The theory (`Comb.theory`): one binary symbol `comb`, associative and commutative, and nothing
else.  Tamarin's development version declares such a symbol with `functions: comb/2 [AC]`; release
1.12.0 cannot, and the reader does not read `[AC]` yet.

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

open Tamalean.Metatheory Tamalean.Engine in
/-- The theory with the AC engine's normalizer at `comb`, whose faithfulness the proof library
proves, and its laws; `comb` is a union, so the leaf tactics read multiset union's facts at it. -/
instance normalized : Theories.NormalizedEquationalTheory Symbols where
  toEquationalTheory := theory
  rtheory S := RTheory.ofAC (AC.acSpec₁ S.comb)
  rtheory_equations _ _ := .rfl
  composable _ := AC.ofAC_composable _
  layerAtomsClosed _ := AC.ofAC_layerAtomsClosed _
  swapAtEach _ := RTheory.ofAC_swapAtEach _
  leafUnion? S := some S.comb
  leafUnion_unionAt S _ h := by
    cases h
    exact RTheory.ofAC_unionAt (d := ⟨S.comb⟩) _ (by rw [AC.declFor_acSpec₁]; simp)

end Comb

tamarin_theory_file "comb_key.spthy" with_theories [Comb.normalized]

end Tamalean.Examples.UserTheory
