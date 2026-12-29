module

public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Tables for sort conditions at sums that never cancel

A sum with no merge, or with a linear merge into a kept symbol, never cancels: a sum of two parts
that are not the unit is an irreducible sum or an application of the merge's symbol, never a name.
Such a sum gets a second table, for sort conditions (`SymbolNormalizer.sortTable?`): the unit on
either side, an irreducible sum, and an application of the merge's symbol.  The search splits a
sort condition on the sum by it without the bound of the sum's own table (`Search.splitBounded`).
On votes cast over the homomorphic tally's theory (`Examples/HEncMonoid`, the model
`../Spthy/spthy/sum_votes.spthy`):

1. **the tables**: `hadd` and `padd` have one each, after their own;
2. **`isFresh(hadd(?0, ?1))`**: four cases; the two where a part is the unit stay open, with the
   other part fresh;
3. **`isFresh(hadd(~5, ~6))` closes**: no part is the unit;
4. **`vote_atomic`**: a cast vote that is a sum `padd(a, b)` has `pzero` for a part.  Without the
   table the search stops at `isFresh(padd(?1, ?2))`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.SortTables

open Tamalean.Examples.HEncMonoid

tamarin_theory_file "../Spthy/spthy/sum_votes.spthy" with_theories [HEnc.theory]

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open SumVotes

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def hadd (a b : Pat) : Pat := .func Fun.hadd [a, b]

/-- The constraints of a context are as the checker writes them. -/
private def asWritten (ctx : Ctx S) : Bool :=
  ctx.all fun c => c.toNormal registry.theory == c && c.normalShapedB registry.theory

/-- The tags of the moves the search accepts. -/
private def tags (ctx : Ctx S) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- The open leaves of the search from a context with fuel `10`, by the moves of their paths. -/
private def ends (ctx : Ctx S) : List (List String) :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok _ => []
  | .error ls => ls.map fun l => l.path.map (Search.reductionTag ·.move)

/-! ## 1. The tables -/

/-- `hdec`'s table at its rule, then `hadd`'s and `padd`'s sum tables, each followed by its table
for sort conditions. -/
example : registry.theory.variants.map (fun V => (V.sym, V.cases.length, V.forSorts)) =
    [(Fun.hdec, 2, false), (Fun.hadd, 7, false), (Fun.hadd, 4, true), (Fun.padd, 6, false),
      (Fun.padd, 3, true)] := by decide +kernel

/-! ## 2. `isFresh(hadd(?0, ?1))` -/

private def openLeaf : Ctx S := [isFresh (hadd (mv 0) (mv 1)), .last ⟨0⟩]

example : asWritten openLeaf = true := by decide +kernel

#guard tags openLeaf == ["sortVariants"]

/-- Four cases: the unit on either side, an irreducible sum, an application of `henc`… -/
example : (checkReduction registry openLeaf (.sortVariants (.isFresh (hadd (mv 0) (mv 1))))).map
    List.length = some 4 := by decide +kernel

-- …of which the two of the unit stay open
#guard (ends openLeaf).length == 2

/-! ## 3. `isFresh(hadd(~5, ~6))` -/

private def namesLeaf : Ctx S := [isFresh (hadd (fr 5) (fr 6)), .last ⟨0⟩]

example : asWritten namesLeaf = true := by decide +kernel

#guard tags namesLeaf == ["sortVariants"]

-- the split closes every case
#guard ends namesLeaf == []

/-! ## 4. `vote_atomic` -/

/-- **`lemma vote_atomic`**:

    All k a b #i. Cast(k, padd(a, b)) @ #i ==> a = pzero | b = pzero
-/
theorem vote_atomic : Lemmas.vote_atomic := by
  certify_all_traces

end Tamalean.Test.Search.SortTables
