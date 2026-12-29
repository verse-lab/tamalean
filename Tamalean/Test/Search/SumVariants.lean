module

public import Tamalean.Metatheory
public import Tamalean.Test.Theories.SumMonoid
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Test.Theories.SumMonoid
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Tables of variants of a sum

A sum with a unit in a theory described per symbol gets a table of variants that splits off one
part at a time (`SymbolNormalizer.acTable?`), and where it never cancels a table for sort
conditions (`SymbolNormalizer.sortTable?`).  On a model over a commutative monoid as a theory it
supplies (`Tamalean/Test/Theories/SumMonoid.lean`):

1. **the tables**: `madd`'s six cases, of which the case of a sum on the left and that of two atoms
   out of order may leave the application as it is (`Variant.mayKeep`), then its three for sort
   conditions;
2. **`isFresh(madd(~5, ~6))` closes**: the cases of the unit need a part that is `mzero`, and an
   irreducible sum is no name;
3. **one part at a time**: `madd(madd(?0, ?1), ?2)` equal to a name splits into six cases, among
   them the sum on the left, `madd(?3, ?4)`, whose last part moves out: `madd(madd(?2, ?3), ?4)`;
4. **the cases that may keep the application rewrite nothing**: the closer of irreducible
   applications refutes a normal sum with a sum on the right, but not a normal sum of three atoms,
   which the case of a sum on the left matches;
5. **the split is bounded** (`Search.splitBounded`): the search splits `madd(?0, ?1)` equal to a
   name only once the part it takes off, `?1`, is a name, a metavariable sorted as one or an
   argument-wise application.

Without the tables the search has no move at the leaves of 2 and 3.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.SumVariants

open Tamalean.Test.Theories

#guard_msgs in
tamarin_theory Mask with_theories [SumMonoid.theory]
functions: madd/2, mzero/0
rule Send: [Fr(~k), Fr(~m)] --[Secret(~m)]-> [Out(madd(~m, ~k))]
end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Mask

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def madd (a b : Pat) : Pat := .func Fun.madd [a, b]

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

/-- `madd` has a table of six cases: the unit on the right and on the left, a sum on the right
and on the left, two atoms in order and out of order; then its table for sort conditions: the
unit on either side and an irreducible sum. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length, V.forSorts)) =
    [(Fun.madd, 2, 6, false), (Fun.madd, 2, 3, true)] := by decide +kernel

/-- The cases of a sum on the left and of two atoms out of order may keep the application, and
so may an irreducible sum. -/
example : registry.theory.variants.map (·.cases.map (·.mayKeep)) =
    [[false, false, false, true, false, true], [false, false, true]] := by decide +kernel

/-! ## 2. `isFresh(madd(~5, ~6))` -/

private def padLeaf : Ctx S := [isFresh (madd (fr 5) (fr 6)), .last ⟨0⟩]

example : asWritten padLeaf = true := by decide +kernel

#guard tags padLeaf == ["sortVariants"]

-- the split closes every case
#guard ends padLeaf == []

/-! ## 3. One part at a time -/

private def sumLeaf : Ctx S := [eq (madd (madd (mv 0) (mv 1)) (mv 2)) (fr 5), .last ⟨0⟩]

example : asWritten sumLeaf = true := by decide +kernel

/-- Six cases, one per variant of `madd`… -/
example :
    (checkReduction registry sumLeaf (.variants (madd (madd (mv 0) (mv 1)) (mv 2)) (fr 5))).map
      List.length = some 6 := by decide +kernel

-- …the fourth the sum on the left: its parts `?3`, `?4`, normal, and the last moved out
#guard ((checkReduction registry sumLeaf
    (.variants (madd (madd (mv 0) (mv 1)) (mv 2)) (fr 5))).bind (·[3]?)).map
    (fun ctx => (Search.eqTermList (Search.readCtx ctx), irreducibleApps (Search.readCtx ctx))) ==
  some ([(madd (mv 0) (mv 1), madd (mv 3) (mv 4)), (madd (madd (mv 2) (mv 3)) (mv 4), fr 5),
    (madd (madd (mv 0) (mv 1)) (mv 2), fr 5)], [madd (mv 3) (mv 4)])

/-! ## 4. The closer of irreducible applications -/

example : irreducibleClash registry
    [.irreducible (madd (mv 0) (madd (mv 1) (mv 2))), .irreducible (madd (mv 1) (mv 2)),
      .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (madd (madd (mv 0) (mv 1)) (mv 2)), .irreducible (madd (mv 0) (mv 1)),
      .last ⟨0⟩] = false := by
  decide +kernel

/-! ## 5. The bound -/

private def openLeaf : Ctx S := [eq (madd (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten openLeaf = true := by decide +kernel

-- `?1` may be a sum: no split
#guard tags openLeaf == []

private def sortedLeaf : Ctx S :=
  [isFresh (mv 1), eq (madd (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten sortedLeaf = true := by decide +kernel

-- `?1` is a name: the split
#guard tags sortedLeaf == ["variants"]

end Tamalean.Test.Search.SumVariants
