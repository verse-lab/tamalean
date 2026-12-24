module

public import Tamalean.Metatheory
public import Tamalean.Test.Theories.XorTable
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Test.Theories.XorTable
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Tables of variants of a sum

A sum with a unit in a theory described per symbol gets a table of variants that splits off one
part at a time (`PerSymbol.acTable?`).  On a model over xor as a theory it supplies
(`Tamalean/Test/Theories/XorTable.lean`):

1. **the table**: `xx`'s seven cases, of which the case of a sum on the left and that of two atoms
   out of order may leave the application as it is (`Variant.mayKeep`);
2. **`isFresh(xx(~5, ~6))` closes**: the cases of the unit and of sums need an argument that is
   `zz` or a sum, and the others' results are `zz` or sums;
3. **one part at a time**: `xx(xx(?0, ?1), ?2)` equal to a name splits into seven cases, among
   them the sum on the left, `xx(?3, ?4)`, whose last part moves out: `xx(xx(?2, ?3), ?4)`;
4. **the cases that may keep the application rewrite nothing**: the closer of irreducible
   applications refutes `xx(?0, ?0)` normal (equal atoms cancel), but not a normal sum of three
   atoms, which the case of a sum on the left matches;
5. **the split is bounded** (`Search.splitBounded`): the search splits `xx(?0, ?1)` equal to a
   name only once the part it takes off, `?1`, is a name, a metavariable sorted as one or an
   argument-wise application.

Without the table the search has no move at the leaves of 2 and 3.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.SumVariants

open Tamalean.Test.Theories

/--
info: tamarin_theory: `registry` is over a theory the model supplies (`with_theories`), for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its all-traces lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.
-/
#guard_msgs in
tamarin_theory OTP with_theories [XorTable.normalized]
functions: xx/2, zz/0
rule Send: [Fr(~k), Fr(~m)] --[Secret(~m)]-> [Out(xx(~m, ~k))]
end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open OTP

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def xx (a b : Pat) : Pat := .func .xx [a, b]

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

/-! ## 1. The table -/

/-- `xx` has a table of seven cases: the unit on the right and on the left, a sum on the right
and on the left, two atoms in order and out of order, and two equal atoms. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length)) =
    [(.xx, 2, 7)] := by decide +kernel

/-- The cases of a sum on the left and of two atoms out of order may keep the application. -/
example : registry.theory.variants.flatMap (·.cases.map (·.mayKeep)) =
    [false, false, false, true, false, true, false] := by decide +kernel

/-! ## 2. `isFresh(xx(~5, ~6))` -/

private def padLeaf : Ctx S := [isFresh (xx (fr 5) (fr 6)), .last ⟨0⟩]

example : asWritten padLeaf = true := by decide +kernel

#guard tags padLeaf == ["sortVariants"]

-- the split closes every case
#guard ends padLeaf == []

/-! ## 3. One part at a time -/

private def sumLeaf : Ctx S := [eq (xx (xx (mv 0) (mv 1)) (mv 2)) (fr 5), .last ⟨0⟩]

example : asWritten sumLeaf = true := by decide +kernel

/-- Seven cases, one per variant of `xx`… -/
example : (checkReduction registry sumLeaf (.variants (xx (xx (mv 0) (mv 1)) (mv 2)) (fr 5))).map
    List.length = some 7 := by decide +kernel

-- …the fourth the sum on the left: its parts `?3`, `?4`, normal, and the last moved out
#guard ((checkReduction registry sumLeaf (.variants (xx (xx (mv 0) (mv 1)) (mv 2)) (fr 5))).bind
    (·[3]?)).map (fun ctx => (Search.eqTermList (Search.readCtx ctx),
      irreducibleApps (Search.readCtx ctx))) ==
  some ([(xx (mv 0) (mv 1), xx (mv 3) (mv 4)), (xx (xx (mv 2) (mv 3)) (mv 4), fr 5),
    (xx (xx (mv 0) (mv 1)) (mv 2), fr 5)], [xx (mv 3) (mv 4)])

/-! ## 4. The closer of irreducible applications -/

example : irreducibleClash registry [.irreducible (xx (mv 0) (mv 0)), .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (xx (xx (mv 0) (mv 1)) (mv 2)), .irreducible (xx (mv 0) (mv 1)), .last ⟨0⟩] =
      false := by
  decide +kernel

/-! ## 5. The bound -/

private def openLeaf : Ctx S := [eq (xx (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten openLeaf = true := by decide +kernel

-- `?1` may be a sum: no split
#guard tags openLeaf == []

private def sortedLeaf : Ctx S :=
  [isFresh (mv 1), eq (xx (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten sortedLeaf = true := by decide +kernel

-- `?1` is a name: the split
#guard tags sortedLeaf == ["variants"]

end Tamalean.Test.Search.SumVariants
