module

public import Tamalean.Metatheory
public import Tamalean.Test.Theories.SumRule
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Test.Theories.SumRule
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Tables of variants of a sum whose merge is a rule

A sum whose merge is given by a rule (`MergeForm.rule`) gets the table of a sum with the rule's
case (`SymbolNormalizer.ruleCase`), where the kernel decides what the case's laws need
(`SymbolNormalizer.ruleMergeOk`); with the rule's result an application of a kept symbol, it also
gets a table for sort conditions.  On a model over ballots that add up by a rule
(`Tamalean/Test/Theories/SumRule.lean`), `bsum(ballot(x, z), ballot(y, z)) ⇒ ballot(wadd(x, y), z)`:

1. **the tables**: `bsum`'s seven cases, the last the rule's, then its four for sort conditions;
2. **an equation with an unknown part splits on the rule's case**: in `bsum(?0, ballot(~6, ~7))`
   equal to `ballot(?1, ~7)`, `?0` a ballot for `~7` that merges;
3. **the closer of irreducible applications** refutes an irreducible sum of two ballots for one
   candidate, but not for two;
4. **`isFresh(bsum(~6, ballot(?0, ~5)))` closes**: no part is the unit, and an irreducible sum or a
   ballot is no name; `isFresh(bsum(?0, ?1))` has four cases, of which the two of the unit stay
   open;
5. **a rule that fails the checks gives no table**: a result's variable that no atom has, a `right`
   that is not `left` renamed with the shared variables kept, a symbol below `left`'s root that
   normalization rewrites, a result at the sum itself, or a `left` that is no application.

The search splits an equation on the sum only where the part it takes off is bounded
(`Search.splitBounded`): a ballot is not, so the split of 2 is the checker's.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.RuleVariants

open Tamalean.Test.Theories

#guard_msgs (drop info) in
tamarin_theory Tally with_theories [SumRule.theory]
functions: ballot/2, bsum/2, bnone/0, wadd/2, wzero/0
rule Cast: [Fr(~c), Fr(~w)] --[Cast(~c)]-> [Out(ballot(~w, ~c))]
end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tally

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def bsum (a b : Pat) : Pat := .func Fun.bsum [a, b]
private def ballot (a b : Pat) : Pat := .func Fun.ballot [a, b]
private def wadd (a b : Pat) : Pat := .func Fun.wadd [a, b]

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

/-- `bsum` has a table of seven cases and one of four for sort conditions; `wadd`, a sum with no
merge, has six and three. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length, V.forSorts)) =
    [(Fun.bsum, 2, 7, false), (Fun.bsum, 2, 4, true), (Fun.wadd, 2, 6, false),
      (Fun.wadd, 2, 3, true)] := by
  decide +kernel

/-- The rule's case: the second atom matched to `left`, the first to `right`. -/
example : ((registry.theory.variants.head?.bind (·.cases.getLast?)).map fun c =>
      (c.args, c.normal, c.result, c.mayKeep)) =
    some ([ballot (mv 1) (mv 2), ballot (mv 0) (mv 2)], [], ballot (wadd (mv 0) (mv 1)) (mv 2),
      false) := by
  decide +kernel

/-! ## 2. An equation with an unknown part -/

private def splitLeaf : Ctx S :=
  [eq (bsum (mv 0) (ballot (fr 6) (fr 7))) (ballot (mv 1) (fr 7)), .last ⟨0⟩]

example : asWritten splitLeaf = true := by decide +kernel

private def splitCases : Option (List (Ctx S)) :=
  checkReduction registry splitLeaf
    (.variants (bsum (mv 0) (ballot (fr 6) (fr 7))) (ballot (mv 1) (fr 7)))

/-- Five cases: not the unit on the right, nor a sum on the right, since `ballot(~6, ~7)` keeps
its head (`GTheory.keepsHead`)… -/
example : splitCases.map List.length = some 5 := by decide +kernel

-- …the last `?0` a ballot for `~7`, which merges with `ballot(~6, ~7)`
#guard (splitCases.bind (·[4]?)).map (fun ctx => Search.eqTermList (Search.readCtx ctx)) ==
  some [(mv 0, ballot (mv 3) (mv 4)), (ballot (fr 6) (fr 7), ballot (mv 2) (mv 4)),
    (ballot (wadd (mv 2) (mv 3)) (mv 4), ballot (mv 1) (fr 7)),
    (bsum (mv 0) (ballot (fr 6) (fr 7)), ballot (mv 1) (fr 7))]

/-! ## 3. The closer of irreducible applications -/

example : irreducibleClash registry
    [.irreducible (bsum (ballot (mv 0) (mv 2)) (ballot (mv 1) (mv 2))), .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (bsum (ballot (mv 0) (mv 2)) (ballot (mv 1) (mv 3))), .last ⟨0⟩] = false := by
  decide +kernel

/-! ## 4. Sort conditions -/

private def freshLeaf : Ctx S := [isFresh (bsum (fr 6) (ballot (mv 0) (fr 5))), .last ⟨0⟩]

example : asWritten freshLeaf = true := by decide +kernel

#guard tags freshLeaf == ["sortVariants"]

-- the split closes every case
#guard ends freshLeaf == []

private def openLeaf : Ctx S := [isFresh (bsum (mv 0) (mv 1)), .last ⟨0⟩]

example : asWritten openLeaf = true := by decide +kernel

/-- Four cases: the unit on either side, an irreducible sum, a ballot… -/
example : (checkReduction registry openLeaf (.sortVariants (.isFresh (bsum (mv 0) (mv 1))))).map
    List.length = some 4 := by decide +kernel

-- …of which the two of the unit stay open
#guard ends openLeaf == [["sortVariants"], ["sortVariants"]]

/-! ## 5. Rules that fail the checks -/

/-- The table with `bsum`'s merge by the rule `R`. -/
private def withRule (R : MergeRule S.toGTermSignature) : SymbolNormalizer S.toGTermSignature :=
  ⟨[(Fun.ballot, .kept), (Fun.bsum, .ac Fun.bnone (some (.rule R))), (Fun.bnone, .kept),
    (Fun.wadd, .ac Fun.wzero none), (Fun.wzero, .kept)], by simp only [List.map]; decide⟩

/-- The tables' symbols under the model's rule: `bsum` twice, `wadd` twice. -/
example : (withRule ⟨ballot (mv 0) (mv 2), ballot (mv 1) (mv 2),
    ballot (wadd (mv 0) (mv 1)) (mv 2)⟩).variants.map (·.sym) =
    [Fun.bsum, Fun.bsum, Fun.wadd, Fun.wadd] := by decide +kernel

/-- A result's variable that no atom has. -/
example : (withRule ⟨ballot (mv 0) (mv 2), ballot (mv 1) (mv 2),
    ballot (wadd (mv 0) (mv 3)) (mv 2)⟩).variants.map (·.sym) = [Fun.wadd, Fun.wadd] := by
  decide +kernel

/-- `right` swaps `left`'s variables, which both atoms have. -/
example : (withRule ⟨ballot (mv 0) (mv 2), ballot (mv 2) (mv 0),
    ballot (wadd (mv 0) (mv 2)) (mv 2)⟩).variants.map (·.sym) = [Fun.wadd, Fun.wadd] := by
  decide +kernel

/-- `right` has one variable twice where `left` has two. -/
example : (withRule ⟨ballot (mv 0) (mv 2), ballot (mv 1) (mv 1),
    ballot (wadd (mv 0) (mv 1)) (mv 2)⟩).variants.map (·.sym) = [Fun.wadd, Fun.wadd] := by
  decide +kernel

/-- A sum below `left`'s root, which normalization rewrites. -/
example : (withRule ⟨ballot (wadd (mv 0) (mv 1)) (mv 2), ballot (mv 3) (mv 2),
    ballot (wadd (mv 0) (mv 3)) (mv 2)⟩).variants.map (·.sym) = [Fun.wadd, Fun.wadd] := by
  decide +kernel

/-- A result at the sum, where normalization merges and the merges' normalizer does not. -/
example : (withRule ⟨ballot (mv 0) (mv 2), ballot (mv 1) (mv 2),
    bsum (ballot (mv 1) (mv 2)) (ballot (mv 0) (mv 2))⟩).variants.map (·.sym) =
    [Fun.wadd, Fun.wadd] := by
  decide +kernel

/-- A `left` that is no application. -/
example : (withRule ⟨mv 0, mv 1, wadd (mv 0) (mv 1)⟩).variants.map (·.sym) =
    [Fun.wadd, Fun.wadd] := by
  decide +kernel

end Tamalean.Test.Search.RuleVariants
