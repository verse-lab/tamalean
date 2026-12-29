module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHModule
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHModule
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Tables of variants over the module of group elements

The symbols of `diffie-hellman-additive` get search moves from their entries in the theory's
table, as those of any theory described per symbol do.  On a model over it:

1. **the ring's product** `mult` has a table (`SymbolNormalizer.ringTable?`): the six cases of a
   sum at `mult` and `one`, then the zero, a sum and a negation on either side;
2. **`isFresh(mult(~5, ~6))` closes**: the cases of the unit need a part that is `one`, and an
   irreducible product is no name;
3. **`mult(?0, ~6)` equal to a name splits**: seven cases match, among them `?0` a sum, whose
   product distributes;
4. **the closer of irreducible applications** refutes a product with the zero, a sum or a negation
   as an argument, but not a normal product of three atoms;
5. **the split is bounded** as a sum's (`Search.splitBounded`): `mult(?0, ?1)` equal to a name is
   split only once `?1` is sorted.

Without the table the search has no move at the leaves of 2 and 3.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.ModuleVariants

#guard_msgs (drop info) in
tamarin_theory ProductMask
builtins: diffie-hellman-additive
rule Send: [Fr(~k), Fr(~m)] --[Secret(~m)]-> [Out('g'^(~m * ~k))]
end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open ProductMask

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def mult (a b : Pat) : Pat := .func Fun.mult [a, b]
private def add (a b : Pat) : Pat := .func Fun.add [a, b]
private def neg (a : Pat) : Pat := .func Fun.neg [a]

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

/-! ## 1. The ring's product -/

/-- `mult` has one table of twelve cases, of which those of a sum on the left and of two atoms out
of order may keep the application. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length, V.forSorts)) =
    [(Fun.mult, 2, 12, false)] := by decide +kernel

example : registry.theory.variants.map (·.cases.map (·.mayKeep)) =
    [[false, false, false, true, false, true, false, false, false, false, false, false]] := by
  decide +kernel

/-! ## 2. `isFresh(mult(~5, ~6))` -/

private def freshLeaf : Ctx S := [isFresh (mult (fr 5) (fr 6)), .last ⟨0⟩]

example : asWritten freshLeaf = true := by decide +kernel

#guard tags freshLeaf == ["sortVariants"]

-- the split closes every case
#guard ends freshLeaf == []

/-! ## 3. A product equal to a name -/

private def nameLeaf : Ctx S := [eq (mult (mv 0) (fr 6)) (fr 5), .last ⟨0⟩]

example : asWritten nameLeaf = true := by decide +kernel

#guard tags nameLeaf == ["variants"]

/-- Seven cases: `?0` the unit, a product, an atom in either order, the zero, a sum or a
negation… -/
example :
    (checkReduction registry nameLeaf (.variants (mult (mv 0) (fr 6)) (fr 5))).map
      List.length = some 7 := by decide +kernel

-- …the sixth a sum `?0`, whose product distributes
#guard ((checkReduction registry nameLeaf (.variants (mult (mv 0) (fr 6)) (fr 5))).bind
    (·[5]?)).map (fun ctx => Search.eqTermList (Search.readCtx ctx)) ==
  some [(mv 0, add (mv 1) (mv 2)), (add (mult (mv 1) (fr 6)) (mult (mv 2) (fr 6)), fr 5),
    (mult (mv 0) (fr 6), fr 5)]

/-! ## 4. The closer of irreducible applications -/

example : irreducibleClash registry
    [.irreducible (mult (mv 0) (.func Fun.DH_zero [])), .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (mult (mv 0) (add (mv 1) (mv 2))), .irreducible (add (mv 1) (mv 2)),
      .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (mult (mv 0) (neg (mv 1))), .irreducible (neg (mv 1)), .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (mult (mult (mv 0) (mv 1)) (mv 2)), .irreducible (mult (mv 0) (mv 1)),
      .last ⟨0⟩] = false := by
  decide +kernel

/-! ## 5. The bound -/

private def openLeaf : Ctx S := [eq (mult (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten openLeaf = true := by decide +kernel

-- `?1` may be a sum: no split
#guard tags openLeaf == []

private def sortedLeaf : Ctx S := [isFresh (mv 1), eq (mult (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten sortedLeaf = true := by decide +kernel

-- `?1` is a name: the split
#guard tags sortedLeaf == ["variants"]

end Tamalean.Test.Search.ModuleVariants
