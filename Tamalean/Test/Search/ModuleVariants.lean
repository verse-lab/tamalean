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
   irreducible product is no name; and a product of two fresh-sorted metavariables is no public
   name, whether they are one name or two (`atomDistinctClash`);
3. **`mult(?0, ~6)` equal to a name splits**: seven cases match, among them `?0` a sum, whose
   product distributes;
4. **the closer of irreducible applications** refutes a product with the zero, a sum or a negation
   as an argument, but not a normal product of three atoms;
5. **the split is bounded** as a sum's (`Search.splitBounded`): `mult(?0, ?1)` equal to a name is
   split only once `?1` is sorted; and a definition by a product is evaluated once, since its case
   out of order writes it back next to an irreducible pattern that stands for it
   (`Search.outOfOrder`);
6. **the action** `exp` has a table (`SymbolNormalizer.actionTableOf`): Diffie–Hellman's five
   cases, with the zero exponent and a base that is a product `gmult`, distributed;
   `isFresh(exp(~5, ~6))` closes, and `exp(?0, ?1)` equal to a name splits into seven cases;
7. **the group's product** `gmult` has a table (`SymbolNormalizer.acTable?`): the six cases of a
   sum, the linear merge, and with `one` an atom merging with its power or with itself;
8. **two irreducible exponentiations are decomposed once** where the context defines their
   exponents: once it has the equation of the exponents after its definitions, the decomposition
   adds nothing and is not taken again (`Search.heldEq`).

Without the tables the search has no move at the leaves of 2, 3, 6 and 7.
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
private def exp (a b : Pat) : Pat := .func Fun.exp [a, b]
private def gmult (a b : Pat) : Pat := .func Fun.gmult [a, b]
private def one : Pat := .func Fun.one []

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

/-- `mult` has a table of twelve cases, of which those of a sum on the left and of two atoms out
of order may keep the application; `gmult` has one of ten (§7), `exp` one of seven (§6). -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length, V.forSorts)) =
    [(Fun.mult, 2, 12, false), (Fun.gmult, 2, 10, false), (Fun.exp, 2, 7, false)] := by
  decide +kernel

example : registry.theory.variants.map (·.cases.map (·.mayKeep)) =
    [[false, false, false, true, false, true, false, false, false, false, false, false],
      [false, false, false, true, false, true, false, false, false, false],
      [false, false, false, false, false, false, false]] := by
  decide +kernel

/-! ## 2. `isFresh(mult(~5, ~6))` -/

private def freshLeaf : Ctx S := [isFresh (mult (fr 5) (fr 6)), .last ⟨0⟩]

example : asWritten freshLeaf = true := by decide +kernel

#guard tags freshLeaf == ["sortVariants"]

-- the split closes every case
#guard ends freshLeaf == []

private def pubLeaf : Ctx S :=
  [.termCondition (.isConst (mult (mv 0) (mv 1))), isFresh (mv 0), isFresh (mv 1), .last ⟨0⟩]

example : asWritten pubLeaf = true := by decide +kernel

example : atomDistinctClash registry pubLeaf = true := by decide +kernel

example (dt : GDetailedTrace S) : CtxRealized registry dt pubLeaf → False := by
  rclose

#guard ends pubLeaf == []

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

private def defLeaf : Ctx S :=
  [eq (mult (fr 5) (fr 6)) (mv 2), .irreducible (.func Fun.exp [fr 7, mv 2]), .last ⟨0⟩]

example : asWritten defLeaf = true := by decide +kernel

-- two cases, in order and out of order; neither is evaluated again
#guard ends defLeaf == [["defVariants"], ["defVariants"]]

#guard tags (.irreducible (mult (fr 6) (fr 5)) :: defLeaf) == []

/-! ## 6. The action -/

private def expFresh : Ctx S := [isFresh (exp (fr 5) (fr 6)), .last ⟨0⟩]

example : asWritten expFresh = true := by decide +kernel

#guard tags expFresh == ["sortVariants"]

#guard ends expFresh == []

private def expLeaf : Ctx S := [eq (exp (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten expLeaf = true := by decide +kernel

#guard tags expLeaf == ["variants"]

/-- Seven cases: the unit exponent, the zero exponent, the base `DH_neutral`, a tower that
collapses or not, a base that is a product, and the irreducible application… -/
example :
    (checkReduction registry expLeaf (.variants (exp (mv 0) (mv 1)) (fr 5))).map
      List.length = some 7 := by decide +kernel

-- …the sixth distributes over the product
#guard ((checkReduction registry expLeaf (.variants (exp (mv 0) (mv 1)) (fr 5))).bind
    (·[5]?)).map (fun ctx => Search.eqTermList (Search.readCtx ctx)) ==
  some [(mv 0, gmult (mv 2) (mv 3)), (gmult (exp (mv 2) (mv 1)) (exp (mv 3) (mv 1)), fr 5),
    (exp (mv 0) (mv 1), fr 5)]

-- the closer refutes an irreducible tower, product base or zero exponent
example : irreducibleClash registry
    [.irreducible (exp (mv 0) (.func Fun.DH_zero [])), .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (exp (exp (mv 0) (mv 1)) (mv 2)), .irreducible (exp (mv 0) (mv 1)),
      .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry
    [.irreducible (exp (gmult (mv 0) (mv 1)) (mv 2)), .irreducible (gmult (mv 0) (mv 1)),
      .last ⟨0⟩] = true := by
  decide +kernel

/-! ## 7. The group's product -/

private def gmultLeaf : Ctx S := [eq (gmult (mv 0) (fr 6)) (fr 5), .last ⟨0⟩]

example : asWritten gmultLeaf = true := by decide +kernel

#guard tags gmultLeaf == ["variants"]

/-- Six cases: `?0` the unit, a product, an atom in either order, a power of `~6`, or `~6`… -/
example :
    (checkReduction registry gmultLeaf (.variants (gmult (mv 0) (fr 6)) (fr 5))).map
      List.length = some 6 := by decide +kernel

-- …the fifth a power of `~6`, which merges with `~6`
#guard ((checkReduction registry gmultLeaf (.variants (gmult (mv 0) (fr 6)) (fr 5))).bind
    (·[4]?)).map (fun ctx => Search.eqTermList (Search.readCtx ctx)) ==
  some [(mv 0, exp (fr 6) (mv 1)), (exp (fr 6) (add (mv 1) one), fr 5),
    (gmult (mv 0) (fr 6), fr 5)]

-- the closer refutes an atom next to its power or to itself, but not two atoms
example : irreducibleClash registry
    [.irreducible (gmult (exp (mv 0) (mv 1)) (mv 0)), .irreducible (exp (mv 0) (mv 1)),
      .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry [.irreducible (gmult (mv 0) (mv 0)), .last ⟨0⟩] = true := by
  decide +kernel

example : irreducibleClash registry [.irreducible (gmult (mv 0) (mv 1)), .last ⟨0⟩] = false := by
  decide +kernel

/-! ## 8. A decomposition the context has -/

/-- `exp(~7, ?1)` and `exp(~7, ?2)` irreducible, with `?1` and `?2` defined by products, which
the normal-form conditions keep, and the equation of the two after the definitions. -/
private def towerLeaf : Ctx S :=
  [eq (exp (fr 7) (mult (mv 3) (fr 5))) (exp (fr 7) (mult (fr 5) (fr 6))),
    eq (mv 1) (mult (mv 3) (fr 5)), eq (mv 2) (mult (fr 5) (fr 6)),
    .irreducible (exp (fr 7) (mv 1)), .irreducible (exp (fr 7) (mv 2)), .last ⟨0⟩]

example : asWritten towerLeaf = true := by decide +kernel

#guard (tags towerLeaf).contains "irreducibleEq"

-- the decomposition adds `?1 = ?2`, which the substitutions of `?1` and `?2` write as the
-- context's own equation of the exponents: it is not taken again
#guard !(tags (eq (mult (mv 3) (fr 5)) (mult (fr 5) (fr 6)) :: towerLeaf)).contains
  "irreducibleEq"

end Tamalean.Test.Search.ModuleVariants
