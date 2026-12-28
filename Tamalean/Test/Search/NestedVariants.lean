module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The split of an exponentiation inside a product or an inverse, where it stands

The closers that count the atoms of a group term (`Checker.groupConflict`,
`Checker.atomConflict`) read an exponentiation as an atom only where the leaf marks it
irreducible: otherwise its value may be any of its variants' results, a product among them.  The
search splits such an exponentiation where it stands (`variants t t`, `Search.groupTargets` in
`Search.variantEquationMoves`), where it is an atom below the group's symbols of an equation
that fails, or of the term of a sort condition after the definitions.  On `Keys`, a model over
Tamarin's Diffie–Hellman theory with a hash, each leaf past the first step (`#0 is the last
position`) and in the normal form the search writes:

1. **`isFresh(?2)` with `inv(exp(?0, ?1)) = ?2`**, which has a solution (`?1 = one`,
   `?0 = inv(~a)`, `?2 = ~a`): the split of `exp(?0, ?1)` is the leaf's one move, by the kernel.
   Of its five cases, the exponent `one` and the collapse of a tower end where every equation
   holds; the base `DH_neutral` and the tower that does not collapse close once substituted; the
   case that keeps the exponentiation marks it irreducible and closes at once, by the degrees of
   the group (`inv(exp(?0, ?1))` has degree `-1`, a name `1`);
2. **`~5·exp(?0, ?1) = ?0·?2`**: the split is proposed, but `?2` is solved for first
   (`solveFor`, an earlier tier), and the leaf ends where every equation holds.  With `?2` sorted
   fresh nothing can be solved for, and the split comes first, before the split of the two names
   `~5` and `?2`.  Its cases end at solutions or close by the occurs check through the group
   (`atomConflict`); the tower that does not collapse leaves two irreducible exponentiations as
   atoms, whose split ends at a solution where they are equal and closes where they are apart;
3. **the leaves at Diffie–Hellman's heads with no exponentiation to split**: the counting closers
   close `?0·?0 = DH_neutral` (`DH_neutral` is an atom), `?0·?1 = <?0, ?1>` and
   `inv(?0) = h(?0)` (the occurs check through the group, `atomConflict`); `exp(?0, ?1·?2) =
   ?1·?2` with the exponentiation irreducible, where the metavariables lie inside the atom only
   below a product, has no move and no closer;
4. **a lemma whose search reaches an exponentiation inside an inverse**, `inv(x^y) = a` for a
   fresh `a`, which `certify` proves.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.NestedVariants

open Tamalean.Engine.Frontend

tamarin_theory Keys

builtins: diffie-hellman, hashing

rule Init:
  [ Fr(~x), In(Y) ] --[ IKey(Y^~x), H(h(~x)) ]-> [ Out('g'^~x) ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Keys

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def expP (a b : Pat) : Pat := .func Fun.exp [a, b]
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def invP (a : Pat) : Pat := .func Fun.inv [a]
private def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]
private def hP (a : Pat) : Pat := .func Fun.h [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def irr (t : Pat) : Constraint S := .irreducible t
/-- A term in the normal form the search writes it in. -/
private def norm (p : Pat) : Pat := normNodeTerm registry.theory p

/-- The constraints of a context are as the checker writes them: each in normal form, and its
normal-form conditions in their shape, as at every leaf the search reaches. -/
private def asWritten (ctx : Ctx S) : Bool :=
  ctx.all fun c => c.toNormal registry.theory == c && c.normalShapedB registry.theory

/-- The tags of the moves the search accepts. -/
private def tags (ctx : Ctx S) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- Every equation of a context holds as its definitions leave it. -/
private def solved (ctx : Ctx S) : Bool :=
  let rc := Search.readCtx ctx
  let defs := ctxDefs registry.theory rc
  (Search.eqTermList rc).all fun (a, b) => Search.equated registry defs (defs.length + 1) a b

/-- The open leaves of the search from a context with fuel `10`: each with the moves of its path,
the first one first, and whether every equation holds there (`true`) or which fail (as text). -/
private def ends (ctx : Ctx S) : List (List String × String) :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok _ => []
  | .error ls => ls.map fun l =>
      (l.path.map (Search.reductionTag ·.move),
        if solved l.ctx then "solved" else
        let rc := Search.readCtx l.ctx
        let defs := ctxDefs registry.theory rc
        ", ".intercalate (((Search.eqTermList rc).filter fun (a, b) =>
            !Search.equated registry defs (defs.length + 1) a b).map fun (a, b) =>
          s!"{Graph.Printer.plain.pat a} = {Graph.Printer.plain.pat b}"))

/-- `exp(?0, ?1)`. -/
private def e : Pat := expP (mv 0) (mv 1)

/-- The application a split by variants splits, and the side it is equated with. -/
private def variantsData : Reduction S → Option (Pat × Pat)
  | .variants l r => some (l, r)
  | _ => none

/-! ## 1. `isFresh(?2)` with `inv(exp(?0, ?1)) = ?2` -/

private def invLeaf : Ctx S := [isFresh (mv 2), eq (invP e) (mv 2), .last ⟨0⟩]

example : asWritten invLeaf = true := by decide +kernel

/-- **The split** of `exp(?0, ?1)` where it stands is proposed: the equation defines `?2`, and the
sort condition on `?2` is one on `inv(exp(?0, ?1))`, whose atom `exp(?0, ?1)` no irreducible
pattern covers… -/
example : (Search.variantEquationMoves registry invLeaf {}).map variantsData =
    [some (e, e)] := by decide +kernel

/-- …and accepted… -/
example : (Search.searchAccept registry {} (Supply.ofCtx invLeaf) invLeaf
    (.variants e e)).isSome = true := by decide +kernel

-- …as the leaf's one move
#guard tags invLeaf == ["variants"]

/-- **Five cases**, one per variant of `exp`, none pruned. -/
example : (checkReduction registry invLeaf (.variants e e)).map List.length = some 5 := by
  decide +kernel

/-- **The case that keeps the exponentiation** marks it irreducible and closes at once: the
degrees of the group give `inv(exp(?0, ?1))` the degree `-1`, which no fresh name has. -/
example : groupConflict registry (irr e :: invLeaf) = true ∧
    Search.leafCloses registry (irr e :: invLeaf) = true := by decide +kernel
example : (checkReduction registry invLeaf (.variants e e)).map (·.getLast?) =
    some (some (irr e :: invLeaf)) := by decide +kernel

-- the search ends at two solutions: the exponent `one` (`?0 = inv(?2)`) and the collapse of a
-- tower; the other three cases close
#guard ends invLeaf == [
  (["variants", "substitute", "solveFor", "substitute"], "solved"),
  (["variants", "substitute", "solveFor", "substitute", "defVariants", "substitute", "substitute",
    "solveFor", "substitute", "solveFor", "substitute"], "solved")]

/-! ## 2. `~5·exp(?0, ?1) = ?0·?2` -/

private def prodLeaf : Ctx S :=
  [eq (norm (multP (fr 5) e)) (norm (multP (mv 0) (mv 2))), .last ⟨0⟩]

example : asWritten prodLeaf = true := by decide +kernel

/-- **The split is proposed**, `exp(?0, ?1)` being an atom of the failing equation… -/
example : (Search.variantEquationMoves registry prodLeaf {}).map variantsData =
    [some (e, e)] := by decide +kernel

-- …but `?2` is solved for first, and the leaf ends where every equation holds
#guard tags prodLeaf == ["solveFor"]
#guard ends prodLeaf == [(["solveFor"], "solved")]

/-- With `?2` sorted fresh, nothing is solved for. -/
private def prodFresh : Ctx S := isFresh (mv 2) :: prodLeaf

example : asWritten prodFresh = true := by decide +kernel

/-- **The split comes first**, before the split of the two names `~5` and `?2`. -/
example : (Search.variantEquationMoves registry prodFresh {}).map variantsData =
    [some (e, e)] := by decide +kernel
example : (Search.searchAccept registry {} (Supply.ofCtx prodFresh) prodFresh
    (.variants e e)).isSome = true := by decide +kernel

#guard tags prodFresh == ["variants", "splitGroupAtoms"]

/-- **The case that keeps `exp(?0, ?1)`** closes at once: the occurs check through the group
(`atomConflict`) counts the irreducible `exp(?0, ?1)` once on the left, and `?0`, inside it, `0`
times; `~5` and `?2` are apart from it by their heads. -/
example : (checkReduction registry prodFresh (.variants e e)).map (·.getLast?) =
    some (some (irr e :: prodFresh)) := by decide +kernel
example : atomConflict registry (irr e :: prodFresh) = true := by decide +kernel

-- its three open leaves are solutions, none with a move: the exponent `one` and the base
-- `DH_neutral`, with `?2 = ~5`; and the tower that does not collapse, whose two irreducible
-- exponentiations the split of two atoms makes equal (`splitGroupAtoms`, then `irreducibleEq` and
-- `solveFor`: `?1 = one`; apart, the leaf closes).  The collapse of a tower closes (one of its
-- leaves by the occurs check through the group, `atomConflict`, the others by the occurs check and
-- the irreducible closers), and so does the case that keeps `exp(?0, ?1)` (above)
#guard ends prodFresh == [
  (["variants", "substitute", "splitGroupAtoms", "substitute"], "solved"),
  (["variants", "substitute", "splitGroupAtoms", "substitute"], "solved"),
  (["variants", "substitute", "substitute", "splitGroupAtoms", "substitute", "splitGroupAtoms",
      "irreducibleEq", "substitute", "solveFor", "substitute", "substitute"], "solved")]

/-! ## 3. The leaves with no exponentiation to split -/

/-- `?0·?0 = DH_neutral`: no solution (every atom of `?0·?0` counts an even number of times). -/
private def neutralSquare : Ctx S :=
  [eq (norm (multP (mv 0) (mv 0))) (.func Fun.DH_neutral []), .last ⟨0⟩]
/-- `?0·?1 = <?0, ?1>`: no solution (the pair would be an atom of the value of `?0` or `?1`,
which it contains). -/
private def productPair : Ctx S :=
  [eq (norm (multP (mv 0) (mv 1))) (pairP (mv 0) (mv 1)), .last ⟨0⟩]
/-- `inv(?0) = h(?0)`: no solution, likewise. -/
private def inverseHash : Ctx S := [eq (invP (mv 0)) (hP (mv 0)), .last ⟨0⟩]
/-- `exp(?0, ?1·?2) = ?1·?2`, the exponentiation irreducible (as `exp(?0, ?3)` with
`?3 = ?1·?2`, the form a split by variants writes): no solution, which only a count of atoms
through the product `?1·?2` shows. -/
private def expProduct : Ctx S :=
  [eq (mv 3) (multP (mv 1) (mv 2)), irr (expP (mv 0) (mv 3)),
    eq (norm (expP (mv 0) (multP (mv 1) (mv 2)))) (norm (multP (mv 1) (mv 2))), .last ⟨0⟩]

example : [neutralSquare, productPair, inverseHash, expProduct].all asWritten = true := by
  decide +kernel

/-- None has an application with a table to split. -/
example : [neutralSquare, productPair, inverseHash, expProduct].all
    (fun c => (Search.variantEquationMoves registry c {}).isEmpty) = true := by decide +kernel

/-- **Three close**, by the counting closers (`atomConflict`): in `?0·?0 = DH_neutral` the
ground `DH_neutral` is an atom, counted once on the right and an even number of times on the left;
in `?0·?1 = <?0, ?1>` and `inv(?0) = h(?0)` the application counts itself once and each
metavariable inside it `0` times (the occurs check through the group). -/
example : [neutralSquare, productPair, inverseHash].all (atomConflict registry) = true := by
  decide +kernel

-- **one is left**, with no move and no closer: in `exp(?0, ?1·?2) = ?1·?2` the metavariables lie
-- inside the atom only below a product, whose factors may cancel
#guard tags expProduct == [] && !Search.leafCloses registry expProduct

/-! ## 4. A lemma whose search reaches an exponentiation inside an inverse

`spthy/dh_nested_inverse.spthy`: `Two` logs two terms the attacker sends, `Gen` a fresh `~a`,
publishing `'g'^~a`.  That `inv(x^y)` is never `~a` takes a split of `x^y` inside the inverse:
where `y = one`, `x` is `inv(~a)`, and where `x` is a tower that collapses, its base is, and the
attacker learns neither.  The search reaches the sort condition `isFresh(inv(exp(?1, ?2)))` and
splits its atom `exp(?1, ?2)` where it stands: the exponent `one` needs `KU(~a)`, the collapse
of a tower `KU(exp(inv(~a), inv(?2)))`, and both are refuted; the other three cases close.
`certify` proves the lemma, whose search used to stop at that leaf with no move. -/

tamarin_theory_file "../Spthy/spthy/dh_nested_inverse.spthy"

namespace NestedInverse

theorem nested_inv : Lemmas.nested_inv := by
  certify 30

end NestedInverse

end Tamalean.Test.Search.NestedVariants
