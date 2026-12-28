module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Torsion-free groups, the naming of a sorted group term, and linear moves

The carrier's record of its torsion-free groups (`GTheory.torsionFree`), `Reduction.nameTerm`,
`Reduction.changeVar` and `Reduction.root` (`Tamalean/Engine/Proof/Checker/GroupMoves.lean`) and
the search's moves with them (`Search.nameTermMove?`, `Search.linearMove`).  On `Keys`, a model over
Tamarin's Diffie–Hellman theory, and `Pads`, one
over xor:

1. **the carrier's record**: the group of exponents is torsion-free, through the destructor layer
   of implicit pairing and through the layer with the ground equation of a model with `signing`; xor's group is
   not;
2. **the reduction**, by the kernel, and what it rejects;
3. **the search** on the roadmap's examples, each pinned to what happens: `isFresh(?x·?y)` is
   solved by naming and `solveFor`, and under xor `isFresh(?x ⊕ ~a)` likewise; `?x·?x = ~a` is
   closed by the divisibility test; `?x·?x = ~a·~a` is solved by its root, and
   `?x·?x·?y·?y·?y = ~a`, whose metavariables all have coefficients other than `±1`, by a change of
   variables and `solveFor`; `?x·?x·~b = ~a` has no linear move, as `2` does not divide `1`, and
   no other move either; a sorted metavariable defined by a product read off an equation between
   pairs is solved: the search decomposes the equation, solves the product's equation, and
   substitutes the solution;
4. **under Tamarin's ranking** (`Heuristic.tamarinSmart`), which sees the moves of every tier at
   once (`Search.goalMovesAcross`): the naming is ranked with the moves that have no goal in
   Tamarin, whose unification answers a sort condition on a product, not as a split;
5. the axioms of the soundness theorem.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.GroupMoves

open Tamalean.Engine.Frontend

tamarin_theory Keys

builtins: diffie-hellman

rule Init:
  [ Fr(~x), In(Y) ] --[ IKey(Y^~x) ]-> [ Out('g'^~x) ]

end

tamarin_theory SignedKeys

builtins: diffie-hellman, signing

rule Init:
  [ Fr(~x), Fr(~k) ] --[ Signed(~x) ]-> [ Out(sign('g'^~x, ~k)) ]

end

tamarin_theory Pads

builtins: xor, hashing

rule Init:
  [ Fr(~x), In(y) ] --[ Masked(y ⊕ ~x) ]-> [ Out(h(~x)) ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-! ## 1. The carrier's record -/

/-- The group of exponents is torsion-free, through the destructor layer of implicit pairing… -/
example : Keys.registry.theory.groups.map Keys.registry.theory.torsionFree = [true] := by
  decide +kernel

/-- …and through the layer with `signing`'s ground equation. -/
example : SignedKeys.registry.theory.groups.map SignedKeys.registry.theory.torsionFree =
    [true] := by decide +kernel

/-- xor's group, in which every sum is its own inverse, is not. -/
example : Pads.registry.theory.groups.map Pads.registry.theory.torsionFree = [false] := by
  decide +kernel

open Keys

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]
private def hP (a : Pat) : Pat := .func Fun.exp [.const "g", a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-- `?0·?0 = ~1·~1`: its one solution is a root. -/
private def square : Ctx S := [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1))]

/-- `?0·?0·?1·?1·?1 = ~2`: no coefficient `±1`. -/
private def twoThree : Ctx S :=
  [isFresh (mv 2),
    eq (multP (multP (mv 0) (mv 0)) (multP (mv 1) (multP (mv 1) (mv 1)))) (mv 2)]

/-- `?0·?0 = ~1`: no solution. -/
private def odd : Ctx S := [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (mv 1)]

/-- `?0·?0·~3 = ~2`: one unsorted metavariable, whose coefficient does not divide `~3`'s. -/
private def oddPlus : Ctx S :=
  [isFresh (mv 2), eq (multP (multP (mv 0) (mv 0)) (.fresh 3)) (mv 2)]

/-- `isFresh(?0·?1)`: a sorted product. -/
private def sortedProduct : Ctx S := [isFresh (multP (mv 0) (mv 1))]

/-- `isFresh(?0)` with `?5 = <?0, ?1>` and `?5 = <?2·?3, ?4>`, past the first step: the
substitution makes `<?2·?3, ?1> = <?0, ?1>`, off which the definitions read `?0 = ?2·?3`. -/
private def pairedProduct : Ctx S := [isFresh (mv 0), eq (mv 5) (pairP (mv 0) (mv 1)),
  eq (mv 5) (pairP (multP (mv 2) (mv 3)) (mv 4)), .last ⟨0⟩]

/-- The leaf the two substitutions make of `pairedProduct`: `?0` is defined as `?2·?3`, read off
the equation between pairs, which the leaf does not have as it stands. -/
private def pairedLeaf : Ctx S :=
  [isFresh (mv 0), eq (pairP (multP (mv 2) (mv 3)) (mv 1)) (pairP (mv 0) (mv 1)), .last ⟨0⟩]

/-- The leaf after the decomposition of `pairedLeaf` and the group solution of `?2·?3 = ?0` for
`?3`: the definitions read `?0 = ?2·?3` off the pair, the older equation, and skip
`?3 = ?0·?2⁻¹`, which would make them cyclic. -/
private def afterSolution : Ctx S :=
  [eq (mv 3) (multP (mv 0) (.func Fun.inv [mv 2])), eq (mv 1) (mv 1), isFresh (mv 0),
    eq (pairP (multP (mv 2) (mv 3)) (mv 1)) (pairP (mv 0) (mv 1)), .last ⟨0⟩]

/-! ## 2. The reduction -/

section Reductions

/-- **Naming**: the condition is on `?2`, the next metavariable, with the equation of the product
with it. -/
example : checkReduction registry sortedProduct (.nameTerm (.isFresh (multP (mv 0) (mv 1)))) =
    some [[isFresh (mv 2), eq (multP (mv 0) (mv 1)) (mv 2)]] := by decide +kernel

/-- **Rejected**: a condition the context does not have, and one on a term that is no group's. -/
example : checkReduction registry sortedProduct (.nameTerm (.isFresh (multP (mv 1) (mv 0)))) =
    none := by decide +kernel
example : checkReduction registry [isFresh (hP (mv 0))] (.nameTerm (.isFresh (hP (mv 0)))) =
    none := by decide +kernel

/-- **A change of variables**: `?0 = ?3·?1⁻¹`, at `?3`, the next metavariable, in front of the
context. -/
example : (checkReduction registry twoThree (.changeVar ⟨0⟩ Fun.mult (.func Fun.inv [mv 1]))).map
    (·.map List.length) = some [3] := by decide +kernel

/-- **Rejected**: a change of variables by a symbol that is no group's operation, and one whose
term mentions the next metavariable. -/
example : checkReduction registry twoThree (.changeVar ⟨0⟩ Fun.exp (mv 1)) = none := by
  decide +kernel
example : checkReduction registry twoThree (.changeVar ⟨0⟩ Fun.mult (mv 3)) = none := by
  decide +kernel

/-- **A root**: `?0·?0 = ~1·~1` becomes `?0 = ?1`, its square root, since the exponents' group is
torsion-free. -/
example : checkReduction registry square
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 2) =
    some [[eq (mv 0) (mv 1), isFresh (mv 1)]] := by decide +kernel

/-- **Rejected**: a root of the wrong power, and one that is not a power of the root at all
(`?0·?0 = ~1·~1` is no cube of `?0·~1⁻¹`, and `?0·?0·~1 = ~2` no square). -/
example : checkReduction registry square
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 3) = none := by
  decide +kernel
example : checkReduction registry oddPlus
    (.root (multP (multP (mv 0) (mv 0)) (.fresh 3)) (mv 2) (mv 0) (mv 2) 2) = none := by
  decide +kernel

end Reductions

/-- A sum under xor, and its unit. -/
private def xsum (a b : Pads.protocolSig.GTermPattern) : Pads.protocolSig.GTermPattern :=
  .func Pads.Fun.xor [a, b]

/-- **Under xor**, a sorted sum is named too. -/
example : checkReduction Pads.registry
    [.termCondition (.isFresh (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))]
    (.nameTerm (.isFresh (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))) =
    some [[.termCondition (.isFresh (.metaVar ⟨2⟩)),
      Constraint.eqTerm (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)) (.metaVar ⟨2⟩)]] := by
  decide +kernel

/-! ## 3. The search -/

section Search

/-- The tags of the moves the search accepts. -/
private def tags {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry]
    (ctx : Ctx Sig) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- What the search does from a context with fuel `10`: closed, or the open leaves, each with the
moves on its path (the last one first) and its constraints. -/
private def run {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (ctx : Ctx Sig) : String :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok p => s!"closed: {Search.planRender p}"
  | .error ls => String.intercalate " || " (ls.map fun l =>
      s!"{(l.path.reverse.map (Search.reductionTag ·.move))} {
        l.ctx.map (Search.constraintText Graph.Printer.plain)}")

-- the naming, alone (no other tier has a move on this leaf); it costs no fuel
#guard tags registry sortedProduct == ["nameTerm"]
#guard tags registry odd == []
#guard ({} : Search.Memo S).freeStep sortedProduct
  (.nameTerm (.isFresh (multP (mv 0) (mv 1))))

-- `?x·?x = ~a·~a`: one unsorted metavariable, of coefficient `2`, which divides `~a`'s: its root,
-- `?x = ~a`, the leaf's one solution
#guard tags registry square == ["root"]
#guard run registry square == "[root] [?0 = ?1, isFresh(?1)]"
-- `?x·?x·?y·?y·?y = ~a`: two unsorted metavariables, of coefficients `2` and `3`: a change of
-- variables, `?0 = ?3·?1⁻¹`, leaves `?3·?3·?1 = ~2`, which is solved for `?1`; the leaf's solutions
-- are `?1 = ~2·(?3·?3)⁻¹` and `?0 = ~2⁻¹·?3·?3·?3` (the substituted definition of `?0` is dropped:
-- nothing else reads it)
#guard tags registry twoThree == ["changeVar"]
#guard run registry twoThree ==
  "[solveFor, substitute, changeVar] [?1 = mult(?2, inv(mult(?3, ?3))), isFresh(?2)]"
-- `?x·?x·~b = ~a`: one unsorted metavariable, whose coefficient `2` does not divide `~b`'s: no
-- linear move, and no other move (`GroupUnsolved.coefficients`)
#guard tags registry oddPlus == []
#guard run registry oddPlus == "[] [isFresh(?2), mult(mult(?0, ?0), ~3) = ?2]"
-- `?x·?x = ~a`: no move, and none is needed: the divisibility test closes the leaf, as `2`
-- does not divide `1`
#guard run registry odd == "closed: •"
-- `isFresh(?0)` with `?0` defined as `?2·?3` by an equation between pairs: the search decomposes
-- the equation, which hides a definition by a group term (`hidesDefinition`), solves `?2·?3 = ?0`
-- for `?3` (`solveFor`), and substitutes that solution, which the definitions skip
-- (`skippedSolutionMove?`); the leaf it reaches has no move and passes the solved check, `?0` a
-- fresh name and `?3 = ?0·?2⁻¹`.  Before, it stopped with no move at `pairedLeaf`
#guard run registry pairedProduct == "[substitute, solveFor, decomposeTermEq, substitute, " ++
  "substitute] [?1 = ?1, isFresh(?0), pair(?0, ?1) = pair(?0, ?1), #0 is the last position]"
#guard match Search.synthPlanE registry {} 10 pairedProduct with
  | .ok _ => false
  | .error ls => ls.all fun (l : Search.OpenLeaf S) =>
      (Search.acceptedMoves registry {} l.ctx l.memo l.next).isEmpty && !l.fuelOut &&
        (SolvedForm.leafFailure registry {} [] l matches .ok none)
-- the leaf where the search stopped has a move now, the decomposition, by the kernel
example : tags registry pairedLeaf = ["decomposeTermEq"] := by decide +kernel
-- after the decomposition and the group solution, the substitution of the solution the
-- definitions skip, by the kernel: without it, the decomposition would be proposed again
example : tags registry afterSolution = ["substitute"] := by decide +kernel
-- `isFresh(?x·?y)`: named, then solved for `?y`
#guard run registry sortedProduct == "[solveFor, nameTerm] [?1 = mult(?2, inv(?0)), isFresh(?2)]"
-- under xor, `isFresh(?x ⊕ ~a)`: named, then solved for `?x`
#guard run Pads.registry
    [.termCondition (.isFresh (.metaVar ⟨1⟩)),
      .termCondition (.isFresh (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))] ==
  "[solveFor, nameTerm] [?0 = xor(?1, ?2), isFresh(?2), isFresh(?1)]"

end Search

/-! ## 4. Under Tamarin's ranking -/

section Ranking

/-- `isFresh(?0·?1)` next to the attacker's knowledge of a fresh value, `KU(?2) @ #0`. -/
private def productAndKnowledge : Ctx S :=
  [isFresh (mv 2), .observed (.KU (mv 2)) ⟨0⟩, isFresh (multP (mv 0) (mv 1))]

/-- The criteria's data with Tamarin's ranking. -/
private def smart : CriteriaData S := { heuristic := Heuristic.tamarinSmart registry }

/-- The tags of the moves the search may take at `productAndKnowledge`, in the order of the
criteria's data `D`. -/
private def ordered (D : CriteriaData S) : List String :=
  (Search.pickedMoves registry D productAndKnowledge {}).map (Search.reductionTag ·.1)

/-- The tags of the goal moves `gs` at `productAndKnowledge` that the search takes, in the order of
the criteria's data `D`. -/
private def orderedGoals (D : CriteriaData S) (gs : List (Search.GoalMove S)) : List String :=
  ((Search.orderGoalMoves registry D productAndKnowledge {} (Supply.ofCtx productAndKnowledge)
    gs).filterMap Search.GoalMove.taken).map (Search.reductionTag ·.1)

/-- The goal moves at `productAndKnowledge`, with the criteria's data `D`. -/
private def goals (D : CriteriaData S) : List (Search.GoalMove S) :=
  Search.goalMovesAcross registry D productAndKnowledge {} (Supply.ofCtx productAndKnowledge)

/-- Tamarin's ranking's keys of the moves the search offers at `productAndKnowledge`. -/
private def smartKeys : List (List Int) :=
  let ms := Search.acceptedMoves registry smart productAndKnowledge {}
  let cs := ms.zipIdx.map fun (m, i) => Search.candidateOf registry smart {} productAndKnowledge
    (Supply.ofCtx productAndKnowledge) m.1 m.2.length i
  match smart.heuristic.keys with
  | some keys => keys { «lemma» := "", depth := 0, ctx := productAndKnowledge } cs
  | none => []

-- the search's own order: the naming first, as the first fallback tier, before the raw attacker
-- move on `KU(?2)`, and the search takes it
#guard ordered {} == ["nameTerm", "solveAction"]
#guard (Search.pickedMove? registry {} productAndKnowledge {}).map (Search.reductionTag ·.1) ==
  some "nameTerm"
-- Tamarin's ranking is offered both at once (`goalMovesAcross`), and takes the naming first in
-- either order
#guard ordered smart == ["nameTerm", "solveAction"]
#guard orderedGoals smart (goals smart) == ["nameTerm", "solveAction"]
#guard orderedGoals smart (goals smart).reverse == ["nameTerm", "solveAction"]
-- the naming answers no goal of Tamarin's: its class is `0`, before the `KU` of a fresh value
-- (class `8`), where a split of at most three cases would be `9`
#guard Search.moveGoalView productAndKnowledge (.nameTerm (.isFresh (multP (mv 0) (mv 1)))) ==
  .other "nameTerm"
#guard smartKeys == [[0, 0, 0, 0, 0, 0], [0, 0, 0, -8, -1, 0]]

end Ranking

/-! ## 5. Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.nameTerm_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nameTerm_extends

end Tamalean.Test.Checker.GroupMoves
