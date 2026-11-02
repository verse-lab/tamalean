module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Two atoms of an equation in a group: equal or apart

`Reduction.splitGroupAtoms l r u v` (`Tamalean/Engine/Proof/Checker/GroupAtoms.lean`): where the
context has the equation `l = r` and `u` and `v` are two different atoms of its sides after the
context's definitions, in a group the carrier records, two cases: the equations of the two atoms
identified, and their negated equation.  On `Hashes` below, a model over Tamarin's
Diffie–Hellman theory with a hash, and `Pairs`, over xor:

1. **the reduction**, by the kernel: two hashes (`h(?0) = h(?3)·~1·~2⁻¹`), whose equal case is
   the equation of their arguments; two sorted metavariables, whose equal case is their equation;
   two pairs under xor; and what it rejects: a pattern that is no atom of the equation, one atom
   twice, no such equation, a carrier without groups;
2. **the search**: the first pair it splits, the pairs it skips (one this path split, one the
   context has apart, one of different kinds), none under a carrier without groups; where nothing
   else is accepted the move is taken, and it costs fuel;
3. **the search to its end** on `h(?0) = h(?3)·~1·~2⁻¹`: no path loops, the case where the two
   hashes and the two names are each equal is a solution, the one where the hashes are apart and
   the names equal closes, and the two where the names are apart are left open, with no move:
   over atoms that are pairwise apart, the degrees of the group, which count atoms by their head,
   do not separate the sides;
4. the axioms of the soundness theorems.
-/

@[expose] public section

namespace Tamalean.Test.Checker.GroupAtoms

open Tamalean.Core.Frontend

tamarin_theory Hashes

builtins: diffie-hellman, hashing

rule Init:
  [ Fr(~x), In(y) ] --[ Key(h(y)^~x) ]-> [ Out('g'^~x) ]

end

tamarin_theory Pairs

builtins: xor

rule Init:
  [ Fr(~x), In(y) ] --[ Masked(y ⊕ ~x) ]-> [ Out(~x) ]

end

tamarin_theory Plain

builtins: hashing

rule Recv:
  [ In(x) ] --[ Got(x) ]-> [ ]

end

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

namespace DH

open Hashes

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def hP (a : Pat) : Pat := .func .h [a]
private def multP (a b : Pat) : Pat := .func .mult [a, b]
private def invP (a : Pat) : Pat := .func .inv [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def neq (a b : Pat) : Constraint S := .formula (.atom false (.mEq a b))
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-- `h(?0)·~1·~2⁻¹`, the right side. -/
private def rhs : Pat := multP (multP (hP (mv 3)) (mv 1)) (invP (mv 2))

/-- `h(?0) = h(?3)·~1·~2⁻¹`, with `~1` and `~2` sorted fresh. -/
private def hashes : Ctx S := [isFresh (mv 1), isFresh (mv 2), eq (hP (mv 0)) rhs]

/-! ## 1. The reduction -/

/-- **Two hashes**: `?0 = ?3`, or `h(?0) ≠ h(?3)`, each in front of the context. -/
example : checkReduction registry hashes (.splitGroupAtoms (hP (mv 0)) rhs (hP (mv 0)) (hP (mv 3)))
    = some [eq (mv 0) (mv 3) :: hashes, neq (hP (mv 0)) (hP (mv 3)) :: hashes] := by
  decide +kernel

/-- **Two sorted metavariables**: `~1 = ~2`, or `~1 ≠ ~2`. -/
example : checkReduction registry hashes (.splitGroupAtoms (hP (mv 0)) rhs (mv 1) (mv 2))
    = some [eq (mv 1) (mv 2) :: hashes, neq (mv 1) (mv 2) :: hashes] := by
  decide +kernel

/-- **After the definitions**: with the older definition `?5 = h(?0)`, the equation
`?5 = h(?3)·~1·~2⁻¹` has the atom `h(?0)`. -/
example : checkReduction registry [eq (mv 5) rhs, eq (mv 5) (hP (mv 0))]
    (.splitGroupAtoms (mv 5) rhs (hP (mv 0)) (hP (mv 3))) =
    some [[eq (mv 0) (mv 3), eq (mv 5) rhs, eq (mv 5) (hP (mv 0))],
      [neq (hP (mv 0)) (hP (mv 3)), eq (mv 5) rhs, eq (mv 5) (hP (mv 0))]] := by
  decide +kernel

/-- **Rejected: no atom of the equation.**  `h(?9)` is none. -/
example : checkReduction registry hashes
    (.splitGroupAtoms (hP (mv 0)) rhs (hP (mv 0)) (hP (mv 9))) = none := by decide +kernel

/-- **Rejected: one atom twice.** -/
example : checkReduction registry hashes
    (.splitGroupAtoms (hP (mv 0)) rhs (hP (mv 0)) (hP (mv 0))) = none := by decide +kernel

/-- **Rejected: no such equation.** -/
example : checkReduction registry hashes.dropLast
    (.splitGroupAtoms (hP (mv 0)) rhs (hP (mv 0)) (hP (mv 3))) = none := by decide +kernel

/-- **Rejected: a carrier without groups.**  `Plain`'s free theory records none. -/
example : checkReduction Plain.registry
    [Constraint.eqTerm (.func .h [.metaVar ⟨0⟩]) (.func .h [.metaVar ⟨3⟩])]
    (.splitGroupAtoms (.func .h [.metaVar ⟨0⟩]) (.func .h [.metaVar ⟨3⟩])
      (.func .h [.metaVar ⟨0⟩]) (.func .h [.metaVar ⟨3⟩])) = none := by decide +kernel

/-! ## 2. The search -/

/-- The pairs of atoms the search would split, in its order. -/
private def pairsOf (ctx : Ctx S) (memo : Search.Memo S := {}) : List (Pat × Pat) :=
  (Search.groupAtomMoves registry ctx memo).filterMap fun r => match r with
    | .splitGroupAtoms _ _ u v => some (u, v)
    | _ => none

-- the two hashes first, then the two names; a hash and a name are of different kinds
#guard pairsOf hashes == [(hP (mv 0), hP (mv 3)), (mv 1, mv 2)]
-- a pair this path split is not split again
#guard pairsOf hashes { atomSplit := [(hP (mv 0), hP (mv 3))] } == [(mv 1, mv 2)]
-- nor one the context has apart, in either orientation
#guard pairsOf (neq (hP (mv 3)) (hP (mv 0)) :: hashes) == [(mv 1, mv 2)]
-- nor one the open comparison equates: `h(?3)·~1·~1⁻¹` has the atom `h(?3)` twice
#guard pairsOf [isFresh (mv 1), eq (hP (mv 0)) (multP (hP (mv 3)) (hP (mv 3)))] ==
  [(hP (mv 0), hP (mv 3))]
-- a fresh name and a public one are of different sorts
#guard pairsOf [isFresh (mv 1), .termCondition (.isConst (mv 2)), eq (hP (mv 0)) rhs] ==
  [(hP (mv 0), hP (mv 3))]
-- none under a carrier without groups
#guard (Search.groupAtomMoves Plain.registry
  [Constraint.eqTerm (.func .h [.metaVar ⟨0⟩]) (.func .h [.metaVar ⟨3⟩])] {}).isEmpty

-- where nothing else is accepted, it is the move, with its two cases; it costs fuel
#guard match (Search.acceptedMoves registry {} hashes {}).head? with
  | some (.splitGroupAtoms _ _ u v, [_, _]) => u == hP (mv 0) && v == hP (mv 3)
  | _ => false
#guard !(({} : Search.Memo S).freeStep hashes
  (.splitGroupAtoms (hP (mv 0)) rhs (hP (mv 0)) (hP (mv 3))))

/-! ## 3. The search to its end -/

/-- The open leaves of the search from a context, each with the moves of its path, as their tags,
and whether its fuel ran out. -/
private def openLeaves (ctx : Ctx S) : List (List String × Bool) :=
  match Search.synthPlanE registry {} 20 ctx with
  | .error ls => ls.map fun l => (l.path.map (Search.reductionTag ·.move), l.fuelOut)
  | .ok _ => []

-- the search ends with fuel to spare; three leaves are left: the hashes equal and the names equal
-- (a solution: the equation is `h(?3) = h(?3)` once the product is in normal form), the hashes
-- equal and the names apart, and the hashes apart and the names apart; the hashes apart with the
-- names equal closes, by the decomposition of `h(?0) = h(?3)`
/--
info: [(["splitGroupAtoms", "substitute", "splitGroupAtoms", "substitute", "normalize", "decomposeTermEq"], false),
  (["splitGroupAtoms", "substitute", "splitGroupAtoms"], false), (["splitGroupAtoms", "splitGroupAtoms"], false)]
-/
#guard_msgs in
#eval openLeaves hashes

end DH

namespace Xor

open Pairs

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def xorP (a b : Pat) : Pat := .func .xor [a, b]
private def pairP (a b : Pat) : Pat := .func .pair [a, b]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def neq (a b : Pat) : Constraint S := .formula (.atom false (.mEq a b))
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-- `<~0, ~1> ⊕ ~2 = <?3, ?4> ⊕ ~5`. -/
private def lhs : Pat := xorP (pairP (mv 0) (mv 1)) (mv 2)
private def rhs : Pat := xorP (pairP (mv 3) (mv 4)) (mv 5)
private def sums : Ctx S :=
  [isFresh (mv 0), isFresh (mv 1), isFresh (mv 2), isFresh (mv 5), eq lhs rhs]

/-- **Two pairs**: `~0 = ?3` and `~1 = ?4`, or `<~0, ~1> ≠ <?3, ?4>`. -/
example : checkReduction registry sums
    (.splitGroupAtoms lhs rhs (pairP (mv 0) (mv 1)) (pairP (mv 3) (mv 4))) =
    some [eq (mv 0) (mv 3) :: eq (mv 1) (mv 4) :: sums,
      neq (pairP (mv 0) (mv 1)) (pairP (mv 3) (mv 4)) :: sums] := by decide +kernel

-- the search splits the two pairs, then the two names
#guard (Search.groupAtomMoves registry sums {}).filterMap (fun r => match r with
    | .splitGroupAtoms _ _ u v => some (u, v)
    | _ => none) ==
  [(pairP (mv 0) (mv 1), pairP (mv 3) (mv 4)), (mv 2, mv 5)]

end Xor

/-! ## 4. Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.splitGroupAtoms_extends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms splitGroupAtoms_extends

/--
info: 'Tamalean.Core.Refutation.Checker.checkSplitGroupAtomsReduction_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkSplitGroupAtomsReduction_sound

end Tamalean.Test.Checker.GroupAtoms
