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
import Tamalean.Metatheory.Proof.Constraints.GroupConflictSound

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
3. **the atom conflict** (`Checker.atomConflict`, `Engine/Proof/Constraints/GroupConflict.lean`):
   an equation whose sides count an atom differently, where its atoms are pairwise apart, closes
   by the kernel: `h(?0) = h(?3)·~1·~2⁻¹` with the hashes and the names apart, a fresh name and a
   public one, one atom apart from all others, and `<?0, ?1> ⊕ ~2 = <?3, ?4> ⊕ ~2` with the pairs
   apart; with a term that may be anything, where its count does not divide the atom's
   (`?0·?0 = ~1`, `?0 ⊕ ?0 ⊕ ~1 = zero`), a term sorted as a name whose counts have a common
   divisor (`?0·?0` for `~1`), and one with an atom that is no such name and that no other atom
   counts (`~0 ⊕ ~1 ⊕ $2` sorted public, `<~0, ~1> ⊕ <?2, ~1>` sorted fresh with the pairs apart by
   an argument); and what it leaves: no atom known apart from the others, a term
   that may be anything whose count divides the atom's, a true equation, a count xor takes
   modulo 2;
4. **the search to its end** on `h(?0) = h(?3)·~1·~2⁻¹`: no path loops, the case where the two
   hashes and the two names are each equal is a solution, and every other case closes, the two
   where the names are apart by the atom conflict; and under xor, on `<~0, ~1> ⊕ ~2 = <?3, ?4> ⊕
   ~5` and on the shape of two leaves of the pair-gap model, the cases where the pairs are equal
   give solutions, and those where they are apart close, by the atom conflict;
5. **two irreducible exponentiations**, the atoms of the leaf that the split of `exp(?0, ?1) =
   ?0·?1` on the variants of `exp` leaves where the base is itself an exponentiation:
   `exp(?2, ?1·?3) = ?1·exp(?2, ?3)`, both marked irreducible, which holds where `?1 = one`.
   The search splits them, by the kernel: equal, the decomposition of the two exponentiations
   gives `?1·?3 = ?3`, solved for `?1`, and the search ends where every equation holds; apart,
   the leaf has no move and no closer, an equation whose metavariable `?1` lies inside an atom
   below a product;
6. the axioms of the soundness theorems.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.GroupAtoms

open Tamalean.Engine.Frontend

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

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

namespace DH

open Hashes

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def hP (a : Pat) : Pat := .func Fun.h [a]
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def invP (a : Pat) : Pat := .func Fun.inv [a]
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
    [Constraint.eqTerm (.func Plain.Fun.h [.metaVar ⟨0⟩]) (.func Plain.Fun.h [.metaVar ⟨3⟩])]
    (.splitGroupAtoms (.func Plain.Fun.h [.metaVar ⟨0⟩]) (.func Plain.Fun.h [.metaVar ⟨3⟩])
      (.func Plain.Fun.h [.metaVar ⟨0⟩]) (.func Plain.Fun.h [.metaVar ⟨3⟩])) = none := by decide +kernel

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
  [Constraint.eqTerm (.func Plain.Fun.h [.metaVar ⟨0⟩]) (.func Plain.Fun.h [.metaVar ⟨3⟩])] {}).isEmpty

-- where nothing else is accepted, it is the move, with its two cases; it costs fuel
#guard match (Search.acceptedMoves registry {} hashes {}).head? with
  | some (.splitGroupAtoms _ _ u v, [_, _]) => u == hP (mv 0) && v == hP (mv 3)
  | _ => false
#guard !(({} : Search.Memo S).freeStep hashes
  (.splitGroupAtoms (hP (mv 0)) rhs (hP (mv 0)) (hP (mv 3))))

/-! ## 3. The atom conflict -/

/-- **The two leaves with the names apart close**: with `h(?0) ≠ h(?3)` and `~1 ≠ ~2`, the four
atoms are pairwise apart (a hash and a name by their heads), and `h(?0)` is counted once on the
left and not at all on the right. -/
example : atomConflict registry (neq (mv 1) (mv 2) :: neq (hP (mv 0)) (hP (mv 3)) :: hashes) =
    true := by decide +kernel

/-- With the hashes equal (`h(?3) = h(?3)·~1·~2⁻¹`), `~1` is counted once on the right. -/
example : atomConflict registry
    [neq (mv 1) (mv 2), isFresh (mv 1), isFresh (mv 2), eq (hP (mv 3)) rhs] = true := by
  decide +kernel

/-- **Over every trace**: no realization of the leaf, by `atomConflict_sound`. -/
example {dt : GDetailedTrace S} (h : CtxRealized registry dt
    (neq (mv 1) (mv 2) :: neq (hP (mv 0)) (hP (mv 3)) :: hashes)) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

/-- **The checker's closer**, as a plan's leaf names it. -/
example : NamedCloser.atomConflict.check registry {}
    (neq (mv 1) (mv 2) :: neq (hP (mv 0)) (hP (mv 3)) :: hashes) = true := by decide +kernel

/-- **Apart by their sorts**: a fresh name and a public one, `h(?0) = h(?0)·~1·$2⁻¹`. -/
example : atomConflict registry [isFresh (mv 1), .termCondition (.isConst (mv 2)),
    eq (hP (mv 0)) (multP (multP (hP (mv 0)) (mv 1)) (invP (mv 2)))] = true := by
  decide +kernel

/-- **An atom apart from the others suffices**: with `h(?0) ≠ h(?3)` only, `h(?0)` is apart from
every other atom (from the names by their heads), whatever `~1` and `~2` are. -/
example : atomConflict registry (neq (hP (mv 0)) (hP (mv 3)) :: hashes) = true := by
  decide +kernel

/-- With `~1 ≠ ~2` only, `~1` is apart from every other atom, counted once on the right and not
at all on the left. -/
example : atomConflict registry (neq (mv 1) (mv 2) :: hashes) = true := by decide +kernel

-- left: no atom known apart from the others (`?0 = ?3` and `~1 = ~2` is a solution)
#guard !atomConflict registry hashes
/-- **A term that may be anything, counted twice**: `?0·?0 = ~1` counts the name once on the
right, and `?0`, whose normal form may count it any number of times, twice on the left: `2` does
not divide `1`. -/
example : atomConflict registry [eq (multP (mv 0) (mv 0)) (.fresh 1)] = true := by
  decide +kernel

/-- **A term sorted as a name**: with `~1` a sorted metavariable the equation is the definition
`~1 := ?0·?0`, and the sort condition on `~1` says `?0·?0` is a name: the name's count in itself
is `1`, and `2` does not divide it. -/
example : atomConflict registry [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (mv 1)] = true := by
  decide +kernel

/-- **Over every trace**, by `atomConflict_sound`. -/
example {dt : GDetailedTrace S}
    (h : CtxRealized registry dt [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (mv 1)]) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- left: `?2` unsorted, which may be a product: `?2 = h(?3)·~1·h(?0)⁻¹` is a solution
#guard !atomConflict registry
  [neq (mv 1) (mv 2), neq (hP (mv 0)) (hP (mv 3)), isFresh (mv 1), eq (hP (mv 0)) rhs]
-- left: `?0·?0 = ~1·~1`, which `?0 = ~1` meets
#guard !atomConflict registry
  [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1))]
-- left: a true equation, `h(?0)·~1·~1⁻¹ = h(?0)`, whose counts agree
#guard !atomConflict registry
  [isFresh (mv 1), eq (multP (multP (hP (mv 0)) (mv 1)) (invP (mv 1))) (hP (mv 0))]
-- none under a carrier without groups
#guard !atomConflict Plain.registry
  [.formula (.atom false (.mEq (.func Plain.Fun.h [.metaVar ⟨0⟩]) (.func Plain.Fun.h [.metaVar ⟨3⟩]))),
    Constraint.eqTerm (.func Plain.Fun.h [.metaVar ⟨0⟩]) (.func Plain.Fun.h [.metaVar ⟨3⟩])]

/-! ## 4. The search to its end -/

/-- The open leaves of the search from a context, each with the moves of its path, as their tags,
and whether its fuel ran out. -/
private def openLeaves (ctx : Ctx S) : List (List String × Bool) :=
  match Search.synthPlanE registry {} 20 ctx with
  | .error ls => ls.map fun l => (l.path.map (Search.reductionTag ·.move), l.fuelOut)
  | .ok _ => []

-- the search ends with fuel to spare; one leaf is left: the hashes equal and the names equal
-- (a solution: the equation is `h(?3) = h(?3)` once the product is in normal form); the hashes
-- apart with the names equal closes, by the decomposition of `h(?0) = h(?3)`, and the two with
-- the names apart by the atom conflict
/--
info: [(["splitGroupAtoms", "substitute", "splitGroupAtoms", "substitute", "decomposeTermEq"], false)]
-/
#guard_msgs in
#eval openLeaves hashes

/-! ## 5. Two irreducible exponentiations -/

private def expP (a b : Pat) : Pat := .func Fun.exp [a, b]
private def irr (t : Pat) : Constraint S := .irreducible t

/-- `exp(?2, ?1·?3)`, which `exp(?2, ?5)` with `?5 = ?1·?3` denotes, and `exp(?2, ?3)`. -/
private def e1 : Pat := expP (mv 2) (multP (mv 1) (mv 3))
private def e2 : Pat := expP (mv 2) (mv 3)
/-- `?1·exp(?2, ?3)`. -/
private def towerRhs : Pat := multP (mv 1) e2

/-- **The leaf the tower case leaves**: from `exp(?0, ?1) = ?0·?1`, the case of the split on the
variants of `exp` where the base `?0` is `exp(?2, ?3)` and the result `exp(?2, ?5)` with
`?5 = ?1·?3`, both irreducible, past the first step. -/
private def tower : Ctx S := [eq (mv 5) (multP (mv 1) (mv 3)), irr e2, irr (expP (mv 2) (mv 5)),
  eq e1 towerRhs, .last ⟨0⟩]

/-- Its constraints are as the checker writes them, each in normal form and its normal-form
conditions in their shape, as at every leaf the search reaches. -/
example : tower.all (fun c => c.toNormal registry.theory == c &&
    c.normalShapedB registry.theory) = true := by decide +kernel

/-- The data of a split of two atoms. -/
private def splitData : Reduction S → Option (Pat × Pat × Pat × Pat)
  | .splitGroupAtoms l r u v => some (l, r, u, v)
  | _ => none

/-- **The split**: the two exponentiations are atoms of the equation, both marked irreducible
after the definitions, so the search proposes their split… -/
example : (Search.groupAtomMoves registry tower {}).map splitData =
    [some (e1, towerRhs, e1, e2)] := by decide +kernel

/-- …and accepts it. -/
example : (Search.searchAccept registry {} (Supply.ofCtx tower) tower
    (.splitGroupAtoms e1 towerRhs e1 e2)).isSome = true := by decide +kernel

-- it is the leaf's one move: no metavariable can be solved for, `?1` being inside an atom
#guard (Search.acceptedMoves registry {} tower {}).map (Search.reductionTag ·.1) ==
  ["splitGroupAtoms"]

/-- **Its two cases**: the exponentiations equal, by their own equation, or apart. -/
example : checkReduction registry tower (.splitGroupAtoms e1 towerRhs e1 e2) =
    some [eq e1 e2 :: tower, neq e1 e2 :: tower] := by decide +kernel

/-- **Equal**: the decomposition of two irreducible applications of one symbol is proposed… -/
example : (Search.variantEquationMoves registry (eq e1 e2 :: tower) {}).map Search.reductionTag =
    ["irreducibleEq"] := by decide +kernel

/-- …and the search ends where every equation holds: `?1·?3 = ?3` is solved for `?1`
(`?1 = one`), and with it `exp(?2, ?1·?3)` is `exp(?2, ?3)`.  No closer closes that leaf. -/
private def towerSolved : Ctx S := [eq (mv 2) (mv 2), eq e2 e2, irr e2, irr e2, eq e2 e2,
  .last ⟨0⟩]

example : Search.leafCloses registry towerSolved = false := by decide +kernel

/-- **Apart**: no closer closes the leaf, and it has no move (below).  It has no solution:
`?1·?3` would have to contain `exp(?2, ?1·?3)`, the value of `?1·exp(?2, ?3)`, as an atom; but
`?1` lies inside that atom below a product, whose factors may cancel, so only a count of atoms
through the product shows it, which no closer makes. -/
example : Search.leafCloses registry (neq e1 e2 :: tower) = false := by decide +kernel

/-- The open leaves of the search from a context with fuel `10`, each with the moves of its path,
the first one first, and its constraints. -/
private def towerRun (ctx : Ctx S) : List (List String × Ctx S) :=
  match Search.synthPlanE registry {} 10 ctx with
  | .error ls => ls.map fun l => (l.path.map (Search.reductionTag ·.move), l.ctx)
  | .ok _ => []

-- the search's two open leaves: the solution, and the apart case, neither with a move
#guard towerRun tower ==
  [(["splitGroupAtoms", "irreducibleEq", "substitute", "solveFor", "substitute", "substitute"],
      towerSolved),
    (["splitGroupAtoms"], neq e1 e2 :: tower)]
#guard (Search.acceptedMoves registry {} towerSolved {}).isEmpty
#guard (Search.acceptedMoves registry {} (neq e1 e2 :: tower) {}).isEmpty

end DH

namespace Xor

open Pairs

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def xorP (a b : Pat) : Pat := .func Fun.xor [a, b]
private def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]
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

/-- **The pairs apart, with `~2` on both sides**: `<?0, ?1> ⊕ ~2 = <?3, ?4> ⊕ ~2`, where
`<?0, ?1> ≠ <?3, ?4>`.  The pair `<?0, ?1>` is counted once on the left and not at all on the
right; `~2`, once on each side, cancels. -/
private def shared : Ctx S :=
  [neq (pairP (mv 0) (mv 1)) (pairP (mv 3) (mv 4)), isFresh (mv 2),
    eq (xorP (pairP (mv 0) (mv 1)) (mv 2)) (xorP (pairP (mv 3) (mv 4)) (mv 2))]

example : atomConflict registry shared = true := by decide +kernel

example {dt : GDetailedTrace S} (h : CtxRealized registry dt shared) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- left: the pairs not known apart
#guard !atomConflict registry shared.tail
-- left: xor counts modulo 2, so `<?0, ?1> ⊕ <?0, ?1> ⊕ ~2 = ~2` is a true equation
#guard !atomConflict registry
  [isFresh (mv 2), eq (xorP (xorP (pairP (mv 0) (mv 1)) (pairP (mv 0) (mv 1))) (mv 2)) (mv 2)]

/-- **A term that may be anything, by parity**: `?0 ⊕ ?0 ⊕ ~1 = zero` counts `~1` once, and `?0`
twice, which is `0` modulo 2. -/
example : atomConflict registry
    [isFresh (mv 1), eq (xorP (xorP (mv 0) (mv 0)) (mv 1)) (.func Fun.zero [])] = true := by
  decide +kernel

-- left: `?0 ⊕ ~1 = ~2`, which `?0 = ~1 ⊕ ~2` meets
#guard !atomConflict registry [isFresh (mv 1), isFresh (mv 2), eq (xorP (mv 0) (mv 1)) (mv 2)]
-- a term sorted as a name: `?0 ⊕ ?0` is `zero`, `?0 ⊕ ?1` may be a name
#guard atomConflict registry [isFresh (mv 1), eq (xorP (mv 0) (mv 0)) (mv 1)]
#guard !atomConflict registry [isFresh (mv 2), eq (xorP (mv 0) (mv 1)) (mv 2)]

private def isConst (t : Pat) : Constraint S := .termCondition (.isConst t)

/-- **A sum sorted public whose atoms are apart**: `~0 ⊕ ~1 ⊕ $2`, where `~0 ≠ ~1`.  Its atom `~0`
is no public name, and no other atom counts it, so the public name counts it once. -/
private def publicSum : Ctx S :=
  [neq (mv 0) (mv 1), isFresh (mv 0), isFresh (mv 1), isConst (mv 2),
    isConst (xorP (xorP (mv 0) (mv 1)) (mv 2))]

example : atomConflict registry publicSum = true := by decide +kernel

example {dt : GDetailedTrace S} (h : CtxRealized registry dt publicSum) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- left: the fresh names not known apart, where `~0 = ~1` makes the sum `$2`
#guard !atomConflict registry publicSum.tail
-- left: a term that may be anything, which may cancel `~0`
#guard !atomConflict registry
  [neq (mv 0) (mv 1), isFresh (mv 0), isFresh (mv 1), isConst (xorP (xorP (mv 0) (mv 1)) (mv 3))]

/-- **A sum sorted fresh whose pairs are apart by an argument**: `<~0, ~1> ⊕ <?2, ~1>`, where
`?2 ≠ ~0`.  The pair `<~0, ~1>` is no name, and the other pair, apart from it by its first
argument, does not count it. -/
private def pairSum : Ctx S :=
  [neq (mv 2) (mv 0), isFresh (mv 0), isFresh (mv 1),
    isFresh (xorP (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 1)))]

example : atomConflict registry pairSum = true := by decide +kernel

example {dt : GDetailedTrace S} (h : CtxRealized registry dt pairSum) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- left: the first arguments not known apart
#guard !atomConflict registry pairSum.tail

/-- The open leaves of the search from a context, as for `DH.openLeaves`. -/
private def openLeaves (ctx : Ctx S) : List (List String × Bool) :=
  match Search.synthPlanE registry {} 20 ctx with
  | .error ls => ls.map fun l => (l.path.map (Search.reductionTag ·.move), l.fuelOut)
  | .ok _ => []

/-- The open leaves whose path splits two pairs of atoms first, the first pair apart. -/
private def apartFirst (ctx : Ctx S) : Nat :=
  ((openLeaves ctx).filter (·.1.take 2 == ["splitGroupAtoms", "splitGroupAtoms"])).length

-- the search ends with fuel to spare, at five leaves: down the pairs equal, every name is
-- sorted fresh and the nonce split (`splitAtoms`) gives the five identifications of the names
-- that fit, each a solution; down the pairs apart, `~2` and `~5` are split too, and both
-- cases close by the atom conflict: `~2 = ~5` leaves `<~0, ~1> ⊕ ~2 = <?3, ?4> ⊕ ~2` (`shared`
-- above), and `~2 ≠ ~5` leaves atoms that are pairwise apart
#guard (openLeaves sums).length == 5 && (openLeaves sums).all (!·.2) && apartFirst sums == 0

/-- The shape of two open leaves of the search on the pair-gap model
(`Tamalean/Test/Search/DeadEnds.lean`, where the fuel runs out before it): the pair the chain's
end projects, equated with the received sum and the key, `<?3, ?4> = ~0 ⊕ ~7 ⊕ <~5, ~6>`. -/
private def gap : Ctx S :=
  [isFresh (mv 0), isFresh (mv 5), isFresh (mv 6), isFresh (mv 7),
    eq (pairP (mv 3) (mv 4)) (xorP (xorP (mv 0) (mv 7)) (pairP (mv 5) (mv 6)))]

-- five leaves: down the pairs equal, the identifications with `~0 = ~7`, each a solution, which
-- in the model is one step that takes one name twice; down the pairs apart, `~0 = ~7` closes
-- and so does `~0 ≠ ~7`, by the atom conflict.  No case gives the attack, which needs the key's
-- `KU` read as the sum it is defined by
#guard (openLeaves gap).length == 5 && (openLeaves gap).all (!·.2) && apartFirst gap == 0

end Xor

/-! ## 6. Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.splitGroupAtoms_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms splitGroupAtoms_extends

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkSplitGroupAtomsReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkSplitGroupAtomsReduction_sound

/--
info: 'Tamalean.Metatheory.Refutation.Checker.atomConflict_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms atomConflict_sound

end Tamalean.Test.Checker.GroupAtoms
