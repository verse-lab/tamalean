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
# The counting closers at Diffie–Hellman's heads: ground atoms, and the occurs check through
# the group

The two counting closers (`Checker.groupConflict`, `Checker.atomConflict`,
`Engine/Proof/Constraints/GroupConflict.lean`) read an equation in a group as one over atoms.  On
`Heads` below, a model over Tamarin's Diffie–Hellman theory with a hash, and `Pads`, over xor:

1. **a ground application in normal form is an atom** (`groundAtom`): `DH_neutral`, whose normal
   form is itself, so `?0·?0 = DH_neutral` (counted once on the right, `?0` twice on the left),
   `~0·$1 = DH_neutral` and `inv($0) = DH_neutral` close; so does `?0·?0 = 'g'^~1`; an
   application that is not its own normal form (`'g'^one`) is none;
2. **the occurs check through the group** (`insideAtom`): a metavariable strictly inside the atom,
   below argument-wise heads, irreducible applications and the inverse, counts it `0` times:
   `?0·?1 = <?0, ?1>`, `~1·?0 = h(?0)`, `inv(?0) = h(?0)`, the irreducible `'g'^?0 = inv(?0)` and
   `?3 = inv('g'^?3)` close, by the kernel and over every trace; under xor, `?0 ⊕ ?1 = <?0, ?1>`,
   and, below a sum whose other summands are names, `?0 ⊕ ~1 ⊕ <~2 ⊕ ?0, ~3>` sorted fresh;
3. **what stays open**: a metavariable inside the atom below a product, whose factors may cancel
   (`exp(?0, ?1·?1·?2) = ?1·?2` irreducible, a neighbour with a solution, and
   `exp(?0, ?1·?2) = ?1·?2`), and a metavariable that is no atom of the equation's sides;
4. **the search**: its leaf test closes every leaf of §1 and §2, so none is an open leaf;
5. the axioms of the soundness theorem.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.GroupOccurs

open Tamalean.Engine.Frontend

tamarin_theory Heads

builtins: diffie-hellman, hashing

rule Init:
  [ Fr(~x), In(y) ] --[ Key(h(y)^~x) ]-> [ Out(<'g'^~x, ~x>) ]

end

tamarin_theory Pads

builtins: xor

rule Init:
  [ Fr(~x), In(y) ] --[ Masked(y ⊕ ~x) ]-> [ Out(<~x, y>) ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

namespace DH

open Heads

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def g : Pat := .const "g"
private def hP (a : Pat) : Pat := .func Fun.h [a]
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def invP (a : Pat) : Pat := .func Fun.inv [a]
private def expP (b e : Pat) : Pat := .func Fun.exp [b, e]
private def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]
private def oneP : Pat := .func Fun.one []
private def neutralP : Pat := .func Fun.DH_neutral []
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def isConst (t : Pat) : Constraint S := .termCondition (.isConst t)
private def irr (p : Pat) : Constraint S := .irreducible p

/-! ## 1. A ground application in normal form is an atom -/

/-- `?0·?0 = DH_neutral`. -/
private def square : Ctx S := [eq (multP (mv 0) (mv 0)) neutralP]

/-- `~0·$1 = DH_neutral`. -/
private def names : Ctx S := [isFresh (mv 0), isConst (mv 1), eq (multP (mv 0) (mv 1)) neutralP]

/-- `inv($0) = DH_neutral`. -/
private def inverse : Ctx S := [isConst (mv 0), eq (invP (mv 0)) neutralP]

/-- `?0·?0 = 'g'^~1`, with a literal fresh name: a ground exponentiation in normal form. -/
private def groundExp : Ctx S := [eq (multP (mv 0) (mv 0)) (expP g (.fresh 1))]

-- `DH_neutral` and `'g'^~1` are atoms of the exponents; `'g'^one`, whose normal form is `'g'`, is
-- not, nor is an application with a metavariable, nor the unit
#guard registry.theory.groups.length == 1
#guard registry.theory.groups.any (groundAtom registry.theory · neutralP)
#guard registry.theory.groups.any (groundAtom registry.theory · (expP g (.fresh 1)))
#guard !registry.theory.groups.any (groundAtom registry.theory · (expP g oneP))
#guard !registry.theory.groups.any (groundAtom registry.theory · (expP g (mv 0)))
#guard !registry.theory.groups.any (groundAtom registry.theory · oneP)

/-- **Counted once on the right, `?0` twice on the left**: `2` does not divide `1`. -/
example : atomConflict registry square = true := by decide +kernel

/-- **Over every trace**: no realization of the leaf, by `atomConflict_sound`. -/
example {dt : GDetailedTrace S} (h : CtxRealized registry dt square) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

/-- **Two names against the constant**: of degree `2` and `1`, by the degrees. -/
example : groupConflict registry names = true := by decide +kernel

/-- **An inverse of a name against the constant**: of degree `-1` and `1`. -/
example : groupConflict registry inverse = true := by decide +kernel

/-- **A ground exponentiation in normal form** is an atom too. -/
example : atomConflict registry groundExp = true := by decide +kernel

-- `'g'^one` is not its own normal form, so neither closer takes it for an atom
#guard !atomConflict registry [eq (multP (mv 0) (mv 0)) (expP g oneP)]
#guard !groupConflict registry [eq (multP (mv 0) (mv 0)) (expP g oneP)]

/-! ## 2. The occurs check through the group -/

/-- `?0·?1 = <?0, ?1>`: the pair would be an atom of `?0`'s value or `?1`'s, which it contains. -/
private def pairEq : Ctx S := [eq (multP (mv 0) (mv 1)) (pairP (mv 0) (mv 1))]

/-- `~1·?0 = h(?0)`. -/
private def hashEq : Ctx S := [isFresh (mv 1), eq (multP (mv 0) (mv 1)) (hP (mv 0))]

/-- `inv(?0) = h(?0)`. -/
private def invHash : Ctx S := [eq (invP (mv 0)) (hP (mv 0))]

/-- `'g'^?0 = inv(?0)`, the exponentiation irreducible. -/
private def expInv : Ctx S := [irr (expP g (mv 0)), eq (expP g (mv 0)) (invP (mv 0))]

/-- `?3 = inv('g'^?3)`, the exponentiation irreducible: an equation of a metavariable whose path
to itself passes the inverse, which the occurs check alone (`occursClash`) does not follow. -/
private def metaInv : Ctx S := [irr (expP g (mv 3)), eq (mv 3) (invP (expP g (mv 3)))]

example : atomConflict registry pairEq = true := by decide +kernel
example : atomConflict registry hashEq = true := by decide +kernel
example : atomConflict registry invHash = true := by decide +kernel
example : atomConflict registry expInv = true := by decide +kernel
example : atomConflict registry metaInv = true := by decide +kernel

/-- **The checker's closer**, as a plan's leaf names it. -/
example : NamedCloser.atomConflict.check registry {} pairEq = true := by decide +kernel
example : NamedCloser.atomConflict.check registry {} metaInv = true := by decide +kernel

/-- **Over every trace**, by `atomConflict_sound`. -/
example {dt : GDetailedTrace S} (h : CtxRealized registry dt pairEq) : False :=
  atomConflict_sound registry _ (by decide +kernel) h
example {dt : GDetailedTrace S} (h : CtxRealized registry dt invHash) : False :=
  atomConflict_sound registry _ (by decide +kernel) h
example {dt : GDetailedTrace S} (h : CtxRealized registry dt expInv) : False :=
  atomConflict_sound registry _ (by decide +kernel) h
example {dt : GDetailedTrace S} (h : CtxRealized registry dt metaInv) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- none of these is the occurs check's (no side is a metavariable with the other above it on
-- argument-wise heads and irreducible applications alone), nor the degrees'
#guard [pairEq, hashEq, invHash, expInv, metaInv].all fun c => !occursClash registry c
#guard [pairEq, hashEq, invHash, expInv, metaInv].all fun c => !groupConflict registry c

/-! ## 3. What stays open -/

/-- `exp(?0, ?1·?1·?2) = ?1·?2`, the exponentiation irreducible: `?1` and `?2` are inside it, but
below a product, whose factors may cancel.  It has solutions (`?1 = A⁻¹·r`, `?2 = A²·r⁻¹`, with
`A` the exponentiation's value and the exponent then `r`), so no closer may close it. -/
private def belowProduct : Ctx S :=
  let A := expP (mv 0) (multP (multP (mv 1) (mv 1)) (mv 2))
  [irr A, eq A (multP (mv 1) (mv 2))]

/-- `exp(?0, ?1·?2) = ?1·?2`, the exponentiation irreducible: no solution, but only the counts of
the atoms in the product's value show it. -/
private def countOnly : Ctx S :=
  let A := expP (mv 0) (multP (mv 1) (mv 2))
  [irr A, eq A (multP (mv 1) (mv 2))]

#guard !atomConflict registry belowProduct
#guard !Search.leafCloses registry belowProduct
#guard !atomConflict registry countOnly
-- left: `?0·?1 = h(?0)·?2`, where `?0` is inside the hash but `?1` and `?2`, which are not, may
-- count it any number of times
#guard !atomConflict registry [eq (multP (mv 0) (mv 1)) (multP (hP (mv 0)) (mv 2))]

/-! ## 4. The search -/

-- its leaf test closes every leaf of §1 and §2: none is an open leaf
#guard [square, names, inverse, groundExp, pairEq, hashEq, invHash, expInv, metaInv].all
  (Search.leafCloses registry)

end DH

namespace Xor

open Pads

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def xorP (a b : Pat) : Pat := .func Fun.xor [a, b]
private def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]

/-- **Under xor**, `?0 ⊕ ?1 = <?0, ?1>`: the pair is counted once on the right, modulo 2, and
`?0` and `?1`, inside it, count it `0` times. -/
private def pairEq : Ctx S := [Constraint.eqTerm (xorP (mv 0) (mv 1)) (pairP (mv 0) (mv 1))]

example : atomConflict registry pairEq = true := by decide +kernel

example {dt : GDetailedTrace S} (h : CtxRealized registry dt pairEq) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- left: `?0 ⊕ ?2 = <?0, ?1>`, where `?2` may be anything
#guard !atomConflict registry [Constraint.eqTerm (xorP (mv 0) (mv 2)) (pairP (mv 0) (mv 1))]

private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-- **Below a sum whose other summands are names**: `?0 ⊕ ~1 ⊕ <~2 ⊕ ?0, ~3>` sorted fresh.  The
pair is no name, `~1` is apart from it, and `?0`, inside it below `~2 ⊕ ?0`, counts it `0` times,
as `~2` counts no application. -/
private def sortedSum : Ctx S :=
  [isFresh (mv 1), isFresh (mv 2), isFresh (mv 3),
    isFresh (xorP (xorP (mv 0) (mv 1)) (pairP (xorP (mv 2) (mv 0)) (mv 3)))]

example : atomConflict registry sortedSum = true := by decide +kernel

example {dt : GDetailedTrace S} (h : CtxRealized registry dt sortedSum) : False :=
  atomConflict_sound registry _ (by decide +kernel) h

-- left: `?4 ⊕ ?0` inside the pair, where `?4` may cancel what `?0` counts
#guard !atomConflict registry
  [isFresh (mv 1), isFresh (mv 3),
    isFresh (xorP (xorP (mv 0) (mv 1)) (pairP (xorP (mv 4) (mv 0)) (mv 3)))]

end Xor

/-! ## 5. Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.insideAtom_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms insideAtom_coeff

/--
info: 'Tamalean.Metatheory.Refutation.Checker.atomConflict_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms atomConflict_sound

end Tamalean.Test.Checker.GroupOccurs
