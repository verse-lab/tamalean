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
# Rewriting a term of a context into its normal form

`Reduction.normalize p q` (`Tamalean/Engine/Proof/Checker/Normalize.lean`): where the open
patterns `p` and `q` are equal modulo the theory and every metavariable of `q` is one of `p`,
the context with every occurrence of `p` replaced by `q`.  On `Keys`, a model over Tamarin's
Diffie–Hellman theory, and `Pads`, one over xor:

1. **the reduction over Diffie–Hellman**, by the kernel: a cancelling product, a tower of
   exponentiations, a term below a hash; every kind of constraint that names a term, a formula
   under a binder of a variable of the term included; a normal-form condition left as it is;
2. **what it rejects**: two terms that are not equal, and a replacement that is equal but names
   a metavariable the term lacks; and what it accepts though the replacement is no normal form;
3. **a node**: the entries of its instance are rewritten; a term that its rule's own pattern
   builds over the instance is not, as the context has it nowhere;
4. **the reduction over xor**: a sum with a repeated summand, a sum that is the unit, and a sum
   whose summands are out of order;
5. **the readback**: the normal form the search reads off the normalizer is the replacement of
   each case above, and an atom that encodes no metavariable of the term reads back as a
   metavariable the term lacks, which the reduction rejects;
6. **the search**: it looks for a term to rewrite only after a step that rewrote the context;
   innermost first, and not into a rearrangement of the term; it rewrites a term inside a
   node's instance, in the instance and in the observations alike, and a term the node's rule
   builds over the instance where the context has it, since the engine reads the node's facts in
   normal form, so that an observation under one spelling and a node that has the term under
   the other meet at one pattern; the move is taken alone, at no fuel;
7. **in a proof**: a refutation the kernel checks, by a plan with the step;
8. the axioms of the soundness theorems.
-/

@[expose] public section

namespace Tamalean.Test.Checker.Normalize

open Tamalean.Core.Frontend

tamarin_theory Keys

builtins: diffie-hellman, hashing

rule Init:
  [ Fr(~x), In(Y) ] --[ IKey(h(Y^~x)) ]-> [ Out('g'^~x) ]

end

tamarin_theory Pads

builtins: xor, hashing

rule Init:
  [ Fr(~x), In(y) ] --[ Masked(y ⊕ ~x) ]-> [ Out(h(~x)) ]

end

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-! ## 1. The reduction over Diffie–Hellman -/

section DH

open Keys

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def g : Pat := .const "g"
private def expP (b e : Pat) : Pat := .func .exp [b, e]
private def multP (a b : Pat) : Pat := .func .mult [a, b]
private def invP (a : Pat) : Pat := .func .inv [a]
private def hP (a : Pat) : Pat := .func .h [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def ikey (t : Pat) : GActionPattern S := .ProtoAction .IKey [t]

/-- `?1·((?2·?3)·?1⁻¹)·?2⁻¹`: what a substitution leaves of the solution of an equation between
exponents.  It is `?3`. -/
private def product : Pat :=
  multP (multP (mv 1) (multP (multP (mv 2) (mv 3)) (invP (mv 1)))) (invP (mv 2))

/-- `('g'^?1)^?2`, which is `'g'^(?1·?2)`. -/
private def tower : Pat := expP (expP g (mv 1)) (mv 2)

/-- **A cancelling product**: every occurrence is rewritten, in an observation and in an
equation. -/
example : checkReduction registry
    [Constraint.observed (.K (expP g product)) ⟨0⟩, eq (mv 5) product] (.normalize product (mv 3)) =
    some [[Constraint.observed (.K (expP g (mv 3))) ⟨0⟩, eq (mv 5) (mv 3)]] := by decide +kernel

/-- **A tower**, by itself and below a hash. -/
example : checkReduction registry
    [Constraint.observed (.K tower) ⟨0⟩, Constraint.observed (.K (hP tower)) ⟨1⟩]
    (.normalize tower (expP g (multP (mv 1) (mv 2)))) =
    some [[Constraint.observed (.K (expP g (multP (mv 1) (mv 2)))) ⟨0⟩,
      Constraint.observed (.K (hP (expP g (multP (mv 1) (mv 2))))) ⟨1⟩]] := by decide +kernel

/-- **Every kind of constraint that names a term**: observations, a sort condition and a formula
under a binder.  The
binder is of `?1`, a variable of the term: the equality holds under every valuation, so nothing
is captured.  A constraint that names no term stays. -/
example : checkReduction registry
    [Constraint.observed (.K tower) ⟨0⟩,
      isFresh tower, Constraint.observed (ikey tower) ⟨0⟩,
      .formula (.allM .msg ⟨1⟩ (.atom false (.action (ikey tower) ⟨0⟩))),
      .edge ⟨0⟩ 0 ⟨1⟩ 0]
    (.normalize tower (expP g (multP (mv 1) (mv 2)))) =
    some [[Constraint.observed (.K (expP g (multP (mv 1) (mv 2)))) ⟨0⟩,
      isFresh (expP g (multP (mv 1) (mv 2))),
      Constraint.observed (ikey (expP g (multP (mv 1) (mv 2)))) ⟨0⟩,
      .formula (.allM .msg ⟨1⟩
        (.atom false (.action (ikey (expP g (multP (mv 1) (mv 2)))) ⟨0⟩))),
      .edge ⟨0⟩ 0 ⟨1⟩ 0]] := by decide +kernel

/-- **A normal-form condition is left as it is**: it is about its pattern as written.  The
observation next to it is rewritten. -/
example : checkReduction registry
    [.irreducible (expP g product), Constraint.observed (.K (expP g product)) ⟨0⟩]
    (.normalize product (mv 3)) =
    some [[.irreducible (expP g product), Constraint.observed (.K (expP g (mv 3))) ⟨0⟩]] := by
  decide +kernel

/-! ## 2. What it rejects, and what it accepts -/

/-- **Rejected: two terms that are not equal.** -/
example : checkReduction registry [Constraint.observed (.K product) ⟨0⟩]
    (.normalize product (mv 2)) = none := by decide +kernel

/-- **Rejected: a replacement with a metavariable the term lacks**, though the two are equal
modulo the theory: `?3` as the product. -/
example : checkReduction registry [Constraint.observed (.K (mv 3)) ⟨0⟩]
    (.normalize (mv 3) product) = none := by decide +kernel

/-- **Accepted: a replacement that is no normal form.**  The check asks that the two are equal,
not that the second is normal: here the normal form is rewritten into the tower. -/
example : checkReduction registry [Constraint.observed (.K (expP g (multP (mv 1) (mv 2)))) ⟨0⟩]
    (.normalize (expP g (multP (mv 1) (mv 2))) tower) =
    some [[Constraint.observed (.K tower) ⟨0⟩]] := by decide +kernel

/-! ## 3. A node -/

/-- The node of `Init` with `~x` as `?2` and `Y` as `p`. -/
private def initNode (p : Pat) : Node S := { rule := Init, inst := [mv 2, p] }

/-- **The entries of a node's instance are rewritten.** -/
example : checkReduction registry [.node ⟨0⟩ (initNode (expP g product))]
    (.normalize product (mv 3)) = some [[.node ⟨0⟩ (initNode (expP g (mv 3)))]] := by
  decide +kernel

/-- **A term the rule's own pattern builds over the instance is not reached.**  With `Y` as
`'g'^?1` the node's action is `IKey(h(('g'^?1)^?2))`: the tower is the rule's `Y^~x` under the
instance, and no entry of the instance has it.  The observation next to the node, which the
context does record, is rewritten; the node is as it was, and so is the action read off it. -/
example : checkReduction registry
    [Constraint.observed (ikey (hP tower)) ⟨0⟩, .node ⟨0⟩ (initNode (expP g (mv 1)))]
    (.normalize tower (expP g (multP (mv 1) (mv 2)))) =
    some [[Constraint.observed (ikey (hP (expP g (multP (mv 1) (mv 2))))) ⟨0⟩,
      .node ⟨0⟩ (initNode (expP g (mv 1)))]] := by decide +kernel

example : (initNode (expP g (mv 1))).actions = [ikey (hP tower)] := by decide +kernel

end DH

/-! ## 4. The reduction over xor -/

section Xor

open Pads

abbrev SX := protocolSig
abbrev PatX := SX.GTermPattern

private def mx (k : Nat) : PatX := .metaVar ⟨k⟩
private def xorP (a b : PatX) : PatX := .func .xor [a, b]
private def zeroP : PatX := .func .zero []
private def hX (a : PatX) : PatX := .func .h [a]

/-- **A sum with a repeated summand**: `(?0 ⊕ ?1) ⊕ ?1` is `?0`. -/
example : checkReduction registry
    [Constraint.observed (.K (hX (xorP (xorP (mx 0) (mx 1)) (mx 1)))) ⟨0⟩]
    (.normalize (xorP (xorP (mx 0) (mx 1)) (mx 1)) (mx 0)) =
    some [[Constraint.observed (.K (hX (mx 0))) ⟨0⟩]] := by decide +kernel

/-- **A sum that is the unit**: `?1 ⊕ ?1` is `zero`. -/
example : checkReduction registry [Constraint.observed (.K (xorP (mx 1) (mx 1))) ⟨0⟩]
    (.normalize (xorP (mx 1) (mx 1)) zeroP) =
    some [[Constraint.observed (.K zeroP) ⟨0⟩]] := by decide +kernel

/-- **Summands out of order**: `?1 ⊕ ?0` is no normal form, and `?0 ⊕ ?1` is its. -/
example : checkReduction registry [Constraint.observed (.K (xorP (mx 1) (mx 0))) ⟨0⟩]
    (.normalize (xorP (mx 1) (mx 0)) (xorP (mx 0) (mx 1))) =
    some [[Constraint.observed (.K (xorP (mx 0) (mx 1))) ⟨0⟩]] := by decide +kernel

/-- **Rejected**: `?0 ⊕ ?1` is not `?0`. -/
example : checkReduction registry [Constraint.observed (.K (xorP (mx 0) (mx 1))) ⟨0⟩]
    (.normalize (xorP (mx 0) (mx 1)) (mx 0)) = none := by decide +kernel

end Xor

/-! ## 5. The readback -/

section Readback

open Keys in
-- an open pattern is normal when its encoding is a normal form: `?0^?2` is, the tower and the
-- product are not
#guard openNormal registry.theory (expP (mv 0) (mv 2))
open Keys in
#guard !openNormal registry.theory tower
open Keys in
#guard !openNormal registry.theory product

open Keys in
-- the normal form the search reads off the normalizer is the replacement of each case above
#guard Search.normPat registry.theory product == mv 3
open Keys in
#guard Search.normPat registry.theory tower == expP g (multP (mv 1) (mv 2))
open Keys in
#guard Search.normPat registry.theory (expP g product) == expP g (mv 3)

open Pads in
#guard Search.normPat registry.theory (xorP (xorP (mx 0) (mx 1)) (mx 1)) == mx 0
open Pads in
#guard Search.normPat registry.theory (xorP (mx 1) (mx 1)) == zeroP
open Pads in
#guard Search.normPat registry.theory (xorP (mx 1) (mx 0)) == xorP (mx 0) (mx 1)
open Pads in
#guard !openNormal registry.theory (xorP (mx 1) (mx 0))
open Pads in
#guard openNormal registry.theory (xorP (mx 0) (mx 1))

open Pads in
-- the readback is total: an atom at or above the offset reads as a metavariable, whether or not
-- it encodes one of the term.  No carrier here returns such an atom; were one to, for `?3`, the
-- replacement would name `?9`, which the reduction rejects although the two are equal
#guard (GTermPattern.decodeMetas 0 (.func .xor [.fresh 3, .fresh 9]) : PatX) == xorP (mx 3) (mx 9)

open Pads in
/-- **Rejected: a replacement that reads back with a metavariable the term lacks.** -/
example : checkReduction registry [Constraint.observed (.K (mx 3)) ⟨0⟩]
    (.normalize (mx 3) (xorP (xorP (mx 3) (mx 9)) (mx 9))) = none := by decide +kernel

end Readback

/-! ## 6. The search -/

section Search

open Keys

/-- `?1·(?3·?1⁻¹)`, which is `?3`. -/
private def cancelling : Pat := multP (mv 1) (multP (mv 3) (invP (mv 1)))

/-- The memo of a path whose last step rewrote the context. -/
private def rewrote : Search.Memo S := { rewritten := true }

/-- The move as the two patterns of its reduction and the number of its cases. -/
private def asRewrite : Reduction S × List (Supply × Ctx S) → Option (Pat × Pat × Nat)
  | (.normalize p q, cs) => some (p, q, cs.length)
  | _ => none

/-- The context the move leads to. -/
private def moved (ctx : Ctx S) : Option (Ctx S) :=
  match Search.normalizationMove? registry ctx rewrote with
  | some (_, [c]) => some c.2
  | _ => none

-- no term is looked for on a path whose last step rewrote nothing
#guard (Search.normalizationMove? registry
  [Constraint.observed (.K (expP g cancelling)) ⟨0⟩] {}).isNone
-- after a step that rewrote the context: the product, with its normal form
#guard (Search.normalizationMove? registry
  [Constraint.observed (.K (expP g cancelling)) ⟨0⟩] rewrote).bind asRewrite
    == some (cancelling, mv 3, 1)
-- below a hash, at which the carrier normalizes argument-wise, the term is the same
#guard (Search.normalizationMove? registry
  [Constraint.observed (.K (hP (expP g cancelling))) ⟨0⟩] rewrote).bind asRewrite
    == some (cancelling, mv 3, 1)
-- a normal term: no move
#guard (Search.normalizationMove? registry
  [Constraint.observed (.K (expP (mv 0) (mv 2))) ⟨0⟩] rewrote).isNone

-- innermost first: of a product in a product, the inner one, then the outer one
#guard (Search.normalizationMove? registry
  [Constraint.observed (.K product) ⟨0⟩] rewrote).bind asRewrite
    == some (multP (mv 1) (multP (multP (mv 2) (mv 3)) (invP (mv 1))), multP (mv 2) (mv 3), 1)
#guard ((moved [Constraint.observed (.K product) ⟨0⟩]).bind fun c =>
    (Search.normalizationMove? registry c rewrote).bind asRewrite)
    == some (multP (multP (mv 2) (mv 3)) (invP (mv 2)), mv 3, 1)

-- not into a rearrangement: `?8·?3` is no normal form, and its normal form `?3·?8` has its
-- symbols and leaves; it is left as it is
#guard !openNormal registry.theory (multP (mv 8) (mv 3))
#guard Search.rearranges (multP (mv 8) (mv 3)) (Search.normPat registry.theory (multP (mv 8) (mv 3)))
#guard (Search.normalizationMove? registry
  [Constraint.observed (.K (expP g (multP (mv 8) (mv 3)))) ⟨0⟩] rewrote).isNone
-- a cancellation and a tower are no rearrangements
#guard !Search.rearranges cancelling (mv 3)
#guard !Search.rearranges tower (expP g (multP (mv 1) (mv 2)))

-- a tower that no node builds is rewritten
#guard (Search.normalizationMove? registry [Constraint.observed (.K tower) ⟨0⟩] rewrote).bind
    asRewrite == some (tower, expP g (multP (mv 1) (mv 2)), 1)
-- a tower that the rule's own pattern builds over the instance is rewritten too, where the
-- context has it: the checker and the search read the node's facts in normal form
-- (`Node.actionsN`), so the observation and the node's action meet at the normal form
#guard (Search.normalizationMove? registry
  [Constraint.observed (ikey (hP tower)) ⟨0⟩, .node ⟨0⟩ (initNode (expP g (mv 1)))]
  rewrote).bind asRewrite == some (tower, expP g (multP (mv 1) (mv 2)), 1)

/-- `Init` with `Y` as `'g'^(?1·(?3·?1⁻¹))`, and its action as the context records it: the
rule's tower over a product inside the instance. -/
private def towerOverProduct : Ctx S :=
  [Constraint.observed (ikey (hP (expP (expP g cancelling) (mv 2)))) ⟨0⟩,
    .node ⟨0⟩ (initNode (expP g cancelling))]

/-- The product is rewritten, in the instance and in the observation alike.  The observation is
the action the node has, before the move and after it. -/
example : moved towerOverProduct =
    some [Constraint.observed (ikey (hP (expP (expP g (mv 3)) (mv 2)))) ⟨0⟩,
      .node ⟨0⟩ (initNode (expP g (mv 3)))] := by decide +kernel

example : (initNode (expP g (mv 3))).actions = [ikey (hP (expP (expP g (mv 3)) (mv 2)))] := by
  decide +kernel

-- …then the tower, which the context has in the observation, into the normal form the node's
-- action reads as…
#guard ((moved towerOverProduct).bind fun c =>
  (Search.normalizationMove? registry c rewrote).bind asRewrite) ==
    some (expP (expP g (mv 3)) (mv 2), expP g (multP (mv 2) (mv 3)), 1)
-- …and then nothing is left to rewrite
#guard (((moved towerOverProduct).bind moved).bind fun c =>
  Search.normalizationMove? registry c rewrote).isNone

/-- **An observation under one spelling, where a node has the term under the other.**  The
observation at `#1` is `K(('g'^(?1·(?3·?1⁻¹)))^?2)`; the node at `#0` has `('g'^?3)^?2` in its
action, by its rule.  The two terms have one value, and are two patterns. -/
private def twoSpellings : Ctx S :=
  [Constraint.observed (.K (expP (expP g cancelling) (mv 2))) ⟨1⟩,
    Constraint.observed (ikey (hP (expP (expP g (mv 3)) (mv 2)))) ⟨0⟩,
    .node ⟨0⟩ (initNode (expP g (mv 3)))]

/-- After the move they are one pattern: the product is rewritten, and the observation has the
tower as the node's rule spells it. -/
example : moved twoSpellings =
    some [Constraint.observed (.K (expP (expP g (mv 3)) (mv 2))) ⟨1⟩,
      Constraint.observed (ikey (hP (expP (expP g (mv 3)) (mv 2)))) ⟨0⟩,
      .node ⟨0⟩ (initNode (expP g (mv 3)))] := by decide +kernel

-- the next move rewrites the tower, in both observations, into the node's action as the engine
-- reads it, and then nothing is left
#guard ((moved twoSpellings).bind fun c =>
  (Search.normalizationMove? registry c rewrote).bind asRewrite) ==
    some (expP (expP g (mv 3)) (mv 2), expP g (multP (mv 2) (mv 3)), 1)
#guard (((moved twoSpellings).bind moved).bind fun c =>
  Search.normalizationMove? registry c rewrote).isNone

-- the move is the search's, first and alone, after a step that rewrote the context…
#guard (Search.acceptedMoves registry {} twoSpellings rewrote).map (Search.reductionTag ·.1)
  == ["normalize"]
-- …and not otherwise
#guard !((Search.acceptedMoves registry {} twoSpellings {}).map
  (Search.reductionTag ·.1)).contains "normalize"
-- it costs no fuel
#guard rewrote.freeStep twoSpellings (.normalize cancelling (mv 3))
-- a rewriting, a substitution or the solution of an equation in a group asks for the next
-- look; any other step ends it
#guard (Search.Memo.update registry {} twoSpellings {} (.normalize cancelling (mv 3))).rewritten
#guard (Search.Memo.update registry {} twoSpellings {}
  (.normalize cancelling (mv 3))).normalizations == 1
#guard (Search.Memo.update registry {} twoSpellings {} (.substitute ⟨0⟩ (mv 1))).rewritten
#guard !(Search.Memo.update registry {} twoSpellings rewrote (.freshUnique (mv 1))).rewritten

end Search

/-! ## 7. In a proof -/

section Proofs

open Keys

/-- `?5 = ?1·(?3·?1⁻¹)` next to `?5 ≠ ?3`: the product is `?3`. -/
private def apart : Ctx S :=
  [.formula (.atom false (.mEq (mv 5) (mv 3))), eq (mv 5) cancelling]

/-- The plan: the product rewritten into `?3`, then a leaf in Lean's context. -/
private def apartPlan : LeafPlan S :=
  .reduce (.normalize cancelling (mv 3)) [.leaf .lean]

/-- **No valid trace realizes the context**: the plan checker's verdict on the plan, over every
trace, and the leaf closed by `grind_leaf`.  (Over non-redundant traces the plan of
`unblinded_registered`, `Tamalean/Test/Spthy/DHExponentProduct.lean`, has two such steps.) -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt apart :=
  checkLeafPlan_sound_all registry hv apartPlan apart
    [[.formula (.atom false (.mEq (mv 5) (mv 3))), eq (mv 5) (mv 3)]]
    (by decide +kernel) (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      grind_leaf)

end Proofs

/-! ## 8. Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.normalize_extends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms normalize_extends

/--
info: 'Tamalean.Core.Refutation.Checker.checkNormalizeReduction_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkNormalizeReduction_iff

/--
info: 'Tamalean.Core.Refutation.Checker.checkNormalizeReduction_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms checkNormalizeReduction_sound

end Tamalean.Test.Checker.Normalize
