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
# Linear moves in a group, and the naming of a sorted group term

`Reduction.changeVar`, `Reduction.root` and `Reduction.nameTerm`
(`Tamalean/Engine/Proof/Checker/GroupMoves.lean`) and the search's moves with them
(`Search.linearMove?`).  On `Keys`, a model over Tamarin's Diffie–Hellman theory, and `Pads`, one
over xor:

1. **the carrier's record**: the group of exponents is torsion-free, through the destructor layer
   of implicit pairing and through the ground layer of a model with `signing`; xor's group is
   not;
2. **the reductions**, by the kernel, and what each rejects;
3. **the search** on the roadmap's examples, each pinned to what happens: `?x·?x = ~a·~a` is solved
   by a root, `?x·?x·?y·?y·?y = ~a` by a change of variables and `solveFor`, `isFresh(?x·?y)` by
   naming and `solveFor`, and under xor `isFresh(?x ⊕ ~a)` likewise; `?x·?x = ~a` has no move (it
   has no solution, and no closer decides it yet);
4. **in a proof**: a refutation the kernel checks, through a root;
5. the axioms of the soundness theorems.
-/

@[expose] public section

namespace Tamalean.Test.Checker.GroupMoves

open Tamalean.Core.Frontend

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

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-! ## 1. The carrier's record -/

/-- The group of exponents is torsion-free, through the destructor layer of implicit pairing… -/
example : Keys.registry.theory.groups.map Keys.registry.theory.torsionFree = [true] := by
  decide +kernel

/-- …and through the ground layer of `signing`'s equation. -/
example : SignedKeys.registry.theory.groups.map SignedKeys.registry.theory.torsionFree =
    [true] := by decide +kernel

/-- xor's group, in which every sum is its own inverse, is not. -/
example : Pads.registry.theory.groups.map Pads.registry.theory.torsionFree = [false] := by
  decide +kernel

open Keys

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def multP (a b : Pat) : Pat := .func .mult [a, b]
private def invP (a : Pat) : Pat := .func .inv [a]
private def hP (a : Pat) : Pat := .func .exp [.const "g", a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def neq (a b : Pat) : Constraint S := .formula (.atom false (.mEq a b))

/-- `?0·?0 = ~1·~1`: a root. -/
private def square : Ctx S := [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1))]

/-- `?0·?0·?1·?1·?1 = ~2`: a change of variables first. -/
private def twoThree : Ctx S :=
  [isFresh (mv 2),
    eq (multP (multP (mv 0) (mv 0)) (multP (mv 1) (multP (mv 1) (mv 1)))) (mv 2)]

/-- `?0·?0 = ~1`: no solution. -/
private def odd : Ctx S := [isFresh (mv 1), eq (multP (mv 0) (mv 0)) (mv 1)]

/-- `isFresh(?0·?1)`: a sorted product. -/
private def sortedProduct : Ctx S := [isFresh (multP (mv 0) (mv 1))]

/-! ## 2. The reductions -/

section Reductions

/-- **A change of variables**: `?0 = ?3·?1⁻¹`, at `?3` the next metavariable; the context stays. -/
example : checkReduction registry twoThree (.changeVar ⟨0⟩ .mult (invP (mv 1))) =
    some [eq (mv 0) (multP (mv 3) (invP (mv 1))) :: twoThree] := by decide +kernel

/-- **Rejected**: the new metavariable as the one changed, the new metavariable in `s`, and an
operation that is no group's. -/
example : checkReduction registry twoThree (.changeVar ⟨3⟩ .mult (invP (mv 1))) = none := by
  decide +kernel
example : checkReduction registry twoThree (.changeVar ⟨0⟩ .mult (invP (mv 3))) = none := by
  decide +kernel
example : checkReduction registry twoThree (.changeVar ⟨0⟩ .exp (invP (mv 1))) = none := by
  decide +kernel

/-- **A root**: `?0·?0·(~1·~1)⁻¹` is `(?0·~1⁻¹)²`, so the equation becomes `?0 = ~1`. -/
example : checkReduction registry square
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 2) =
    some [[eq (mv 0) (mv 1), isFresh (mv 1)]] := by decide +kernel

/-- **Rejected**: a wrong root, the power `0`, a wrong power, and no such equation. -/
example : checkReduction registry square
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (invP (mv 1)) 2) = none := by
  decide +kernel
example : checkReduction registry square
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 0) = none := by
  decide +kernel
example : checkReduction registry square
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 1) = none := by
  decide +kernel
example : checkReduction registry odd
    (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 2) = none := by
  decide +kernel

/-- **Naming**: the condition is on `?2`, the next metavariable, with the equation of the product
with it. -/
example : checkReduction registry sortedProduct (.nameTerm (.isFresh (multP (mv 0) (mv 1)))) =
    some [[isFresh (mv 2), eq (multP (mv 0) (mv 1)) (mv 2)]] := by decide +kernel

/-- **Rejected**: a condition the context does not have, and one on a term that is no group's. -/
example : checkReduction registry sortedProduct (.nameTerm (.isFresh (multP (mv 1) (mv 0)))) =
    none := by decide +kernel
example : checkReduction registry [isFresh (hP (mv 0))] (.nameTerm (.isFresh (hP (mv 0)))) =
    none := by decide +kernel

end Reductions

/-- A sum under xor, and its unit. -/
private def xsum (a b : Pads.protocolSig.GTermPattern) : Pads.protocolSig.GTermPattern :=
  .func .xor [a, b]
private def xzero : Pads.protocolSig.GTermPattern := .func .zero []

/-- **Under xor**: the group is no torsion-free one, so `?0 ⊕ ?0 = zero` has no root… -/
example : checkReduction Pads.registry
    [Constraint.eqTerm (xsum (.metaVar ⟨0⟩) (.metaVar ⟨0⟩)) xzero]
    (.root (xsum (.metaVar ⟨0⟩) (.metaVar ⟨0⟩)) xzero (.metaVar ⟨0⟩)
      xzero 2) = none := by decide +kernel

/-- …but a sorted sum is named. -/
example : checkReduction Pads.registry
    [.termCondition (.isFresh (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))]
    (.nameTerm (.isFresh (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))) =
    some [[.termCondition (.isFresh (.metaVar ⟨2⟩)),
      Constraint.eqTerm (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)) (.metaVar ⟨2⟩)]] := by
  decide +kernel

/-! ## 3. The search -/

section Search

/-- The tags of the moves the search accepts. -/
private def tags {Sig : GProtocolSignature} (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- What the search does from a context with fuel `10`: closed, or the open leaves, each with the
moves on its path (from the root) and its constraints. -/
private def run {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (ctx : Ctx Sig) : String :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok p => s!"closed: {Search.planRender p}"
  | .error ls => String.intercalate " || " (ls.map fun l =>
      s!"{(l.path.reverse.map (Search.reductionTag ·.move))} {
        l.ctx.map (Search.constraintText Graph.Printer.plain)}")

-- the root, alone where nothing else moves; it costs no fuel, and a change of variables does
#guard tags registry square == ["root"]
#guard tags registry twoThree == ["changeVar"]
#guard tags registry sortedProduct == ["nameTerm"]
#guard tags registry odd == []
#guard ({} : Search.Memo S).freeStep square
  (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 2)
#guard !({} : Search.Memo S).freeStep twoThree (.changeVar ⟨0⟩ .mult (invP (mv 1)))

-- `?x·?x = ~a·~a`: solved, `?x = ~a`
#guard run registry square == "[substitute, root] [?0 = ?1, isFresh(?0)]"
-- `?x·?x·?y·?y·?y = ~a`: the change of variables `?x = ?3·?y⁻¹`, then `solveFor` on
-- `?3·?3·?y = ~a`: solved, `?y = ~a·?3⁻²` and `?x = ?3³·~a⁻¹`
#guard run registry twoThree ==
  "[normalize, substitute, solveFor, normalize, normalize, substitute, changeVar] \
    [?1 = mult(?2, inv(mult(?3, ?3))), ?0 = mult(?3, mult(mult(?3, ?3), inv(?2))), isFresh(?2)]"
-- `?x·?x = ~a`: no move; the leaf has no solution, which no closer decides yet
#guard run registry odd == "[] [isFresh(?1), mult(?0, ?0) = ?1]"
-- `isFresh(?x·?y)`: named, then solved for `?y`
#guard run registry sortedProduct == "[solveFor, nameTerm] [?1 = mult(?2, inv(?0)), isFresh(?2)]"
-- under xor, `isFresh(?x ⊕ ~a)`: named, then solved for `?x`
#guard run Pads.registry
    [.termCondition (.isFresh (.metaVar ⟨1⟩)),
      .termCondition (.isFresh (xsum (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))] ==
  "[solveFor, nameTerm] [?0 = xor(?1, ?2), isFresh(?2), isFresh(?1)]"
-- none under a carrier without groups, nor a linear move under xor
#guard (Search.linearMoves Pads.registry
  ([Constraint.eqTerm (xsum (.metaVar ⟨0⟩) (.metaVar ⟨0⟩)) (.metaVar ⟨1⟩)] :
    Ctx Pads.protocolSig)).isEmpty

end Search

/-! ## 4. In a proof -/

section Proofs

/-- `?0·?0 = ~1·~1` next to `?0 ≠ ~1`: the root is `~1`. -/
private def squareApart : Ctx S := neq (mv 0) (mv 1) :: square

/-- The plan: the root, then a leaf in Lean's context. -/
private def squarePlan : LeafPlan S :=
  .reduce (.root (multP (mv 0) (mv 0)) (multP (mv 1) (mv 1)) (mv 0) (mv 1) 2) [.leaf .lean]

/-- **No valid trace realizes the context**: the checker's verdict on the plan, and the leaf
closed by `grind_leaf`. -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt squareApart :=
  checkLeafPlan_sound_all registry hv squarePlan squareApart
    [[eq (mv 0) (mv 1), neq (mv 0) (mv 1), isFresh (mv 1)]]
    (by decide +kernel) (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      grind_leaf)

end Proofs

/-! ## 5. Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.changeVar_extends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms changeVar_extends

/--
info: 'Tamalean.Core.Refutation.Checker.root_extends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms root_extends

/--
info: 'Tamalean.Core.Refutation.Checker.nameTerm_extends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms nameTerm_extends

end Tamalean.Test.Checker.GroupMoves
