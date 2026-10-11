import Tamalean.Core
import Tamalean.Theories.Xor
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Solving an equation modulo xor for a metavariable

xor's terms form a group under `⊕`, with `zero`, in which every element is its own inverse
(`Tamalean.Theories.Xor.xorGroup`, with its law `xorGroup_law`).  The carrier records it, so
`Reduction.solveFor` (`Tamalean/Test/Checker/SolveFor.lean`) solves an equation modulo xor for a
metavariable that occurs in it once: `?1 ⊕ ~0 = h(~2)` gives `?1 = ~0 ⊕ h(~2)`.  Such an equation
is what a chain through `d_xor_0` leaves at its end: the `KD` it concludes, `x ⊕ ?k`, equated with
the `KD` premise the chain ends at (`Tamalean/Test/Search/DeadEndsXor.lean`).

1. **the carrier's record**: the group of xor, through the destructor layer of implicit pairing;
2. **the reduction**, by the kernel, and what it rejects: a wrong solution, a metavariable that
   occurs twice (`?1 ⊕ ?1` is `zero`);
3. **the search**: the solution it reads off the normalizer;
4. the axioms of the group's law.
-/

namespace Tamalean.Test.Checker.SolveForXor

open Tamalean.Core.Frontend

tamarin_theory Sums

builtins: xor

functions: h/1

rule Init:
  [ Fr(~x), In(Y) ] --[ Got(Y) ]-> [ Out(~x) ]

end

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Sums

set_option maxRecDepth 8000

private abbrev S := protocolSig
private abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def xorP (a b : Pat) : Pat := .func .xor [a, b]
private def hP (a : Pat) : Pat := .func .h [a]
private abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-! ## 1. The carrier's record -/

/-- The carrier records the group of xor, `⊕` with no inverse symbol and `zero`, through the
destructor layer of implicit pairing. -/
example : registry.theory.groups.map (fun G => (G.op, G.inv, G.unit)) =
    [(.xor, none, .zero)] := by decide +kernel

/-! ## 2. The reduction -/

/-- `~0 ⊕ ?1 = h(~2)`: the end of a chain from `~0` through `d_xor_0`, at a hash. -/
private def chainEnd : Ctx S :=
  [isFresh (mv 0), isFresh (mv 2), eq (xorP (mv 0) (mv 1)) (hP (mv 2))]

/-- **The solution**: `?1 = ~0 ⊕ h(~2)`, in front; the equation is gone, the rest stays. -/
example : checkReduction registry [] chainEnd
    (.solveFor (xorP (mv 0) (mv 1)) (hP (mv 2)) ⟨1⟩ (xorP (mv 0) (hP (mv 2)))) = some
      [[eq (mv 1) (xorP (mv 0) (hP (mv 2))), isFresh (mv 0), isFresh (mv 2)]] := by
  decide +kernel

/-- **Rejected: a wrong solution.** -/
example : checkReduction registry [] chainEnd
    (.solveFor (xorP (mv 0) (mv 1)) (hP (mv 2)) ⟨1⟩ (hP (mv 2))) = none := by decide +kernel

/-- **Rejected: a metavariable that occurs twice**, which cancels: `?1 ⊕ ?1 ⊕ ~0 = h(~2)` says
nothing about `?1`. -/
example : checkReduction registry []
    [eq (xorP (xorP (mv 1) (mv 1)) (mv 0)) (hP (mv 2))]
    (.solveFor (xorP (xorP (mv 1) (mv 1)) (mv 0)) (hP (mv 2)) ⟨1⟩
      (xorP (mv 0) (hP (mv 2)))) = none := by decide +kernel

/-! ## 3. The search -/

/-- The move, if it is a solution, with its cases. -/
private def asSolution : Reduction S × List (Ctx S) → Option (Pat × Pat × Nat × Pat × List (Ctx S))
  | (.solveFor l r x t, cases) => some (l, r, x.val, t, cases)
  | _ => none

-- the unsorted metavariable `?1` is solved for, the solution read off the normalizer
#guard match (Search.groupSolveMove? registry chainEnd).bind asSolution with
  | some (_, _, 1, t, [_]) => openEq registry.theory t (xorP (mv 0) (hP (mv 2)))
  | _ => false

/-! ## 4. Axioms -/

/--
info: 'Tamalean.Theories.Xor.xorGroup_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.Xor.xorGroup_law

end Tamalean.Test.Checker.SolveForXor
