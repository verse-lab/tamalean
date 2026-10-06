import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Reuse.Lemmas

/-!
# Moves for a leaf that is not yet a trace

A leaf of a failed search is a candidate attack, and `certify` builds a trace from it.  A leaf
can lack what a trace needs: then it is neither closed nor a trace.  The search equates two
rule instances of one step eagerly (`Search.instanceEqMoves`).  This file has a lemma on a
small model whose search needs that, and the move on a small context:

* **two instances of one rule at one step** (`instanceEq`): `Quiet`'s rule has no conclusion,
  so no conclusion equates two instances of it.

The reductions themselves are tested in `Tamalean/Test/Checker/LeafReductions.lean`.
-/

namespace Tamalean.Test.Search.LeafMoves

open Tamalean.Core.Frontend

/-! A rule without a conclusion, whose premise `In(x)` has a parameter its action has not. -/
tamarin_theory Quiet
rule R:
  [ Fr(~n), In(x) ]
  --[ Act(~n) ]->
  [ ]
end

end Tamalean.Test.Search.LeafMoves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Refutation.Interactive
open Tamalean.Test.Reuse.Lemmas

/-! ## Two instances of one rule at one step -/

namespace Tamalean.Test.Search.LeafMoves.Quiet

/-! The negated lemma has `Act(n)` at two time points and their equality: two instances of `R`
at one step.  `R` concludes nothing, so no conclusion equates them; `instanceEq` equates their
`In` premises, and the leaf is the trace with one `R` step. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. gen_fresh: [Fr(~2)] --[KU(~2)]-> [KU(~2)]
  2. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
  3. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
  4. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  5. R: [Fr(~0), In(~2)] --[Act(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j) := by
  certify

theorem one_step :
    ¬ (tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j)) := by
  certify

/-! On a small context: two instances of `R`, as the reductions that introduce a step record
them (`matchedRuleBody`), with one fresh name `?0` and the premises `In(?1)` and `In(?2)`.  The
collision of the fresh name identifies the two steps; then `instanceEq` is the one move, taken
as the collision is, before any other and at no cost in fuel.  After it the two are one
instance. -/

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

private def accepted (ctx : Ctx S) : List (String × Nat) :=
  (acceptedMoves registry [] {} ctx {}).map fun (r, cs) => (reductionTag r, cs.length)

private def step (ctx : Ctx S) : Ctx S :=
  match acceptedMoves registry [] {} ctx {} with
  | (_, [c]) :: _ => c
  | _ => ctx

private def twoInstances : Ctx S :=
  matchedRuleBody R [(⟨0⟩, mv 0)] 1 ⟨1⟩ ++ matchedRuleBody R [] 0 ⟨0⟩

#guard twoInstances.contains (.premiseAt (.In (mv 2)) ⟨1⟩)
#guard twoInstances.contains (.premiseAt (.In (mv 1)) ⟨0⟩)
#guard (identifiedInstances twoInstances).isEmpty
#guard accepted twoInstances == [("freshUnique", 1)]
#guard identifiedInstances (step twoInstances) == [(⟨0⟩, ⟨1⟩)]
#guard accepted (step twoInstances) == [("instanceEq", 1)]
#guard (step (step twoInstances)).contains (Constraint.eqTerm (mv 1) (mv 2))
#guard (instanceEqMoves registry (step (step twoInstances))).isEmpty
#guard ({} : Memo S).freeStep registry (step twoInstances) (.instanceEq ⟨0⟩ ⟨1⟩)

end Tamalean.Test.Search.LeafMoves.Quiet
