import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Reuse.Lemmas

/-!
# Moves for a leaf that is not yet a trace

A leaf of a failed search is a candidate attack, and `certify` builds a trace from it.  A leaf
can lack what a trace needs: then it is neither closed nor a trace.  The search equates two
rule instances of one step eagerly (`Search.nodeEqMoves`), and has four moves that it
tries only where no other move is accepted (`Search.completionMoves`).  This file has, for
each, a lemma on a small model whose search needs it, and the move on a small context:

* **two instances of one rule at one step** (`nodeEq`): `Quiet`'s rule has no conclusion,
  so no conclusion equates two instances of it;
* **an occurrence of a fact that no step supplies** (`solvePremise` at a second premise
  position, `producerAt` for a fact a node does not have as a premise): two steps consume one
  linear fact pattern, and the search chases a pattern once.  `Twice`'s lemma is false, and its
  attack has two producers.  One step with two premises of one linear fact gets both positions
  solved: `TwoPremises`'s lemma holds, and `TwoSuppliers`'s is false;
* **a negated ordering the context leaves open** (`splitNotBefore`): the trace's layout reads
  the orderings, and no negated one.  On `Apart` one lemma is false, with an attack in the
  order the split gives, and one holds, by the split;
* **an action observed at a step that is none of its instance's** (`solveAction` at a slot
  that has a node: a case per action of the node, with the equations of their arguments):
  MinimalPSK's `b2Send` logs `Honest` twice, and an `Honest(C)` observed there is one of the
  two;
* **an equation whose sides differ once the definitions are substituted** (`decomposeTermEq`
  on the substituted sides): `Echo`'s lemma has `y = h(x)` and `y = h(h(x))`.

And what is as it was: a negated equality of two time points needs no order.  Two steps that
consume one linear fact which a single step concludes, with no fresh name to identify them, are
one step: each premise is solved by an edge (`solvePremise`), and the two edges out of the one
linear conclusion go to one premise (`edgeUnique`), as in Tamarin.

The reductions themselves are tested in `Tamalean/Test/Checker/LeafReductions.lean`.
-/

namespace Tamalean.Test.Search.LeafMoves

open Tamalean.Core.Frontend

/-! A linear fact with a public name only: any number of `Start` steps conclude the same
`St($A)`. -/
tamarin_theory Twice
rule Start:
  [ Fr(~n) ]
  --[ Started(~n) ]->
  [ St($A) ]
rule Use:
  [ St(x) ]
  --[ Used(x) ]->
  [ ]
end

/-! Two rules that have nothing to do with each other. -/
tamarin_theory Apart
rule RA:
  [ Fr(~a) ]
  --[ A(~a) ]->
  [ ]
rule RB:
  [ Fr(~b) ]
  --[ B(~b) ]->
  [ ]
end

/-! A rule without a conclusion, whose premise `In(x)` has a parameter its action has not. -/
tamarin_theory Quiet
rule R:
  [ Fr(~n), In(x) ]
  --[ Act(~n) ]->
  [ ]
end

/-! A rule with two premises of one linear fact, and one `St` per fresh name: no `Use` step can
fire. -/
tamarin_theory TwoPremises
rule Init:
  [ Fr(~x) ]
  --[ Gen(~x) ]->
  [ St(~x) ]
rule Use:
  [ St(x), St(x) ]
  --[ Done(x) ]->
  [ ]
end

/-! The same `Use` rule, with its two `St` premises supplied by steps of two different rules. -/
tamarin_theory TwoSuppliers
rule Init:
  [ Fr(~x) ]
  --[ Gen(~x) ]->
  [ A(~x), B(~x) ]
rule RA:
  [ A(x) ]
  --[ ]->
  [ St(x) ]
rule RB:
  [ B(x) ]
  --[ ]->
  [ St(x) ]
rule Use:
  [ St(x), St(x) ]
  --[ Done(x) ]->
  [ ]
end

/-! A rule that logs what it receives. -/
tamarin_theory Echo
functions: h/1
rule R:
  [ In(x) ]
  --[ Got(x) ]->
  [ ]
end

end Tamalean.Test.Search.LeafMoves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Refutation.Interactive
open Tamalean.Test.Reuse.Lemmas

namespace Tamalean.Test.Search.LeafMoves

/-- How the search with `fuel` ends at a leaf, in a line: that it finds a plan; or how many
leaves it leaves open, how many of them out of fuel, and how often each reduction is taken on
the paths to them. -/
def searchOutcome {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : String :=
  match synthPlanE registry refs D fuel ctx with
  | .ok _ => "the search finds a plan"
  | .error leaves =>
      let tags := leaves.flatMap fun l => l.path.map fun st => reductionTag st.move
      let counts := tags.eraseDups.map fun t => s!"{t} × {tags.count t}"
      s!"{leaves.length} open, {(leaves.filter (·.fuelOut)).length} of them out of fuel; on the \
        paths: {", ".intercalate counts}"

open Lean Meta in
private unsafe def evalStringImpl (e : Expr) : MetaM String := evalExpr String (mkConst ``String) e

open Lean Meta in
@[implemented_by evalStringImpl]
private def evalString (_e : Expr) : MetaM String := return ""

open Lean Meta Elab Tactic in
/-- `search_outcome fuel` reports, as an error, how the search with `fuel` ends at the current
refutation leaf (`searchOutcome`), with the registry's source tables and graph sources, as the
step tactics read them (`stepData`). -/
elab "search_outcome " fuel:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, _, ctx) ← parseInteractiveGoal g
    let refs ← elabRefs registry none
    throwError (← evalString (← mkAppM ``searchOutcome
      #[registry, refs, (← stepData "search_outcome" sig registry).D, mkNatLit fuel.getNat, ctx]))

end Tamalean.Test.Search.LeafMoves

/-! ## An occurrence of a fact that no step supplies -/

namespace Tamalean.Test.Search.LeafMoves.Twice

/-! Two `Use` steps consume `St(x)`, one pattern at two slots.  `solvePremise` supplies the
frontmost by an edge, and the other at its own position: the attack has a `Start` for each. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. Start: [Fr(~2)] --[Started(~2)]-> [St($A')]
  2. Use: [St($A')] --[Used($A')]-> []
  3. fr: [] --[FreshBuiltin(~1)]-> [Fr(~1)]
  4. Start: [Fr(~1)] --[Started(~1)]-> [St($A')]
  5. Use: [St($A')] --[Used($A')]-> []
-/
#guard_msgs in
example : tamarinProperty All x #i #j. Used(x) @ #i & Used(x) @ #j ==> #i = #j := by
  certify

theorem used_twice :
    ¬ (tamarinProperty All x #i #j. Used(x) @ #i & Used(x) @ #j ==> #i = #j) := by
  certify

/-! **Two consumers of one linear fact that one step concludes.**  With a single `Start`, two
`Use` steps would consume the one `St` it concludes, so the lemma below holds.  No fresh name
identifies the two steps.  Each `Use` step's `St` premise is solved by an edge from a `Start`
step (`solvePremise`), and the lemma's own restriction identifies the two `Start` steps
(`nodeEq`).  The one linear `St` conclusion then has two outgoing edges, which edge uniqueness
makes one (`edgeUnique`, Tamarin's DG3): the two `Use` steps are one, against `#i ≠ #j`.
Without edges, a second `Start` that the restriction identified with the first left the two
occurrences without a supplier, and the search ended at a leaf that was no trace. -/

/-- error: the search finds a plan -/
#guard_msgs in
example : tamarinProperty All x n #i #j #k. Used(x) @ #i & Used(x) @ #j & Started(n) @ #k
    ==> (#i = #j) | (Ex m #l. Started(m) @ #l & not (#l = #k)) := by
  refute_enter
  search_outcome 26

theorem used_once_of_one_start : tamarinProperty All x n #i #j #k.
    Used(x) @ #i & Used(x) @ #j & Started(n) @ #k
    ==> (#i = #j) | (Ex m #l. Started(m) @ #l & not (#l = #k)) := by
  certify

/-! By hand: after the origins of the two `Used`, the context has `St(?0)` in the state at two
steps, each the premise of a `Use` node.  `chase St 1` solves the frontmost by an edge
(`solvePremise`), and `chase St 2` the other, at its own position. -/
example : tamarinProperty All x #i #j. Used(x) @ #i & Used(x) @ #j
    ==> Ex n #k. Started(n) @ #k := by
  refute_enter
  origin Used 1
  rstep (.solveAction ⟨1⟩ (.ProtoAction .Used [.metaVar ⟨0⟩]))
  chase St 2

/-! On a small context: two steps consume `St(?0)`, at `#0` and at `#1`, and one `Start`,
ordered before `#1`, concludes it.  More steps consume the fact than conclude it, so its
occurrences have no supplier, the one without a producer before it first.  `producerAt` is
proposed for a pattern the path has chased (the frontmost occurrence of one it has not is
`producer`'s), and a second `Start` supplies both. -/

private abbrev S := protocolSig
private def st (n : Nat) : GFactPattern S := .ProtoFact .St [.metaVar ⟨n⟩]
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- A `Start` step at `#s` that takes the fresh name `?n`, with the `fr` step at `#f` that
generated it and the edge into its `Fr` premise, as a reduction adds the node (`withExploit`). -/
private def startAt (s f n : Nat) : Ctx S :=
  [.node ⟨s⟩ ⟨Start, [mv n, mv 0]⟩, .node ⟨f⟩ ⟨AttackerRules.fr S, [mv n]⟩, .edge ⟨f⟩ 0 ⟨s⟩ 0]

/-- A `Start` step at `#2`, a node, which concludes `St(?0)`, and `St(?0)` consumed at `#1` and
at `#0`: in the state there, and a premise of the step there. -/
private def twoUses : Ctx S :=
  [Constraint.ltIdx ⟨2⟩ ⟨1⟩] ++ startAt 2 4 1 ++
  [.factInState (st 0) ⟨1⟩, .premiseAt (st 0) ⟨1⟩,
   .factInState (st 0) ⟨0⟩, .premiseAt (st 0) ⟨0⟩]

#guard unsuppliedOccurrences registry twoUses == [(st 0, ⟨0⟩, none), (st 0, ⟨1⟩, none)]
#guard (producerAtMoves registry [] twoUses { chased := [st 0] }).map reductionTag ==
  ["producerAt", "producerAt"]
#guard (producerAtMoves registry [] twoUses {}).isEmpty
#guard (unsuppliedOccurrences registry (startAt 3 5 2 ++ twoUses)).isEmpty

/-! An occurrence is chased once per path before the last tier.  The path's bookkeeping records
the occurrence each chase takes (`Memo.chasedAt`): `producer` the frontmost, `#1` here, and
`producerAt` the one it names.  `producerAt` is proposed here for an occurrence no chase has
taken. -/

private def chasedSlots (memo : Memo S) : List Nat := memo.chasedAt.map (·.2.val)

private def proposedSlots (memo : Memo S) : List Nat :=
  (producerAtMoves registry [] twoUses memo).filterMap fun r => match r with
    | .producerAt _ s => some s.val
    | _ => none

#guard chasedSlots (Memo.update registry [] {} twoUses {} (.producer (st 0))) == [1]
#guard chasedSlots (Memo.update registry [] {} twoUses {} (.producerAt (st 0) ⟨0⟩)) == [0]
#guard proposedSlots { chased := [st 0] } == [0, 1]
#guard proposedSlots (Memo.update registry [] {} twoUses {} (.producer (st 0))) == [0]
#guard proposedSlots { chased := [st 0], chasedAt := [(st 0, ⟨0⟩), (st 0, ⟨1⟩)] } == []

/-! The bookkeeping only defers a chase: the search's last tier proposes a move for every
occurrence that no step supplies, whatever the path chased (`supplyMoves`): `producer` at the
frontmost occurrence, `#1`, and `producerAt` at the other. -/
#guard (supplyMoves registry [] twoUses).map reductionTag == ["producerAt", "producer"]

/-! The move is a proof step: it costs fuel. -/
#guard !({} : Memo S).freeStep registry twoUses (.producerAt (st 0) ⟨0⟩)

end Tamalean.Test.Search.LeafMoves.Twice

/-! ## Two premises of one linear fact at one node

`Use` has the premise `St(x)` twice.  The search solves the first position by an edge
(`solvePremise`), and the solved check counts the second position, which has no edge yet, as an
occurrence that no step supplies.  The reader keys such an occurrence by its premise position
(`unsuppliedOccurrences`), so the two positions are two goals, and an open premise position is
solved whatever the path's bookkeeping records (`producerAtMoves`), as the check reads it.
Before, the search stopped at that leaf on every lemma below. -/

namespace Tamalean.Test.Search.LeafMoves.TwoPremises

/-! On a small context: a `Use` node at `#0`, whose two premises `St(?0)` no edge ends at.  The
reader lists one goal for each position, and the search's last tier solves each at its position
(`supplyMoves`). -/

private abbrev S := protocolSig
private def st (n : Nat) : GFactPattern S := .ProtoFact .St [.metaVar ⟨n⟩]

private def useNode : Ctx S := [.node ⟨0⟩ ⟨Use, [.metaVar ⟨0⟩]⟩]

#guard unsuppliedOccurrences registry useNode == [(st 0, ⟨0⟩, some 0), (st 0, ⟨0⟩, some 1)]
#guard (supplyMoves registry [] useNode).map (fun r => match r with
  | .solvePremise s l => some (s.val, l)
  | _ => none) == [some (0, 0), some (0, 1)]

/-- **No `Use` step fires**: each fresh name has one `St`, and `Use` consumes two.  True. -/
theorem done_never : tamarinProperty All x #i. Done(x) @ #i ==> not (x = x) := by
  certify

end Tamalean.Test.Search.LeafMoves.TwoPremises

namespace Tamalean.Test.Search.LeafMoves.TwoSuppliers

/-- **A `Use` step fires**, after `RA` and `RB` each conclude one `St`: `certify` finds the attack
on the lemma that says it does not. -/
theorem done_once : ¬ (tamarinProperty All x #i. Done(x) @ #i ==> not (x = x)) := by
  certify

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (5 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. Init: [Fr(~0)] --[Gen(~0)]-> [A(~0), B(~0)]
  2. RA: [A(~0)] --[]-> [St(~0)]
  3. RB: [B(~0)] --[]-> [St(~0)]
  4. Use: [St(~0), St(~0)] --[Done(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All x #i. Done(x) @ #i ==> not (x = x) := by
  certify

/-- **Every `Use` step has a fresh name generated before it**: true, and it needs one premise. -/
theorem done_gen : tamarinProperty All x #i. Done(x) @ #i ==> Ex #j. Gen(x) @ #j := by
  certify

end Tamalean.Test.Search.LeafMoves.TwoSuppliers

/-! ## A negated ordering the context leaves open -/

namespace Tamalean.Test.Search.LeafMoves.Apart

/-! Nothing orders an `RA` step and an `RB` step.  The negated lemma has `¬(#i < #j)`, which
the split decides: `#i = #j` closes (one step has one rule), and `#j < #i` is the attack's
order. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (4 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~1)]-> [Fr(~1)]
  1. RB: [Fr(~1)] --[B(~1)]-> []
  2. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  3. RA: [Fr(~0)] --[A(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All a b #i #j. A(a) @ #i & B(b) @ #j ==> #i < #j := by
  certify

theorem not_ordered :
    ¬ (tamarinProperty All a b #i #j. A(a) @ #i & B(b) @ #j ==> #i < #j) := by
  certify

/-- The two steps are in one order or the other: the negated lemma has `¬(#i < #j)` and
`¬(#j < #i)`, which no closer refutes together, and both cases of the split close. -/
theorem ordered_either_way :
    tamarinProperty All a b #i #j. A(a) @ #i & B(b) @ #j ==> (#i < #j) | (#j < #i) := by
  refute_enter
  guard_plan_steps "splitNotBefore"
  certify_leaf

/-! **A negated equality needs no split.**  The negated lemma has `¬(#i = #j)` between two `RA`
steps, and nothing orders them.  The trace's layout gives two steps two positions, whatever
their order, so the leaf is a trace as it is. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (4 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. RA: [Fr(~0)] --[A(~0)]-> []
  2. fr: [] --[FreshBuiltin(~1)]-> [Fr(~1)]
  3. RA: [Fr(~1)] --[A(~1)]-> []
-/
#guard_msgs in
example : tamarinProperty All a b #i #j. A(a) @ #i & A(b) @ #j ==> #i = #j := by
  certify

/-! On a small context: `¬(#0 < #1)` between an `RA` step and an `RB` step, nodes whose `Fr`
premises their `fr` steps supply, is undecided, and the split is the one move; its case
`#0 = #1` closes at once (two rules at one step), so one case is left.  With `#1 < #0` the
negated ordering is decided, and there is no move.  The split is a proof step: it costs
fuel. -/

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- The tags of the moves the search accepts at `ctx`, with the number of cases each leaves. -/
private def accepted (ctx : Ctx S) : List (String × Nat) :=
  (acceptedMoves registry [] {} ctx {}).map fun (r, cs) => (reductionTag r, cs.length)

private def unordered : Ctx S :=
  [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), .node ⟨1⟩ ⟨RB, [mv 1]⟩, .node ⟨0⟩ ⟨RA, [mv 0]⟩,
   .node ⟨3⟩ ⟨AttackerRules.fr S, [mv 1]⟩, .edge ⟨3⟩ 0 ⟨1⟩ 0,
   .node ⟨2⟩ ⟨AttackerRules.fr S, [mv 0]⟩, .edge ⟨2⟩ 0 ⟨0⟩ 0]

#guard accepted unordered == [("splitNotBefore", 1)]
#guard accepted (Constraint.ltIdx ⟨1⟩ ⟨0⟩ :: unordered) == []
#guard !({} : Memo S).freeStep registry unordered (.splitNotBefore ⟨0⟩ ⟨1⟩)

end Tamalean.Test.Search.LeafMoves.Apart

/-! ## Two instances of one rule at one step -/

namespace Tamalean.Test.Search.LeafMoves.Quiet

/-! The negated lemma has `Act(n)` at two time points and their equality: two instances of `R`
at one step.  `R` concludes nothing, so no conclusion equates them; `nodeEq` equates their
parameters, edge uniqueness makes the two `fr` steps one and the two `isend` steps one, and the
leaf is the trace with one `R` step and one `isend`.  (The premise `In` of the second instance,
which its `isend` supplies, is not restated under the first instance's name: its copy would be
chased again, which added a third `isend`.) -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (5 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  2. gen_fresh: [Fr(~2)] --[KU(~2)]-> [KU(~2)]
  3. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
  4. R: [Fr(~0), In(~2)] --[Act(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j) := by
  certify

theorem one_step :
    ¬ (tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j)) := by
  certify

/-! On a small context: two instances of `R`, as the reductions that introduce a step record
them (`matchedRuleBody`, a node each), with one fresh name `?0` and the premises `In(?1)` and
`In(?2)`.  The collision of the fresh name identifies the two steps; then `nodeEq` is the one
move, taken as the collision is, before any other and at no cost in fuel.  After it the two are
one instance. -/

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

private def accepted (ctx : Ctx S) : List (String × Nat) :=
  (acceptedMoves registry [] {} ctx {}).map fun (r, cs) => (reductionTag r, cs.length)

private def step (ctx : Ctx S) : Ctx S :=
  match acceptedMoves registry [] {} ctx {} with
  | (_, [c]) :: _ => c.2
  | _ => ctx

private def twoInstances : Ctx S :=
  matchedRuleBody R [(⟨0⟩, mv 0)] 1 ⟨1⟩ ++ matchedRuleBody R [] 0 ⟨0⟩

#guard twoInstances.expand.contains (.premiseAt (.In (mv 2)) ⟨1⟩)
#guard twoInstances.expand.contains (.premiseAt (.In (mv 1)) ⟨0⟩)
#guard (identifiedInstances twoInstances).isEmpty
#guard accepted twoInstances == [("freshUnique", 1)]
#guard identifiedInstances (step twoInstances) == [(⟨0⟩, ⟨1⟩)]
#guard accepted (step twoInstances) == [("nodeEq", 1)]
#guard (step (step twoInstances)).contains (Constraint.eqTerm (mv 1) (mv 2))
#guard (nodeEqMoves registry (step (step twoInstances))).isEmpty
#guard ({} : Memo S).freeStep registry (step twoInstances) (.nodeEq ⟨0⟩ ⟨1⟩)

end Tamalean.Test.Search.LeafMoves.Quiet

/-! ## An action observed at a step that is none of its instance's -/

namespace Tamalean.Test.Search.LeafMoves.Minimal

open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK

/-- `Honest(C)` is observed at the step that logs `Secret(A, B, s)`.  That step is a `b2Send`
or an `a2Receive`, which log `Honest` of both agents: `C` is `A` or `B`.  `solveAction` on
`Honest(C)` at the step, a node, has a case for each of the two `Honest` actions of the node,
with the equation of `C` and its agent, and each case closes on one of the two negated
equations.  Without it the search ends with nothing left to do, at a leaf that leaves `C` open
and whose trace is no attack. -/
theorem honest_one_of_two :
    tamarinProperty All A B s C #i. Secret(A, B, s) @ #i & Honest(C) @ #i
      ==> (C = A) | (C = B) := by
  refute_enter
  guard_plan_steps "solveAction"
  certify_leaf

/-! On a small context: the actions an instance brought are its node's (`ownActions`). -/

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- An instance of `b2Send` at `#0`, its parameters the metavariables from `?100`. -/
private def responder : Ctx S := matchedRuleBody b2Send [] 100 ⟨0⟩

#guard ownActions responder ==
  b2Send.rule.actions.map fun ap => (ap.subst (Bindings.toSubstOffset [] 100), ⟨0⟩)

/-- The tags of `stepActionMoves`. -/
private def stepTags (ctx : Ctx S) : List String :=
  (stepActionMoves registry ctx).map reductionTag

/-! An action of the instance has no move.  `Honest(?9)` and `Secret(?7, ?8, ?9)`, observed at
the step, are none of its actions, and are solved at the step (`solveAction`): a case per action
of the node that each can be, two for `Honest`, which the rule logs twice, one for `Secret`,
with the equations of the arguments. -/
#guard stepTags responder == []
#guard stepTags (.observed (.ProtoAction .Honest [mv 9]) ⟨0⟩ :: responder) == ["solveAction"]
#guard stepTags (.observed (.ProtoAction .Secret [mv 7, mv 8, mv 9]) ⟨0⟩ :: responder) ==
  ["solveAction"]
#guard (checkReduction registry [] (.observed (.ProtoAction .Secret [mv 7, mv 8, mv 9]) ⟨0⟩ ::
  responder) (.solveAction ⟨0⟩ (.ProtoAction .Secret [mv 7, mv 8, mv 9]))).map List.length ==
  some 1

/-! An attacker's step at `#0`, a `coerce` of `?100`, at which the leaf observes `KU(?9)`: no
instance of the step logs it, so it is a goal of the reader.  The earlier tiers do not propose its
origin there, since the attacker's rule can log the action; the search's last tier does
(`actionMoves`). -/
private def coerced : Ctx S :=
  .observed (.KU (mv 9)) ⟨0⟩ :: matchedRuleBody (AttackerRules.coerce S) [] 100 ⟨0⟩

#guard stepTags coerced == []
#guard (actionMoves registry coerced).map reductionTag == ["solveAction"]

end Tamalean.Test.Search.LeafMoves.Minimal

/-! ## An equation whose sides differ once the definitions are substituted -/

namespace Tamalean.Test.Search.LeafMoves.Echo

/-- `y = h(x)` defines `y`, so `y = h(h(x))` is no definition; on its substituted sides it is
`h(x) = h(h(x))`, whose decomposition `x = h(x)` fails the occurs check.  The search substitutes
the definition, so that the equation is `h(x) = h(h(x))` in the context, which the occurs check
closes; without the substitution, for measurements, it decomposes the equation on its substituted
sides. -/
theorem no_fixed_point :
    tamarinProperty All x y #i. Got(y) @ #i & y = h(x) & y = h(h(x)) ==> not (y = h(x)) := by
  refute_enter
  guard_plan_steps "substitute"
  certify_leaf

set_option tamalean.certifySubstitution false in
example :
    tamarinProperty All x y #i. Got(y) @ #i & y = h(x) & y = h(h(x)) ==> not (y = h(x)) := by
  refute_enter
  guard_plan_steps "decomposeTermEq"
  certify_leaf

end Tamalean.Test.Search.LeafMoves.Echo
