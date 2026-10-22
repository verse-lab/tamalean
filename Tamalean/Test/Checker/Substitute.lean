import Tamalean.Core
import Tamalean.Theories.DHGroup
import Tamalean.Examples.DH.Certified
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Reuse.Lemmas

/-!
# Substituting a definition

`Reduction.substitute x t` (`Tamalean/Engine/Proof/Checker/Substitute.lean`): where the context
has the equation of `?x` with `t` and `?x` does not occur in `t`, the context with `?x` replaced
by `t` in every other constraint.  Tamarin applies the substitution of its equation store to the
whole constraint system (`substSystem`).  On `Relay` below, a model over Tamarin's Diffie–Hellman
theory in which `Send` puts `'g'^~x` in a `Msg` that `Recv` reads as `Msg(X)`:

1. **the reduction**, by the kernel: what it replaces (a fact, an observation, a sort condition,
   another equation), that the defining equation stays, an equation the context has only below a
   pair; and what it rejects or leaves as it is: the occurs check, no definition, an equation
   below `exp` (which is no definition), the normal-form condition under a definition that is no
   normal form, a formula whose binder would capture the replacement;
2. **a node and an edge**: `solvePremise` on `Recv`'s premise `Msg(?0)` adds the `Send` node, the
   edge and the definition `'g'^?1 = ?0`.  After the substitution the node's premise is
   `Msg('g'^?1)` at the same position, the edge is the edge, and the search still reads the
   premise as solved; a fact restated along the equation (`rewriteFact`) is a premise to chase;
3. **the search**: it proposes the substitution where the criteria's data asks for it, not for a
   sorted metavariable defined as an application; its memo follows, and so does the explanation
   of an attacker fact that the trace's construction reads; a substitution the plan below does
   not need is dropped;
4. **in a proof**: a refutation the kernel checks, by a plan with the substitution; and a lemma
   of `Relay` step by step, where bare `chase` takes the substitution, under a binder of the
   negated goal too;
5. **end to end**, on `dh.spthy`'s forward secrecy: with the substitution the search restates no
   fact, and its plan is smaller;
6. the axioms of the soundness theorem.
-/

namespace Tamalean.Test.Checker.Substitute

open Tamalean.Core.Frontend

tamarin_theory Relay

builtins: diffie-hellman

rule Send:
  [ Fr(~x) ] --[ Sent(~x) ]-> [ Msg('g'^~x), Out('g'^~x) ]

rule Recv:
  [ Msg(X) ] --[ Got(X) ]-> [ ]

end

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Relay

private abbrev S := protocolSig
private abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def g : Pat := .const "g"
private def expP (b e : Pat) : Pat := .func .exp [b, e]
private def multP (a b : Pat) : Pat := .func .mult [a, b]
private def pairP (a b : Pat) : Pat := .func .pair [a, b]
private def msg (t : Pat) : GFactPattern S := .ProtoFact .Msg [t]
private def got (t : Pat) : GActionPattern S := .ProtoAction .Got [t]
private abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-! ## 1. The reduction -/

section Reduction

/-- `?0` is defined as `'g'^?1`; a fact, an observation, a sort condition and another equation
mention it. -/
private def defined : Ctx S :=
  [.factInState (msg (mv 0)) ⟨0⟩, Constraint.observed (got (pairP (mv 0) (mv 2))) ⟨0⟩,
    isFresh (mv 0), eq (mv 2) (mv 0), eq (mv 0) (expP g (mv 1))]

/-- **Every other constraint has `'g'^?1` for `?0`; the defining equation stays.** -/
example : checkReduction registry [] defined (.substitute ⟨0⟩ (expP g (mv 1))) = some
    [[.factInState (msg (expP g (mv 1))) ⟨0⟩,
      Constraint.observed (got (pairP (expP g (mv 1)) (mv 2))) ⟨0⟩,
      isFresh (expP g (mv 1)), eq (mv 2) (expP g (mv 1)), eq (mv 0) (expP g (mv 1))]] := by
  decide +kernel

/-- The equation may be recorded the other way round. -/
example : checkReduction registry [] [.factInState (msg (mv 0)) ⟨0⟩, eq (expP g (mv 1)) (mv 0)]
    (.substitute ⟨0⟩ (expP g (mv 1))) = some
      [[.factInState (msg (expP g (mv 1))) ⟨0⟩, eq (expP g (mv 1)) (mv 0)]] := by decide +kernel

/-- **An equation the context has only below a pair** defines `?0` too (`ctxEqPairs`, where the
context's definitions are read from); the case states it, in front. -/
example : checkReduction registry []
    [.factInState (msg (mv 0)) ⟨0⟩, eq (pairP (mv 0) (mv 2)) (pairP (expP g (mv 1)) (mv 3))]
    (.substitute ⟨0⟩ (expP g (mv 1))) = some
      [[eq (mv 0) (expP g (mv 1)), .factInState (msg (expP g (mv 1))) ⟨0⟩,
        eq (pairP (expP g (mv 1)) (mv 2)) (pairP (expP g (mv 1)) (mv 3))]] := by decide +kernel

/-- **Rejected: the occurs check.**  `?0` occurs in the pattern. -/
example : checkReduction registry [] [eq (mv 0) (pairP (mv 0) (mv 1))]
    (.substitute ⟨0⟩ (pairP (mv 0) (mv 1))) = none := by decide +kernel

/-- **Rejected: no definition.**  The context has no equation of `?0` with the pattern. -/
example : checkReduction registry [] defined (.substitute ⟨0⟩ (expP g (mv 2))) = none := by
  decide +kernel

example : checkReduction registry [] defined (.substitute ⟨3⟩ (expP g (mv 1))) = none := by
  decide +kernel

/-- **Rejected: an equation below `exp` is no definition.**  Modulo Diffie–Hellman,
`exp(?0, ?2) = exp('g'^?1, ?3)` does not give `?0 = 'g'^?1`. -/
example : checkReduction registry [] [eq (expP (mv 0) (mv 2)) (expP (expP g (mv 1)) (mv 3))]
    (.substitute ⟨0⟩ (expP g (mv 1))) = none := by decide +kernel

/-- **The normal-form condition is left as it is under a definition that is no normal form**:
`irreducible (exp(?0, ?2))` says that the instance under the normal forms of the values is a
normal form, and `exp('g'^?1, ?2)` never is one (the tower law); the fact next to it is
replaced. -/
example : checkReduction registry []
    [.irreducible (expP (mv 0) (mv 2)), .factInState (msg (mv 0)) ⟨0⟩, eq (mv 0) (expP g (mv 1))]
    (.substitute ⟨0⟩ (expP g (mv 1))) = some
      [[.irreducible (expP (mv 0) (mv 2)), .factInState (msg (expP g (mv 1))) ⟨0⟩,
        eq (mv 0) (expP g (mv 1))]] := by decide +kernel

/-- It is replaced under a definition whose instance is a normal form whenever the values are:
a pair, at which the carrier normalizes argument-wise, or a metavariable. -/
example : checkReduction registry []
    [.irreducible (expP (mv 0) (mv 2)), eq (mv 0) (pairP (mv 1) (mv 3))]
    (.substitute ⟨0⟩ (pairP (mv 1) (mv 3))) = some
      [[.irreducible (expP (pairP (mv 1) (mv 3)) (mv 2)), eq (mv 0) (pairP (mv 1) (mv 3))]] := by
  decide +kernel

example : checkReduction registry [] [.irreducible (expP (mv 0) (mv 2)), eq (mv 0) (mv 1)]
    (.substitute ⟨0⟩ (mv 1)) = some
      [[.irreducible (expP (mv 1) (mv 2)), eq (mv 0) (mv 1)]] := by decide +kernel

/-- `∀ ?5. ¬Got(<?0, ?5>) @ #0`: a formula that binds `?5`. -/
private def bound : NNFFormula S :=
  .allM .msg ⟨5⟩ (.atom false (.action (got (pairP (mv 0) (mv 5))) ⟨0⟩))

/-- **A formula whose binder would capture the replacement is left as it is**: `?0` is defined
with the context's `?5`, which the formula binds.  The fact next to it is replaced. -/
example : checkReduction registry []
    [.formula bound, .factInState (msg (mv 0)) ⟨0⟩, eq (mv 0) (pairP (mv 5) (mv 1))]
    (.substitute ⟨0⟩ (pairP (mv 5) (mv 1))) = some
      [[.formula bound, .factInState (msg (pairP (mv 5) (mv 1))) ⟨0⟩,
        eq (mv 0) (pairP (mv 5) (mv 1))]] := by decide +kernel

/-- Under a binder of another variable, `?0` is replaced. -/
example : checkReduction registry [] [.formula bound, eq (mv 0) (pairP (mv 6) (mv 1))]
    (.substitute ⟨0⟩ (pairP (mv 6) (mv 1))) = some
      [[.formula (.allM .msg ⟨5⟩
          (.atom false (.action (got (pairP (pairP (mv 6) (mv 1)) (mv 5))) ⟨0⟩))),
        eq (mv 0) (pairP (mv 6) (mv 1))]] := by decide +kernel

/-- A bound occurrence is no occurrence of the context's metavariable: `∀ ?0. ¬Got(?0) @ #0`
stays. -/
example : checkReduction registry []
    [.formula (.allM .msg ⟨0⟩ (.atom false (.action (got (mv 0)) ⟨0⟩))), eq (mv 0) (mv 1)]
    (.substitute ⟨0⟩ (mv 1)) = some
      [[.formula (.allM .msg ⟨0⟩ (.atom false (.action (got (mv 0)) ⟨0⟩))), eq (mv 0) (mv 1)]] := by
  decide +kernel

/-- A plan with the substitution and one leaf in Lean's context: the checker returns the
substituted context as the leaf's obligation. -/
example : checkLeafPlan registry [] {} defined
    (.reduce (.substitute ⟨0⟩ (expP g (mv 1))) [.leaf .lean]) = some
      [[.factInState (msg (expP g (mv 1))) ⟨0⟩,
        Constraint.observed (got (pairP (expP g (mv 1)) (mv 2))) ⟨0⟩,
        isFresh (expP g (mv 1)), eq (mv 2) (expP g (mv 1)), eq (mv 0) (expP g (mv 1))]] := by
  decide +kernel

end Reduction

/-! ## 2. A node and an edge -/

section Nodes

/-- `Recv` reading `Msg(?0)`. -/
private def recv (t : Pat) : Node S := { rule := Recv, inst := [t] }

/-- A `Recv` step at `#0`, with its action. -/
private def received : Ctx S := [Constraint.observed (got (mv 0)) ⟨0⟩, .node ⟨0⟩ (recv (mv 0))]

/-- `solvePremise` on its premise `Msg(?0)`: one case, the `Send` node at `#1` with the edge from
its conclusion and its own `Fr` premise solved, and the definition `'g'^?1 = ?0` of the
context's `?0`. -/
private def solved : Ctx S :=
  [.edge ⟨1⟩ 0 ⟨0⟩ 0, .node ⟨1⟩ { rule := Send, inst := [mv 1] }, isFresh (mv 1),
    Constraint.observed (.ProtoAction .Sent [mv 1]) ⟨1⟩, eq (expP g (mv 1)) (mv 0),
    .node ⟨2⟩ { rule := AttackerRules.fr S, inst := [mv 1] }, isFresh (mv 1),
    Constraint.observed (.Fresh (mv 1)) ⟨2⟩, .edge ⟨2⟩ 0 ⟨1⟩ 0] ++ received

example : checkReduction registry [] received (.solvePremise ⟨0⟩ 0) = some [solved] := by
  decide +kernel

/-- **After the substitution** the `Recv` node's instance is `'g'^?1`, and so is its action;
the edges, the `Send` node and the defining equation are as they were. -/
private def substituted : Ctx S :=
  [.edge ⟨1⟩ 0 ⟨0⟩ 0, .node ⟨1⟩ { rule := Send, inst := [mv 1] }, isFresh (mv 1),
    Constraint.observed (.ProtoAction .Sent [mv 1]) ⟨1⟩, eq (expP g (mv 1)) (mv 0),
    .node ⟨2⟩ { rule := AttackerRules.fr S, inst := [mv 1] }, isFresh (mv 1),
    Constraint.observed (.Fresh (mv 1)) ⟨2⟩, .edge ⟨2⟩ 0 ⟨1⟩ 0,
    Constraint.observed (got (expP g (mv 1))) ⟨0⟩, .node ⟨0⟩ (recv (expP g (mv 1)))]

example : checkReduction registry [] solved (.substitute ⟨0⟩ (expP g (mv 1))) =
    some [substituted] := by decide +kernel

/-- **The premise is the same position of the same rule**, under the substituted instance, and
the edge into it is untouched. -/
example : ((nodesAt substituted ⟨0⟩).head?.bind (·.premise? 0), substituted.contains (.edge ⟨1⟩ 0 ⟨0⟩ 0))
    = (some (msg (expP g (mv 1))), true) := by decide +kernel

-- the search reads it as solved, before and after: no premise of the context is open
#guard (Search.openPremises registry solved).isEmpty
#guard (Search.openPremises registry substituted).isEmpty
#guard (Search.solvedOccurrences substituted).contains (msg (expP g (mv 1)), ⟨0⟩)
#guard (Search.openPosition? substituted (msg (expP g (mv 1))) ⟨0⟩).isNone

/-- **A fact restated along the equation is a fact of its own**: `rewriteFact` adds
`Msg('g'^?1)` in the state at `#0`, which no edge solves, and the search has it to chase. -/
example : checkReduction registry [] solved (.rewriteFact (msg (mv 0)) (mv 0) (expP g (mv 1))) =
    some [.factInState (msg (expP g (mv 1))) ⟨0⟩ :: solved] := by decide +kernel

#guard (Search.openPremises registry (.factInState (msg (expP g (mv 1))) ⟨0⟩ :: solved))
  == [(msg (expP g (mv 1)), ⟨0⟩)]

end Nodes

/-! ## 3. The search -/

section Search

/-- The data of criteria that ask for eager substitution, as the search runs for every model
(the default). -/
private def eager : CriteriaData S := {}

/-- The data without eager substitution, for measurements (`tamalean.certifySubstitution`). -/
private def restating : CriteriaData S := { eagerSubstitution := false }

/-- The move, if it is the substitution of `t` for `?x`, with its cases. -/
private def asSubstitution :
    Reduction S × List (Supply × Ctx S) → Option (Nat × Pat × List (Ctx S))
  | (.substitute x t, cases) => some (x.val, t, caseCtxs cases)
  | _ => none

-- the substitution is the move, and alone; without the flag it is none
#guard (Search.substitutionMove? registry eager solved).bind asSubstitution ==
  some (0, expP g (mv 1), [substituted])
#guard (Search.acceptedMoves registry [] eager solved {}).map asSubstitution ==
  [some (0, expP g (mv 1), [substituted])]
#guard (Search.substitutionMove? registry restating solved).isNone
#guard (Search.acceptedMoves registry [] restating solved {}).all (asSubstitution · |>.isNone)
-- once substituted, there is none: `?0` occurs in its defining equation only
#guard (Search.substitutionMove? registry eager substituted).isNone
-- it costs no fuel
#guard (({} : Search.Memo S).freeStep registry solved (.substitute ⟨0⟩ (expP g (mv 1))))

-- **a sorted metavariable defined as an application keeps its equation**: the closers read
-- `~?0 = 'g'^?1` as a fresh name against an exponentiation
#guard (Search.substitutionMove? registry eager
  [.factInState (msg (mv 0)) ⟨0⟩, isFresh (mv 0), eq (mv 0) (expP g (mv 1))]).isNone
-- defined as another metavariable, it is substituted, and the sort is the other's
#guard (Search.substitutionMove? registry eager
  [.factInState (msg (mv 1)) ⟨0⟩, isFresh (mv 1), eq (mv 1) (mv 0)]).bind asSubstitution ==
    some (1, mv 0, [[.factInState (msg (mv 0)) ⟨0⟩, isFresh (mv 0), eq (mv 1) (mv 0)]])

-- **the memo follows**: a fact the path has chased, and the occurrence, are chased under the
-- new spelling; so is a `KU` it has logged
#guard
  let memo : Search.Memo S :=
    { chased := [msg (mv 0)], chasedAt := [(msg (mv 0), ⟨0⟩)], kuLogged := [(mv 0, ⟨3⟩)] }
  let memo' := Search.Memo.update registry [] solved memo (.substitute ⟨0⟩ (expP g (mv 1)))
  memo'.chased == [msg (expP g (mv 1))] && memo'.chasedAt == [(msg (expP g (mv 1)), ⟨0⟩)]
    && memo'.kuLogged == [(expP g (mv 1), ⟨3⟩)]

-- **the explanation of an attacker fact follows too** (`SolvedForm.Explanation.after`): the
-- source case that solved `KU(<?0, ?2>)` from `KU(?0)` is what the leaf records once it is
-- spelled as the substitution left the two facts, and a trace is built from the leaf with it
#guard
  let ctx : Ctx S :=
    [.factInState (.KU (pairP (mv 0) (mv 2))) ⟨0⟩, .factInState (.KU (mv 0)) ⟨5⟩,
      Constraint.ltIdx ⟨5⟩ ⟨0⟩, eq (mv 0) (expP g (mv 1))]
  let e : SolvedForm.Explanation S :=
    { fact := .KU (pairP (mv 0) (mv 2)), slot := ⟨0⟩, first := 5
      case := { description := "pairing", ingredientFacts := [.KU (mv 0)] } }
  let step : Search.PathStep S :=
    { next := Supply.ofCtx ctx, ctx := ctx, move := .substitute ⟨0⟩ (expP g (mv 1)), case := 0,
      cases := 1 }
  match checkReduction registry [] ctx (.substitute ⟨0⟩ (expP g (mv 1))) with
  | some [leaf] =>
      e.recordedIn ctx && !e.recordedIn leaf && (e.after [step]).recordedIn leaf
        && (e.after [step]).fact == .KU (pairP (expP g (mv 1)) (mv 2))
  | _ => false

-- **a substitution the plan below does not need is dropped**: `Got(?0) @ #0` against
-- `¬Got(?1) @ #0` under `?1 = ?0` is a leaf the closers close as it is, resolving the definition
-- themselves
#guard
  let ctx : Ctx S := [Constraint.observed (got (mv 0)) ⟨0⟩,
    .formula (.atom false (.action (got (mv 1)) ⟨0⟩)), eq (mv 1) (mv 0)]
  match Search.dropStep registry [] eager (Supply.ofCtx ctx) ctx
    (.reduce (.substitute ⟨1⟩ (mv 0)) [.close .contra])
  with
  | .close _ => true
  | _ => false

-- **a step below it that names the new spelling is spelled as before**: the chase of
-- `Msg('g'^?1)` is that of `Msg(?0)` on the context without the substitution, which has the
-- fact so and takes the step; the checker decides whether the plan then checks (`respell`)
#guard
  match Search.respellReduction ⟨0⟩ (expP g (mv 1)) (.producerAt (msg (expP g (mv 1))) ⟨0⟩) with
  | .producerAt F s => F == msg (mv 0) && s == ⟨0⟩
  | _ => false
#guard (checkReduction registry [] solved (.producerAt (msg (expP g (mv 1))) ⟨0⟩)).isNone
#guard (checkReduction registry [] solved (.producerAt (msg (mv 0)) ⟨0⟩)).isSome

end Search

/-! ## 4. In a proof -/

section Proofs

/-- The solved premise's context, with the negation of what `Recv` logs once `?0` is replaced:
`¬Got('g'^?1) @ #0`. -/
private def denied : Ctx S :=
  .formula (.atom false (.action (got (expP g (mv 1))) ⟨0⟩)) :: solved

/-- The plan: the substitution, then a leaf in Lean's context, which has `Got('g'^?1) @ #0` and
its negation. -/
private def deniedPlan : LeafPlan S :=
  .reduce (.substitute ⟨0⟩ (expP g (mv 1))) [.leaf .lean]

/-- **No valid trace realizes the context**: the checker's verdict on the plan, and the leaf
closed by `grind_leaf`. -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt denied :=
  checkLeafPlan_sound_all registry [] (by simp) hv deniedPlan denied
    [.formula (.atom false (.action (got (expP g (mv 1))) ⟨0⟩)) :: substituted]
    (by decide +kernel) (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      grind_leaf)

/-- What `Recv` reads is a registered exponentiation: `X = 'g'^x` for an `x` that `Send`
logged. -/
private abbrev gotKey : TraceFormula S :=
  tamarinFormula All X #i. Got(X) @ #i ==> Ex x #j. Sent(x) @ #j & X = exp("g", x)

/-! **Step by step.**  After the premise `Msg(?0)` is solved the context has the definition
`'g'^?2 = ?0`, and the applicable step is its substitution, which bare `chase` takes; the kernel
re-derives it (`checkReductionR_step`).  It replaces `?0` under the binders of the negated goal
too, `∀ x #j. ¬Sent(x) @ #j ∨ ?0 ≠ 'g'^x`, whose instance at the `Send` step then closes the
goal. -/

/--
info: applicable steps (bare `chase` applies the first):
  1. `chase` — substitute exp($g, ?2) for ?0, which the context defines so
---
info: Applicable steps:
  [apply] chase -- substitute exp($g, ?2) for ?0, which the context defines so
---
info: applicable steps (bare `chase` applies the first):
  1. `chase` — instantiate (∀?1. (∀#1. (¬Sent(?1) @ #1 ∨ exp($g, ?2) ≠ exp($g, ?1)))) with ?1 ↦ ?2, #1 ↦ #2 — closes this goal
---
info: Applicable steps:
  [apply] chase -- instantiate (∀?1. (∀#1. (¬Sent(?1) @ #1 ∨ exp($g, ?2) ≠ exp($g, ?1)))) with ?1 ↦ ?2, #1 ↦ #2 — closes this goal
-/
#guard_msgs in
example : ModuloTheory.Holds registry gotKey := by
  refute_enter
  origin Got
  chase Msg
  steps?
  chase
  steps?
  chase

example : ModuloTheory.Holds registry gotKey := by
  certify

end Proofs

/-! ## 5. End to end: forward secrecy of `dh.spthy`

The key of a `Secret` is `?2`, which the step that logs it defines as `exp(?9, ?8)`.  Without
substitution the search restates `KU(?2)` along that equation to find the key's sources
(`rewriteFact`), twice in each of the two roles, and the restated facts stay in its plan.  With
it the search works on `KU(exp(?9, ?8))` and restates nothing, and the substitutions themselves
are dropped from the plan it hands the kernel where the steps below them check on the context as
it was (`Search.respell`).  The guards above read the model's default sources.  `certify` reads
its graph sources, whose source for an honest key reads the key after the context's definitions:
so its two plans below are the same, and neither restates a fact. -/

section EndToEnd

open Tamalean.Examples.DH
open Tamalean.Test.Reuse.Lemmas

example : ModuloTheory.Holds DH.baseRegistry Properties.forwardSecrecyFormula := by
  refute_enter
  guard_plan_lacks "rewriteFact" "rewriteObserved"
  certify_leaf

set_option tamalean.certifySubstitution false in
example : ModuloTheory.Holds DH.baseRegistry Properties.forwardSecrecyFormula := by
  refute_enter
  guard_plan_steps "rewriteFact"
  certify_leaf

set_option tamalean.certifyStats true in
/--
info: certify: plan of 38 nodes, 8 leaves, all closed in Lean's context, 0 eager splits, 2 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 13, solveAction 8, decomposeFormula 2, freshUnique 2, kuUnique 2, nodeEq 2, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds DH.baseRegistry Properties.forwardSecrecyFormula := by
  certify

set_option tamalean.certifyStats true in
set_option tamalean.certifySubstitution false in
/--
info: certify: plan of 38 nodes, 8 leaves, all closed in Lean's context, 0 eager splits, 2 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 13, solveAction 8, decomposeFormula 2, freshUnique 2, kuUnique 2, nodeEq 2, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds DH.baseRegistry Properties.forwardSecrecyFormula := by
  certify

end EndToEnd

/-! ## 6. Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkSubstituteReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkSubstituteReduction_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkSubstituteReduction_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkSubstituteReduction_iff

/--
info: 'Tamalean.Core.Refutation.Checker.Constraint.substitute_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Constraint.substitute_holds

end Tamalean.Test.Checker.Substitute
