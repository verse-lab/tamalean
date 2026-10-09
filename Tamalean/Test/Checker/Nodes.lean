import Tamalean.Core
import Tamalean.Engine.Tactics.LeafAutomation
import Tamalean.Examples.Minimal.ExampleTraces

/-!
# Nodes

A node (`Constraint.node`, `Tamalean/Engine/Normalized/Node.lean`) is a step of a context as an
instance of its rule: the rule, and a pattern for each of its parameters.  Nothing emits a node
yet; here they are written by hand.  What is checked, each by the kernel:

* **a node's facts, computed** from its rule's lists through its instance: the premises,
  conclusions, actions and side conditions of the initiator's send of MinimalPSK, by position;
* **a node on a trace**: on MinimalPSK's happy path, under the valuations of the test of the
  evaluator (`Tamalean/Test/Semantics/ConstraintEval.lean`), the nodes of the key's
  registration, the initiator's send and the attacker's first `coerce` hold, and a node with
  another rule or another value of a parameter does not (`Constraint.holdsB`);
* **`nodeEq`**: accepted, with one case that adds the equations of the parameters; accepted with
  no case, for two rules; refused, for slots the context does not identify and for a slot
  without a node; the same answers from the checker over non-redundant traces; and a plan of one
  `nodeEq` that refutes a context, with the theorem that it gives;
* **what `instanceEq` cannot do**: a rule `[In(x), In(y)] --> [Got(x)]` and two of its steps at one
  time point.  Recorded loosely, `instanceEq` equates the actions and not the second parameter,
  since either `In` premise can be an instance of either pattern.  As nodes, `nodeEq` equates
  both parameters;
* **the expansion**: the loose record of a node (`Node.record`) is what the reductions record
  of the same instance today; a context of nodes the happy path realizes has its expansion
  realized, decided by the evaluator and by the theorem (`CtxRealized.expand`); a context
  without nodes is its own expansion;
* **a leaf with nodes, in Lean's context**: `realize` states a node as `Leaf.NodeAt`, its rule and
  the realized values of its parameters, and two nodes of two rules at one time point are a
  contradiction there;
* the axioms.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker Tamalean.Core.Witness
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern Tamalean.Examples.Minimal.ExampleTraces.HappyPath

namespace Tamalean.Test.Checker.Nodes

private abbrev S := protocolSig

/-- The first message, with the key `?0` and the nonce `?1`. -/
private def m1 : TermPattern := sencP (pairP (constP "1") (mv 1)) (mv 0)

/-! ## A node's facts

`i1Send` has the parameters `I`, `sid`, `R`, `psk`, `n`, in that order.  The node below is the
initiator `A`'s send to `B`, in the session `?2`, with the key `?0` and the nonce `?1`. -/

/-- The initiator's send. -/
private def send : Node S := ⟨i1Send, [constP "A", mv 2, constP "B", mv 0, mv 1]⟩

example : send.premise? 0 =
    some (.ProtoFact .Setup_I [constP "A", mv 2, constP "B", mv 0]) := by decide +kernel
example : send.premise? 1 = some (.Fr (mv 1)) := by decide +kernel
example : send.premise? 2 = none := by decide +kernel
example : send.conclusion? 0 =
    some (.ProtoFact .St_I_1 [constP "A", mv 2, constP "B", mv 0, mv 1]) := by decide +kernel
example : send.conclusion? 1 = some (.Out m1) := by decide +kernel
example : send.actions =
    [.ProtoAction .Running [constP "R", constP "I", pairP (pairP (constP "A") (constP "B")) (mv 1)],
     .ProtoAction .Fresh [mv 1]] := by decide +kernel
example : send.sides = [.isFresh (mv 1)] := by decide +kernel

/-! ## A node on a trace -/

/-- The valuations of the evaluator's test: the key `~0`, the nonce `~3` and the initiator's
session `~1`; `#0` the key's registration (step 1), `#1` the initiator's send (step 7), `#3` the
attacker's `coerce` of the first message (step 9). -/
private def r : Realization S :=
  { terms := [(⟨0⟩, .fresh 0), (⟨1⟩, .fresh 3), (⟨2⟩, .fresh 1)]
    times := [(⟨0⟩, 1), (⟨1⟩, 7), (⟨2⟩, 8), (⟨3⟩, 9), (⟨4⟩, 10), (⟨5⟩, 40)] }

private abbrev holds (c : Constraint S) : Bool := c.holdsB registry happyRun r.tv r.iv

/-- The key's registration: `registerPsk` has the parameters `psk`, `A`, `B`. -/
private def register : Node S := ⟨registerPsk, [mv 0, constP "A", constP "B"]⟩

/-- The attacker's `coerce` of the first message. -/
private def coerce1 : Node S := ⟨AttackerRules.coerce S, [m1]⟩

example : holds (.node ⟨0⟩ register) = true := by decide +kernel
example : holds (.node ⟨1⟩ send) = true := by decide +kernel
example : holds (.node ⟨3⟩ coerce1) = true := by decide +kernel
-- another rule at the step; another initiator; another nonce; a step beyond the trace
example : holds (.node ⟨1⟩ ⟨initA, [mv 2, constP "A", constP "B", mv 0]⟩) = false := by
  decide +kernel
example : holds (.node ⟨1⟩ ⟨i1Send, [constP "B", mv 2, constP "B", mv 0, mv 1]⟩) = false := by
  decide +kernel
example : holds (.node ⟨1⟩ ⟨i1Send, [constP "A", mv 2, constP "B", mv 0, mv 2]⟩) = false := by
  decide +kernel
example : holds (.node ⟨5⟩ send) = false := by decide +kernel

/-! ## `nodeEq` -/

/-- A second send, with parameters of its own, at `#6`, which the context identifies with `#1`. -/
private def send' : Node S := ⟨i1Send, [mv 10, mv 11, mv 12, mv 13, mv 14]⟩

private def twoSends : Ctx S := [.node ⟨1⟩ send, .node ⟨6⟩ send', Constraint.eqIdx ⟨1⟩ ⟨6⟩]

/-- One case: the equations of the five parameters. -/
example : checkReduction registry [] twoSends (.nodeEq ⟨1⟩ ⟨6⟩) =
    some [[Constraint.eqTerm (constP "A") (mv 10), Constraint.eqTerm (mv 2) (mv 11),
      Constraint.eqTerm (constP "B") (mv 12), Constraint.eqTerm (mv 0) (mv 13),
      Constraint.eqTerm (mv 1) (mv 14)] ++ twoSends] := by decide +kernel

/-- Two nodes at one slot, compared once: the same equations. -/
example : checkReduction registry [] [.node ⟨1⟩ send, .node ⟨1⟩ send'] (.nodeEq ⟨1⟩ ⟨1⟩) =
    some [[Constraint.eqTerm (constP "A") (mv 10), Constraint.eqTerm (mv 2) (mv 11),
      Constraint.eqTerm (constP "B") (mv 12), Constraint.eqTerm (mv 0) (mv 13),
      Constraint.eqTerm (mv 1) (mv 14), .node ⟨1⟩ send, .node ⟨1⟩ send']] := by decide +kernel

/-- Two rules at one time point: no case. -/
private def twoRules : Ctx S := [.node ⟨1⟩ send, .node ⟨6⟩ register, Constraint.eqIdx ⟨1⟩ ⟨6⟩]

example : checkReduction registry [] twoRules (.nodeEq ⟨1⟩ ⟨6⟩) = some [] := by decide +kernel

-- refused: the context does not identify the slots; a slot without a node; one node at a slot
example : checkReduction registry [] [.node ⟨1⟩ send, .node ⟨6⟩ send'] (.nodeEq ⟨1⟩ ⟨6⟩) =
    none := by decide +kernel
example : checkReduction registry [] twoSends (.nodeEq ⟨1⟩ ⟨2⟩) = none := by decide +kernel
example : checkReduction registry [] twoSends (.nodeEq ⟨1⟩ ⟨1⟩) = none := by decide +kernel

/-- The checker over non-redundant traces gives the same answers: `nodeEq` is sound on every
trace. -/
example : checkReductionR registry []
    (HasRedundancyCriteria.criteria (registry := registry)).checkerData twoRules
    (.nodeEq ⟨1⟩ ⟨6⟩) = some [] := by decide +kernel

/-- **A refutation of one step**: `nodeEq` closes the context with two rules at one time
point. -/
example : checkPlan registry [] twoRules (.reduce (.nodeEq ⟨1⟩ ⟨6⟩) []) = true := by
  decide +kernel

/-- What it gives, through the plan checker: no valid trace realizes that context. -/
example (dt : GDetailedTrace S) (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ¬ CtxRealized registry dt twoRules :=
  checkLeafPlan_sound_all registry [] (by simp) ⟨htr, hfu⟩ (.reduce (.nodeEq ⟨1⟩ ⟨6⟩) [])
    twoRules [] (by decide +kernel) (by simp)

/-- Two sends at one time point by two initiators: the case's equation `A = B` is refuted by the
closer. -/
example : checkPlan registry []
    [.node ⟨1⟩ send, .node ⟨6⟩ ⟨i1Send, [constP "B", mv 11, mv 12, mv 13, mv 14]⟩,
      Constraint.eqIdx ⟨1⟩ ⟨6⟩]
    (.reduce (.nodeEq ⟨1⟩ ⟨6⟩) [.close .contra]) = true := by decide +kernel

end Tamalean.Test.Checker.Nodes

/-! ## What `instanceEq` cannot do

A step of `Both` receives two messages and logs the first.  Two steps of it at one time point,
recorded loosely as `actionOrigin` records a rule instance (its rule, its action, each premise in
the state and as a premise of the step), are merged by `instanceEq` only where the rule has a
single pattern a recorded fact can be an instance of: the action, so `?0 = ?2`.  Either `In`
premise can be an instance of either `In` pattern, so `?1` and `?3` are not equated, and no other
reduction equates them.  The same two steps as nodes are merged parameter by parameter. -/

namespace Tamalean.Test.Checker.Nodes

tamarin_theory NodeBoth

functions: h/1

rule Both:
  [ In(x), In(y) ]
  --[ Got(x) ]->
  [ ]

end

namespace NodeBoth

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- The rule. -/
private def both : GLawfulProtocolRule S := Both

private def got (t : S.GTermPattern) : GActionPattern S := .ProtoAction .Got [t]

/-- The two steps, at `#0` and `#1`, recorded loosely. -/
private def loose : Ctx S :=
  [.ruleAt both ⟨0⟩, Constraint.observed (got (mv 0)) ⟨0⟩,
   .factInState (.In (mv 0)) ⟨0⟩, .premiseAt (.In (mv 0)) ⟨0⟩,
   .factInState (.In (mv 1)) ⟨0⟩, .premiseAt (.In (mv 1)) ⟨0⟩,
   .ruleAt both ⟨1⟩, Constraint.observed (got (mv 2)) ⟨1⟩,
   .factInState (.In (mv 2)) ⟨1⟩, .premiseAt (.In (mv 2)) ⟨1⟩,
   .factInState (.In (mv 3)) ⟨1⟩, .premiseAt (.In (mv 3)) ⟨1⟩,
   Constraint.eqIdx ⟨0⟩ ⟨1⟩]

/-- `instanceEq` equates the actions' arguments, and nothing about the second message. -/
example : checkReduction registry [] loose (.instanceEq ⟨0⟩ ⟨1⟩) =
    some [[Constraint.eqTerm (mv 0) (mv 2)] ++ loose] := by decide +kernel

/-- The two steps as nodes. -/
private def nodes : Ctx S :=
  [.node ⟨0⟩ ⟨both, [mv 0, mv 1]⟩, .node ⟨1⟩ ⟨both, [mv 2, mv 3]⟩, Constraint.eqIdx ⟨0⟩ ⟨1⟩]

/-- `nodeEq` equates both parameters. -/
example : checkReduction registry [] nodes (.nodeEq ⟨0⟩ ⟨1⟩) =
    some [[Constraint.eqTerm (mv 0) (mv 2), Constraint.eqTerm (mv 1) (mv 3)] ++ nodes] := by
  decide +kernel

/-- The loose record of the nodes is the loose context, but for the order. -/
example : Ctx.expand nodes =
    [.ruleAt both ⟨0⟩, Constraint.observed (got (mv 0)) ⟨0⟩,
     .factInState (.In (mv 0)) ⟨0⟩, .premiseAt (.In (mv 0)) ⟨0⟩,
     .factInState (.In (mv 1)) ⟨0⟩, .premiseAt (.In (mv 1)) ⟨0⟩,
     .ruleAt both ⟨1⟩, Constraint.observed (got (mv 2)) ⟨1⟩,
     .factInState (.In (mv 2)) ⟨1⟩, .premiseAt (.In (mv 2)) ⟨1⟩,
     .factInState (.In (mv 3)) ⟨1⟩, .premiseAt (.In (mv 3)) ⟨1⟩,
     Constraint.eqIdx ⟨0⟩ ⟨1⟩] := by decide +kernel

end NodeBoth

/-! ## The expansion -/

/-- The nodes of three steps of the happy path, and an ordering. -/
private def steps : Ctx S :=
  [.node ⟨0⟩ register, .node ⟨1⟩ send, .node ⟨3⟩ coerce1, Constraint.ltIdx ⟨0⟩ ⟨1⟩]

/-- The record of the initiator's send: its rule, its side condition, its actions, its premises,
in the state and as premises of the step (the `Fr` as consumed), and its conclusions. -/
example : send.record ⟨1⟩ =
    [.ruleAt i1Send ⟨1⟩, .termCondition (.isFresh (mv 1)),
     Constraint.observed (Sig := S) (.ProtoAction .Running
       [constP "R", constP "I", pairP (pairP (constP "A") (constP "B")) (mv 1)]) ⟨1⟩,
     Constraint.observed (Sig := S) (.ProtoAction .Fresh [mv 1]) ⟨1⟩,
     .factInState (.ProtoFact .Setup_I [constP "A", mv 2, constP "B", mv 0]) ⟨1⟩,
     .premiseAt (.ProtoFact .Setup_I [constP "A", mv 2, constP "B", mv 0]) ⟨1⟩,
     .factInState (.Fr (mv 1)) ⟨1⟩, .frPremise (mv 1) ⟨1⟩,
     .conclusionAt (.ProtoFact .St_I_1 [constP "A", mv 2, constP "B", mv 0, mv 1]) ⟨1⟩,
     .conclusionAt (.Out m1) ⟨1⟩] := by decide +kernel

/-- The happy path realizes the nodes, and their expansion. -/
example : realizesB registry happyRun r.tv r.iv steps = true := by decide +kernel
example : realizesB registry happyRun r.tv r.iv (Ctx.expand steps) = true := by decide +kernel

/-- The theorem: a context realized on a valid trace has its expansion realized. -/
example : CtxRealized registry happyPath (Ctx.expand steps) :=
  CtxRealized.expand (traces_of_replayD (by decide +kernel))
    (ctxRealized_of_realizesB (tv := r.tv) (iv := r.iv) (by decide +kernel))

/-- A context without nodes is its own expansion. -/
example : Ctx.expand ([Constraint.ltIdx ⟨0⟩ ⟨1⟩, .ruleAt i1Send ⟨1⟩] : Ctx S) =
    [Constraint.ltIdx ⟨0⟩ ⟨1⟩, .ruleAt i1Send ⟨1⟩] :=
  Ctx.expand_eq_self (by decide)

/-! ## A leaf with nodes, in Lean's context

`realize` states each node as `Leaf.NodeAt`: the step's rule, and the realized value of each
parameter, paired with the parameter.  Two nodes of two rules at one time point contradict
there: the step has one rule. -/

example (dt : GDetailedTrace S) : CtxRealized registry dt [.node ⟨0⟩ register, .node ⟨0⟩ send] →
    False := by
  realize
  obtain ⟨_, hr₀, _⟩ := h0
  obtain ⟨_, hr₁, _⟩ := h1
  exact absurd (hr₀.symm.trans hr₁) (by decide)

/-! ## Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.node_fact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms node_fact

/--
info: 'Tamalean.Core.Refutation.Checker.node_unique' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms node_unique

/--
info: 'Tamalean.Core.Refutation.Checker.nodeEq_sound' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nodeEq_sound

/--
info: 'Tamalean.Core.Refutation.Checker.Ctx.expand_holds' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ctx.expand_holds

end Tamalean.Test.Checker.Nodes
