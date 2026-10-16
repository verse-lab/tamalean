import Tamalean.Core
import Tamalean.Engine.Tactics.LeafAutomation
import Tamalean.Examples.Minimal.ExampleTraces

/-!
# The checker's reductions read nodes through the expansion

Here contexts with nodes are written by hand, on MinimalPSK, and each reduction below finds what
it reads in the loose record of a node (`Node.record`, `Ctx.expand`), not in the context itself,
or, for an action, next to the node:

* `freshUnique` reads the `Fr` premises of two nodes of the initiator's send that take one nonce,
  and identifies their slots;
* `producerAt` reads a node's premise `Setup_I(…)` as a fact in the state, and has the cases of
  its producers;
* `kuLog` reads the `KU` premise of a node of the attacker's `isend`;
* `solveAction` reads an action of a node, which stands next to it, and the node at its slot;
* `producer` reads the `KD` premise of a node of `coerce` as a fact in the state, and has the
  cases of the rules that conclude `KD`.

The cases extend the context itself: its nodes stay nodes.  And a refutation: two sends that take
one nonce at slots the context says differ are refuted by `freshUnique` and a leaf in Lean's
context, checked by `checkLeafPlan_sound_all` (each step's soundness through `Ctx.expand_holds`).

The reflected closers a leaf's hint names read the expansion too.  A comparison modulo the theory
(`openContra`) closes a leaf with a node by the node's action, which stands next to it: the
kernel evaluates `NamedCloser.check`, and the refutation is `checkLeafPlan_sound_all`'s.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern

namespace Tamalean.Test.Checker.NodeReaders

private abbrev S := protocolSig

/-- The first message, with the key `?0` and the nonce `?1`. -/
private def m1 : TermPattern := sencP (pairP (constP "1") (mv 1)) (mv 0)

/-- `i1Send` (parameters `I`, `sid`, `R`, `psk`, `n`): `A` sends to `B`, in the session `?2`,
under the key `?0`, with the nonce `?1`. -/
private def send : Node S := ⟨i1Send, [constP "A", mv 2, constP "B", mv 0, mv 1]⟩

/-- Another send with the same nonce `?1`: by `B`, in the session `?3`. -/
private def sendB : Node S := ⟨i1Send, [constP "B", mv 3, constP "A", mv 0, mv 1]⟩

/-! ## What each reduction reads off a node -/

/-- `freshUnique ?1`: the two nodes consume `Fr(?1)`, so their slots are one. -/
example : checkReduction registry [] [.node ⟨1⟩ send, .node ⟨6⟩ sendB] (.freshUnique (mv 1)) =
    some [[Constraint.eqIdx ⟨1⟩ ⟨6⟩, .node ⟨1⟩ send, .node ⟨6⟩ sendB]] := by decide +kernel

/-- The context itself has no `Fr` premise: the expansion is what the reduction reads. -/
example : ([.node ⟨1⟩ send, .node ⟨6⟩ sendB] : Ctx S).all
    (fun c => match c with | .frPremise .. => false | _ => true) = true := by decide

/-- The setup the send consumes, a premise of the node. -/
private def setupI : GFactPattern S := .ProtoFact .Setup_I [constP "A", mv 2, constP "B", mv 0]

/-- `producerAt` on the node's premise: one case, the producer `initA`, a node too, with the `fr`
node of its fresh name (its `Fr` premise, exploited), which extends the context. -/
example : (checkReduction registry [] [.node ⟨1⟩ send] (.producerAt setupI ⟨1⟩)).map
    (·.map fun br => (br.countP Constraint.isNode, br.getLast?)) =
      some [(3, some (.node ⟨1⟩ send))] := by decide +kernel

example : (checkReduction registry [] [.node ⟨1⟩ send] (.producerAt setupI ⟨1⟩)).map
    (·.all fun br => br.expand.contains (.factInState setupI ⟨1⟩)) = some true := by
  decide +kernel

/-- `kuLog` on the `KU` premise of a node of `isend`: the `KU` was logged before. -/
example : checkReduction registry [] [.node ⟨2⟩ ⟨AttackerRules.isend S, [m1]⟩] (.kuLog m1 ⟨2⟩) =
    some [[Constraint.observed (.KU m1) ⟨3⟩, Constraint.ltIdx ⟨3⟩ ⟨2⟩,
      .node ⟨2⟩ ⟨AttackerRules.isend S, [m1]⟩]] := by decide +kernel

/-- `solveAction` on an action of a node, next to it: one case, the node's action, which is
the observed one. -/
example : (checkReduction registry [] (.node ⟨1⟩ send :: send.actions.map (.observed · ⟨1⟩))
    (.solveAction ⟨1⟩ (.ProtoAction .Fresh [mv 1]))).map List.length = some 1 := by
  decide +kernel

/-- `producer` on the `KD` premise of a node of `coerce`: a case for `irecv` and for each of the
three deconstruction rules, `kd_fst`, `kd_snd` and `kd_sdec`. -/
example : (checkReduction registry [] [.node ⟨4⟩ ⟨AttackerRules.coerce S, [m1]⟩]
    (.producer (.KD m1))).map List.length = some 4 := by decide +kernel

/-! ## A refutation through the expansion -/

/-- Two sends with one nonce, at slots the context says differ. -/
private def collision : Ctx S :=
  [.node ⟨1⟩ send, .node ⟨6⟩ sendB, Constraint.neIdx ⟨1⟩ ⟨6⟩]

/-- The plan: `freshUnique ?1`, then a leaf in Lean's context (`#1 = #6` against `#1 ≠ #6`). -/
private def collisionPlan : LeafPlan S := .reduce (.freshUnique (mv 1)) [.leaf .lean]

example : checkLeafPlan registry [] (RedundancyCriteria.none (registry := registry)).checkerData
    collision collisionPlan = some [Constraint.eqIdx ⟨1⟩ ⟨6⟩ :: collision] := by decide +kernel

/-- No valid trace realizes the context: the checker's verdict, and the leaf closed by
`grind_leaf` (its nodes realized as `Leaf.NodeAt`). -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt collision :=
  checkLeafPlan_sound_all registry [] (by simp) hv collisionPlan collision
    [Constraint.eqIdx ⟨1⟩ ⟨6⟩ :: collision] (by decide +kernel) (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      grind_leaf)

/-! ## A reflected closer of the theory on a leaf with a node -/

/-- The send's node with its actions next to it, as a reduction writes the step, and the
negation, at its slot, of the action `Fresh(?1)` it logs. -/
private def denied : Ctx S :=
  .node ⟨1⟩ send :: send.actions.map (.observed · ⟨1⟩) ++
    [.formula (.atom false (.action (.ProtoAction .Fresh [mv 1]) ⟨1⟩))]

/-- The named closer reads the leaf through its expansion: the comparison modulo the theory
finds the action and its negation at one slot. -/
example : NamedCloser.openContra.check registry {} denied = true := by decide +kernel

/-- A leaf hinted to the closer is closed by the kernel's evaluation, with no obligation left. -/
example : checkLeafPlan registry [] (RedundancyCriteria.none (registry := registry)).checkerData
    denied (.leaf (.closer .openContra)) = some [] := by decide +kernel

/-- No valid trace realizes the context: the closer's soundness on the expansion, which a
context realized on a valid trace realizes (`NamedCloser.check_sound`). -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt denied :=
  checkLeafPlan_sound_all registry [] (by simp) hv (.leaf (.closer .openContra)) denied []
    (by decide +kernel) (by simp)

end Tamalean.Test.Checker.NodeReaders
