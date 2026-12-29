module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Examples.Minimal.ExampleTraces
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.LeafAutomation
meta import Tamalean.Examples.Minimal.ExampleTraces

/-!
# The checker's reductions read nodes through the expansion

Here contexts with nodes are written by hand, on MinimalPSK, and each reduction below finds what
it reads of a step in the step's node, and, for an action, next to the node, in the context's
expansion (`Ctx.expand`):

* `freshUnique` reads the `Fr` premises of two nodes of the initiator's send that take one nonce,
  and identifies their slots;
* `solvePremise` reads a node's premise `Setup_I(…)` at its position, and has the cases of its
  producers, each with the edge into the premise;
* `solveAction` reads an action of a node, which stands next to it, and the node at its slot;
* `solvePremise` on the `KD` premise of a node of `coerce` has one case: a node of `irecv` and the
  chain from its conclusion to the premise.

The cases extend the context itself: its nodes stay nodes.  And a refutation: two sends that take
one nonce at slots the context says differ are refuted by `freshUnique` and a leaf in Lean's
context, checked by `checkTree_sound` (each step's soundness through `Ctx.expand_holds`).

The reflected closers a leaf's hint names read the expansion too.  A comparison modulo the theory
(`openContra`) closes a leaf with a node by the node's action, which stands next to it: the
kernel evaluates `NamedCloser.check`, and the refutation is `checkTree_sound`'s.
-/

public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern
open Tamalean.Spec

namespace Tamalean.Test.Checker.NodeReaders

abbrev S := protocolSig

/-- The first message, with the key `?0` and the nonce `?1`. -/
private def m1 : TermPattern := sencP (pairP (constP "1") (mv 1)) (mv 0)

/-- `i1Send` (parameters `I`, `sid`, `R`, `psk`, `n`): `A` sends to `B`, in the session `?2`,
under the key `?0`, with the nonce `?1`. -/
private def send : Node S := ⟨i1Send, [constP "A", mv 2, constP "B", mv 0, mv 1]⟩

/-- Another send with the same nonce `?1`: by `B`, in the session `?3`. -/
private def sendB : Node S := ⟨i1Send, [constP "B", mv 3, constP "A", mv 0, mv 1]⟩

/-! ## What each reduction reads off a node -/

/-- `freshUnique ?1`: the two nodes consume `Fr(?1)`, so their slots are one. -/
example : checkReduction registry [.node ⟨1⟩ send, .node ⟨6⟩ sendB] (.freshUnique (mv 1)) =
    some [[Constraint.eqIdx ⟨1⟩ ⟨6⟩, .node ⟨1⟩ send, .node ⟨6⟩ sendB]] := by decide +kernel

/-- The reduction reads the fresh names the nodes take (`Node.freshTaken`). -/
example : send.freshTaken = [mv 1] ∧ sendB.freshTaken = [mv 1] := by decide +kernel

/-- The setup the send consumes, a premise of the node. -/
private def setupI : GFactPattern S := .ProtoFact .Setup_I [constP "A", mv 2, constP "B", mv 0]

/-- `solvePremise` on the node's premise `Setup_I(…)`, its position 0: one case, the producer
`initA`, a node too, with the edge into the premise and the `fr` node of its fresh name (its `Fr`
premise, exploited), which extends the context. -/
example : (checkReduction registry [.node ⟨1⟩ send] (.solvePremise ⟨1⟩ 0)).map
    (·.map fun br => (br.countP Constraint.isNode, br.contains (.edge ⟨2⟩ 0 ⟨1⟩ 0),
      br.getLast?)) =
      some [(3, true, some (.node ⟨1⟩ send))] := by decide +kernel

example : (checkReduction registry [.node ⟨1⟩ send] (.solvePremise ⟨1⟩ 0)).map
    (·.all fun br => br.hasPremise setupI ⟨1⟩) = some true := by
  decide +kernel

/-- `solveAction` on an action of a node, next to it: one case, the node's action, which is
the observed one. -/
example : (checkReduction registry (.node ⟨1⟩ send :: send.actions.map (.observed · ⟨1⟩))
    (.solveAction ⟨1⟩ (.ProtoAction .Fresh [mv 1]))).map List.length = some 1 := by
  decide +kernel

/-- `solvePremise` on the `KD` premise of a node of `coerce`: one case, a node of `irecv` at `#5`
and the chain from its conclusion to the premise, which later steps unfold. -/
example : (checkReduction registry [.node ⟨4⟩ ⟨AttackerRules.coerce S, [m1]⟩]
    (.solvePremise ⟨4⟩ 0)).map (·.map (·.contains (.chain ⟨5⟩ 0 ⟨4⟩ 0))) = some [true] := by
  decide +kernel

/-! ## A refutation through the expansion -/

/-- Two sends with one nonce, at slots the context says differ. -/
private def collision : Ctx S :=
  [.node ⟨1⟩ send, .node ⟨6⟩ sendB, Constraint.neIdx ⟨1⟩ ⟨6⟩]

/-- The plan: `freshUnique ?1`, then a leaf in Lean's context (`#1 = #6` against `#1 ≠ #6`). -/
private def collisionPlan : LeafPlan S := .reduce (.freshUnique (mv 1)) [.leaf .lean]

example : checkLeafPlan registry (RedundancyCriteria.none (registry := registry)).checkerData
    collision collisionPlan = some [Constraint.eqIdx ⟨1⟩ ⟨6⟩ :: collision] := by decide +kernel

/-- No valid trace realizes the context: the checker's verdict, and the leaf closed by the
syntactic closer (`rclose`), which reads the slot equation next to the disequality. -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt collision :=
  checkTree_sound registry RedundancyCriteria.none [] (extendsOn_nil registry fun _ => True) hv
    trivial trivial (.ofPlan collisionPlan) collisionPlan _ collision
    [Constraint.eqIdx ⟨1⟩ ⟨6⟩ :: collision] ⟨Supply.ofCtx_bounds _, by decide +kernel⟩ (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      rclose)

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
example : checkLeafPlan registry (RedundancyCriteria.none (registry := registry)).checkerData
    denied (.leaf (.closer .openContra [2, 3])) = some [] := by decide +kernel

/-- No valid trace realizes the context: the closer's soundness on the expansion, which a
context realized on a valid trace realizes (`NamedCloser.check_sound`). -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt denied :=
  checkTree_sound registry RedundancyCriteria.none [] (extendsOn_nil registry fun _ => True) hv
    trivial trivial .hint (.leaf (.closer .openContra [2, 3])) _ denied []
    ⟨Supply.ofCtx_bounds _, by decide +kernel⟩ (by simp)

end Tamalean.Test.Checker.NodeReaders
