module

public import Tamalean.Core
public import Tamalean.Examples.Minimal.ExampleTraces
public import Tamalean.Engine.Tactics.LeafAutomation
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.LeafAutomation

/-!
# The last position: regression examples

A context with a last position (`Constraint.last L`, Tamarin's `last`) reads `#s ≤ L` for every
slot of the trace (`Tamalean/Engine/Proof/Constraints/Last.lean`).  On MinimalPSK's signature,
with its rules for the nodes, each of the following is decided by the kernel:

* **the closer of the last position** (`lastClash`): a slot of the trace after `L` (Tamarin's
  `NodeAfterLast`); a negated ordering that the ordering with `L` refutes; `¬(#t < L)` where
  nodes of two rules stand at `#t` and at `L`.  Each is inert without a last position, and the
  first two without the action that puts their slot in the trace; the last with two nodes of
  one rule, which may be one step;
* **what an instance drops** (`refutedIn`): `L < #s` for `#s` a slot of the trace, and
  `¬(#t < L)` where a slot of the trace lies after `#t`, each only with a last position;
* each closed context has no realization (`lastClash_sound`), and a node after the last position
  is arithmetic in Lean's context.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern

namespace Tamalean.Test.Checker.Last

abbrev S := protocolSig

/-- An observed action at `#s`, which makes `#s` a slot of the trace. -/
def act (s : Nat) : Constraint S :=
  .observed (.ProtoAction .Running [constP "R", constP "I", constP "A"]) ⟨s⟩

/-! ## The closer -/

/-- A slot of the trace, `#1`, after the last position `#5`. -/
def afterLast : Ctx S := [.last ⟨5⟩, act 1, Constraint.ltIdx ⟨5⟩ ⟨1⟩]

example : lastClash afterLast = true := by decide +kernel
-- without the action, nothing puts `#1` in the trace; without the last position, nothing is last
example : lastClash (afterLast.erase (act 1)) = false := by decide +kernel
example : lastClash (afterLast.erase (.last ⟨5⟩)) = false := by decide +kernel

/-- `¬(#0 < #5)` with `#0 < #1`, `#1` a slot of the trace and `#5` last: `#0 < #1 ≤ #5`. -/
def notBeforeLast : Ctx S :=
  [.last ⟨5⟩, act 1, Constraint.ltIdx ⟨0⟩ ⟨1⟩, .formula (.atom false (.tLt ⟨0⟩ ⟨5⟩))]

example : lastClash notBeforeLast = true := by decide +kernel
-- the ordering closer, which does not read the last position, leaves it open
example : orderClash notBeforeLast = false := by decide +kernel
example : lastClash (notBeforeLast.erase (.last ⟨5⟩)) = false := by decide +kernel

/-- The initiator's send, and the key's registration: two rules. -/
def send : Node S := ⟨i1Send, [constP "A", mv 2, constP "B", mv 0, mv 1]⟩
def register : Node S := ⟨registerPsk, [mv 0, constP "A", constP "B"]⟩
def send' : Node S := ⟨i1Send, [mv 10, mv 11, mv 12, mv 13, mv 14]⟩

/-- `¬(#0 < #6)`, `#6` of the class of the last position `#5`, with nodes of two rules at `#0`
and `#6`: `#0` is at or before `#5`, and not `#5`. -/
def twoRules : Ctx S :=
  [.last ⟨5⟩, .node ⟨0⟩ send, .node ⟨6⟩ register, Constraint.eqIdx ⟨5⟩ ⟨6⟩,
   .formula (.atom false (.tLt ⟨0⟩ ⟨6⟩))]

example : lastClash twoRules = true := by decide +kernel
-- two nodes of one rule may be one step
example : lastClash [.last ⟨5⟩, .node ⟨0⟩ send, .node ⟨5⟩ send',
    .formula (.atom false (.tLt ⟨0⟩ ⟨5⟩))] = false := by decide +kernel

/-! ## What an instance drops -/

-- `#5 < #1` is false: `#5` is last and `#1` a slot of the trace; without the last position it
-- is not decided
example : refutedIn registry [] 1 [.last ⟨5⟩, act 1] (.atom true (.tLt ⟨5⟩ ⟨1⟩)) = true := by
  decide +kernel
example : refutedIn registry [] 1 [act 1] (.atom true (.tLt ⟨5⟩ ⟨1⟩)) = false := by
  decide +kernel

-- `¬(#0 < #5)` is false: `#0 < #1 ≤ #5`
example : refutedIn registry [] 1 [.last ⟨5⟩, act 1, Constraint.ltIdx ⟨0⟩ ⟨1⟩]
    (.atom false (.tLt ⟨0⟩ ⟨5⟩)) = true := by decide +kernel
example : refutedIn registry [] 1 [act 1, Constraint.ltIdx ⟨0⟩ ⟨1⟩]
    (.atom false (.tLt ⟨0⟩ ⟨5⟩)) = false := by decide +kernel

/-! ## Soundness

A context the closer judges closed has no realization; the kernel evaluates the test. -/

example (dt : GDetailedTrace S) : CtxRealized registry dt afterLast → False :=
  lastClash_sound registry afterLast (by decide +kernel)

example (dt : GDetailedTrace S) : CtxRealized registry dt notBeforeLast → False :=
  lastClash_sound registry notBeforeLast (by decide +kernel)

example (dt : GDetailedTrace S) : CtxRealized registry dt twoRules → False :=
  lastClash_sound registry twoRules (by decide +kernel)

/-! ## In Lean's context

`realize` states the last position as `#L + 1 = dt.length`; a node's time point is a position of
the trace (`Leaf.nodeAt_lt`), so a node after the last position is arithmetic. -/

example (dt : GDetailedTrace S) :
    CtxRealized registry dt [.last ⟨5⟩, .node ⟨1⟩ send, Constraint.ltIdx ⟨5⟩ ⟨1⟩] → False := by
  realize
  have := Tamalean.Core.Refutation.Leaf.nodeAt_lt h1
  omega

end Tamalean.Test.Checker.Last
