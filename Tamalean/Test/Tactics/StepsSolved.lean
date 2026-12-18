module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The step tactics do not open an existential twice

`chase` opens an existential of a leaf: it adds the existential's instance at a new time point
and records the existential as opened (`Constraint.solved`).  On the search's own path the
existential is then solved: the path's memo has the opening, and the solved check reads the
record (`openedIn`), as Tamarin marks an existential as solved when it opens it and never opens
it again (`insertFormula`, case S_∃, `Theory/Constraint/Solver/Reduction.hs:455-462`).

The step tactics start from the leaf, not from the path that led there.  They read the leaf with
an empty memo, so `steps?` listed the opening again, first, and bare `chase` took it: a second
instance at another new time point, and so on at every `chase`.  They now read the leaf with the
openings it records (`Search.Memo.ofLeaf`): `steps?`, `visualize`, bare `chase`, the report of
`close_suffix`, and `refute`.

Each lemma below states that two time points of one action are ordered.  Its negation has the
existential `∃#j. A @ #j ∧ #i ≠ #j ∧ #i ≮ #j ∧ #j ≮ #i`, which the first `chase` opens, at `#2`.
`steps?` then lists the case splits on the comparisons, each of which closes the leaf, and the
second `chase` takes the first of them.  Before, it listed the opening first, and the second
`chase` opened the existential again at `#3`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.StepsSolved

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

/-- Two time points of the attacker's knowledge of one term are ordered, over every trace. -/
abbrev trichotomyFormula : TraceFormula protocolSig :=
  tamarinFormula
    All x #i. KU(x) @ #i ==> All #j. KU(x) @ #j ==> ((#i = #j | #i < #j) | #j < #i)

/-! Over every trace of MinimalPSK's registry: the opening is listed once, before it is taken. -/

/--
info: applicable steps (bare `chase` applies the first):
  1. `chase` — open (∃#1. (KU(?0) @ #1 ∧ ((#0 ≠ #1 ∧ #0 ≮ #1) ∧ #1 ≮ #0)))
---
info: Applicable steps:
  [apply] chase -- open (∃#1. (KU(?0) @ #1 ∧ ((#0 ≠ #1 ∧ #0 ≮ #1) ∧ #1 ≮ #0)))
---
info: applicable steps (bare `chase` applies the first):
  1. `chase` — case split on #2 ≮ #0: #2 = #0, or #0 < #2 — closes this goal
  2. (unnamed — bare `chase` applies it when first) — case split on #0 ≮ #2: #0 = #2, or #2 < #0 — closes this goal
---
info: Applicable steps:
  [apply] chase -- case split on #2 ≮ #0: #2 = #0, or #0 < #2 — closes this goal
-/
#guard_msgs in
example : ModuloTheory.Holds registry trichotomyFormula := by
  rw [ModuloTheory.holds_iff, RedundancyCriteria.holds_iff_none]
  refute_enter
  steps?
  chase
  steps?
  chase

/-! Over the criteria, the protocol's property against the textbook attacker, of two `Reveal`
actions: the same leaf, where `origin Reveal` is listed too. -/

/--
info: applicable steps (bare `chase` applies the first):
  1. `chase` — open (∃#1. (Reveal(?0) @ #1 ∧ ((#0 ≠ #1 ∧ #0 ≮ #1) ∧ #1 ≮ #0)))
  2. `origin Reveal` — the step that emitted Reveal(?0) — splits this goal into 2
---
info: Applicable steps:
  [apply] chase -- open (∃#1. (Reveal(?0) @ #1 ∧ ((#0 ≠ #1 ∧ #0 ≮ #1) ∧ #1 ≮ #0)))
  [apply] origin Reveal -- the step that emitted Reveal(?0) — splits this goal into 2
---
info: applicable steps (bare `chase` applies the first):
  1. `chase` — case split on #2 ≮ #0: #2 = #0, or #0 < #2 — closes this goal
  2. (unnamed — bare `chase` applies it when first) — case split on #0 ≮ #2: #0 = #2, or #2 < #0 — closes this goal
  3. `origin Reveal #0` — the step that emitted Reveal(?0) — splits this goal into 2
  4. `origin Reveal #2` — the step that emitted Reveal(?0) — splits this goal into 2
---
info: Applicable steps:
  [apply] chase -- case split on #2 ≮ #0: #2 = #0, or #0 < #2 — closes this goal
  [apply] origin Reveal #0 -- the step that emitted Reveal(?0) — splits this goal into 2
  [apply] origin Reveal #2 -- the step that emitted Reveal(?0) — splits this goal into 2
-/
#guard_msgs in
example : model.Holds (tamarinFormula
    All a #i. Reveal(a) @ #i ==> All #j. Reveal(a) @ #j ==> ((#i = #j | #i < #j) | #j < #i)) := by
  refute_enter
  steps?
  chase
  steps?
  chase

end Tamalean.Test.Tactics.StepsSolved
