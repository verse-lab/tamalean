module

public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory

/-!
# A step tactic is one step of the search

A step tactic takes its move, then the search's simplification of every case, as the search's own
step does (Tamarin's `solve g <* simplifySystem`).  Before, it took the move alone, and the
listing of applicable steps showed the pending simplification only, so an open goal vanished from
it until a bare `chase` had taken the simplification.

`tally.spthy`: after `origin Tally`, the step substitutes the ballots the tally read, and the
listing shows the origins of both `Cast` actions, each named by its time point.  The proof is one
step per action.  `trace.tamalean.step` names what each step simplified.

Solving `Cast` at #1 adds the actions of its step, that `Cast` among them, so the context records it
twice.  The step tactics take it as one candidate, so every candidate has a name of its own.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.StepSimplify

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

tamarin_theory_file "../Spthy/spthy/tally.spthy"

/--
info: applicable steps (bare `chase` applies the first):
  1. `origin Cast #2` — the step that emitted Cast(pk(?6), ?5, aenc(?8, pk(?6)))
  2. `origin Cast #1` — the step that emitted Cast(pk(?6), ?4, aenc(?7, pk(?6)))
  3. `chase Key` — case-split the sources of Key(?6)
  4. `origin KU #8` — the step that emitted KU(aenc(?8, pk(?6))) — splits this goal into 2
  5. `chase KU #7` — case-split the sources of KU(aenc(?8, pk(?6))) — splits this goal into 3
  6. `origin KU #6` — the step that emitted KU(aenc(?7, pk(?6))) — splits this goal into 2
  7. `chase KU #5` — case-split the sources of KU(aenc(?7, pk(?6))) — splits this goal into 3
---
info: Applicable steps:
  [apply] origin Cast #2 -- the step that emitted Cast(pk(?6), ?5, aenc(?8, pk(?6)))
  [apply] origin Cast #1 -- the step that emitted Cast(pk(?6), ?4, aenc(?7, pk(?6)))
  [apply] chase Key -- case-split the sources of Key(?6)
  [apply] origin KU #8 -- the step that emitted KU(aenc(?8, pk(?6))) — splits this goal into 2
  [apply] chase KU #7 -- case-split the sources of KU(aenc(?8, pk(?6))) — splits this goal into 3
  [apply] origin KU #6 -- the step that emitted KU(aenc(?7, pk(?6))) — splits this goal into 2
  [apply] chase KU #5 -- case-split the sources of KU(aenc(?7, pk(?6))) — splits this goal into 3
---
trace: [tamalean.step] origin Tally: the step that emitted Tally(?0, ?1, ?2, ?3), then:
    substitute pair(?7, ?8) for ?3, which the context defines so
    substitute aenc(?8, pk(?6)) for ?2, which the context defines so
    substitute aenc(?7, pk(?6)) for ?1, which the context defines so
    substitute pk(?6) for ?0, which the context defines so
---
trace: [tamalean.step] origin Cast #1: the step that emitted Cast(pk(?6), ?4, aenc(?7, pk(?6))), then:
    substitute ?4 for ?7, which the context defines so
---
trace: [tamalean.step] origin Cast #2: the step that emitted Cast(pk(?6), ?5, aenc(?8, pk(?6))), then:
    closed by the contradiction test
-/
#guard_msgs in
set_option trace.tamalean.step true in
theorem tally_integrity : Tally.Lemmas.tally_integrity := by
  refute_enter
  origin Tally
  steps?
  origin Cast #1
  origin Cast #2

/--
error: origin Cast: 2 candidates — name one by its time point:
  `origin Cast #1` — GAction.ProtoAction Tally.Action.Cast
  [GTerm.func ⟨{ name := "pk", arity := 1 }, ⋯⟩ [GTerm.metaVar { val := 6 }], GTerm.metaVar { val := 4 },
    GTerm.func ⟨{ name := "aenc", arity := 2 }, ⋯⟩
      [GTerm.metaVar { val := 4 }, GTerm.func ⟨{ name := "pk", arity := 1 }, ⋯⟩ [GTerm.metaVar { val := 6 }]]] @ #1
  `origin Cast #2` — GAction.ProtoAction Tally.Action.Cast
  [GTerm.func ⟨{ name := "pk", arity := 1 }, ⋯⟩ [GTerm.metaVar { val := 6 }], GTerm.metaVar { val := 5 },
    GTerm.func ⟨{ name := "aenc", arity := 2 }, ⋯⟩
      [GTerm.metaVar { val := 8 }, GTerm.func ⟨{ name := "pk", arity := 1 }, ⋯⟩ [GTerm.metaVar { val := 6 }]]] @ #2
-/
#guard_msgs in
example : Tally.Lemmas.tally_integrity := by
  refute_enter
  origin Tally
  origin Cast #1
  origin Cast

/-! Where one time point has several actions of one name, the listing names each by its place
there, counted from 0 as `chase`'s positions are, and `origin A #t k` reads it so. -/
def castAt (i : Nat) : GActionPattern Tally.protocolSig :=
  .ProtoAction Tally.Action.Cast [.metaVar ⟨i⟩, .metaVar ⟨i⟩, .metaVar ⟨i⟩]

#guard Refutation.Graph.slotSuffix [(castAt 1, ⟨2⟩), (castAt 3, ⟨2⟩)] (castAt 1) ⟨2⟩ = " #2 0"
#guard Refutation.Graph.slotSuffix [(castAt 1, ⟨2⟩), (castAt 3, ⟨2⟩)] (castAt 3) ⟨2⟩ = " #2 1"

end Tamalean.Test.Tactics.StepSimplify
