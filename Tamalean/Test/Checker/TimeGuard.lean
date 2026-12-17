module

public import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
public import Tamalean.Test.Checker.OpenEquality
import Tamalean.Metatheory

/-!
# The time-guard closer: regression examples

Regression examples for the search's closers on time points
(`Tamalean/Engine/Proof/Constraints/TimeGuard.lean`), on the signature of
`Tamalean/Test/Checker/OpenEquality.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.TimeGuard

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

/-! ## Regression examples -/

open Tamalean.Test.Checker.OpenEquality (sig acReg)

private def run (t : sig.GTermPattern) : GActionPattern sig := .ProtoAction .run [t]

private def key (a b : Nat) : sig.GTermPattern :=
  .func .mun [.func .mun [.const "g", .metaVar ⟨a⟩], .metaVar ⟨b⟩]

/-- `Run((g ∪ x) ∪ y)` at `#1` before `#0`, and the guarded negative
`∀#9. ¬Run((g ∪ y) ∪ x) @ #9 ∨ ¬(#9 < #0)`: the two keys agree modulo the AC theory. -/
def guardedCtx : Ctx sig :=
  [.observed (run (key 0 1)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
   .formula (.allT ⟨9⟩ (.or (.atom false (.action (run (key 1 0)) ⟨9⟩))
     (.atom false (.tLt ⟨9⟩ ⟨0⟩))))]

example : timeGuardClash acReg guardedCtx = true := by decide

/-- Without the ordering, the guard does not apply. -/
example : timeGuardClash acReg (guardedCtx.erase (Constraint.ltIdx ⟨1⟩ ⟨0⟩)) = false := by
  decide

/-- `¬(#0 < #1)` against `#0 = #2` and `#2 < #1`: the negated ordering is refuted through the
slot equation. -/
def orderCtx : Ctx sig :=
  [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), .formula (.atom true (.tEq ⟨0⟩ ⟨2⟩)),
   Constraint.ltIdx ⟨2⟩ ⟨1⟩]

example : orderClash orderCtx = true := by decide

/-- Without the slot equation nothing orders `#0` before `#1`. -/
example : orderClash (orderCtx.erase (.formula (.atom true (.tEq ⟨0⟩ ⟨2⟩)))) = false := by
  decide

/-! ## Soundness

A context the closers judge closed has no realization; the kernel evaluates the test. -/

example (dt : GDetailedTrace sig) : CtxRealized acReg dt guardedCtx → False :=
  timeGuardClash_sound acReg guardedCtx (by decide)

example (dt : GDetailedTrace sig) : CtxRealized acReg dt orderCtx → False :=
  orderClash_sound acReg orderCtx (by decide)

end Tamalean.Test.Checker.TimeGuard
