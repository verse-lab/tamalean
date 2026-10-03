import Tamalean.Core.Proof.Constraints.TimeGuardSound
import Tamalean.Core.Proof.Constraints.OpenEqualityDemo

/-!
# The time-guard closer: regression examples

Regression examples for `Tamalean/Core/Proof/Constraints/TimeGuardSound.lean`, on the signature of
`Tamalean/Core/Proof/Constraints/OpenEqualityDemo.lean`.
-/

namespace Tamalean.Core.Refutation.Checker.TimeGuardDemo

open Tamalean.Core Tamalean.Core.Refutation.Checker

/-! ## Regression examples -/

open Tamalean.Core.Refutation.Checker.OpenEqualityDemo (sig towerReg)

private def run (t : sig.GTermPattern) : GActionPattern sig := .ProtoAction .run [t]

private def key (a b : Nat) : sig.GTermPattern :=
  .func .exp [.func .exp [.concrete (.const "g"), .metaVar ⟨a⟩], .metaVar ⟨b⟩]

/-- `Run((g^x)^y)` at `#1` before `#0`, and the guarded negative
`∀#9. ¬Run((g^y)^x) @ #9 ∨ ¬(#9 < #0)`: the two keys agree modulo the tower theory. -/
def guardedCtx : Ctx sig :=
  [.observed (run (key 0 1)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
   .formula (.allT ⟨9⟩ (.or (.atom false (.action (run (key 1 0)) ⟨9⟩))
     (.atom false (.tLt ⟨9⟩ ⟨0⟩))))]

example : timeGuardClash towerReg guardedCtx = true := by decide

/-- Without the ordering, the guard does not apply. -/
example : timeGuardClash towerReg (guardedCtx.erase (Constraint.ltIdx ⟨1⟩ ⟨0⟩)) = false := by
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

end Tamalean.Core.Refutation.Checker.TimeGuardDemo
