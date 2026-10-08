import Tamalean.Examples.Minimal.ExampleTraces

/-!
# A constraint, decided on a witness

Unit tests of the evaluator of constraints on a witness (`Constraint.holdsB`,
`Witness.realizesB`, `Tamalean/Engine/Normalized/ConstraintEval.lean`), on MinimalPSK's 17-step
happy path (`ExampleTraces.HappyPath.happyRun`), each by `decide +kernel`:

* a context with a constraint of every kind but a chain, which the happy path realizes under
  valuations written by hand, as data (`Witness.Realization`);
* for every one of those kinds, a constraint the happy path does not satisfy under them;
* the statement that no step lies between two slots, which the formula evaluator does not
  decide, and which is decided by what it says;
* a state beyond the trace, which is the state after its last step, and a step beyond it, which
  there is none of;
* the theorem the evaluator is for: a witness that replays, generates each fresh name once,
  passes the criteria and realizes a context gives a valid non-redundant trace that realizes it
  (`Witness.realized_of_realizesB`), by four kernel evaluations.

The evaluator on the traces the construction builds from the open leaves of a search is in
`Tamalean/Test/Search/SolvedCheck.lean`.  A chain of deconstruction steps (`Constraint.kdChain`)
is decided on a trace that has one, in `Tamalean/Test/Checker/KdChains.lean`: the happy path
has no deconstruction step.
-/

namespace Tamalean.Test.Semantics.ConstraintEval

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Witness
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern Tamalean.Examples.Minimal.ExampleTraces.HappyPath

private abbrev S := protocolSig

/-- The first message, with the key `?0` and the nonce `?1`. -/
private def m1 : TermPattern := sencP (pairP (constP "1") (mv 1)) (mv 0)

/-- **The valuations**: the key, the nonce and the initiator's session; and the time points:
`#0` the key's registration (step 1), `#1` the initiator's send (step 7), `#2` the cut before the
attacker receives the first message (8), `#3` the step that derives its `KU` (9), `#4` the cut
right after it (10), and `#5` a cut beyond the trace. -/
private def r : Realization S :=
  { terms := [(⟨0⟩, .fresh 0), (⟨1⟩, .fresh 3), (⟨2⟩, .fresh 1)]
    times := [(⟨0⟩, 1), (⟨1⟩, 7), (⟨2⟩, 8), (⟨3⟩, 9), (⟨4⟩, 10), (⟨5⟩, 40)]
    providers := Tamalean.Core.Refutation.SolvedForm.providersD registry happyRun [] }

/-- A constraint, decided on the happy path under the valuations above. -/
private abbrev holds (c : Constraint S) : Bool := c.holdsB registry happyRun r.tv r.iv r.π

private def psk : GFactPattern S := .ProtoFact .Psk [constP "A", constP "B", mv 0]

/-! ## A context the happy path realizes -/

/-- A constraint of every kind but a chain: the step that registers the key, with its rule, its
premise, its conclusion and its action; the key's sort; the persistent key and the output of the
first message in a state; the attacker's knowledge of that message, logged at a step and in the
state right after it; an ordering; a universal; and the initiator's last state, beyond the
trace. -/
private def ctx : Ctx S :=
  [.ruleAt registerPsk ⟨0⟩,
   .frPremise (mv 0) ⟨0⟩,
   .premiseAt (.Fr (mv 0)) ⟨0⟩,
   .factInState (.Fr (mv 0)) ⟨0⟩,
   .conclusionAt psk ⟨0⟩,
   .observed (.ProtoAction .Register [constP "A", constP "B", mv 0]) ⟨0⟩,
   .termCondition (.isFresh (mv 0)),
   Constraint.ltIdx ⟨0⟩ ⟨1⟩,
   .factInState psk ⟨1⟩,
   .factInState (.Out m1) ⟨2⟩,
   .observed (.KU m1) ⟨3⟩,
   .factInState (.KU m1) ⟨4⟩,
   Constraint.ltIdx ⟨3⟩ ⟨4⟩,
   Constraint.adjacent ⟨3⟩ ⟨4⟩ ⟨9⟩,
   .formula (.allT ⟨9⟩ (.atom false (.action (.ProtoAction .Reveal [constP "A"]) ⟨9⟩))),
   .factInState (.ProtoFact .St_I_2 [constP "A", mv 2, constP "B", mv 0, mv 1]) ⟨5⟩]

example : realizesB registry happyRun r.tv r.iv r.π ctx = true := by decide +kernel

/-! ## Constraints it does not satisfy -/

-- another rule at the step, a premise and a conclusion that are not the step's
example : holds (.ruleAt revealPsk ⟨0⟩) = false := by decide +kernel
example : holds (.frPremise (mv 1) ⟨0⟩) = false := by decide +kernel
example : holds (.premiseAt psk ⟨0⟩) = false := by decide +kernel
example : holds (.conclusionAt (.Fr (mv 0)) ⟨0⟩) = false := by decide +kernel
-- an action the step does not log, and a sort the key does not have
example : holds (.observed (.ProtoAction .Reveal [constP "A"]) ⟨0⟩) = false := by
  decide +kernel
example : holds (.termCondition (.isConst (mv 0))) = false := by decide +kernel
-- an ordering against the time points
example : holds (Constraint.ltIdx ⟨1⟩ ⟨0⟩) = false := by decide +kernel
-- a linear fact, after the step that consumes it: the first message is received at step 8
example : holds (.factInState (.Out m1) ⟨3⟩) = false := by decide +kernel
-- a persistent fact, before the step that concludes it
example : holds (.factInState (.KU m1) ⟨3⟩) = false := by decide +kernel
-- a universal with a counterexample: the key is registered
example : holds (.formula (.allT ⟨9⟩ (.atom false
    (.action (.ProtoAction .Register [constP "A", constP "B", mv 0]) ⟨9⟩)))) = false := by
  decide +kernel

/-! ## No step between two slots

`∀ #k. ¬(#a < #k) ∨ ¬(#k < #b)` has no action that bounds `#k`, so the formula evaluator leaves
it undecided.  It says that `#b` is at most one after `#a`. -/

example : TraceEval.evalG registry.theory (labelsD registry happyRun)
    (.allT ⟨9⟩ (.or (.atom false (.tLt ⟨3⟩ ⟨9⟩)) (.atom false (.tLt ⟨9⟩ ⟨4⟩)))) r.tv r.iv =
      none := by decide +kernel

-- `#3` at 9 and `#4` at 10; `#4` and `#3`; `#2` at 8 and `#4`
example : holds (Constraint.adjacent ⟨3⟩ ⟨4⟩ ⟨9⟩) = true := by decide +kernel
example : holds (Constraint.adjacent ⟨4⟩ ⟨3⟩ ⟨9⟩) = true := by decide +kernel
example : holds (Constraint.adjacent ⟨2⟩ ⟨4⟩ ⟨9⟩) = false := by decide +kernel
-- the bound slot is one of the two: not that statement, and not decided
example : holds (Constraint.adjacent ⟨3⟩ ⟨4⟩ ⟨4⟩) = false := by decide +kernel

/-! ## Beyond the trace

A time point beyond the trace is the state after the last step, for a fact in a state (the
last constraint of the context above, at 40), and no step, for what a step has. -/

example : (stateAtD registry happyRun 40).isSome = true := by decide +kernel
example : holds (.ruleAt a2Receive ⟨5⟩) = false := by decide +kernel
example : holds (.premiseAt psk ⟨5⟩) = false := by decide +kernel

/-! ## A valid non-redundant trace that realizes the context -/

example : ∃ dt, registry.ValidTrace dt ∧
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt ∧
    CtxRealized registry dt ctx :=
  Witness.realized_of_realizesB (tv := r.tv) (iv := r.iv) (π := r.π) (w := happyRun)
    (by decide +kernel) (by decide +kernel)
    (Builtin.nonRedundant_of_checkerData registry_mergeFacts (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.Constraint.holds_of_holdsB' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Constraint.holds_of_holdsB

/--
info: 'Tamalean.Core.Witness.ctxRealized_of_realizesB' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ctxRealized_of_realizesB

/--
info: 'Tamalean.Core.Builtin.realized_of_realizesB' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Builtin.realized_of_realizesB

end Tamalean.Test.Semantics.ConstraintEval
