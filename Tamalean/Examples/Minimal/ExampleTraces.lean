import Tamalean.Core.Normalized.Semantics
import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: trace smoke tests

First contact between the example protocol and the derived semantics: the
attacker's `fr` step fires from the initial state, yielding a valid one-step
trace whose only label is the built-in `Fresh ~0` (Tamarin's Fresh rule logs no action;
`fr` logs this one, a deliberate difference, see `AttackerRules.fr`).  The full
happy-path protocol run follows in plan Step 2.
-/

namespace Tamalean.Examples.Minimal.ExampleTraces

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK

/-- The `fr` step generating the fresh name `~0`. -/
def frStep : GStep protocolSig :=
  { lawfulRule := AttackerRules.fr protocolSig
    valuation := fun _ => .fresh 0
    theory := registry.theory }

-- Side conditions are decidable and hold
example : frStep.sideConditionsHold := by decide

-- `fr` fires from no premises, logging the built-in `Fresh ~0` and producing `Fr ~0`
example : (AttackerRules.fr protocolSig).rule.Fires (fun _ => .fresh 0)
    ↑([] : List (GFact protocolSig))
    ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig))
    ↑([GFact.Fr (.fresh 0)] : List (GFact protocolSig)) :=
  ⟨rfl, rfl, rfl, by decide⟩

-- … and is hence a rule instance of the registry
example : registry.Fires
    ↑([] : List (GFact protocolSig))
    ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig))
    ↑([GFact.Fr (.fresh 0)] : List (GFact protocolSig)) :=
  ⟨AttackerRules.fr protocolSig, by simp [registry, defaultAttackerRules],
   fun _ => .fresh 0, rfl, rfl, rfl, by decide⟩

/-- `fr` makes a step from the initial state. -/
theorem frTransition : GTransition registry
    ⟨initialState.linear + filterLinear frStep.premise, initialState.persistent⟩
    frStep
    ⟨initialState.linear + filterLinear frStep.conclusion,
     initialState.persistent ∪ filterPersistent frStep.conclusion⟩ :=
  GTransition.mk frStep initialState
    (by simp [frStep, registry, defaultAttackerRules])
    rfl
    (by decide)
    (by decide)

/-- The one-step detailed trace `[fr ~0]` is a trace of the protocol. -/
example : registry.DetailedTraces [frStep] :=
  ⟨_, GSteps.ext (GSteps.refl initialState) frTransition⟩

/-- … and it satisfies the freshness discipline. -/
example : GDetailedTrace.FreshUnique [frStep] := by
  intro t i j ⟨hi, _⟩ ⟨hj, _⟩
  simp only [List.length_singleton] at hi hj
  omega

/-- The step's label is the built-in `Fresh ~0`, never a protocol action. -/
example : frStep.label = ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig)) := rfl

/-- Existential trace property: some valid trace generates a fresh name. -/
example : registry.existsTrace
    (fun dt => dt.actionAtIdx (GAction.Fresh (.fresh 0)) 0) := by
  refine ⟨[frStep], ⟨_, GSteps.ext (GSteps.refl initialState) frTransition⟩, ?_, ?_⟩
  · intro t i j ⟨hi, _⟩ ⟨hj, _⟩
    simp only [List.length_singleton] at hi hj
    omega
  · exact ⟨by simp, by decide⟩

end Tamalean.Examples.Minimal.ExampleTraces

-- ============================================================================
-- The happy path: a complete protocol run
-- ============================================================================

/-!
The full protocol execution, with the attacker relaying the two messages
(`irecv → coerce → isend`): key registration, both session setups, the
initiator's send, the responder's receive and reply, and the initiator's
finish.  It is written as a witness (`Witness.StepD`): the rules and their parameters, and
nothing else.  `witness` replays it in the kernel, where the linear facts are consumed
(`Setup_I`, `Fr`, …), the persistent `!Psk` is checked twice but never consumed, and attacker
knowledge (`KD`/`KU`) accumulates persistently.
-/

namespace Tamalean.Examples.Minimal.ExampleTraces.HappyPath

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sidA : Term := .fresh 1
private def sidB : Term := .fresh 2
private def n : Term := .fresh 3
/-- First protocol message: `senc(<$1, n>, psk)`. -/
private def m1 : Term := sencT (pairT (.const "1") n) psk
/-- Second protocol message: `senc(<$2, h(n)>, psk)`. -/
private def m2 : Term := sencT (pairT (.const "2") (hashT n)) psk

/-- **The seventeen steps**, each a rule of the registry and the values of its parameters. -/
def happyRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [psk]), ("registerPsk", [psk, A, B]),
   ("fr", [sidA]), ("initA", [sidA, A, B, psk]),
   ("fr", [sidB]), ("initB", [sidB, A, B, psk]),
   ("fr", [n]), ("i1Send", [A, sidA, B, psk, n]),
   ("irecv", [m1]), ("coerce", [m1]), ("isend", [m1]),
   ("r1Receive", [B, sidB, A, psk, n]), ("b2Send", [B, sidB, A, psk, n]),
   ("irecv", [m2]), ("coerce", [m2]), ("isend", [m2]),
   ("a2Receive", [A, sidA, B, psk, n])]

/-- The complete run. -/
def happyPath : GDetailedTrace protocolSig := Witness.traceOfD registry happyRun

/-- `minimal.spthy`'s `executable` lemma: `exists-trace "Ex #i. Finish() @ i"`.
The 17-step happy path is the witness (it reaches `Finish` at step 16).  The statement is the
checker's reading of the exists-trace formula, which `witness` proves. -/
theorem executable :
    registry.existsTrace (fun dt => ∃ i, dt.actionAtIdx (GAction.ProtoAction .Finish []) i) :=
  show TraceFormula.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) by
    witness happyRun

end Tamalean.Examples.Minimal.ExampleTraces.HappyPath
