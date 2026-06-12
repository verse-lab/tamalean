import TamaleanCore.Semantics
import TamaleanMinimalExample.Registry

/-!
# MinimalPSK: trace smoke tests

First contact between the example protocol and the derived semantics: the
attacker's `fr` step fires from the initial state, yielding a valid one-step
trace.  The full happy-path protocol run follows in plan Step 2.
-/

namespace TamaleanMinimalExample.ExampleTraces

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Registry

/-- The `fr` step generating the fresh name `~0`. -/
def frStep : GStep protocolSig :=
  ⟨AttackerRules.fr protocolSig, fun _ => .fresh 0⟩

-- Side conditions are decidable and hold
example : frStep.sideConditionsHold := by decide

-- `fr` fires from no premises, emitting `Fresh ~0` and producing `Fr ~0`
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
def frTransition : GTransition registry
    ⟨initialState.linear + filterLinear frStep.premise, initialState.persistent⟩
    frStep
    ⟨initialState.linear + filterLinear frStep.conclusion,
     initialState.persistent ∪ filterPersistent frStep.conclusion⟩ :=
  GTransition.mk frStep initialState
    (by simp [frStep, registry, defaultAttackerRules])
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

/-- Existential trace property: some valid trace generates a fresh name. -/
example : registry.existsTrace
    (fun dt => dt.actionAtIdx (GAction.Fresh (.fresh 0)) 0) := by
  refine ⟨[frStep], ⟨_, GSteps.ext (GSteps.refl initialState) frTransition⟩, ?_, ?_⟩
  · intro t i j ⟨hi, _⟩ ⟨hj, _⟩
    simp only [List.length_singleton] at hi hj
    omega
  · exact ⟨by simp, by decide⟩

end TamaleanMinimalExample.ExampleTraces
