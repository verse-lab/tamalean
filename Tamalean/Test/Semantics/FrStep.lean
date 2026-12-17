module

public import Tamalean.Metatheory.Normalized.Semantics
public import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Metatheory.Normalized.Semantics
meta import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: trace smoke tests

First contact between the example protocol and the derived semantics: the attacker's `fr` step fires
from the initial state, yielding a valid one-step trace whose only label is the built-in `Fresh ~0`
(Tamarin's Fresh rule logs no action; `fr` logs this one, a deliberate difference, see
`TextbookAttacker.fr`). The full happy-path protocol run is in
`Tamalean/Examples/Minimal/ExampleTraces.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.FrStep

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

/-- The `fr` step generating the fresh name `~0`. -/
def frStep : GStep protocolSig :=
  { lawfulRule := TextbookAttacker.fr protocolSig
    valuation := fun _ => .fresh 0
    theory := registry.theory }

-- Side conditions are decidable and hold
example : frStep.sideConditionsHold := by decide

-- `fr` fires from no premises, logging the built-in `Fresh ~0` and producing `Fr ~0`
example : (TextbookAttacker.fr protocolSig).rule.Fires (fun _ => .fresh 0)
    ↑([] : List (GFact protocolSig))
    ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig))
    ↑([GFact.Fr (.fresh 0)] : List (GFact protocolSig)) :=
  ⟨rfl, rfl, rfl, by decide⟩

-- … and is hence a rule instance of the registry
example : registry.Fires
    ↑([] : List (GFact protocolSig))
    ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig))
    ↑([GFact.Fr (.fresh 0)] : List (GFact protocolSig)) :=
  ⟨TextbookAttacker.fr protocolSig,
   by simp [registry, SplitAttacker.registry, SplitAttacker.attackerRules,
     defaultAttackerRules],
   fun _ => .fresh 0, rfl, rfl, rfl, by decide⟩

/-- `fr` makes a step from the initial state. -/
theorem frTransition : GTransition registry
    ⟨initialState.linear + filterLinear frStep.premise, initialState.persistent⟩
    frStep
    ⟨initialState.linear + filterLinear frStep.conclusion,
     initialState.persistent ∪ filterPersistent frStep.conclusion⟩ :=
  GTransition.mk frStep initialState
    (by simp [frStep, registry, SplitAttacker.registry, SplitAttacker.attackerRules,
      defaultAttackerRules])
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

end Tamalean.Test.Semantics.FrStep
