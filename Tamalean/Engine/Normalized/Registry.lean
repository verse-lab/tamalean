module

public import Tamalean.Engine.Theory.Theory
public import Tamalean.Engine.Syntax.Rule

/-!
# The registry

A protocol is its `GRuleRegistry`: the list of its rules (`GLawfulProtocolRule`,
`Rule.lean`) and the equational theory its forward semantics normalizes with (`GTheory`,
`Theory.lean`).  The theory-aware reading of a rule's side conditions,
`GTermCondition.evalT`, needs the theory, so it lives here as well.

The proofs about these definitions are in `RegistrySound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

-- ============================================================================
-- The registry
-- ============================================================================

/-- The protocol author supplies this registry explicitly: the value-level list
of rules that constitute the protocol, typically the framework's
`defaultAttackerRules` prepended to the protocol-specific rules.  The forward
semantics and the backward-search lookups are both derived from it. -/
structure GRuleRegistry (Sig : GProtocolSignature) where
  rules : List (GLawfulProtocolRule Sig)
  /-- The equational theory used by the forward semantics.  The identity
  carrier is a default, so existing free-algebra registries remain
  definitionally unchanged. -/
  theory : GTheory Sig := GTheory.free Sig
  /-- **Every rule is constructor-only**, as the flag the checker's gates read (`groundedB`): no
  rule applies a destructor symbol (`GProtocolRule.constructorOnly`), which rule validity asks of
  protocol rules alone.  It defaults to the check itself (`constructorOnlyB`), which a gate then
  evaluates in every proof; a generated model sets it to `true` and proves it once, where the
  model is defined. -/
  constructorOnly : Bool := rules.all (·.rule.constructorOnly)
  constructorOnly_sound : constructorOnly = true →
      ∀ lr ∈ rules, lr.rule.constructorOnly = true := by
    first
      | exact fun h => List.all_eq_true.mp h
      | decide

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

def names (registry : GRuleRegistry Sig) : List String :=
  registry.rules.map (·.name)

/-- **Every rule of the registry is constructor-only**: no rule applies a destructor symbol, in
any pattern (`GProtocolRule.constructorOnly`).  Rule validity asks it of protocol rules only
(`GProtocolRule.valid`); for a whole registry it is this check.  The invariants that every term of
a trace is destructor-free (`DestructorFree.lean`) and well-formed (`WellFormed.lean`) rest on it,
through `GRuleRegistry.Grounded`, which includes it.  A registry the frontend generates passes it
(`GRuleRegistry.constructorOnly_of_default`), and records so in its flag (`constructorOnly`). -/
def constructorOnlyB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all (·.rule.constructorOnly)

/-- **The side conditions of every rule of the registry are constructor-only**
(`GTermCondition.constructorOnly`), which `constructorOnlyB` does not ask.  A side condition is
the sort of a parameter (`~x`, `$x`), so every rule the frontend generates passes.  With
`constructorOnlyB`, no pattern of a rule applies a destructor: what the completeness statements
ask of a model (`Refutation.Search.SolvedCheckFragment`). -/
def sidesConstructorOnlyB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.sideConditions.all GTermCondition.constructorOnly

/-- **No rule of the registry concludes `K`**, the textbook attacker's knowledge fact (`GFact.K`,
`GProtocolRule.noKB`).  Then no state of its traces holds a `K` fact, over normal forms
(`GRuleRegistry.noK_of_reachable`) and modulo the equations (`GRuleRegistry.qNoK_of_reachable`).
Every registry below the textbook attacker passes: a protocol rule concludes only `Out` and
protocol facts, and neither the default attacker nor the construction rules for destructors
conclude `K` (`GRuleRegistry.noKB_of_default`, `GRuleRegistry.noKB_withDestructorConstructions`).
Tamarin's implementation has no fact `K` at all (`FactTag`,
`lib/theory/src/Theory/Model/Fact.hs`:137-148). -/
def noKB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all (·.rule.noKB)

end GRuleRegistry

end Tamalean.Core
