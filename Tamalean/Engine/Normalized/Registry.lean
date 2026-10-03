import Tamalean.Engine.Theory.Theory
import Tamalean.Engine.Syntax.Rule

/-!
# The registry

A protocol is its `GRuleRegistry`: the list of its rules (`GLawfulProtocolRule`,
`Rule.lean`) and the equational theory its forward semantics normalizes with (`GTheory`,
`Theory.lean`).  The theory-aware reading of a rule's side conditions,
`GTermCondition.evalT`, needs the theory, so it lives here as well.

The proofs about these definitions are in `RegistrySound.lean`.
-/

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

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

def names (registry : GRuleRegistry Sig) : List String :=
  registry.rules.map (·.name)

end GRuleRegistry

end Tamalean.Core
