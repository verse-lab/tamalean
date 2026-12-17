module

import Tamalean.Metatheory.Normalized.FreshnessSound
public import Tamalean.Metatheory.Normalized.LinearitySound

/-!
# Lineage induction: uniqueness propagates up a linear-fact chain

The freshness base (`produced_Fr_le_one`) gives `produced (Fr n) ≤ 1`.  This
module adds the **inductive step** that walks that bound up a chain of linear
facts `Fr n = L₀ ⟶ L₁ ⟶ … ⟶ L_k`: if `Lₚᵣₑᵥ` is uniquely produced and every
step produces `Lₘ` no more often than it consumes `Lₚᵣₑᵥ`, then `Lₘ` is uniquely
produced too.  Chained from the `Fr` base, this yields `produced L_k ≤ 1` for the
linear fact the observed action consumes — the engine behind indirect
(`injective_agreement`-style) uniqueness.

This file proves the link/chain at the level of *ground* facts with the per-step
cover supplied as a hypothesis.  Deriving that per-step cover from a decidable
registry check (the `checkLineage` coverage, with the fresh meta threaded along
the chain) is the next step, sharing machinery with the action→premise bridge.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Lineage step.**  `Lₚᵣₑᵥ` uniquely produced and the per-step cover
`linProduces Lₘ ≤ linConsumes Lₚᵣₑᵥ` give `Lₘ` uniquely produced:
`produced Lₘ ≤ consumed Lₚᵣₑᵥ ≤ produced Lₚᵣₑᵥ ≤ 1`. -/
theorem uniquelyProduced_link {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {Lprev Lm : GFact Sig} (htr : registry.DetailedTraces dt)
    (hprev : dt.produced Lprev ≤ 1)
    (hcov : ∀ ra ∈ dt, ra.linProduces Lm ≤ ra.linConsumes Lprev) :
    dt.produced Lm ≤ 1 := by
  have h1 := dt.produced_le_consumed_of_cover hcov
  have h2 := registry.consumed_le_produced htr Lprev
  omega

end Tamalean.Metatheory
