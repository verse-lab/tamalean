import Tamalean.Core.Normalized.FreshnessSound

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

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **Lineage step.**  `Lₚᵣₑᵥ` uniquely produced and the per-step cover
`linProduces Lₘ ≤ linConsumes Lₚᵣₑᵥ` give `Lₘ` uniquely produced:
`produced Lₘ ≤ consumed Lₚᵣₑᵥ ≤ produced Lₚᵣₑᵥ ≤ 1`. -/
theorem uniquelyProduced_link {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {Lprev Lm : GFact Sig} (htr : registry.DetailedTraces dt)
    (hprev : dt.produced Lprev ≤ 1)
    (hcov : ∀ ra ∈ dt, ra.linProduces Lm ≤ ra.linConsumes Lprev) :
    dt.produced Lm ≤ 1 := by
  have h1 := dt.produced_le_consumed_of_cover hcov
  have h2 := registry.consumed_le_produced htr Lprev
  omega

/-- **Validation (depth 2).**  The induction composes end-to-end from the real
`Fr` base: `Fr n → L₁ → L₂` with per-link covers yields `produced L₂ ≤ 1`. -/
example {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hwf : registry.frFromFresh) (hfu : dt.FreshUnique)
    (n : Sig.GTerm) {L1 L2 : GFact Sig}
    (h01 : ∀ ra ∈ dt, ra.linProduces L1 ≤ ra.linConsumes (GFact.Fr n))
    (h12 : ∀ ra ∈ dt, ra.linProduces L2 ≤ ra.linConsumes L1) :
    dt.produced L2 ≤ 1 :=
  uniquelyProduced_link htr
    (uniquelyProduced_link htr (produced_Fr_le_one hwf htr hfu n) h01) h12

end Tamalean.Core
