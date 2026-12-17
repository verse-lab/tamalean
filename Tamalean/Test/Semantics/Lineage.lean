module

public import Tamalean.Metatheory.Proof.Uniqueness.Lineage
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Engine.Normalized.Freshness
import Tamalean.Metatheory

/-!
# Lineage: validation at depth 2

The induction of `Tamalean/Metatheory/Proof/Uniqueness/Lineage.lean` composes end to end from the real
`Fr` base.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.Lineage

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Validation (depth 2).**  The induction composes end-to-end from the real
`Fr` base: `Fr n → L₁ → L₂` with per-link covers yields `produced L₂ ≤ 1`. -/
example {registry : GRuleRegistry Sig} [RegistryCarrier registry] {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hwf : registry.frFromFresh) (hfu : dt.FreshUnique)
    (n : Sig.GTerm) {L1 L2 : GFact Sig}
    (h01 : ∀ ra ∈ dt, ra.linProduces L1 ≤ ra.linConsumes (GFact.Fr n))
    (h12 : ∀ ra ∈ dt, ra.linProduces L2 ≤ ra.linConsumes L1) :
    dt.produced L2 ≤ 1 :=
  uniquelyProduced_link htr
    (uniquelyProduced_link htr (produced_Fr_le_one hwf htr hfu n) h01) h12

end Tamalean.Test.Semantics.Lineage
