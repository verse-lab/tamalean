module

public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Test.Redundancy.GroundCriteria
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Test.Redundancy.GroundCriteria

/-!
# The criteria with normal deduction on models without theory symbols

`Builtin.deductionOrderFreshCriteria` (normal construction, normal deduction, pairing, the
merges, the commutative criterion, deconstruction before construction with fresh names) on two
models without theory symbols, with the theory that has none
(`RedundancyDeductionOrderFree.lean`): MinimalPSK, over free constructors, and `GroundSend`, a
model with `signing`, whose carrier is a ground layer over its destructors.  For each:

* the requirements, from checks the kernel decides once per model: the registry's shape, normal
  construction's check, the rules that read `KD`, no commutative symbol, the carrier's roots law,
  and what building a term from public names needs (`FreshNames.Construction`);
* the bundle keeps exactly the traces that meet pairing, the two merges, deconstruction before
  construction and fresh names (`Builtin.nonRedundant_iff_deductionOrderFresh_empty`);
* the bundle is the criteria the model declares (`{registry}Bundle`).
-/

public section

open Tamalean.Core

namespace Tamalean.Test.Redundancy.BundleFree

/-! ## MinimalPSK -/

namespace Minimal

open Tamalean.Examples.Minimal.MinimalPSK

/-- The requirements of deconstruction before construction with normal deduction, for the theory
without symbols: MinimalPSK's registry is the default attacker followed by its rules, it has
`coerce` and fresh names from `fr` alone, its carrier keeps argument-wise roots, its rules that
read `KD` are `coerce`, the equality check and destructions whose walks are closed, and its
carrier records no commutative symbol. -/
def order : DeductionOrder.Requirements registry [registryPairingHead] :=
  .ofEmpty _ ⟨axioms, [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive],
      [], ⟨rfl, by decide +kernel⟩⟩
    (by decide +kernel) registryDeconstructionFirst.roots (by decide +kernel) (by decide +kernel)

/-- The criteria with normal deduction for MinimalPSK. -/
def bundle : RedundancyCriteria registry :=
  Builtin.deductionOrderFreshCriteria registry [registryPairingHead] order
    (.ofConstruction registryFreshConstruction)

/-- They keep exactly the traces that meet pairing, the merges, deconstruction before
construction and fresh names. -/
example (dt : GDetailedTrace protocolSig) :
    bundle.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_deductionOrderFresh_empty (fun _ => rfl) rfl

/-- The bundle is what MinimalPSK declares. -/
example : HasRedundancyCriteria.criteria (registry := registry) = bundle := rfl

end Minimal

/-! ## A model with `signing` -/

namespace Signing

open Tamalean.Test.Redundancy.GroundCriteria.GroundSend

/-- The same requirements for `GroundSend`, whose carrier is a ground layer
(`verify(sign(m, k), m, pk(k)) = true`) over its destructors: the ground layer keeps argument-wise
roots, which deconstruction before construction already takes of the model. -/
def order : DeductionOrder.Requirements registry [registryPairingHead] :=
  .ofEmpty _ ⟨axioms, [Publish], [], ⟨rfl, by decide +kernel⟩⟩
    (by decide +kernel) registryDeconstructionFirst.roots (by decide +kernel) (by decide +kernel)

/-- The criteria with normal deduction for `GroundSend`. -/
def bundle : RedundancyCriteria registry :=
  Builtin.deductionOrderFreshCriteria registry [registryPairingHead] order
    (.ofConstruction registryFreshConstruction)

/-- They keep exactly the traces that meet pairing, the merges, deconstruction before
construction and fresh names, and are what `GroundSend` declares. -/
example (dt : GDetailedTrace protocolSig) :
    bundle.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_deductionOrderFresh_empty (fun _ => rfl) rfl

example : HasRedundancyCriteria.criteria (registry := registry) = bundle := rfl

end Signing

end Tamalean.Test.Redundancy.BundleFree
