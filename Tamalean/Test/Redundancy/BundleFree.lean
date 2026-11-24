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

* the requirements, from checks the kernel decides once per model: the registry's shape, the
  rules that read `KD`, no commutative symbol, and the requirements of deconstruction before
  construction and of fresh names the frontend declares for the model;
* the bundle keeps exactly the traces that meet pairing, the two merges, deconstruction before
  construction and fresh names (`Builtin.nonRedundant_iff_deductionOrderFresh_empty`): the
  criteria the model declares today (`Builtin.criteria` with fresh names and deconstruction
  before construction).
-/

public section

open Tamalean.Core

namespace Tamalean.Test.Redundancy.BundleFree

/-! ## MinimalPSK -/

namespace Minimal

open Tamalean.Examples.Minimal.MinimalPSK

/-- The requirements of deconstruction before construction with normal deduction, for the theory
without symbols: MinimalPSK's registry is the default attacker followed by its rules, its rules
that read `KD` are `coerce`, the equality check and destructions whose walks are closed, its
carrier records no commutative symbol, and it passes the requirements of deconstruction before
construction. -/
def order : DeductionOrder.Requirements registry [registryPairingHead] :=
  .ofEmpty _ ⟨axioms, [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive],
      [], ⟨rfl, by decide +kernel⟩⟩
    registryDeconstructionFirst (by decide +kernel) (by decide +kernel)

/-- The criteria with normal deduction for MinimalPSK. -/
def bundle : RedundancyCriteria registry :=
  Builtin.deductionOrderFreshCriteria registry [registryPairingHead] order
    (.ofFreshNames registryFreshNames)

/-- They keep exactly the traces that meet pairing, the merges, deconstruction before
construction and fresh names… -/
example (dt : GDetailedTrace protocolSig) :
    bundle.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_deductionOrderFresh_empty (fun _ => rfl) rfl

/-- …which are the traces of the criteria MinimalPSK declares. -/
example (dt : GDetailedTrace protocolSig) :
    bundle.NonRedundant dt ↔ (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt :=
  (Builtin.nonRedundant_iff_deductionOrderFresh_empty (fun _ => rfl) rfl).trans <| by
    show _ ↔ (Builtin.criteria registry [registryPairingHead] (some registryFreshNames)
      (some registryDeconstructionFirst)).NonRedundant dt
    rw [Builtin.nonRedundant_iff_order]
    tauto

end Minimal

/-! ## A model with `signing` -/

namespace Signing

open Tamalean.Test.Redundancy.GroundCriteria.GroundSend

/-- The same requirements for `GroundSend`, whose carrier is a ground layer
(`verify(sign(m, k), m, pk(k)) = true`) over its destructors: the ground layer keeps argument-wise
roots, which deconstruction before construction already takes of the model. -/
def order : DeductionOrder.Requirements registry [registryPairingHead] :=
  .ofEmpty _ ⟨axioms, [Publish], [], ⟨rfl, by decide +kernel⟩⟩
    registryDeconstructionFirst (by decide +kernel) (by decide +kernel)

/-- The criteria with normal deduction for `GroundSend`. -/
def bundle : RedundancyCriteria registry :=
  Builtin.deductionOrderFreshCriteria registry [registryPairingHead] order
    (.ofFreshNames registryFreshNames)

/-- They keep exactly the traces of the criteria `GroundSend` declares. -/
example (dt : GDetailedTrace protocolSig) :
    bundle.NonRedundant dt ↔ (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt :=
  (Builtin.nonRedundant_iff_deductionOrderFresh_empty (fun _ => rfl) rfl).trans <| by
    show _ ↔ (Builtin.criteria registry [registryPairingHead] (some registryFreshNames)
      (some registryDeconstructionFirst)).NonRedundant dt
    rw [Builtin.nonRedundant_iff_order]
    tauto

end Signing

end Tamalean.Test.Redundancy.BundleFree
