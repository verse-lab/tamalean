module

public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Test.Redundancy.GroundCriteria
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Test.Redundancy.GroundCriteria

/-!
# The criteria with normal deduction on models without theory symbols

`Builtin.criteria` (normal construction, normal deduction, pairing, the
merges, the commutative criterion, deconstruction before construction with fresh names) on two
models without theory symbols, with the theory that has none
(`RedundancyDeductionOrderFree.lean`): MinimalPSK, over free constructors, and `GroundSend`, a
model with `signing`, whose carrier has its ground equation in the layer of its destructors.  For each:

* the requirements, from checks the kernel decides once per model: the registry's shape, normal
  construction's check, the rules that read `KD`, no commutative symbol, the carrier's roots law,
  and what building a term from public names needs (`FreshNames.Construction`);
* the built-in criteria keep exactly the traces that meet pairing, the two merges, deconstruction before
  construction and fresh names (`Builtin.nonRedundant_iff_empty`);
* the built-in criteria are the criteria the model declares (`{registry}DeductionOrder`).
-/

public section

open Tamalean.Core
open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Redundancy.BuiltinWithoutTheory

/-! ## MinimalPSK -/

namespace Minimal

open Tamalean.Examples.Minimal.MinimalPSK

/-- The requirements of deconstruction before construction with normal deduction, for the theory
without symbols: MinimalPSK's registry is the default attacker followed by its rules, it has
`coerce` and fresh names from `fr` alone, its carrier keeps argument-wise roots, its rules that
read `KD` are `coerce`, the equality check and destructions whose walks are closed, and its
carrier records no commutative symbol; with the table of heads that opens every position, since
every deconstruction rule concludes an open subterm (`chainSubtermsB`), as the frontend gives it. -/
def order : DeductionOrder.Requirements registry [registryPairingHead] :=
  (DeductionOrder.Requirements.ofEmpty _
      ⟨axioms, [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive],
        [], ⟨rfl, by decide +kernel⟩⟩
      (by decide +kernel) registryDeconstructionFirst.roots (by decide +kernel)
      (by decide +kernel)).withChains (.ofSubterms (by decide +kernel))

/-- The criteria with normal deduction for MinimalPSK. -/
def builtin : RedundancyCriteria registry :=
  Builtin.criteria registry [registryPairingHead] order
    (.ofConstruction registryFreshConstruction)

/-- They keep exactly the traces that meet pairing, the merges, deconstruction before
construction and fresh names. -/
example (dt : GDetailedTrace protocolSig) :
    builtin.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl

/-- The built-in criteria are what MinimalPSK declares. -/
example : HasRedundancyCriteria.criteria (registry := registry) = builtin := rfl

end Minimal

/-! ## A model with `signing` -/

namespace Signing

open Tamalean.Test.Redundancy.GroundCriteria.GroundSend

/-- The same requirements for `GroundSend`, whose carrier has a ground equation
(`verify(sign(m, k), m, pk(k)) = true`) in the layer of its destructors: the layer keeps argument-wise
roots, which deconstruction before construction already takes of the model. -/
def order : DeductionOrder.Requirements registry [registryPairingHead] :=
  (DeductionOrder.Requirements.ofEmpty _ ⟨axioms, [Publish], [], ⟨rfl, by decide +kernel⟩⟩
      (by decide +kernel) registryDeconstructionFirst.roots (by decide +kernel)
      (by decide +kernel)).withChains (.ofSubterms (by decide +kernel))

/-- The criteria with normal deduction for `GroundSend`. -/
def builtin : RedundancyCriteria registry :=
  Builtin.criteria registry [registryPairingHead] order
    (.ofConstruction registryFreshConstruction)

/-- They keep exactly the traces that meet pairing, the merges, deconstruction before
construction and fresh names, and are what `GroundSend` declares. -/
example (dt : GDetailedTrace protocolSig) :
    builtin.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl

example : HasRedundancyCriteria.criteria (registry := registry) = builtin := rfl

end Signing

end Tamalean.Test.Redundancy.BuiltinWithoutTheory
