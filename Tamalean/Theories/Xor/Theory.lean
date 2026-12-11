module

public import Tamalean.Theories.Xor.NormalizeSpec
import Tamalean.Core.Normalized.ModuloTheorySound
import Tamalean.Core.Theory.RTheoryFreshSound
public import Tamalean.Core.Theory.RTheorySound
public import Tamalean.Engine.Normalized.CarrierFaithful
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Core

/-!
# The xor theory carrier

`Tamalean.Theories.Xor.theory Sig xr zr` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `xorTheory xr zr`: `xr` associative-commutative, with unit `zr`
and nilpotence.  Unit and nilpotence break the strong freshness law, so the carrier is
not `freshSafe`.
-/

namespace Tamalean.Theories.Xor

/-- **The xor theory** over the binary symbol `xr` and the constant `zr`. -/
@[expose] def theory (Sig : GProtocolSignature) (xr zr : Sig.FunSym) : GTheory Sig :=
  GTheory.ofRTheory (xorTheory xr zr)

/-- xor, as a `ModuloTheory`: the xor equations. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig) (xr zr : Sig.FunSym) :
    ModuloTheory registry where
  equations := xorEqs xr zr

/-- The xor normalizer decides the xor equations. -/
theorem carrierFaithful (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] {xr zr : Sig.FunSym}
    (heq : ModuloTheory.equations registry = xorEqs xr zr)
    (hth : registry.theory = theory Sig xr zr) : CarrierFaithful registry :=
  .ofCarrier registry _ hth
    (by rw [heq]; exact fun s t => (GTheory.ofRTheory_termEq_iff (xorTheory xr zr) s t).symm)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Theories.Xor
