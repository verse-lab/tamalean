module

public import Tamalean.Theories.Xor.NormalizeSpec
public import Tamalean.Core.Normalized.ModuloTheorySound
public import Tamalean.Core.Theory.RTheoryFreshSound

@[expose] public section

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
def theory (Sig : GProtocolSignature) (xr zr : Sig.FunSym) : GTheory Sig :=
  GTheory.ofRTheory (xorTheory xr zr)

/-- xor, as a `ModuloTheory`. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig) {xr zr : Sig.FunSym}
    (hth : registry.theory = theory Sig xr zr) : ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (xorEqs xr zr) _ hth
    (fun s t => (GTheory.ofRTheory_termEq_iff (xorTheory xr zr) s t).symm)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Theories.Xor
