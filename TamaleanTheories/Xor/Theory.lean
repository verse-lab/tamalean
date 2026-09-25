import TamaleanTheories.Xor.NormalizeSpec
import TamaleanCore.ModuloTheory

open TamaleanCore

/-!
# The xor theory carrier

`TamaleanTheories.Xor.theory Sig xr zr` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `xorTheory xr zr`: `xr` associative-commutative, with unit `zr`
and nilpotence.  Unit and nilpotence break the strong freshness law, so the carrier is
not `freshSafe`.
-/

namespace TamaleanTheories.Xor

/-- **The xor theory** over the binary symbol `xr` and the constant `zr`. -/
def theory (Sig : GProtocolSignature) (xr zr : Sig.FunSym) : GTheory Sig :=
  GTheory.ofRTheory (xorTheory xr zr)


/-- xor, as a `ModuloTheory`. -/
def moduloTheory (registry : GRuleRegistry Sig) {xr zr : Sig.FunSym}
    (hth : registry.theory = theory Sig xr zr) : ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (xorEqs xr zr) _ hth
    (fun s t => (GTheory.ofRTheory_termEq_iff (xorTheory xr zr) s t).symm)
    (fun _ => rfl) (fun _ => rfl)

end TamaleanTheories.Xor
