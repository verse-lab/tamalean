import Tamalean.Theories.Xor.NormalizeSpec
import Tamalean.Core.Normalized.ModuloTheorySound
import Tamalean.Core.Theory.RTheoryFreshSound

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

/-- Not vacuous: xor's unit and nilpotence rules are rejected by the freshness test
`Equations.noFreshCollapse` (`Tamalean/Engine/Theory/RTheoryFresh.lean`), so `xorTheory` keeps the weak
freshness law and `GTheory.ofRTheory`. -/
example {TSig : GTermSignature} (xr zr : TSig.FunSym) :
    (xorTheory xr zr).rules.noFreshCollapse = false := rfl

end Tamalean.Theories.Xor
