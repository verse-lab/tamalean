module

public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
import Tamalean.Metatheory.Normalized.ModuloTheorySound
import Tamalean.Metatheory.Theory.RTheoryFreshSound
public import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The xor theory carrier

`Tamalean.Metatheory.Theories.Xor.theory Sig xr zr` is the engine's rewrite-modulo-AC carrier
`GTheory.ofRTheory` at `rtheory xr zr`: `xr` associative-commutative, with unit `zr`
and nilpotence.  Unit and nilpotence break the strong freshness law, so the carrier is
not `freshSafe`.
-/

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

/-- **The xor theory** over the binary symbol `xr` and the constant `zr`. -/
@[expose] def theory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (xr zr : Sig.FunSym) : GTheory Sig :=
  GTheory.ofRTheory (rtheory xr zr)

/-- xor, as a `ModuloTheory`: the xor equations. -/
@[instance_reducible] def moduloTheory {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig) (xr zr : Sig.FunSym) :
    ModuloTheory registry where
  equations := xorEqs xr zr

/-- The xor normalizer decides the xor equations. -/
theorem lawfulCarrier {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] {xr zr : Sig.FunSym}
    (heq : ModuloTheory.equations registry = xorEqs xr zr)
    (hth : registry.theory = theory Sig xr zr) : LawfulCarrier registry :=
  .ofCarrier registry _ hth
    (by rw [heq]; exact fun s t => (GTheory.ofRTheory_termEq_iff (rtheory xr zr) s t).symm)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Metatheory.Theories.Xor
