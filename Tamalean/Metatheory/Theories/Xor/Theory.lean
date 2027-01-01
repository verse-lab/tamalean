module

public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
import Tamalean.Metatheory.Theory.RTheoryFreshSound
public import Tamalean.Metatheory.Theory.RTheorySound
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

end Tamalean.Metatheory.Theories.Xor
