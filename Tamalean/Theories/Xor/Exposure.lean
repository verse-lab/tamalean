module

import Tamalean.Theories.Xor.Atoms
import Tamalean.Core.Proof.Invariants.TheoryExposureSound
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Core.Theory.LayerAtomsSound
public import Tamalean.Theories.Xor.NormalizeSpec
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The exposure law for Tamarin's xor theory with a model's destructors

`Tamalean.Engine.Proof.Invariants.TheoryExposure` proves the exposure law for any certified theory with
destructors from the theory's layer-atom law.  For Tamarin's `xor` that law is
`xorTop_layerAtomsClosed` (the normal form keeps the summands of odd multiplicity, so it
cancels atoms and never adds one).  A model over xor gets its exposure law from here for
its carrier `GTheory.ofRTheory (RTheory.withDestructors (xorTheory xr zr) D …)` (the base
registry, for a model with ground equations), with the open table
`theoryOpen (xorTheory xr zr) D`: both arguments of `xor` (the 0-ary `zero` has none), and the
positions its destructor equations project through.
-/

public section

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Exposure

variable {Sig : GProtocolSignature} (xr zr : Sig.FunSym)

/-- The layer-atom law of `xorTheory`, read with the theory's own gate. -/
theorem xorTheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(xorTheory xr zr).isOpaque f) (xorTheory xr zr).top :=
  xorTop_layerAtomsClosed

/-- **The exposure law of Tamarin's xor theory with destructors `D`**, for the table
`theoryOpen (xorTheory xr zr) D`. -/
theorem exposureLaw_withDestructors (D : DestructorRules Sig.toGTermSignature)
    (hc : (xorTheory xr zr).Composable) (hd : D.DisjointFrom (xorTheory xr zr)) :
    PositionExposureLaw (GTheory.ofRTheory (RTheory.withDestructors (xorTheory xr zr) D hc hd))
      (theoryOpen (xorTheory xr zr) D) :=
  positionExposureLaw_theoryOpen (xorTheory xr zr) D hc hd (xorTheory_layerAtomsClosed xr zr)

end Tamalean.Theories.Xor
