module

import Tamalean.Metatheory.Theories.Xor.Atoms
import Tamalean.Metatheory.Proof.Invariants.TheoryExposureSound
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The exposure law for Tamarin's xor theory with a model's destructors

`Tamalean.Engine.Proof.Invariants.TheoryExposure` proves the exposure law for any certified theory with
destructors from the theory's layer-atom law.  For Tamarin's `xor` that law is its table's
(`rtheory_layerAtomsClosed`; the normal form keeps the summands of odd multiplicity, so it
cancels atoms and never adds one).  A model over xor gets its exposure law from here for
its carrier `GTheory.ofRTheory (RTheory.withDestructors (rtheory xr zr) D …)` (the base
registry, for a model with ground equations), with the open table
`theoryOpen (rtheory xr zr) D`: both arguments of `xor` (the 0-ary `zero` has none), and the
positions its destructor equations project through.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (xr zr : Sig.FunSym)

/-- The layer-atom law of `rtheory`, read with the theory's own gate. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory xr zr).isOpaque f) (rtheory xr zr).top :=
  SymbolNormalizer.layerAtomsClosed (laws xr zr)

/-- **The exposure law of Tamarin's xor theory with destructors `D`**, for the table
`theoryOpen (rtheory xr zr) D`. -/
theorem exposureLaw_withDestructors (D : DestructorRules Sig.toGTermSignature)
    (hc : (rtheory xr zr).Composable) (hd : D.DisjointFrom (rtheory xr zr)) :
    ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors (rtheory xr zr) D hc hd))
      (theoryOpen (rtheory xr zr) D) :=
  exposureLaw_theoryOpen (rtheory xr zr) D hc hd (rtheory_layerAtomsClosed xr zr)

end Tamalean.Metatheory.Theories.Xor
