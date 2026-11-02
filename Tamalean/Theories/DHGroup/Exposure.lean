module

import Tamalean.Theories.DHGroup.Atoms
import Tamalean.Core.Proof.Invariants.TheoryExposureSound
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Core.Theory.DestructorLayerSound
public import Tamalean.Theories.DHGroup.NormalizeSpec
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The exposure law for Tamarin's DH theory with a model's destructors

`Tamalean.Engine.Proof.Invariants.TheoryExposure` proves the exposure law for any certified theory with
destructors from the theory's layer-atom law.  For Tamarin's `diffie-hellman` that law is
`top_layerAtomsClosed`.  A model over DH gets its exposure law from here for its carrier
`GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D …)` (the base registry, for a model
with ground equations), with the open table `theoryOpen (rtheory S) D`: every argument of
`exp`, `mult`, `inv` (the 0-ary `one` and `DH-neutral` have none), and the positions its
destructor equations project through.
-/

public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Exposure

variable {Sig : GProtocolSignature} (S : Symbols Sig.toGTermSignature)

/-- **The exposure law of Tamarin's DH theory with destructors `D`**, for the table
`theoryOpen (rtheory S) D`. -/
theorem exposureLaw_withDestructors (D : DestructorRules Sig.toGTermSignature)
    (hc : (rtheory S).Composable) (hd : D.DisjointFrom (rtheory S)) :
    ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D hc hd))
      (theoryOpen (rtheory S) D) :=
  exposureLaw_theoryOpen (rtheory S) D hc hd (rtheory_layerAtomsClosed S)

end Tamalean.Theories.DHGroup
