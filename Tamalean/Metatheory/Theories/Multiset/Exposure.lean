module

import Tamalean.Metatheory.Theories.Multiset.NormalForm
import Tamalean.Metatheory.Proof.Invariants.ACLayerAtoms
import Tamalean.Metatheory.Proof.Invariants.ExposureCoverSound
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Metatheory.Theory.UnionNormalForm
public import Tamalean.Metatheory.Theories.Multiset.Attacker
import Tamalean.Metatheory.Proof.Invariants.TheoryExposureSound
public import Mathlib.Data.List.GetD

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The exposure laws of the multiset theory with a model's destructors

The exposure analysis (`Tamalean.Engine.Proof.Invariants.ExposureCover`) derives where an honest
fresh name can reach the attacker from the rules, given which argument positions expose and two
laws of the carrier.  For the multiset theory with a model's equations, the carrier
`GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC (AC.acSpec₁ mun)) D …)` (the layer `D`
of its destructor equations, and of its ground equations for a model with them), both hold for
the table `theoryOpen (RTheory.ofAC (AC.acSpec₁ mun)) D`: both arguments of the union, and the
positions the destructor equations project through.

* `exposureLaw_withDestructors`: normalizing an application exposes a name only if a normalized
  argument does (`ExposureLaw`).  The AC engine only rearranges the elements of its arguments
  (`AC.ofAC_exposureLaw`).
* `unionExposure`: conversely, the normal form of `x ++ y` exposes what the normal form of `x`
  or of `y` exposes (`UnionExposure`), since its elements are theirs
  (`GTheory.UnionCarrier.mem_bag`).  That is the law by which the analysis follows Tamarin's
  `d_union`, `[KD(x ++ y)] --> [KD(x)]`, from its conclusion into its premise.  It is what a
  union has and a symbol with cancellation has not: `x ⊕ y` need not expose what `x` exposes.

The frontend registers the analysis's result as the default sources of a model under
`builtins: multiset` from these two, and from the law at the heads the analysis reads as
argument-wise, which holds for every theory with a layer of equations
(`Exposure.argwiseExposure_groundArgwise`).
-/

namespace Tamalean.Metatheory.Theories.Multiset
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Multiset

open Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (mun : Sig.FunSym)

/-- **The exposure law of the multiset theory with the equations `D`**, for the table
`theoryOpen (RTheory.ofAC (AC.acSpec₁ mun)) D`. -/
theorem exposureLaw_withDestructors (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC (AC.acSpec₁ mun)).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC (AC.acSpec₁ mun))) :
    ExposureLaw
      (GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC (AC.acSpec₁ mun)) D hc hd))
      (theoryOpen (RTheory.ofAC (AC.acSpec₁ mun)) D) :=
  AC.ofAC_exposureLaw _ D hc hd

/-- **The converse at the union**, for every carrier of which `mun` is a union and the same
table: a multiset exposes what a sub-multiset exposes. -/
theorem unionExposure {mun : Sig.FunSym} {T : GTheory Sig} (hc : T.UnionCarrier mun)
    (D : DestructorRules Sig.toGTermSignature) :
    UnionExposure T (theoryOpen (RTheory.ofAC (AC.acSpec₁ mun)) D) (unions mun) :=
  hc.unionExposure fun i k => theoryOpen_of_inTheory _ D (unionAt mun).inTheory i k

end Tamalean.Metatheory.Theories.Multiset
