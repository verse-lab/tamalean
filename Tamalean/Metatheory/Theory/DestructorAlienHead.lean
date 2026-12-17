module

public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theory.ACComposable

/-!
# L4: the alien-head law for the combined (builtin + destructors) carrier
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

variable (hc : R.Composable) (hd : D.DisjointFrom R)
include hc hd

/-- `hargwise` for the combined carrier: direct from the layer's certified gate. -/
theorem destrTop_argwise (g : TSig.FunSym) (hg : (!destrOpaque R D g) = false)
    (args : List (GTerm TSig)) :
    norm (destrTop R D) (.func g args) = .func g (args.map (norm (destrTop R D))) :=
  (destrTop_gated R D hc hd).argwise g (by simpa using hg) args

theorem withDestructors_opaque_occurs :
    NormOpaqueOccurs (RTheory.withDestructors R D hc hd).rNorm
      (fun f => !(RTheory.withDestructors R D hc hd).isOpaque f) :=
  destrTop_opaque_occurs R D hc hd

end Layer

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem withDestructors_theory_opaque_occurs
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R) :
    NormOpaqueOccurs (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm
      (fun f => !destrOpaque R D f) :=
  destrTop_opaque_occurs R D hc hd

theorem withDestructors_theory_argwise
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (g : Sig.FunSym) (hg : (!destrOpaque R D g) = false) (args : List Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func g args) =
      .func g (args.map (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm) :=
  destrTop_argwise R D hc hd g hg args

end Tamalean.Metatheory
