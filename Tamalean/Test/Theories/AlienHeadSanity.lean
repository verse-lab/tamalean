module

public import Tamalean.Metatheory.Theory.DestructorAlienHead
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.Xor.Composable
public import Tamalean.Metatheory.Theories.DHGroup.Composable
import Tamalean.Metatheory.Theory.ACComposable
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theories

/-!
# Sanity: the alien-head law holds for every composable builtin, with no per-theory proof

`Tamalean.Metatheory.withDestructors_opaque_occurs` derives `NormOpaqueOccurs` for the combined
(builtin ⊎ destructors) carrier from nothing but `RTheory.Composable` and
`DestructorRules.DisjointFrom`.  These examples are the evidence: the AC builtin, xor,
Tamarin's full DH theory and the module over the exponent ring all get the law by
instantiation, so it is a *core* theorem and not a per-theory obligation.

This lives here, not in `Tamalean.Metatheory`, because the direction of the dependency is core →
theories: core keeps the engine only, and the theories are its clients.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.AlienHeadSanity

open Tamalean.Metatheory Tamalean.Engine

/-- Any AC builtin (including the free theory, `ACSpec.empty`) plus the model's
destructors. -/
example {TSig : GTermSignature} (A : AC.ACSpec TSig) (D : DestructorRules TSig)
    (hd : D.DisjointFrom (RTheory.ofAC A)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (RTheory.ofAC A) D (AC.ofAC_composable A) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (RTheory.ofAC A) D (AC.ofAC_composable A) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

/-- xor plus the model's destructors. -/
example {TSig : GTermSignature} (xr zr : TSig.FunSym) (D : DestructorRules TSig)
    (hd : D.DisjointFrom (Tamalean.Metatheory.Theories.Xor.rtheory xr zr)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (Tamalean.Metatheory.Theories.Xor.rtheory xr zr) D
          (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (Tamalean.Metatheory.Theories.Xor.rtheory xr zr) D
            (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

/-- Tamarin's full DH theory plus the model's destructors. -/
example {TSig : GTermSignature} (S : Tamalean.Engine.Theories.DHGroup.Symbols TSig)
    (D : DestructorRules TSig)
    (hd : D.DisjointFrom (Tamalean.Metatheory.Theories.DHGroup.rtheory S)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (Tamalean.Metatheory.Theories.DHGroup.rtheory S) D
          (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable S) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (Tamalean.Metatheory.Theories.DHGroup.rtheory S) D
            (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable S) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

open Tamalean.Metatheory.Theories (NormalizedEquationalTheory) in
/-- The module over the exponent ring plus the model's destructors. -/
example {TSig : GTermSignature} (S : Tamalean.Engine.Theories.DHModule.Symbols TSig)
    (D : DestructorRules TSig)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
          (NormalizedEquationalTheory.composable S) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
            (NormalizedEquationalTheory.composable S) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

end Tamalean.Test.Theories.AlienHeadSanity
