import TamaleanCore.Theory.DestructorAlienHead
import TamaleanTheories.Xor.Composable
import TamaleanTheories.DHGroup.Composable

/-!
# Sanity: the alien-head law holds for every composable builtin, with no per-theory proof

`TamaleanCore.withDestructors_opaque_occurs` derives `NormOpaqueOccurs` for the combined
(builtin ⊎ destructors) carrier from nothing but `RTheory.Composable` and
`DestructorRules.DisjointFrom`.  These examples are the evidence: the AC builtin, xor and
Tamarin's full DH theory all get the law by instantiation, so it is a *core* theorem and
not a per-theory obligation.

This lives here, not in `TamaleanCore`, because the direction of the dependency is core →
theories: core keeps the engine only, and the theories are its clients.
-/

namespace TamaleanTheories.AlienHeadSanity

open TamaleanCore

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
    (hd : D.DisjointFrom (TamaleanTheories.Xor.xorTheory xr zr)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (TamaleanTheories.Xor.xorTheory xr zr) D
          (TamaleanTheories.Xor.xorTheory_composable xr zr) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (TamaleanTheories.Xor.xorTheory xr zr) D
            (TamaleanTheories.Xor.xorTheory_composable xr zr) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

/-- Tamarin's full DH theory plus the model's destructors. -/
example {TSig : GTermSignature} (S : TamaleanTheories.DHGroup.Symbols TSig)
    (D : DestructorRules TSig)
    (hd : D.DisjointFrom (TamaleanTheories.DHGroup.rtheory S)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (TamaleanTheories.DHGroup.rtheory S) D
          (TamaleanTheories.DHGroup.rtheory_composable S) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (TamaleanTheories.DHGroup.rtheory S) D
            (TamaleanTheories.DHGroup.rtheory_composable S) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

end TamaleanTheories.AlienHeadSanity
