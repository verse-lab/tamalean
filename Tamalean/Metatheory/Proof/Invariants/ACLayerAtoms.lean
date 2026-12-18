module

import Tamalean.Metatheory.Proof.Invariants.TheoryExposureSound
import Tamalean.Metatheory.Theory.ACComposable
public import Tamalean.Metatheory.Theory.UnionNormalForm
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The AC engine never invents a layer atom

`RTheory.ofAC A` satisfies the layer-atom law (`LayerAtomsClosed`, with the layer
`!(RTheory.ofAC A).isOpaque`, i.e. the declared symbols), for every AC specification `A`.
The engine only rearranges: at an AC symbol it sorts the union of the two arguments' bags,
and at every other head it keeps the application.  None of that creates or
drops a layer atom, so every layer atom of the result is one of an argument.

This is the one fact about a theory that `TheoryExposure.exposureLaw_theoryOpen` needs, so every
builtin the AC engine provides gets its exposure law here (`ofAC_exposureLaw`): multiset
union, with or without a model's destructor equations.

A union has the converse too (`GTheory.UnionCarrier.unionExposure`): the normal form of `x ++ y`
exposes what the normal form of `x` or of `y` exposes, since its elements are theirs
(`GTheory.UnionCarrier.mem_bag`) and a term exposes exactly what its elements do where every
position of the union symbol is open (`exposes_iff_bag`).  That is the law by which the exposure
analysis (`ExposureCover`) follows the attacker's union deconstruction from its conclusion into
its premise.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.AC
open Tamalean.Engine Tamalean.Engine.AC

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

section Layer

variable {inT : TSig.FunSym → Bool}

omit [Destructors TSig] in
/-- Through a layer symbol, the layer atoms of a rebuilt spine are those of its base and of its
list. -/
theorem layerAtoms_rebuild {f : TSig.FunSym} (hf : inT f = true) :
    ∀ (es : List (GTerm TSig)) (base : GTerm TSig),
      layerAtoms inT (Spine.rebuild f base es) =
        layerAtoms inT base ++ es.flatMap (layerAtoms inT)
  | [], base => by simp
  | e :: es, base => by
      rw [Spine.rebuild_cons, layerAtoms_rebuild hf es, layerAtoms_func_in hf]
      simp

omit [Destructors TSig] in
/-- Through a layer symbol, a term's layer atoms are those of the elements of its bag. -/
theorem mem_layerAtoms_bag {f : TSig.FunSym} (hf : inT f = true) (t u : GTerm TSig) :
    u ∈ layerAtoms inT t ↔ ∃ x ∈ bag f t, u ∈ layerAtoms inT x := by
  conv => lhs; rw [← Spine.rebuild_spineOf f t]
  rw [layerAtoms_rebuild hf, List.mem_append, List.mem_flatMap]
  simp [bag]

omit [Destructors TSig] in
/-- **Through a layer symbol, AC normalization never invents a layer atom**: every layer atom of
its result is one of an argument. -/
theorem layerAtoms_acTop (A : ACSpec TSig) {f : TSig.FunSym} (hf : inT f = true)
    (args : List (GTerm TSig)) {u : GTerm TSig} (hu : u ∈ layerAtoms inT (acTop A f args)) :
    ∃ a ∈ args, u ∈ layerAtoms inT a := by
  cases hd : A.declFor f with
  | none =>
      rw [acTop_none A f args hd] at hu
      exact (mem_layerAtoms_func_in hf).mp hu
  | some d =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [b, e], _ =>
            obtain ⟨c, x, cs, hm, htop⟩ := acTop_ac A hd b e
            rw [htop, layerAtoms_rebuild hf] at hu
            -- every element of the rebuilt spine comes from one of the two bags
            have hbag' : ∀ y ∈ c :: x :: cs, y ∈ bag f b ++ bag f e := by
              intro y hy
              rw [← hm] at hy
              simpa using (Sorted.mem_insertAll (xs := bag f b ++ bag f e) (ys := [])).mp hy
            have hfrom : ∀ y ∈ c :: x :: cs, u ∈ layerAtoms inT y →
                ∃ a ∈ [b, e], u ∈ layerAtoms inT a := by
              intro y hy huy
              rcases List.mem_append.mp (hbag' y hy) with hyb | hye
              · exact ⟨b, by simp, (mem_layerAtoms_bag hf b u).mpr ⟨y, hyb, huy⟩⟩
              · exact ⟨e, by simp, (mem_layerAtoms_bag hf e u).mpr ⟨y, hye, huy⟩⟩
            rcases List.mem_append.mp hu with hu | hu
            · exact hfrom c (by simp) hu
            · obtain ⟨y, hy, huy⟩ := List.mem_flatMap.mp hu
              exact hfrom y (List.mem_cons_of_mem _ hy) huy
      · rw [acTop_len A f args hlen] at hu
        exact (mem_layerAtoms_func_in hf).mp hu

end Layer

/-- **The layer-atom law of every AC theory**, read with the theory's own gate: at a declared
symbol, every layer atom of the normalizing constructor's result is a layer atom of one of its
arguments. -/
theorem ofAC_layerAtomsClosed (A : ACSpec TSig) :
    LayerAtomsClosed (fun f => !(RTheory.ofAC A).isOpaque f) (RTheory.ofAC A).top :=
  fun _ hf args _ hu => layerAtoms_acTop A hf args hu

/-- **The exposure law of every AC theory with destructors `D`**, for the table
`theoryOpen (RTheory.ofAC A) D`: every argument of a declared symbol, and the positions the
destructor equations project through. -/
theorem ofAC_exposureLaw {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (A : ACSpec Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (RTheory.ofAC A).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC A)) :
    Exposure.ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd))
      (Exposure.theoryOpen (RTheory.ofAC A) D) :=
  Exposure.exposureLaw_theoryOpen (RTheory.ofAC A) D hc hd (ofAC_layerAtomsClosed A)

/-! ## The converse at a union -/

/-- **Where every position of `u` is open, a term exposes what its elements at `u` expose**
(`bag u`: its flattened arguments, or the term itself when it is no application of `u`). -/
theorem exposes_iff_bag {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {opn : Exposure.OpenTable Sig}
    {u : Sig.FunSym} (hopn : ∀ i k, opn u i k = true) (n : Nat) (t : Sig.GTerm) :
    Exposure.exposes opn (.fresh n) t = true ↔
      ∃ e ∈ bag u t, Exposure.exposes opn (.fresh n) e = true := by
  have hin : ∀ f, (fun f => decide (f = u)) f = true → ∀ i k, opn f i k = true := by
    intro f hf i k
    rw [decide_eq_true_eq] at hf
    subst hf
    exact hopn i k
  have hu : (fun f => decide (f = u)) u = true := by simp
  rw [Exposure.exposes_iff_layerAtoms hin t]
  constructor
  · rintro ⟨w, hw, hew⟩
    obtain ⟨x, hx, hwx⟩ := (mem_layerAtoms_bag hu t w).mp hw
    exact ⟨x, hx, (Exposure.exposes_iff_layerAtoms hin x).mpr ⟨w, hwx, hew⟩⟩
  · rintro ⟨x, hx, hex⟩
    obtain ⟨w, hw, hew⟩ := (Exposure.exposes_iff_layerAtoms hin x).mp hex
    exact ⟨w, (mem_layerAtoms_bag hu t w).mpr ⟨x, hx, hw⟩, hew⟩

end Tamalean.Metatheory.AC

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The converse of the exposure law at a union of the carrier**, for a table that opens every
position of the union symbol: the elements of the normal form of `x`, and of `y`, are elements
of the normal form of `u(x, y)`, so what one of the two exposes, the union exposes. -/
theorem GTheory.UnionCarrier.unionExposure {T : GTheory Sig} {u : Sig.FunSym}
    (hc : T.UnionCarrier u) {opn : Exposure.OpenTable Sig} (hopn : ∀ i k, opn u i k = true) :
    Exposure.UnionExposure T opn [u] := by
  intro v hv n x y h
  rw [List.mem_singleton] at hv
  subst hv
  rw [AC.exposes_iff_bag hopn]
  rcases h with h | h
  · obtain ⟨e, he, hee⟩ := (AC.exposes_iff_bag hopn n _).mp h
    exact ⟨e, (hc.mem_bag x y e).mpr (.inl he), hee⟩
  · obtain ⟨e, he, hee⟩ := (AC.exposes_iff_bag hopn n _).mp h
    exact ⟨e, (hc.mem_bag x y e).mpr (.inr he), hee⟩

end Tamalean.Engine
