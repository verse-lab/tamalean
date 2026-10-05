import TamaleanCore.Proof.Invariants.TheoryExposureSound
import TamaleanCore.Theory.ACComposable

/-!
# The AC engine never invents a layer atom

`RTheory.ofAC A` satisfies the layer-atom law (`LayerAtomsClosed`, with the layer
`!(RTheory.ofAC A).isOpaque`, i.e. the declared symbols), for every AC specification `A`.
The engine only rearranges: at a tower symbol it flattens the base's spine and inserts the new
exponent in sorted position (`Spine.canonTop`), at an AC symbol it sorts the union of the two
arguments' bags, and at every other head it keeps the application.  None of that creates or
drops a layer atom, so every layer atom of the result is one of an argument.

This is the one fact about a theory that `TheoryExposure.exposureLaw_theoryOpen` needs, so every
builtin the AC engine provides gets its exposure law here (`ofAC_exposureLaw`): the
exponent-commutation fragment and multiset union, with or without a model's destructor
equations.
-/

namespace TamaleanCore.AC

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

section Layer

variable {inT : TSig.FunSym → Bool}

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

/-- Through a layer symbol, a term's layer atoms are those of the elements of its bag. -/
theorem mem_layerAtoms_bag {f : TSig.FunSym} (hf : inT f = true) (t u : GTerm TSig) :
    u ∈ layerAtoms inT t ↔ ∃ x ∈ bag f t, u ∈ layerAtoms inT x := by
  conv => lhs; rw [← Spine.rebuild_spineOf f t]
  rw [layerAtoms_rebuild hf, List.mem_append, List.mem_flatMap]
  simp [bag]

end Layer

/-- **The layer-atom law of every AC theory**, read with the theory's own gate: at a declared
symbol, every layer atom of the normalizing constructor's result is a layer atom of one of its
arguments. -/
theorem ofAC_layerAtomsClosed (A : ACSpec TSig) :
    LayerAtomsClosed (fun f => !(RTheory.ofAC A).isOpaque f) (RTheory.ofAC A).top := by
  intro f hf args u hu
  have hf' : (A.declFor f).isNone = false := by simpa [RTheory.ofAC] using hf
  obtain ⟨d, hd⟩ : ∃ d, A.declFor f = some d := by
    cases h : A.declFor f with
    | none => rw [h] at hf'; cases hf'
    | some d => exact ⟨d, rfl⟩
  change u ∈ layerAtoms _ (acTop A f args) at hu
  by_cases hlen : args.length = 2
  · match args, hlen with
    | [b, e], _ =>
        cases hbag : d.baseInBag with
        | false =>
            rw [acTop_dh A hd hbag, Spine.canonTop_exp, layerAtoms_rebuild hf,
              List.mem_append, List.mem_flatMap] at hu
            rcases hu with hu | ⟨x, hx, hux⟩
            · exact ⟨b, by simp, (mem_layerAtoms_bag hf b u).mpr ⟨_, by simp [bag], hu⟩⟩
            · rcases Sorted.mem_sortedInsert.mp hx with rfl | hx
              · exact ⟨x, by simp, hux⟩
              · exact ⟨b, by simp,
                  (mem_layerAtoms_bag hf b u).mpr ⟨x, by simp [bag, hx], hux⟩⟩
        | true =>
            obtain ⟨c, x, cs, hm, htop⟩ := acTop_ac A hd hbag b e
            rw [htop, layerAtoms_rebuild hf] at hu
            -- every element of the rebuilt spine comes from one of the two bags
            have hbag' : ∀ y ∈ c :: x :: cs, y ∈ bag f b ++ bag f e := by
              intro y hy
              rw [← hm] at hy
              simpa using (Sorted.mem_insertAll (xs := bag f b ++ bag f e) (ys := [])).mp hy
            have hfrom : ∀ y ∈ c :: x :: cs,
                u ∈ layerAtoms (fun f => !(RTheory.ofAC A).isOpaque f) y →
                ∃ a ∈ [b, e], u ∈ layerAtoms (fun f => !(RTheory.ofAC A).isOpaque f) a := by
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

/-- **The exposure law of every AC theory with destructors `D`**, for the table
`theoryOpen (RTheory.ofAC A) D`: every argument of a declared symbol, and the positions the
destructor equations project through. -/
theorem ofAC_exposureLaw {Sig : GProtocolSignature} (A : ACSpec Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (RTheory.ofAC A).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC A)) :
    Exposure.ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd))
      (Exposure.theoryOpen (RTheory.ofAC A) D) :=
  Exposure.exposureLaw_theoryOpen (RTheory.ofAC A) D hc hd (ofAC_layerAtomsClosed A)

end TamaleanCore.AC
