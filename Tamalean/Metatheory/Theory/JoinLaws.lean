module

public import Tamalean.Metatheory.Theory.JoinSound
public import Tamalean.Metatheory.Theory.LocalSwap
public import Tamalean.Metatheory.Theory.LayerAtomsSound

/-!
# The laws of a union, from its components'

Two laws of a rewrite theory that later steps read, carried to a union of two disjoint theories
(`RTheory.join`) from each component's, with nothing proved per pair of theories:

* **the swap's theory law in local form** (`RTheory.LocalSwapAt`, `LocalSwap.lean`) and the
  union symbols (`RTheory.UnionAt`): a symbol keeps them in the union (`Join.localSwapAt_left`,
  `Join.unionAt_left` and their right-hand versions), so the union has `RTheory.SwapAtEach` when
  both components have it (`Join.swapAtEach`);
* **the layer-atom law** (`LayerAtomsClosed`, which normal construction and the origin of the
  attacker's knowledge read for the theory's symbols): a layer atom of the union is reached
  through either theory's symbols, so the union has the law when both components have it
  (`Join.layerAtomsClosed`).

The local form is what makes this possible: the union's normalizer agrees with each component at
that component's symbols, and that is all a law in local form asks.  Nothing in the search or the
frontend uses these theorems yet.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

namespace Join

variable {R₁ R₂ : RTheory TSig}

/-- **The local swap law of a symbol of the left component holds in the union.** -/
theorem localSwapAt_left (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    {f : TSig.FunSym} (h : R₁.LocalSwapAt f) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂).LocalSwapAt f := by
  intro N hN hT hI β hβ args hargs
  change ∀ t, Canon (joinTop R₁ R₂) (N t) at hN
  change ∀ g, joinOpaque R₁ R₂ g = false → ∀ args, N (.func g args) = joinTop R₁ R₂ g (args.map N)
    at hT
  change ∀ g, joinOpaque R₁ R₂ g = false → ∀ args, β (.func g args) = .func g (args.map β) at hβ
  refine h N (fun t => canon_join_left hd (hN t)) (fun g hg args => ?_) hI β
    (fun g hg => hβ g (by simp [joinOpaque, hg])) args hargs
  rw [hT g (by simp [joinOpaque, hg]), top_of_left R₁ R₂ hg]

/-- **The local swap law of a symbol of the right component holds in the union.** -/
theorem localSwapAt_right (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    {f : TSig.FunSym} (h : R₂.LocalSwapAt f) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂).LocalSwapAt f := by
  intro N hN hT hI β hβ args hargs
  change ∀ t, Canon (joinTop R₁ R₂) (N t) at hN
  change ∀ g, joinOpaque R₁ R₂ g = false → ∀ args, N (.func g args) = joinTop R₁ R₂ g (args.map N)
    at hT
  change ∀ g, joinOpaque R₁ R₂ g = false → ∀ args, β (.func g args) = .func g (args.map β) at hβ
  rw [top_comm R₁ R₂ hd] at hN hT
  rw [opaque_comm R₁ R₂] at hT hβ
  refine h N (fun t => canon_join_left (disjoint_comm R₁ R₂ hd) (hN t)) (fun g hg args => ?_) hI β
    (fun g hg => hβ g (by simp [joinOpaque, hg])) args hargs
  rw [hT g (by simp [joinOpaque, hg]), top_of_left R₂ R₁ hg]

/-- **A union symbol of a component is a union symbol of the union.** -/
theorem unionAt_left (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    {u : TSig.FunSym} (h : R₁.UnionAt u) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂).UnionAt u where
  decl := by
    obtain ⟨d, hdecl⟩ := h.decl
    show ∃ d, (acJoin R₁.ac R₂.ac (acHeads_ne hd)).declFor u = some d
    simp only [AC.ACSpec.declFor, acJoin, List.find?_append]
    simp only [AC.ACSpec.declFor] at hdecl
    rw [hdecl]
    exact ⟨d, rfl⟩
  inTheory := by show joinOpaque R₁ R₂ u = false; simp [joinOpaque, h.inTheory]
  top args := by
    show joinTop R₁ R₂ u args = AC.acTop (acJoin R₁.ac R₂.ac (acHeads_ne hd)) u args
    rw [top_of_left R₁ R₂ h.inTheory, h.top]
    refine acTop_congr ?_ args
    rw [acJoin_declFor_isSome]
    obtain ⟨d, hdecl⟩ := h.decl
    simp [hdecl]
  topCanon := by show TopCanon (joinTop R₁ R₂); exact topCanon hd hc₁ hc₂

/-- A union symbol of the right component is a union symbol of the union. -/
theorem unionAt_right (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    {u : TSig.FunSym} (h : R₂.UnionAt u) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂).UnionAt u where
  decl := by
    obtain ⟨d, hdecl⟩ := h.decl
    show ∃ d, (acJoin R₁.ac R₂.ac (acHeads_ne hd)).declFor u = some d
    have hnone : R₁.ac.declFor u = none := by
      cases h₁ : R₁.ac.declFor u with
      | none => rfl
      | some d₁ =>
          exfalso
          have hm := List.mem_of_find?_eq_some h₁
          have hh : d₁.head = u := by
            have := List.find?_some h₁
            simpa using this
          have := R₁.acInTheory d₁ hm
          rw [hh] at this
          rcases hd u with h' | h'
          · rw [this] at h'; cases h'
          · rw [h.inTheory] at h'; cases h'
    simp only [AC.ACSpec.declFor, acJoin, List.find?_append]
    simp only [AC.ACSpec.declFor] at hdecl hnone
    rw [hnone, hdecl]
    exact ⟨d, rfl⟩
  inTheory := by show joinOpaque R₁ R₂ u = false; simp [joinOpaque, h.inTheory]
  top args := by
    show joinTop R₁ R₂ u args = AC.acTop (acJoin R₁.ac R₂.ac (acHeads_ne hd)) u args
    have h₁ : R₁.isOpaque u = true := by
      rcases hd u with h' | h'
      · exact h'
      · rw [h.inTheory] at h'; cases h'
    rw [top_of_right R₁ R₂ h₁ h.inTheory, h.top]
    refine acTop_congr ?_ args
    rw [acJoin_declFor_isSome]
    obtain ⟨d, hdecl⟩ := h.decl
    simp [hdecl]
  topCanon := by show TopCanon (joinTop R₁ R₂); exact topCanon hd hc₁ hc₂

/-- **The swap laws of a union, from its components'.** -/
theorem swapAtEach (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    (h₁ : R₁.SwapAtEach) (h₂ : R₂.SwapAtEach) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂).SwapAtEach := by
  intro f hf
  change joinOpaque R₁ R₂ f = false at hf
  cases hf₁ : R₁.isOpaque f with
  | false =>
      rcases h₁ f hf₁ with h | h
      · exact .inl (localSwapAt_left hd hc₁ hc₂ h)
      · exact .inr (unionAt_left hd hc₁ hc₂ h)
  | true =>
      have hf₂ : R₂.isOpaque f = false := by simpa [joinOpaque, hf₁] using hf
      rcases h₂ f hf₂ with h | h
      · exact .inl (localSwapAt_right hd hc₁ hc₂ h)
      · exact .inr (unionAt_right hd hc₁ hc₂ h)

end Join

/-! ## The layer-atom law of a union

Normal construction reads it (`GTheory.LayerAtomsLaw`, through `RTheory.withDestructors_layerAtomsLaw`)
for the model's theory symbols.  For a union, those are both components' symbols: a layer atom of
the union is reached through either theory's symbols, so it is a layer atom, for the union, of a
layer atom for one component. -/

/-- Layer atoms over a larger layer are the larger layer's atoms of the smaller layer's atoms. -/
theorem mem_layerAtoms_split {in₁ inT : TSig.FunSym → Bool}
    (hle : ∀ f, in₁ f = true → inT f = true) :
    ∀ (t : GTerm TSig) {u : GTerm TSig},
      u ∈ layerAtoms inT t ↔ ∃ v ∈ layerAtoms in₁ t, u ∈ layerAtoms inT v
  | .fresh _, _ => by simp
  | .const _, _ => by simp
  | .func f args, u => by
      cases h₁ : in₁ f with
      | false => rw [layerAtoms_func_out h₁]; simp
      | true =>
          rw [mem_layerAtoms_func_in (hle f h₁)]
          constructor
          · rintro ⟨a, ha, hu⟩
            obtain ⟨v, hv, hvu⟩ := (mem_layerAtoms_split hle a).mp hu
            exact ⟨v, (mem_layerAtoms_func_in h₁).mpr ⟨a, ha, hv⟩, hvu⟩
          · rintro ⟨v, hv, hvu⟩
            obtain ⟨a, ha, hva⟩ := (mem_layerAtoms_func_in h₁).mp hv
            exact ⟨a, ha, (mem_layerAtoms_split hle a).mpr ⟨v, hva, hvu⟩⟩

namespace Join

variable {R₁ R₂ : RTheory TSig}

/-- At a symbol of the left component, the union's layer atoms come from the arguments'. -/
theorem layerAtomsClosed_left (h₁ : LayerAtomsClosed (fun f => !R₁.isOpaque f) R₁.top)
    {f : TSig.FunSym} (hf : R₁.isOpaque f = false) (args : List (GTerm TSig)) (u : GTerm TSig)
    (hu : u ∈ layerAtoms (fun f => !joinOpaque R₁ R₂ f) (joinTop R₁ R₂ f args)) :
    ∃ a ∈ args, u ∈ layerAtoms (fun f => !joinOpaque R₁ R₂ f) a := by
  have hle : ∀ g, (!R₁.isOpaque g) = true → (!joinOpaque R₁ R₂ g) = true := fun g hg => by
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hg
    simp [joinOpaque, hg]
  rw [top_of_left R₁ R₂ hf, mem_layerAtoms_split hle] at hu
  obtain ⟨v, hv, hvu⟩ := hu
  obtain ⟨a, ha, hva⟩ := h₁ f (by simp [hf]) args v hv
  exact ⟨a, ha, (mem_layerAtoms_split hle a).mpr ⟨v, hva, hvu⟩⟩

/-- **The union has the layer-atom law for its symbols**, from each component's. -/
theorem layerAtomsClosed (hd : R₁.Disjoint R₂)
    (h₁ : LayerAtomsClosed (fun f => !R₁.isOpaque f) R₁.top)
    (h₂ : LayerAtomsClosed (fun f => !R₂.isOpaque f) R₂.top) :
    LayerAtomsClosed (fun f => !joinOpaque R₁ R₂ f) (joinTop R₁ R₂) := by
  intro f hf args u hu
  cases hf₁ : R₁.isOpaque f with
  | false => exact layerAtomsClosed_left h₁ hf₁ args u hu
  | true =>
      have hf₂ : R₂.isOpaque f = false := by
        simp only [joinOpaque, hf₁, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
        exact hf
      rw [top_comm R₁ R₂ hd] at hu
      rw [opaque_comm R₁ R₂] at hu ⊢
      exact layerAtomsClosed_left h₂ hf₂ args u hu

end Join

end Tamalean.Metatheory
