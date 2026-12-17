module

import Tamalean.Metatheory.Theories.Xor.Theory
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theory.SpineSubterm
public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
import Tamalean.Metatheory.Theory.BagCountSound
public import Mathlib.Data.Finset.Basic

/-!
# xor is composable

`rtheory xr zr` satisfies the destructor layer's `Composable` obligations, so
`builtins: xor` combines with a model's own destructor equations.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Spec.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-- xor's own `Canon` is the generic one at `xorTop`. -/
theorem canon_iff : ∀ t : GTerm TSig, Canon xr zr t ↔ Normalization.Canon (xorTop xr zr) t
  | .fresh _ => Iff.rfl
  | .const _ => Iff.rfl
  | .func f args => by
      rw [Normalization.canon_func]
      simp only [Canon]
      constructor
      · rintro ⟨hl, hfix⟩
        exact ⟨fun a ha => (canon_iff a).mp (canonList_mem hl a ha), hfix⟩
      · rintro ⟨hl, hfix⟩
        exact ⟨canonList_of_forall fun a ha => (canon_iff a).mpr (hl a ha), hfix⟩
where
  canonList_mem : ∀ {l : List (GTerm TSig)}, CanonList xr zr l → ∀ a ∈ l, Canon xr zr a
    | [], _, a, ha => by simp at ha
    | _ :: _, ⟨h1, h2⟩, a, ha => by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact h1
        · exact canonList_mem h2 a ha
  canonList_of_forall : ∀ {l : List (GTerm TSig)}, (∀ a ∈ l, Canon xr zr a) → CanonList xr zr l
    | [], _ => trivial
    | _ :: _, h => ⟨h _ (by simp), canonList_of_forall fun a ha => h a (by simp [ha])⟩

theorem xorTop_topCanon : TopCanon (xorTop xr zr) := by
  intro f args hargs
  rw [← canon_iff]
  exact canon_xorTop f args fun a ha => (canon_iff xr zr a).mpr (Normalization.canonList_iff.mp hargs a ha)

/-- A subterm of an encoding is an `xr`-application, the zero, or a subterm of an element. -/
theorem subterm_encode (l : List (GTerm TSig)) (u : GTerm TSig) (h : u.IsSubterm (encode xr zr l)) :
    (∃ bs, u = .func xr bs) ∨ u = .func zr [] ∨ ∃ e ∈ l, u.IsSubterm e := by
  match l with
  | [] =>
      simp only [encode, zeroT] at h
      cases h with
      | refl => exact Or.inr (Or.inl rfl)
      | func ha _ => simp at ha
  | c :: cs =>
      simp only [encode] at h
      rcases subterm_rebuild xr cs c u h with h' | h' | ⟨e, he, hue⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨c, by simp, h'⟩)
      · exact Or.inr (Or.inr ⟨e, by simp [he], hue⟩)

theorem rtheory_alien_subterm :
    ∀ f, (rtheory xr zr).isOpaque f = false → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
      u.IsSubterm ((rtheory xr zr).top f args) →
      (∀ g bs, u = .func g bs → (rtheory xr zr).isOpaque g = true) →
      ∃ a ∈ args, u.IsSubterm a := by
  intro f hf args u hu halien
  have hf' : f = xr ∨ f = zr := by
    by_cases h : f = xr
    · exact Or.inl h
    · right; simpa [rtheory, h] using hf
  by_cases hfx : f = xr ∧ args.length = 2
  · obtain ⟨hfx1, hl⟩ := hfx
    subst f
    match args, hl with
    | [a, b], _ =>
        change u.IsSubterm (xorTop xr zr xr [a, b]) at hu
        rw [xorTop_xr] at hu
        rcases subterm_encode xr zr _ u hu with ⟨bs, rfl⟩ | rfl | ⟨e, he, hue⟩
        · have := halien xr bs rfl; simp [rtheory] at this
        · have := halien zr [] rfl; simp [rtheory] at this
        · have hmem := mem_of_mem_parity he
          rcases List.mem_append.mp hmem with h' | h'
          · exact ⟨a, by simp, hue.trans (isSubterm_of_mem_xflat h')⟩
          · exact ⟨b, by simp, hue.trans (isSubterm_of_mem_xflat h')⟩
  · change u.IsSubterm (xorTop xr zr f args) at hu
    rw [xorTop_id f args hfx] at hu
    cases hu with
    | refl =>
        have := halien f args rfl
        rw [hf] at this; cases this
    | func ha hsub => exact ⟨_, ha, hsub⟩

theorem rtheory_equations_inTheory :
    ∀ e ∈ (rtheory xr zr).equations,
      patInTheory (rtheory xr zr).isOpaque e.1 = true ∧
        patInTheory (rtheory xr zr).isOpaque e.2 = true := by
  intro e he
  have hin : ∀ g, (g = xr ∨ g = zr) → (rtheory xr zr).isOpaque g = false := by
    rintro g (rfl | rfl) <;> simp [rtheory]
  simp only [RTheory.equations, rtheory, List.mem_append] at he
  rcases he with he | he
  · simp only [AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, AC.SpineDecl.equations, Spine.swapEq, List.mem_append,
      List.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp [patInTheory, patInTheoryList, hin xr (Or.inl rfl)]
  · simp only [xorRules, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      simp [patInTheory, patInTheoryList, hin xr (Or.inl rfl), hin zr (Or.inr rfl)]

/-- **xor is composable.** -/
theorem rtheory_composable : (rtheory xr zr).Composable where
  topCanon := xorTop_topCanon xr zr
  alien_subterm := rtheory_alien_subterm xr zr
  equations_inTheory := rtheory_equations_inTheory xr zr

end Tamalean.Metatheory.Theories.Xor
