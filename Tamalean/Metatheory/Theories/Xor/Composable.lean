module

public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# xor is composable

`rtheory xr zr` satisfies the destructor layer's `Composable` obligations, by its table
(`SymbolNormalizer.rtheoryWith_composable`), so `builtins: xor` combines with a model's own
destructor equations.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Engine.Theories.Xor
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

/-- **xor is composable.** -/
theorem rtheory_composable : (rtheory xr zr).Composable :=
  have h := SymbolNormalizer.rtheoryWith_composable (laws xr zr) (AC.acSpec₁ xr) (acSpec_eq xr zr)
    (xorTop xr zr) (top_eq xr zr) (opaqueGate xr zr) (isOpaque_eq xr zr).symm (shapeGate xr)
    (shapeSafe_eq xr zr).symm
  ⟨h.topCanon, h.alien_subterm, h.equations_inTheory⟩

end Tamalean.Metatheory.Theories.Xor
