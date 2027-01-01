module

public import Tamalean.Metatheory.Theories.Xor.DeductionOrder

/-!
# Fresh names under xor

What xor supplies for the first pass of deconstruction before construction with fresh names
(`DeductionOrder.FreshRequirements`, `RedundancyDeductionOrder.lean`), where the pass builds a
term without a fresh name from public names instead of concluding its `KD`: **an application of
`⊕` that is its own normal form is a normal application** (`CancelCarrier.normalApp_of_normal`).
Its summands are those of its two arguments, each once, so the arguments share none, and neither
is `zero`, which would make the application equal to the other argument, of which it is no
subterm.  So the construction of a normal form, one application at a time, meets normal
deduction.  xor's slice states it (`Xor.slice`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## A normal form at `⊕` is a normal application -/

namespace CancelCarrier

variable {T : GTheory Sig} {xr zr : Sig.FunSym}

/-- **An application of xor's symbols that is its own normal form is a normal application**:
at `⊕`, its arguments, which are normal forms, have its summands between them, each once, so
they share none; and neither is `zero`, since the application would then be the other one. -/
theorem normalApp_of_normal (h : CancelCarrier T xr zr) (g : Sig.FunSym)
    (args : List Sig.GTerm) (ht : T.normTerm (.func g args) = .func g args) :
    normalApp xr zr g args = true := by
  match args, ht with
  | [a, b], ht =>
      by_cases hg : g = xr
      · subst g
        have ha : T.normTerm a = a := T.subtermNormal _ a ht (.func (by simp) (.refl a))
        have hb : T.normTerm b = b := T.subtermNormal _ b ht (.func (by simp) (.refl b))
        have hc := h.count_xor ha hb
        rw [ht, xflat_xr] at hc
        simp only [normalApp, ↓reduceIte]
        refine xorNormal_iff.mpr ⟨?_, ?_, fun x hxa hxb => ?_⟩
        · rintro rfl
          have : (.func xr [.func zr [], b] : Sig.GTerm) = b := h.ext_count ht hb fun u => by
            have := hc u
            rw [xflat_xr, List.count_append]
            rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero] at this ⊢
            simp only [List.count_nil, Nat.zero_add] at this ⊢
          have hs := congrArg sizeOf this
          simp at hs
          omega
        · rintro rfl
          have : (.func xr [a, .func zr []] : Sig.GTerm) = a := h.ext_count ht ha fun u => by
            have := hc u
            rw [xflat_xr, List.count_append]
            rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero] at this ⊢
            simp only [List.count_nil, Nat.add_zero] at this ⊢
          have hs := congrArg sizeOf this
          simp at hs
          omega
        · have h₁ := hc x
          rw [List.count_append] at h₁
          have h₂ := List.count_pos_iff.mpr hxa
          have h₃ := List.count_pos_iff.mpr hxb
          omega
      · simp [normalApp, hg]
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _ :: _, _ => rfl

end CancelCarrier

end Tamalean.Metatheory.Theories.Xor
