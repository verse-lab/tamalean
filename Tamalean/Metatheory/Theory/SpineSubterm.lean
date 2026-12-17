module

public import Tamalean.Metatheory.Theory.SpineSpec

/-!
# Where the subterms of a spine come from

The AC engine only ever *rearranges*: the subterms of `rebuild f c cs` or `spineOf f t` are
`f`-applications or subterms of the inputs.  These are the facts the
destructor layer's `Composable.alien_subterm` obligation needs from an AC theory.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Spine
open Tamalean.Engine Tamalean.Engine.Spine

variable {TSig : GTermSignature}

/-- The base and every exponent of a spine are subterms of the term. -/
theorem spineOf_subterm (f : TSig.FunSym) :
    ∀ t : GTerm TSig, (spineOf f t).1.IsSubterm t ∧ ∀ e ∈ (spineOf f t).2, e.IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => exact ⟨.refl _, by simp⟩
  | const s => exact ⟨.refl _, by simp⟩
  | func g args ih =>
      match args, ih with
      | [], _ => exact ⟨.refl _, by simp⟩
      | [x], _ => exact ⟨.refl _, by simp⟩
      | [b, e], ih =>
          by_cases hg : g = f
          · subst g
            rw [spineOf_exp]
            obtain ⟨hb, hes⟩ := ih b (by simp)
            refine ⟨hb.trans (.func (by simp) (.refl _)), ?_⟩
            intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact (hes x hx).trans (.func (by simp) (.refl _))
            · exact .func (by simp) (.refl _)
          · simp only [spineOf, hg, ite_false]
            exact ⟨.refl _, by simp⟩
      | x :: y :: z :: rest, _ => exact ⟨.refl _, by simp⟩

/-- A subterm of a rebuilt spine is an `f`-application, or a subterm of the base, or a
subterm of an exponent. -/
theorem subterm_rebuild (f : TSig.FunSym) :
    ∀ (es : List (GTerm TSig)) (base u : GTerm TSig), u.IsSubterm (rebuild f base es) →
      (∃ bs, u = .func f bs) ∨ u.IsSubterm base ∨ ∃ e ∈ es, u.IsSubterm e
  | [], base, u, h => Or.inr (Or.inl (by simpa using h))
  | e :: es, base, u, h => by
      rw [rebuild_cons] at h
      rcases subterm_rebuild f es _ u h with h' | h' | ⟨e', he', hue'⟩
      · exact Or.inl h'
      · cases h' with
        | refl => exact Or.inl ⟨_, rfl⟩
        | func hmem hsub =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · exact Or.inr (Or.inl hsub)
            · exact Or.inr (Or.inr ⟨_, List.mem_cons_self .., hsub⟩)
      · exact Or.inr (Or.inr ⟨e', by simp [he'], hue'⟩)

end Tamalean.Metatheory.Spine
