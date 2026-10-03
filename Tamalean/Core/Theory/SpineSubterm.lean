import Tamalean.Core.Theory.SpineSpec

/-!
# Where the subterms of a spine come from

The AC engine only ever *rearranges*: the subterms of `rebuild f c cs`, `canonTop f t` or
`spineOf f t` are `f`-applications or subterms of the inputs.  These are the facts the
destructor layer's `Composable.alien_subterm` obligation needs from an AC theory.
-/

namespace Tamalean.Core.Spine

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

/-- A subterm of `canonTop f t` is an `f`-application or a subterm of `t`. -/
theorem subterm_canonTop (f : TSig.FunSym) (t u : GTerm TSig) (h : u.IsSubterm (canonTop f t)) :
    (∃ bs, u = .func f bs) ∨ u.IsSubterm t := by
  match t with
  | .func g [nb, ne] =>
      by_cases hg : g = f
      · subst g
        simp only [canonTop, ite_true] at h
        rcases subterm_rebuild f _ _ u h with h' | h' | ⟨e, he, hue⟩
        · exact Or.inl h'
        · exact Or.inr ((h'.trans (spineOf_subterm f nb).1).trans (.func (by simp) (.refl _)))
        · rcases Sorted.sortedInsert_mem he with rfl | he'
          · exact Or.inr (hue.trans (.func (by simp) (.refl _)))
          · exact Or.inr ((hue.trans ((spineOf_subterm f nb).2 e he')).trans
              (.func (by simp) (.refl _)))
      · simp only [canonTop, hg, ite_false] at h
        exact Or.inr h
  | .fresh _ => exact Or.inr h
  | .const _ => exact Or.inr h
  | .func _ [] => exact Or.inr h
  | .func _ [_] => exact Or.inr h
  | .func _ (_ :: _ :: _ :: _) => exact Or.inr h

end Tamalean.Core.Spine
