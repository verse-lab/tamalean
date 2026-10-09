import Tamalean.Engine.Theory.ExpVariants
import Tamalean.Core.Theory.Canon

/-!
# The variants of exponentiation through a layer

A carrier over Tamarin's DH theory is never the DH theory alone: the frontend layers the model's
destructor equations, and its ground equations, on top of it (`RTheory.withDestructors`,
`RTheory.withGround`).  Each layer keeps the law of exponentiation's variants (`ExpVariants`):
the layer's constructor agrees with the base's at `exp` and `mult`, the layer's normal forms are
normal forms of the base, and both constructors send canonical arguments to canonical results
(`TopCanon`), so normal forms are closed under subterms.  `ExpVariants.transfer` states the
argument for two normalizers, and `ExpVariants.ofCanon` for two normalizing constructors.
-/

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

namespace ExpVariants

/-- **The law moves from `n₁` to `n₂`** when every normal form of `n₂` is one of `n₁`, the
normal forms of `n₂` are closed under subterms, `n₂` is idempotent, and the two agree at `exp`
and `mult` on normal forms of `n₂`. -/
theorem transfer {n₁ n₂ : GTerm TSig → GTerm TSig} {S : ExpSymbols TSig}
    (h : ExpVariants n₁ S)
    (hnorm : ∀ t, n₂ t = t → n₁ t = t)
    (hsub : ∀ t, n₂ t = t → ∀ u, u.IsSubterm t → n₂ u = u)
    (hidem : ∀ t, n₂ (n₂ t) = n₂ t)
    (hexp : ∀ a b, n₂ a = a → n₂ b = b → n₂ (S.expT a b) = n₁ (S.expT a b))
    (hmult : ∀ a b, n₂ a = a → n₂ b = b → n₂ (S.multT a b) = n₁ (S.multT a b)) :
    ExpVariants n₂ S where
  cases b e hb he := by
    have hexp₀ := hexp b e hb he
    rcases h.cases b e (hnorm b hb) (hnorm e he) with
      ⟨he1, h1⟩ | ⟨hbn, h1⟩ | ⟨b', e', rfl, -, -, hcase⟩ | h1
    · exact .inl ⟨he1, hexp₀.trans h1⟩
    · exact .inr (.inl ⟨hbn, hexp₀.trans h1⟩)
    · have hb' : n₂ b' = b' := hsub _ hb b' (.func (by simp) (.refl _))
      have he' : n₂ e' = e' := hsub _ hb e' (.func (by simp) (.refl _))
      have hm := hmult e' e he' he
      refine .inr (.inr (.inl ⟨b', e', rfl, hb', he', ?_⟩))
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨hm.trans h1, hexp₀.trans h2⟩
      · refine .inr ⟨?_, by rw [hexp₀, h2, hm]⟩
        rw [hm, hexp b' _ hb' (by rw [← hm]; exact hidem _), h1]
    · exact .inr (.inr (.inr (hexp₀.trans h1)))

/-- **The law moves from `norm nm₁` to `norm nm₂`** for two normalizing constructors that send
canonical arguments to canonical results, when `nm₂`-canonical terms are `nm₁`-canonical and the
two agree at `exp` and `mult`. -/
theorem ofCanon {nm₁ nm₂ : NormConstructor TSig} {S : ExpSymbols TSig}
    (h : ExpVariants (norm nm₁) S) (ht₂ : TopCanon nm₂)
    (hc : ∀ t, Canon nm₂ t → Canon nm₁ t)
    (hexp : ∀ args, nm₂ S.exp args = nm₁ S.exp args)
    (hmult : ∀ args, nm₂ S.mult args = nm₁ S.mult args) :
    ExpVariants (norm nm₂) S := by
  have hnorm : ∀ t, norm nm₂ t = t → norm nm₁ t = t := fun t ht =>
    canon_norm_eq (hc t ((isNormalized_iff_canon ht₂ t).mp ht))
  refine transfer h hnorm (fun t ht u hu => isNormalized_of_subterm ht₂ hu ht)
    (norm_idempotent_of_topCanon ht₂) ?_ ?_
  · intro a b ha hb
    simp only [ExpSymbols.expT, norm_func, List.map_cons, List.map_nil, ha, hb,
      hnorm a ha, hnorm b hb, hexp]
  · intro a b ha hb
    simp only [ExpSymbols.multT, norm_func, List.map_cons, List.map_nil, ha, hb,
      hnorm a ha, hnorm b hb, hmult]

end ExpVariants

end Tamalean.Core
