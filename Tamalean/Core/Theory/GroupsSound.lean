module

public import Tamalean.Engine.Theory.Groups
import Tamalean.Core.ModuloE.EquationsSound
public import Tamalean.Engine.Theory.NormalizationSpec

/-!
# A group at symbols: the proofs

What the law of a group at symbols (`SymbolGroup.Law`) gives, for a normalizer that is a
congruence: an equation `a = b` makes `a · b⁻¹` the unit (`Law.div_eq_unit`), and back
(`Law.eq_of_div_eq_unit`).  And a layer of further equations keeps the law: its normalizer
identifies what the one below identifies (`Law.of_coarser`), which a faithful normalizer of a
larger list of equations does (`Law.of_isNormalizingFor`).  It keeps the degree law where its normal
forms are normal forms below and it normalizes an application of a symbol of the group as the one
below does on its own normal forms (`DegreeLaw.of_layer`): a destructor or a ground layer, whose
equations do not mention the group's symbols, which are the theory's (`SymbolGroup.inTheory`).
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

namespace SymbolGroup

variable {nrm : GTerm TSig → GTerm TSig} {G : SymbolGroup TSig}

theorem divP_eval (G : SymbolGroup TSig) (a b : GTermPattern TSig) (tv : TermValuation TSig) :
    (G.divP a b).eval tv = G.mulT (a.eval tv) (G.invT (b.eval tv)) := by
  unfold divP mulT invT
  cases G.inv <;> simp [GTermPattern.eval, GTermPattern.evalList]

/-- The normalizer is a congruence: applications to arguments with equal normal forms have equal
normal forms. -/
def Congruence (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f as bs, as.map nrm = bs.map nrm → nrm (.func f as) = nrm (.func f bs)

/-- **An equation makes the quotient the unit.** -/
theorem Law.div_eq_unit (h : G.Law nrm) (hc : Congruence nrm) {a b : GTerm TSig}
    (hab : nrm a = nrm b) : nrm (G.mulT a (G.invT b)) = nrm G.unitT := by
  rw [← h.inv_right b]
  exact hc _ _ _ (by simp [hab])

/-- **A quotient that is the unit makes an equation.** -/
theorem Law.eq_of_div_eq_unit (h : G.Law nrm) (hc : Congruence nrm) {a b : GTerm TSig}
    (hab : nrm (G.mulT a (G.invT b)) = nrm G.unitT) : nrm a = nrm b := by
  rw [← h.cancel a b, ← h.unit_left b]
  exact hc _ _ _ (by simp [hab])

theorem powP_eval (G : SymbolGroup TSig) (a : GTermPattern TSig) (tv : TermValuation TSig) :
    ∀ n, (G.powP a n).eval tv = G.powT (a.eval tv) n
  | 0 => by simp [powP, powT, unitT]
  | n + 1 => by
      simp only [powP, powT, mulT, GTermPattern.eval, GTermPattern.evalList, ← powP_eval G a tv n]

/-- **A power of the unit is the unit**: of a term whose normal form is the unit's. -/
theorem Law.pow_unit (h : G.Law nrm) (hc : Congruence nrm) {a : GTerm TSig}
    (ha : nrm a = nrm G.unitT) : ∀ n, nrm (G.powT a n) = nrm G.unitT
  | 0 => rfl
  | n + 1 => by
      rw [← h.unit_left G.unitT]
      exact hc _ _ _ (by simp [ha, h.pow_unit hc ha n])

/-- **A coarser normalizer keeps the law**: one that identifies what `n₁` identifies. -/
theorem Law.of_coarser {n₁ n₂ : GTerm TSig → GTerm TSig} (h : G.Law n₁)
    (hc : ∀ s t, n₁ s = n₁ t → n₂ s = n₂ t) : G.Law n₂ where
  inv_right a := hc _ _ (h.inv_right a)
  cancel a b := hc _ _ (h.cancel a b)
  unit_left a := hc _ _ (h.unit_left a)

/-- **A layer of further equations keeps the law**: a faithful normalizer of a larger list of
equations identifies what a faithful normalizer of the smaller one identifies. -/
theorem Law.of_isNormalizingFor {E₁ E₂ : Equations TSig} {n₁ n₂ : GTerm TSig → GTerm TSig}
    (h : G.Law n₁) (h₁ : IsNormalizingFor E₁ n₁) (h₂ : IsNormalizingFor E₂ n₂)
    (hsub : E₁ ⊆ E₂) : G.Law n₂ :=
  h.of_coarser fun s t hst => (h₂ s t).mp (EquationalEq.mono hsub ((h₁ s t).mpr hst))

/-- **A layer keeps the degree law**: `n₂`'s normal forms are normal forms of `n₁`, and `n₂`
normalizes an application of a symbol of the group as `n₁` does on `n₂`'s normal forms of the
arguments. -/
theorem DegreeLaw.of_layer {n₁ n₂ : GTerm TSig → GTerm TSig} (h : G.DegreeLaw n₁)
    (hnorm : ∀ t, n₁ (n₂ t) = n₂ t)
    (happ : ∀ f args, (f = G.op ∨ G.inv = some f ∨ f = G.unit) →
      n₂ (.func f args) = n₁ (.func f (args.map n₂))) : G.DegreeLaw n₂ where
  mul p a b := by
    have := h.mul p (n₂ a) (n₂ b)
    rw [hnorm, hnorm] at this
    rw [mulT, happ G.op [a, b] (.inl rfl)]
    exact this
  inv p a := by
    have := h.inv p (n₂ a)
    rw [hnorm] at this
    unfold invT at this ⊢
    split
    · rename_i i hi
      rw [hi] at this
      rw [happ i [a] (.inr (.inl hi))]
      exact this
    · rename_i hi
      rw [hi, hnorm] at this
      exact this
  unit p := by
    rw [unitT, happ G.unit [] (.inr (.inr rfl))]
    exact h.unit p

/-- **The degree law gives the coefficient law**: the coefficient of a term is the degree of the
atoms equal to it. -/
theorem DegreeLaw.coeffLaw {nrm : GTerm TSig → GTerm TSig} (h : G.DegreeLaw nrm) :
    G.CoeffLaw nrm where
  mul _ := h.mul _
  inv _ := h.inv _
  unit _ := h.unit _

/-- The group's symbols are symbols of the theory. -/
theorem inTheory_sym {isOpaque : TSig.FunSym → Bool} (h : G.inTheory isOpaque = true) :
    ∀ f, (f = G.op ∨ G.inv = some f ∨ f = G.unit) → isOpaque f = false := by
  simp only [inTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.all_eq_true] at h
  rintro f (rfl | hf | rfl)
  · exact h.1.1
  · exact h.1.2 f hf
  · exact h.2

/-- A layer keeps the group's symbols in the theory, where it keeps the theory's symbols. -/
theorem inTheory_mono {o₁ o₂ : TSig.FunSym → Bool} (hmono : ∀ f, o₁ f = false → o₂ f = false)
    (h : G.inTheory o₁ = true) : G.inTheory o₂ = true := by
  have hs := inTheory_sym h
  simp only [inTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.all_eq_true]
  exact ⟨⟨hmono _ (hs _ (.inl rfl)), fun f hf => hmono _ (hs f (.inr (.inl hf)))⟩,
    hmono _ (hs _ (.inr (.inr rfl)))⟩

end SymbolGroup

end Tamalean.Core
