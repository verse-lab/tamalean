module

public import Tamalean.Engine.Theory.Groups
public import Tamalean.Core.ModuloE.EquationsSound
public import Tamalean.Engine.Theory.NormalizationSpec

/-!
# A group at symbols: the proofs

What the law of a group at symbols (`SymbolGroup.Law`) gives, for a normalizer that is a
congruence: an equation `a = b` makes `a · b⁻¹` the unit (`Law.div_eq_unit`), and back
(`Law.eq_of_div_eq_unit`).  And a layer of further equations keeps the law: its normalizer
identifies what the one below identifies (`Law.of_coarser`), which a faithful normalizer of a
larger list of equations does (`Law.of_isNormalizingFor`).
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

end SymbolGroup

end Tamalean.Core
