module

public import Tamalean.Theories.DHRing.Steps
public import Tamalean.Theories.ExpRing.Polynomial
import Tamalean.Theories.ExpRing.RingLaws
import Tamalean.Theories.DHMonoid.NormalizeSpec
import Mathlib.Tactic.Ring
import Tamalean.Core.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Core

/-!
# Exponentiation over the exponent ring: both sides of every equation normalize alike

`NormalizerCert.equations_agree` for `DHRing.top` (`top_equations_agree`).

* **The ring's equations**: both sides normalize to polynomial normal forms of the ring over this
  constructor (`isPoly_norm`), whose denotations in `MvPolynomial` (`ExpRing.den`) agree by `ring`;
  and such normal forms are determined by their denotation (`ExpRing.den_injective`).
* **The equations of exponentiation**: `exp(x, one) = x`, `exp(DH-neutral, x) = DH-neutral` and
  `exp(x, zero) = DH-neutral` by computation; the tower law `exp(exp(x, y), z) = exp(x, y * z)` by
  cases (`expTop_tower`): a `zero` exponent on either side gives `DH-neutral` on both (`zero` is
  absorbing); otherwise the product is not `zero` (no zero divisors), and the DH monoid's tower law
  applies, with the ring's product associative and `one` its unit on normal forms
  (`DHMonoid.expTop_tower`).

Importing this module puts Mathlib's `MvPolynomial` notation in scope, as `ExpRing.Polynomial`
does, so it is imported privately (`NormalizeSpec.lean`).
-/

namespace Tamalean.Theories.DHRing

open Tamalean.Core Tamalean.Core.Normalization
open Tamalean.Theories.ExpRing (IsPoly den)

variable {TSig : GTermSignature}

section Agree

variable (S : Symbols TSig)

/-! ### The ring's equations -/

theorem den_norm_add (a b : GTerm TSig) :
    den S.toRing (norm (top S) (.func S.add [a, b])) =
      den S.toRing (norm (top S) a) + den S.toRing (norm (top S) b) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_add]
  exact ExpRing.den_gmul _ _

theorem den_norm_neg (a : GTerm TSig) :
    den S.toRing (norm (top S) (.func S.neg [a])) = - den S.toRing (norm (top S) a) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_neg]
  exact ExpRing.den_ginv _

theorem den_norm_mult (a b : GTerm TSig) :
    den S.toRing (norm (top S) (.func S.mult [a, b])) =
      den S.toRing (norm (top S) a) * den S.toRing (norm (top S) b) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_mult]
  exact ExpRing.den_rmul (isPoly_norm S a) (isPoly_norm S b)

theorem den_norm_zero : den S.toRing (norm (top S) (.func S.zero [])) = 0 := by
  simp only [norm_func, List.map_nil, top_nil]
  exact ExpRing.den_zero

theorem den_norm_one : den S.toRing (norm (top S) (.func S.one [])) = 1 := by
  simp only [norm_func, List.map_nil, top_nil]
  exact ExpRing.den_one

private theorem acSpec₁_equations (f : TSig.FunSym) :
    (AC.acSpec₁ f).equations =
      Spine.swapEq f ++
        [((GTermPattern.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (GTermPattern.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := by
  simp [AC.ACSpec.equations, AC.acSpec₁, AC.SpineDecl.equations]

/-- **The ring's equations agree** under this constructor. -/
theorem ring_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ ExpRing.eqs S.toRing →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  refine ExpRing.den_injective (isPoly_norm S _) (isPoly_norm S _) ?_
  rw [ExpRing.eqs, acSpec₁_equations, acSpec₁_equations, ExpRing.rules] at hmem
  simp only [Spine.swapEq, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      Symbols.toRing_add, Symbols.toRing_neg, Symbols.toRing_zero, Symbols.toRing_mult,
      Symbols.toRing_one, den_norm_add, den_norm_neg, den_norm_mult, den_norm_zero, den_norm_one]
    ring

/-! ### The equations of exponentiation -/

/-- **The tower law, on normal forms.** -/
theorem expTop_tower {X Y Z : GTerm TSig} (hX : Canon (top S) X) (hY : Canon (top S) Y)
    (hZ : Canon (top S) Z) :
    expTop S (expTop S X Y) Z = expTop S X (ExpRing.rmul S.toRing Y Z) := by
  have hpY := isPoly_of_canon S hY
  have hpZ := isPoly_of_canon S hZ
  by_cases hY0 : Y = .func S.zero []
  · rw [hY0, expTop_zero, expTop_neutral,
      show ExpRing.rmul S.toRing (.func S.zero []) Z = .func S.zero [] from
        ExpRing.rmul_zero_left hpZ, expTop_zero]
  by_cases hZ0 : Z = .func S.zero []
  · rw [hZ0, expTop_zero,
      show ExpRing.rmul S.toRing Y (.func S.zero []) = .func S.zero [] from
        ExpRing.rmul_zero_right hpY, expTop_zero]
  have hYZ0 : ExpRing.rmul S.toRing Y Z ≠ .func S.zero [] := ExpRing.rmul_ne_zero hpY hpZ hY0 hZ0
  rw [expTop_of_ne S hY0, expTop_of_ne S hZ0, expTop_of_ne S hYZ0]
  refine DHMonoid.expTop_tower (IsPoly S.toRing (top S)) (fun _ ha => ExpRing.rmul_one_left ha)
    (fun _ ha => ExpRing.rmul_one_right ha) (fun _ _ _ ha hb hc => ExpRing.rmul_assoc ha hb hc)
    hpY hpZ ?_
  intro X' E' hXe
  subst hXe
  obtain ⟨_, hE, _, hE1, hX'n, hX'a⟩ := (canon_exp S).mp hX
  exact ⟨isPoly_of_canon S hE, hE1, hX'n, hX'a⟩

/-- **The equations of exponentiation agree** under this constructor. -/
theorem exp_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ expRules S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  simp only [expRules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `exp(x, one) = x`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, top_exp, top_nil, expTop_one]
  · -- `exp(DH-neutral, x) = DH-neutral`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, top_exp, top_nil, expTop_neutral]
  · -- `exp(exp(x, y), z) = exp(x, y * z)`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, top_exp, top_mult]
    exact expTop_tower S (canon_norm S _) (canon_norm S _) (canon_norm S _)
  · -- `exp(x, zero) = DH-neutral`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, top_exp, top_nil, expTop_zero]

/-- **`NormalizerCert.equations_agree`**. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ eqs S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  rcases mem_eqs S hmem with h | h
  · exact ring_agree S lhs rhs h tv
  · exact exp_agree S lhs rhs h tv

/-! ### The additive group -/

/-- **The law of the additive group**: the normal forms of `a + neg(a)` and `zero`, of
`(a + neg(b)) + b` and `a`, of `zero + a` and `a`, of `a + b` and `b + a`, and of `(a + b) + c` and
`a + (b + c)` agree, by their denotations. -/
theorem addGroup_law : (addGroup S).Law (norm (top S)) := by
  have hd : ∀ {s t : GTerm TSig},
      den S.toRing (norm (top S) s) = den S.toRing (norm (top S) t) →
        norm (top S) s = norm (top S) t :=
    fun h => ExpRing.den_injective (isPoly_norm S _) (isPoly_norm S _) h
  refine ⟨fun a => hd ?_, fun a b => hd ?_, fun a => hd ?_, fun a b => hd ?_,
    fun a b c => hd ?_⟩ <;>
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, SymbolGroup.unitT, addGroup, den_norm_add,
      den_norm_neg, den_norm_zero]
    ring

/-- **The additive group is torsion-free**: the denotation of `n + 1` copies of `a` is `n + 1`
times that of `a`, which is `0` only where that of `a` is (no zero divisors). -/
theorem addGroup_torsionFree : (addGroup S).TorsionFree (norm (top S)) := by
  have hpow : ∀ (a : GTerm TSig) (n : Nat),
      den S.toRing (norm (top S) ((addGroup S).powT a n)) =
        MvPolynomial.C (n : ℤ) * den S.toRing (norm (top S) a) := by
    intro a n
    induction n with
    | zero =>
        simp only [SymbolGroup.powT, SymbolGroup.unitT, addGroup, den_norm_zero, Nat.cast_zero,
          MvPolynomial.C_0, zero_mul]
    | succ n ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, addGroup, den_norm_add] at ih ⊢
        rw [ih, Nat.cast_succ, map_add, MvPolynomial.C_1]
        ring
  intro n a h
  have h' := congrArg (den S.toRing) h
  rw [hpow] at h'
  simp only [SymbolGroup.unitT, addGroup, den_norm_zero] at h'
  have h0 : den S.toRing (norm (top S) a) = 0 :=
    (mul_eq_zero.mp h').resolve_left (MvPolynomial.C_ne_zero.mpr (by omega))
  exact ExpRing.den_injective (isPoly_norm S _) (isPoly_norm S _) (by
    simp only [SymbolGroup.unitT, addGroup, den_norm_zero, h0])

end Agree

end Tamalean.Theories.DHRing
