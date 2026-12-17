module

public import Tamalean.Metatheory.Theories.ExpRing.Steps
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.BagCountSound
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The exponent ring: its denotation in `MvPolynomial`, and faithfulness

The normal forms of the exponent ring, read as integer polynomials, and the condition of
`NormalizerCert` that needs them: both sides of every equation normalize alike
(`top_equations_agree`).  `NormalizeSpec.lean` assembles the certificate.

* **The denotation** (`den`): a term's signed bag of monomials, read as an integer polynomial over
  its atoms, in `MvPolynomial (GTerm TSig) ℤ`.  A monomial denotes the monomial of its `mult`-atoms
  (`monoD`), with exponent vector the multiset of those atoms (`expo`).
* **`top` computes the ring operations on denotations**: `den` sends `add` to `+` and `neg` to
  negation on every term (`den_gmul`, `den_ginv`), and `mult` to `*` on polynomial normal forms
  (`den_rmul`); `zero` denotes `0` and `one` denotes `1`.
* **Polynomial normal forms are determined by their denotation** (`den_injective`): the coefficient
  of a monomial's exponent vector is its integer coefficient in the signed bag, because two
  monomials with the same atoms are the same sorted comb; a reduced bag is determined by its
  coefficients (`DHGroup.Reduced.ext`).
* **`equations_agree`**: both sides of each of the eight equations normalize to polynomial normal
  forms (`isPoly_norm`) whose denotations are equal by `ring`.
* **Equality modulo the ring is equality of denotations** of the normal forms (`eqs_iff_den`).

Importing this module puts Mathlib's notation for `MvPolynomial` and what it imports in scope, and
among it the token `~r` (`List.IsRotated`), which breaks a fresh name `~r…` in the embedded
Tamarin syntax.  So the modules that every model imports, `NormalizeSpec.lean` and the root
`Tamalean.Metatheory.Theories`, import this one privately, which keeps its notation out of their importers.
-/

namespace Tamalean.Metatheory.Theories.ExpRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing

open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gmul ginv nfPair cancelCommon)
open Tamalean.Metatheory.Theories.DHGroup (gcoef InBag)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open MvPolynomial

variable {TSig : GTermSignature}

/-! ## §1  The denotation -/

section Denotation

variable (S : Symbols TSig)

/-- The exponent vector of a monomial: how often each `mult`-atom occurs in it. -/
noncomputable def expo (m : GTerm TSig) : GTerm TSig →₀ ℕ :=
  Multiset.toFinsupp (xflat S.mult S.one m : Multiset (GTerm TSig))

/-- The denotation of a monomial. -/
noncomputable def monoD (m : GTerm TSig) : MvPolynomial (GTerm TSig) ℤ :=
  monomial (expo S m) 1

/-- The denotation of a signed bag of monomials: the numerator's sum less the denominator's. -/
noncomputable def bagD (X : SBag TSig) : MvPolynomial (GTerm TSig) ℤ :=
  (X.1.map (monoD S)).sum - (X.2.map (monoD S)).sum

/-- **The denotation of a term**: its signed bag of monomials (`gflat` at `(add, neg, zero)`), as an
integer polynomial over its atoms.  It reads the term's top layers only, so it is the polynomial a
term writes out when the term is a polynomial normal form (`IsPoly`), which is where it is used. -/
noncomputable def den (t : GTerm TSig) : MvPolynomial (GTerm TSig) ℤ :=
  bagD S (gflat S.add S.neg S.zero t)

variable {S}

theorem expo_mulN (m n : GTerm TSig) :
    expo S (mulN S.mult S.one m n) = expo S m + expo S n := by
  unfold expo
  rw [DHMonoid.xflat_mulN, Multiset.coe_eq_coe.mpr (perm_insertAll_nil _), ← Multiset.coe_add,
    map_add]

theorem monoD_mulN (m n : GTerm TSig) :
    monoD S (mulN S.mult S.one m n) = monoD S m * monoD S n := by
  simp only [monoD, expo_mulN, monomial_mul_monomial, mul_one]

theorem sum_pairs (P Q : List (GTerm TSig)) :
    ((pairs S.mult S.one P Q).map (monoD S)).sum =
      (P.map (monoD S)).sum * (Q.map (monoD S)).sum := by
  induction P with
  | nil => simp [pairs]
  | cons p ps ih =>
      rw [show pairs S.mult S.one (p :: ps) Q =
          Q.map (mulN S.mult S.one p) ++ pairs S.mult S.one ps Q from List.flatMap_cons ..]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, monoD_mulN,
        List.sum_map_mul_left, ih, List.map_cons, List.sum_cons]
      ring

theorem bagD_bagMul (X Y : SBag TSig) :
    bagD S (bagMul S.mult S.one X Y) = bagD S X * bagD S Y := by
  simp only [bagD, bagMul, List.map_append, List.sum_append, sum_pairs]
  ring

theorem bagD_gadd (X Y : SBag TSig) : bagD S (gadd X Y) = bagD S X + bagD S Y := by
  simp only [bagD, DHGroup.gadd_fst, DHGroup.gadd_snd, List.map_append, List.sum_append]
  ring

theorem bagD_swap (X : SBag TSig) : bagD S X.swap = - bagD S X := by
  simp only [bagD, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Cancelling common monomials does not change the denotation. -/
theorem bagD_cancelCommon : ∀ P Q : List (GTerm TSig),
    bagD S (cancelCommon P Q) = bagD S (P, Q)
  | [], _ => rfl
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · simp only [cancelCommon, ite_eq_left hp]
        rw [bagD_cancelCommon ps (Q.erase p)]
        have hQ := ((List.perm_cons_erase hp).map (monoD S)).sum_eq
        simp only [List.map_cons, List.sum_cons] at hQ
        simp only [bagD, List.map_cons, List.sum_cons, hQ]
        ring
      · simp only [cancelCommon, ite_eq_right hp]
        have ih := bagD_cancelCommon ps Q
        simp only [bagD, List.map_cons, List.sum_cons] at ih ⊢
        rw [add_sub_assoc, ih]
        ring

theorem bagD_nfPair (X : SBag TSig) : bagD S (nfPair X) = bagD S X := by
  have h1 := ((perm_insertAll_nil (cancelCommon X.1 X.2).1).map (monoD S)).sum_eq
  have h2 := ((perm_insertAll_nil (cancelCommon X.1 X.2).2).map (monoD S)).sum_eq
  have h := bagD_cancelCommon (S := S) X.1 X.2
  simp only [bagD] at h ⊢
  simp only [nfPair, h1, h2, h]

theorem den_gmul (a b : GTerm TSig) :
    den S (gmul S.add S.neg S.zero a b) = den S a + den S b := by
  rw [den, gmul, DHGroup.gflat_gNF (DHGroup.atoms_gadd_gflat a b), bagD_nfPair, bagD_gadd]
  rfl

theorem den_ginv (a : GTerm TSig) : den S (ginv S.add S.neg S.zero a) = - den S a := by
  rw [den, ginv, DHGroup.gflat_gNF (DHGroup.atoms_swap_gflat a), bagD_nfPair, bagD_swap]
  rfl

theorem den_rmul {nm : NormConstructor TSig} {a b : GTerm TSig} (ha : IsPoly S nm a)
    (hb : IsPoly S nm b) :
    den S (rmul S a b) = den S a * den S b := by
  rw [den, rmul,
    DHGroup.gflat_gNF (fun v hv => (isMono_bagMul ha.monos hb.monos v hv).gatom), bagD_nfPair,
    bagD_bagMul]
  rfl

theorem den_zero : den S (.func S.zero []) = 0 := by
  simp [den, DHGroup.gflat_one, bagD]

theorem den_one : den S (.func S.one []) = 1 := by
  have hg : gflat S.add S.neg S.zero (.func S.one [] : GTerm TSig) = ([.func S.one []], []) :=
    DHGroup.gflat_atom (DHGroup.isGAtom_func (by simp [S.add_ne_one.symm]) (by simp)
      (by simp [S.zero_ne_one.symm]))
  simp [den, hg, bagD, monoD, expo, ACU.xflat_unit, monomial_zero']

/-! ### On normal forms -/

theorem den_norm_add (a b : GTerm TSig) :
    den S (norm (top S) (.func S.add [a, b])) = den S (norm (top S) a) + den S (norm (top S) b) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_add, den_gmul]

theorem den_norm_neg (a : GTerm TSig) :
    den S (norm (top S) (.func S.neg [a])) = - den S (norm (top S) a) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_neg, den_ginv]

theorem den_norm_mult (a b : GTerm TSig) :
    den S (norm (top S) (.func S.mult [a, b])) = den S (norm (top S) a) * den S (norm (top S) b) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_mult]
  exact den_rmul (isPoly_norm a) (isPoly_norm b)

theorem den_norm_zero : den S (norm (top S) (.func S.zero [])) = 0 := by
  simp only [norm_func, List.map_nil, top_nil, den_zero]

theorem den_norm_one : den S (norm (top S) (.func S.one [])) = 1 := by
  simp only [norm_func, List.map_nil, top_nil, den_one]

end Denotation

/-! ## §2  Polynomial normal forms are determined by their denotation -/

section Injective

variable {S : Symbols TSig} {nm : NormConstructor TSig}

theorem coeff_sum_monoD (e : GTerm TSig →₀ ℕ) : ∀ L : List (GTerm TSig),
    ((L.map (monoD S)).sum).coeff e = (L.countP (fun n => decide (expo S n = e)) : ℤ)
  | [] => by simp
  | n :: L => by
      have ih := coeff_sum_monoD e L
      by_cases h : expo S n = e
      · simp [monoD, ih, h]
        ring
      · simp [monoD, ih, h, Ne.symm h]

/-- Two monomials with the same exponent vector are the same comb. -/
theorem IsMono.eq_of_expo {m n : GTerm TSig} (hm : IsMono S nm m) (hn : IsMono S nm n)
    (h : expo S m = expo S n) : m = n := by
  obtain ⟨Lm, hsm, hLm, rfl⟩ := hm
  obtain ⟨Ln, hsn, hLn, rfl⟩ := hn
  unfold expo at h
  rw [xflat_encode_rAtoms hLm, xflat_encode_rAtoms hLn] at h
  rw [sorted_eq_of_perm hsm hsn (Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h))]

theorem countP_expo {L : List (GTerm TSig)} (hL : ∀ n ∈ L, IsMono S nm n) {m : GTerm TSig}
    (hm : IsMono S nm m) : L.countP (fun n => decide (expo S n = expo S m)) = L.count m := by
  rw [List.count]
  refine List.countP_congr (fun n hn => ?_)
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact ⟨(hL n hn).eq_of_expo hm, fun h => h ▸ rfl⟩

/-- The coefficient of a monomial in a signed bag of monomials is its integer coefficient. -/
theorem coeff_bagD {X : SBag TSig} (hX : ∀ v, InBag v X → IsMono S nm v) {m : GTerm TSig}
    (hm : IsMono S nm m) : (bagD S X).coeff (expo S m) = gcoef m X := by
  have h1 := coeff_sum_monoD (S := S) (expo S m) X.1
  have h2 := coeff_sum_monoD (S := S) (expo S m) X.2
  rw [countP_expo (fun n hn => hX n (Or.inl hn)) hm] at h1
  rw [countP_expo (fun n hn => hX n (Or.inr hn)) hm] at h2
  simp only [bagD, gcoef]
  rw [← h1, ← h2]
  simp

/-- **Polynomial normal forms are determined by their denotation.** -/
theorem den_injective {s t : GTerm TSig} (hs : IsPoly S nm s) (ht : IsPoly S nm t)
    (h : den S s = den S t) : s = t := by
  obtain ⟨Xs, hrs, hXs, hes⟩ := hs
  obtain ⟨Xt, hrt, hXt, het⟩ := ht
  rw [den, den, IsPoly.gflat_eq hXs hes, IsPoly.gflat_eq hXt het] at h
  have hc : ∀ x, gcoef x Xs = gcoef x Xt := by
    intro x
    by_cases hx : IsMono S nm x
    · rw [← coeff_bagD hXs hx, ← coeff_bagD hXt hx, h]
    · have hn : ∀ {X : SBag TSig}, (∀ v, InBag v X → IsMono S nm v) → gcoef x X = 0 := by
        intro X hX
        simp only [gcoef]
        rw [List.count_eq_zero.mpr (fun h => hx (hX x (Or.inl h))),
          List.count_eq_zero.mpr (fun h => hx (hX x (Or.inr h)))]
        rfl
      rw [hn hXs, hn hXt]
  rw [hes, het, hrs.ext hrt hc]

end Injective

/-! ## §3  `NormalizerCert.equations_agree` -/

section Agree

variable (S : Symbols TSig)

private theorem acSpec₁_equations (f : TSig.FunSym) :
    Theories.AC.equations f =
      Spine.swapEq f ++
        [((GTermPattern.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (GTermPattern.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := rfl

/-- **`NormalizerCert.equations_agree`**: every one of the eight equations.  Both sides normalize to
polynomial normal forms, whose denotations agree by `ring`. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ eqs S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  refine den_injective (isPoly_norm _) (isPoly_norm _) ?_
  rw [eqs, acSpec₁_equations, acSpec₁_equations, eqsWithoutAC] at hmem
  simp only [Spine.swapEq, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      den_norm_add, den_norm_neg, den_norm_mult, den_norm_zero, den_norm_one]
    ring

end Agree

/-! ## §4  Equality modulo the ring, by denotation -/

section Faithful

variable (S : Symbols TSig)

/-- **Two terms are equal modulo the ring axioms exactly when their normal forms denote the same
integer polynomial.** -/
theorem eqs_iff_den (s t : GTerm TSig) :
    EquationalEq (eqs S) s t ↔ den S (ringNorm S s) = den S (ringNorm S t) := by
  rw [isNormalizingFor (E := eqs S) (nm := top S)
    ⟨⟨top_stays_equal S, top_output_normal⟩, top_equations_agree S⟩ s t]
  exact ⟨congrArg (den S), den_injective (isPoly_norm s) (isPoly_norm t)⟩

end Faithful

end Tamalean.Metatheory.Theories.ExpRing
