module

public import Tamalean.Metatheory.Theories.DHModule.Steps
public import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Tamalean.Metatheory.Theories.ExpRing.RingLaws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.BagCountSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec Tamalean.Spec.Theories

/-!
# The module: its denotation in the free module, and faithfulness

`NormalizerCert.equations_agree` for `DHModule.top` (`top_equations_agree`).

* **The ring's equations**: both sides normalize to polynomial normal forms of the ring over this
  constructor (`isPoly_norm`), whose denotations in `MvPolynomial` (`ExpRing.den`) agree by `ring`.
* **The other equations** (exponentiation and the module's): both sides normalize to group normal
  forms (`isGrp_norm`), read in the free module `GTerm →₀ MvPolynomial GTerm ℤ` (`gden`): a factor
  over the base `b` with exponent `p` denotes `p` at `b`, a group normal form the sum of its
  factors.  `top` computes the module's operations on denotations: `gmult` is the sum
  (`gden_gmultTop`), `exp` the scalar action of the exponent's polynomial (`gden_expTop`), and
  `DH-neutral` is zero.  So each equation is an identity of modules, closed by `module`.
* **Group normal forms are determined by their denotation** (`gden_injective`): a factor's exponent
  is the coefficient at its base, which is nonzero; factors over distinct bases are read back one by
  one, and a sorted list is determined by its elements.

Importing this module puts Mathlib's `MvPolynomial` notation in scope, as `ExpRing.Polynomial`
does, so it is imported privately (`NormalizeSpec.lean`).
-/

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly den)
open Tamalean.Engine.Theories.ExpRing (rmul)
open Tamalean.Engine.Theories.DHGroup (gmul)

variable {TSig : GTermSignature}

section Denotation

variable (S : Symbols TSig)

/-- The denotation of a factor: its exponent's polynomial at its base. -/
noncomputable def fden (v : GTerm TSig) : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ :=
  Finsupp.single (fbase S.exp v) (den S.toRing (fexp S.exp S.one v))

/-- **The denotation of a term** in the free module: the sum of its factors' denotations.  It reads
the term's `gmult`-comb only, so it is the element a term writes out when the term is a group normal
form (`IsGrp`), which is where it is used. -/
noncomputable def gden (t : GTerm TSig) : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ :=
  ((xflat S.gmult S.neutral t).map (fden S)).sum

variable {S}

theorem den_gmul' (a b : GTerm TSig) :
    den S.toRing (gmul S.add S.neg S.zero a b) = den S.toRing a + den S.toRing b :=
  ExpRing.den_gmul a b

theorem den_zero' : den S.toRing (.func S.zero [] : GTerm TSig) = 0 := ExpRing.den_zero

theorem den_one' : den S.toRing (.func S.one [] : GTerm TSig) = 1 := ExpRing.den_one

theorem fden_mkF {b p : GTerm TSig} (hb : ¬ Spine.IsApp S.exp b) :
    fden S (mkF S.exp S.one b p) = Finsupp.single b (den S.toRing p) := by
  rw [fden, fbase_mkF hb, fexp_mkF hb]

/-- **Inserting a factor adds its denotation.** -/
theorem sum_ins {f : GTerm TSig} (hf : IsFactor S f) : ∀ {L : List (GTerm TSig)},
    (∀ v ∈ L, IsFactor S v) → ((ins S f L).map (fden S)).sum = fden S f + (L.map (fden S)).sum
  | [], _ => by simp [ins]
  | g :: gs, hL => by
      have hg := hL g (by simp)
      by_cases hb : fbase S.exp f = fbase S.exp g
      · have hsum : fden S f + fden S g = Finsupp.single (fbase S.exp g)
            (den S.toRing (gmul S.add S.neg S.zero (fexp S.exp S.one f) (fexp S.exp S.one g))) := by
          rw [fden, fden, hb, den_gmul', Finsupp.single_add]
        simp only [ins, ite_eq_left hb, List.map_cons, List.sum_cons, ← add_assoc, hsum]
        split
        · rename_i h0; rw [h0, den_zero', Finsupp.single_zero, zero_add]
        · simp only [List.map_cons, List.sum_cons, fden_mkF hg.base.2.2.1]
      · simp only [ins, ite_eq_right hb, List.map_cons, List.sum_cons]
        rw [sum_ins hf (L := gs) (fun v hv => hL v (by simp [hv]))]
        abel

/-- **Merging a list of factors into another adds their denotations.** -/
theorem sum_foldr {L : List (GTerm TSig)} (hL : ∀ v ∈ L, IsFactor S v)
    (hn : (L.map (fbase S.exp)).Nodup) : ∀ {M : List (GTerm TSig)}, (∀ v ∈ M, IsFactor S v) →
    ((M.foldr (ins S) L).map (fden S)).sum = (L.map (fden S)).sum + (M.map (fden S)).sum
  | [], _ => by simp
  | m :: ms, hM => by
      have hms : ∀ v ∈ ms, IsFactor S v := fun v hv => hM v (by simp [hv])
      rw [List.foldr_cons, sum_ins (hM m (by simp)) (foldr_spec hL hn hms).1, sum_foldr hL hn hms]
      simp only [List.map_cons, List.sum_cons]
      abel

theorem gden_encode {L : List (GTerm TSig)} (hL : ∀ v ∈ L, IsFactor S v) :
    gden S (encode S.gmult S.neutral L) = (L.map (fden S)).sum := by
  rw [gden, IsGrp.xflat_eq hL]

theorem gden_insertAll {L : List (GTerm TSig)} (hL : ∀ v ∈ L, IsFactor S v) :
    gden S (encode S.gmult S.neutral (insertAll L [])) = (L.map (fden S)).sum := by
  have hp : (insertAll L []).Perm L := perm_insertAll_nil L
  rw [gden_encode (fun v hv => hL v (hp.subset hv))]
  exact (hp.map _).sum_eq

/-- **`gmult` is the sum** on group normal forms. -/
theorem gden_gmultTop {a b : GTerm TSig} (ha : IsGrp S a) (hb : IsGrp S b) :
    gden S (gmultTop S a b) = gden S a + gden S b := by
  obtain ⟨La, _, hLa, hna, rfl⟩ := ha
  obtain ⟨Lb, _, hLb, _, rfl⟩ := hb
  rw [gmultTop, IsGrp.xflat_eq hLa, IsGrp.xflat_eq hLb, gden_insertAll (foldr_spec hLa hna hLb).1,
    sum_foldr hLa hna hLb, gden_encode hLa, gden_encode hLb]

theorem gden_neutral : gden S (.func S.neutral [] : GTerm TSig) = 0 := by
  simp [gden, ACU.xflat_unit]

/-- Scaling every factor's exponent scales the denotation. -/
theorem sum_scale {e : GTerm TSig} (he : IsPoly S.toRing (top S) e) : ∀ {L : List (GTerm TSig)},
    (∀ c ∈ L, IsFactor S c) →
    ((L.map fun c => mkF S.exp S.one (fbase S.exp c) (rmul S.toRing (fexp S.exp S.one c) e)).map
      (fden S)).sum = den S.toRing e • (L.map (fden S)).sum
  | [], _ => by simp
  | c :: cs, hL => by
      have hc := hL c (by simp)
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [sum_scale he (L := cs) (fun v hv => hL v (by simp [hv])), fden_mkF hc.base.2.2.1,
        ExpRing.den_rmul hc.poly he, fden, Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- **`exp` is the scalar action** of the exponent's polynomial on group normal forms. -/
theorem gden_expTop {b e : GTerm TSig} (hb : IsGrp S b) (he : IsPoly S.toRing (top S) e) :
    gden S (expTop S b e) = den S.toRing e • gden S b := by
  by_cases h0 : e = .func S.zero []
  · rw [expTop, ite_eq_left h0, gden_neutral, h0, den_zero', zero_smul]
  obtain ⟨Lb, _, hLb, _, rfl⟩ := hb
  rw [expTop_encode hLb he h0, gden_insertAll (fun v hv => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      exact (hLb c hc).scale he h0), gden_encode hLb]
  exact sum_scale he hLb

/-! ### Group normal forms are determined by their denotation -/

theorem sum_apply_not {L : List (GTerm TSig)} {B : GTerm TSig}
    (hB : B ∉ L.map (fbase S.exp)) : (L.map (fden S)).sum B = 0 := by
  induction L with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hB
      simp only [List.map_cons, List.sum_cons, FunLike.coe_add, Pi.add_apply, ih hB.2, fden,
        Finsupp.single_apply, ite_eq_right hB.1, add_zero]

theorem sum_apply_mem {L : List (GTerm TSig)} (hn : (L.map (fbase S.exp)).Nodup) {v : GTerm TSig}
    (hv : v ∈ L) : (L.map (fden S)).sum (fbase S.exp v) = den S.toRing (fexp S.exp S.one v) := by
  induction L with
  | nil => simp at hv
  | cons w ws ih =>
      simp only [List.map_cons, List.nodup_cons] at hn
      simp only [List.map_cons, List.sum_cons, FunLike.coe_add, Pi.add_apply]
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [sum_apply_not hn.1, fden, Finsupp.single_eq_same, add_zero]
      · have hne : fbase S.exp w ≠ fbase S.exp v := fun h => hn.1 (h ▸ List.mem_map_of_mem hv)
        rw [ih hn.2 hv, fden, Finsupp.single_apply, ite_eq_right hne.symm, zero_add]

/-- A factor's exponent denotes a nonzero polynomial. -/
theorem IsFactor.den_ne_zero {v : GTerm TSig} (hv : IsFactor S v) :
    den S.toRing (fexp S.exp S.one v) ≠ 0 := fun h =>
  hv.ne_zero (ExpRing.den_injective hv.poly ExpRing.isPoly_zero (by rw [h, den_zero']))

private theorem mem_of_gden {Ls Lt : List (GTerm TSig)} (hLs : ∀ v ∈ Ls, IsFactor S v)
    (hns : (Ls.map (fbase S.exp)).Nodup) (hLt : ∀ v ∈ Lt, IsFactor S v)
    (hnt : (Lt.map (fbase S.exp)).Nodup)
    (h : (Ls.map (fden S)).sum = (Lt.map (fden S)).sum) {v : GTerm TSig} (hv : v ∈ Ls) :
    v ∈ Lt := by
  have hsv := sum_apply_mem hns hv
  rw [h] at hsv
  by_cases hB : fbase S.exp v ∈ Lt.map (fbase S.exp)
  · obtain ⟨w, hw, hwv⟩ := List.mem_map.mp hB
    have hfw := hLt w hw
    rw [← hwv, sum_apply_mem hnt hw] at hsv
    have hp : fexp S.exp S.one w = fexp S.exp S.one v :=
      ExpRing.den_injective hfw.poly (hLs v hv).poly hsv
    rw [(hLs v hv).eq, ← hwv, ← hp, ← hfw.eq]
    exact hw
  · rw [sum_apply_not hB] at hsv
    exact absurd hsv.symm (hLs v hv).den_ne_zero

/-- **Group normal forms are determined by their denotation.** -/
theorem gden_injective {s t : GTerm TSig} (hs : IsGrp S s) (ht : IsGrp S t)
    (h : gden S s = gden S t) : s = t := by
  obtain ⟨Ls, hss, hLs, hns, rfl⟩ := hs
  obtain ⟨Lt, hst, hLt, hnt, rfl⟩ := ht
  rw [gden_encode hLs, gden_encode hLt] at h
  have hp : Ls.Perm Lt := (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ hns)
    (List.Nodup.of_map _ hnt)).mpr fun v =>
      ⟨mem_of_gden hLs hns hLt hnt h, mem_of_gden hLt hnt hLs hns h.symm⟩
  rw [sorted_eq_of_perm hss hst hp]

end Denotation

/-! ## `NormalizerCert.equations_agree` -/

section Agree

variable (S : Symbols TSig)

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

theorem den_norm_zero : den S.toRing (norm (top S) (.func S.zero [])) = 0 := den_zero'

theorem den_norm_one : den S.toRing (norm (top S) (.func S.one [])) = 1 := den_one'

theorem gden_norm_gmult (a b : GTerm TSig) :
    gden S (norm (top S) (.func S.gmult [a, b])) =
      gden S (norm (top S) a) + gden S (norm (top S) b) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_gmult]
  exact gden_gmultTop (isGrp_norm S a) (isGrp_norm S b)

theorem gden_norm_exp (b e : GTerm TSig) :
    gden S (norm (top S) (.func S.exp [b, e])) =
      den S.toRing (norm (top S) e) • gden S (norm (top S) b) := by
  simp only [norm_func, List.map_cons, List.map_nil, top_exp]
  exact gden_expTop (isGrp_norm S b) (isPoly_norm S e)

theorem gden_norm_neutral : gden S (norm (top S) (.func S.neutral [])) = 0 := gden_neutral

private theorem acSpec₁_equations (f : TSig.FunSym) :
    Theories.AC.equations f =
      Spine.swapEq f ++
        [((GTermPattern.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (GTermPattern.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := rfl

/-- Every equation is one of the ring's, or one of AC for `gmult`, exponentiation's or the
module's. -/
theorem mem_eqs {e : GTermPattern TSig × GTermPattern TSig} (h : e ∈ EquationalTheory.equations S) :
    e ∈ ExpRing.eqs S.toRing ∨ e ∈ (AC.acSpec₁ S.gmult).equations ++ DHRing.expRules S.toDHRing ++
      modRules S := by
  simp only [eqs_eq, eqsWithoutAC, DHRing.eqsWithoutAC, acSpec, AC.ACSpec.equations, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append] at h
  simp only [ExpRing.eqs_eq, AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append]
  rcases h with (h | h | h) | (h | h) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

/-- **The ring's equations agree**: by the ring's denotation. -/
theorem ring_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ ExpRing.eqs S.toRing →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  refine ExpRing.den_injective (isPoly_norm S _) (isPoly_norm S _) ?_
  rw [ExpRing.eqs, acSpec₁_equations, acSpec₁_equations, ExpRing.eqsWithoutAC] at hmem
  simp only [Spine.swapEq, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      Symbols.toRing_add, Symbols.toRing_neg, Symbols.toRing_zero, Symbols.toRing_mult,
      Symbols.toRing_one, den_norm_add, den_norm_neg, den_norm_mult, den_norm_zero, den_norm_one]
    ring

/-- **The equations of the group elements agree**: AC for `gmult`, exponentiation's and the
module's, by the denotation in the free module. -/
theorem module_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ (AC.acSpec₁ S.gmult).equations ++ DHRing.expRules S.toDHRing ++
      modRules S → ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  refine gden_injective (isGrp_norm S _) (isGrp_norm S _) ?_
  rw [AC.acSpec₁_equations, acSpec₁_equations] at hmem
  simp only [Spine.swapEq, DHRing.expRules, modRules, List.cons_append, List.nil_append,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      gden_norm_gmult, gden_norm_exp, gden_norm_neutral, den_norm_add,
      den_norm_mult, den_norm_zero, den_norm_one]
    module

/-- **`NormalizerCert.equations_agree`**. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ EquationalTheory.equations S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  rcases mem_eqs S hmem with h | h
  · exact ring_agree S lhs rhs h tv
  · exact module_agree S lhs rhs h tv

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

end Tamalean.Metatheory.Theories.DHModule
