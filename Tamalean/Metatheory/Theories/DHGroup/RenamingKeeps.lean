module

public import Tamalean.Metatheory.Search.RenamingKeeps
public import Tamalean.Metatheory.Theories.DHGroup.Composable
import Tamalean.Metatheory.Theories.DHGroup.Signed
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theory.SortedInsertSound

/-!
# Diffie–Hellman keeps a normal exponentiation under renaming

The realization of a solved leaf reads, at the head of each of its normal-form conditions, that the
carrier keeps a normal application under renaming (`Normalization.RenamingKeeps`).  Over
Diffie–Hellman with the layer of a model's equations, the conditions the checker writes are at
`exp`, from the cases of its table (`expVariants`), and at the ground equations' heads.  This file
proves the law at `exp` (`withDestructors_renamingKeeps_exp`), and so the carrier's law at the heads
of its tables (`withDestructors_tableHeadsKept`).

**Why it holds.**  `exp(b, e)` of two normal forms is a normal form exactly where `e` is not `one`,
`b` is not `DH-neutral`, and `b` is no exponentiation.  An injective renaming of atoms reflects
equality of normal forms (`IsNormalizingFor.renamed_inj`), so the renamed `e` is not `one` and the
renamed `b` is not `DH-neutral`.  That the renamed `b` is no exponentiation is the substance
(`renamed_kinds`), by induction on the size of the normal form `b`:

* an atom stays an atom, a constructor stays one, and at a rule's head a normal application stays
  one (`destrTop_rule_renamed`);
* a normal exponentiation stays one, by the induction on its base;
* a normal product or inverse never becomes a single atom, such as an exponentiation: the
  coefficient of every term in the normal form of the renamed product is that of the term's
  preimage in the product (the degree law, `coef_gmul`, with the induction on the product's
  atoms, which stay atoms), so a product renamed to an atom would have a single atom with
  coefficient `1`, and the normal form of such a product is that atom (`gNF_congr`).

The order of a product's factors does not survive a renaming, so the law fails at `mult` with the
identity; it is not needed there, as no table of the carrier has a normal-form pattern at `mult`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.SymbolNormalizer (actionTable actionUnitExponent actionNeutralBase
  actionCollapse actionTower actionIrreducible)
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)

variable {TSig : GTermSignature} [Destructors TSig]

/-! ## Sums over a signed bag -/

section Bag

/-- **The signed sum of `f` over a signed bag**: the numerator's values less the denominator's. -/
@[expose] def bsum (f : GTerm TSig → Int) (X : SBag TSig) : Int :=
  (X.1.map f).sum - (X.2.map f).sum

theorem bsum_gadd (f : GTerm TSig → Int) (X Y : SBag TSig) :
    bsum f (gadd X Y) = bsum f X + bsum f Y := by
  simp only [bsum, gadd_fst, gadd_snd, List.map_append, List.sum_append]
  omega

theorem bsum_swap (f : GTerm TSig → Int) (X : SBag TSig) : bsum f X.swap = - bsum f X := by
  simp only [bsum, Prod.fst_swap, Prod.snd_swap]
  omega

theorem bsum_congr {f g : GTerm TSig → Int} {X : SBag TSig}
    (h : ∀ a, InBag a X → f a = g a) : bsum f X = bsum g X := by
  unfold bsum
  rw [List.map_congr_left fun a ha => h a (Or.inl ha),
    List.map_congr_left fun a ha => h a (Or.inr ha)]

theorem bsum_map (f : GTerm TSig → Int) (g : GTerm TSig → GTerm TSig) (X : SBag TSig) :
    bsum f (X.1.map g, X.2.map g) = bsum (f ∘ g) X := by
  simp [bsum, List.map_map]

private theorem sum_indicator [DecidableEq (GTerm TSig)] (y : GTerm TSig) :
    ∀ l : List (GTerm TSig), ((l.map fun a => if y = a then (1 : Int) else 0).sum) = l.count y
  | [] => rfl
  | a :: l => by
      rw [List.map_cons, List.sum_cons, sum_indicator y l, List.count_cons]
      by_cases h : y = a
      · subst h; simp; omega
      · have : (a == y) = false := by simpa using Ne.symm h
        simp [h, this]

theorem bsum_indicator (y : GTerm TSig) (X : SBag TSig) :
    bsum (fun a => if y = a then 1 else 0) X = gcoef y X := by
  unfold bsum gcoef
  rw [sum_indicator, sum_indicator]

theorem exists_of_bsum_ne_zero {f : GTerm TSig → Int} {X : SBag TSig} (h : bsum f X ≠ 0) :
    ∃ a, InBag a X ∧ f a ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  rw [bsum_congr (g := fun _ => 0) hne]
  simp [bsum]

end Bag

/-- A proper subterm is smaller. -/
private theorem sizeOf_lt_of_subterm_ne {u t : GTerm TSig} (h : u.IsSubterm t) (hne : u ≠ t) :
    sizeOf u < sizeOf t := by
  cases h with
  | refl => exact absurd rfl hne
  | func ha hsub =>
      have h1 := IsSubterm.sizeOf_le hsub
      have h2 := List.sizeOf_lt_of_mem ha
      simp only [GTerm.func.sizeOf_spec]
      omega

theorem not_isApp_fresh (f : TSig.FunSym) (n : Nat) : ¬ Spine.IsApp f (GTerm.fresh n : GTerm TSig) := by
  rintro ⟨_, _, h⟩; cases h

theorem not_isApp_const (f : TSig.FunSym) (c : String) :
    ¬ Spine.IsApp f (GTerm.const c : GTerm TSig) := by
  rintro ⟨_, _, h⟩; cases h

/-! ## The carrier -/

variable (S : Symbols TSig) (D : DestructorRules TSig) (hc : (rtheory S).Composable)
  (hd : D.DisjointFrom (rtheory S))

section Carrier

include hd in
/-- **No rule of the layer is at a symbol of the group**: the rules' heads are foreign to it. -/
theorem ruleFor_dh {g : TSig.FunSym}
    (hg : g = S.exp ∨ g = S.mult ∨ g = S.inv ∨ g = S.one ∨ g = S.neutral) : D.ruleFor g = none := by
  cases h : D.ruleFor g with
  | none => rfl
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some h
      have := hd.head_opaque r hr
      rw [rtheory_isOpaque] at this
      rcases hg with h | h | h | h | h <;> simp [opaqueGate, h] at this

/-- **Away from a rule's head, the layer is the group's normalizing constructor.** -/
theorem destrNorm_dh {g : TSig.FunSym} (hg : D.ruleFor g = none) (xs : List (GTerm TSig)) :
    norm (destrTop (rtheory S) D) (.func g xs) = top S g (xs.map (norm (destrTop (rtheory S) D))) := by
  rw [norm_func, destrTop_of_none _ D hg, rtheory_top]

include hd in
/-- **The coefficients of a normal form are those of its atoms' normal forms**, over its signed
bag: the layer normalizes the group's symbols as the group does (`coef_gmul`, `coef_ginv`). -/
theorem coef_destrNorm (x : GTerm TSig) :
    ∀ t : GTerm TSig, coef S.mult S.inv S.one x (norm (destrTop (rtheory S) D) t) =
      bsum (fun a => coef S.mult S.inv S.one x (norm (destrTop (rtheory S) D) a))
        (gflat S.mult S.inv S.one t) := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      rw [destrNorm_dh S D (ruleFor_dh S D hd (.inr (.inl rfl))), List.map_cons, List.map_cons,
        List.map_nil, top_mult, coef_gmul, iha, ihb, gflat_mult, bsum_gadd]
  | neg a iha =>
      rw [destrNorm_dh S D (ruleFor_dh S D hd (.inr (.inr (.inl rfl)))), List.map_cons,
        List.map_nil, top_inv, coef_ginv, iha, gflat_inv, bsum_swap]
  | unit =>
      rw [destrNorm_dh S D (ruleFor_dh S D hd (.inr (.inr (.inr (.inl rfl))))), List.map_nil,
        top_nil, coef_one, gflat_one]
      simp [bsum]
  | atom t ht =>
      rw [gflat_atom ht]
      simp [bsum]

/-- An application is a group atom exactly where its head and its number of arguments make it
one. -/
theorem isGAtom_func_iff {g : TSig.FunSym} {xs ys : List (GTerm TSig)}
    (hl : xs.length = ys.length) (h : IsGAtom S.mult S.inv S.one (.func g xs)) :
    IsGAtom S.mult S.inv S.one (.func g ys) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, he⟩
    cases he
    match xs, hl with
    | [a', b'], _ => exact h1 ⟨a', b', rfl⟩
  · intro a he
    cases he
    match xs, hl with
    | [a'], _ => exact h2 a' rfl
  · intro he
    cases he
    match xs, hl with
    | [], _ => exact h3 rfl

/-- **A renamed group atom is one**: names go to names. -/
theorem isGAtom_substFresh {σ : Nat → GTerm TSig}
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) {t : GTerm TSig}
    (ht : IsGAtom S.mult S.inv S.one t) : IsGAtom S.mult S.inv S.one (t.substFresh σ) := by
  match t with
  | .fresh k =>
      rw [GTerm.substFresh_fresh]
      rcases hatom k with ⟨n, hn⟩ | ⟨c, hc⟩
      · rw [hn]; exact isGAtom_fresh n
      · rw [hc]; exact isGAtom_const c
  | .const c => exact ht
  | .func g xs =>
      rw [GTerm.substFresh_func]
      exact isGAtom_func_iff S (by simp) ht

/-- **The signed bag of a renamed term is the renamed signed bag.** -/
theorem gflat_substFresh {σ : Nat → GTerm TSig}
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) :
    ∀ t : GTerm TSig, gflat S.mult S.inv S.one (t.substFresh σ) =
      ((gflat S.mult S.inv S.one t).1.map (·.substFresh σ),
        (gflat S.mult S.inv S.one t).2.map (·.substFresh σ)) := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      simp only [GTerm.substFresh_func, List.map_cons, List.map_nil, gflat_mult, iha, ihb]
      simp [gadd]
  | neg a iha =>
      simp only [GTerm.substFresh_func, List.map_cons, List.map_nil, gflat_inv, iha]
      rfl
  | unit => simp [GTerm.substFresh_func, gflat_one]
  | atom t ht =>
      rw [gflat_atom ht, gflat_atom (isGAtom_substFresh S hatom ht)]
      rfl

/-- **A canonical product or inverse is the group's normal form of its signed bag.** -/
theorem eq_gNF_of_fix {g : TSig.FunSym} {xs : List (GTerm TSig)}
    (hg : (g = S.mult ∧ xs.length = 2) ∨ (g = S.inv ∧ xs.length = 1))
    (hfix : top S g xs = .func g xs) :
    GTerm.func g xs = gNF S.mult S.inv S.one (gflat S.mult S.inv S.one (.func g xs)) := by
  rcases hg with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · match xs, hl with
    | [x, y], _ =>
        calc GTerm.func S.mult [x, y] = top S S.mult [x, y] := hfix.symm
          _ = gmul S.mult S.inv S.one x y := top_mult S x y
          _ = _ := by rw [gflat_mult]; rfl
  · match xs, hl with
    | [x], _ =>
        calc GTerm.func S.inv [x] = top S S.inv [x] := hfix.symm
          _ = ginv S.mult S.inv S.one x := top_inv S x
          _ = _ := by rw [gflat_inv]; rfl

/-- **The group's normal form of a single atom is the atom.** -/
theorem gNF_single {a : GTerm TSig} :
    gNF S.mult S.inv S.one ([a], []) = a := by
  rw [gNF_of_reduced (reduced_of_sorted_nil (List.pairwise_singleton _ _))]
  rfl

end Carrier

/-! ## The kinds of a renamed normal form -/

section Kinds

variable (hE : (RTheory.withDestructors (rtheory S) D hc hd).equations.nameFree = true)
  {σ : Nat → GTerm TSig} (hinj : ∀ k k', σ k = σ k' → k = k')
  (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c)

include hE hinj hatom

/-- A renaming reflects equality of normal forms (`IsNormalizingFor.renamed_inj`). -/
theorem destrNorm_renamed_inj {s t : GTerm TSig} (hs : ∀ k c, σ k = .const c → c ∉ termConsts s)
    (ht : ∀ k c, σ k = .const c → c ∉ termConsts t)
    (hst : norm (destrTop (rtheory S) D) (s.substFresh σ) =
      norm (destrTop (rtheory S) D) (t.substFresh σ)) :
    norm (destrTop (rtheory S) D) s = norm (destrTop (rtheory S) D) t :=
  (RTheory.rNorm_isNormalizingFor (RTheory.withDestructors (rtheory S) D hc hd)).renamed_inj hE
    hinj hatom hs ht hst

/-- **The kinds of a renamed normal form**, by induction on its size: a renamed group atom
normalizes to one; a renamed normal form that is no exponentiation normalizes to none; and a
renamed normal exponentiation normalizes to the exponentiation of its renamed arguments' normal
forms. -/
theorem renamed_kinds : ∀ (n : Nat) (b : GTerm TSig), sizeOf b ≤ n →
    norm (destrTop (rtheory S) D) b = b → (∀ k c, σ k = .const c → c ∉ termConsts b) →
    (IsGAtom S.mult S.inv S.one b →
      IsGAtom S.mult S.inv S.one (norm (destrTop (rtheory S) D) (b.substFresh σ))) ∧
    (¬ Spine.IsApp S.exp b →
      ¬ Spine.IsApp S.exp (norm (destrTop (rtheory S) D) (b.substFresh σ))) ∧
    (∀ c d, b = .func S.exp [c, d] →
      norm (destrTop (rtheory S) D) (b.substFresh σ) =
        .func S.exp [norm (destrTop (rtheory S) D) (c.substFresh σ),
          norm (destrTop (rtheory S) D) (d.substFresh σ)]) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hsize hb hcl
  have hidem : ∀ t, (norm (destrTop (rtheory S) D)) ((norm (destrTop (rtheory S) D)) t) = (norm (destrTop (rtheory S) D)) t :=
    RTheory.rNorm_idempotent (RTheory.withDestructors (rtheory S) D hc hd)
  -- the induction at a proper subterm of `b`
  have hsub : ∀ u, u.IsSubterm b → u ≠ b → _ := fun u hu hne =>
    ih (sizeOf u) (Nat.lt_of_lt_of_le (sizeOf_lt_of_subterm_ne hu hne) hsize) u (Nat.le_refl _)
      (isNormalized_of_subterm (destrTop_topCanon (rtheory S) D hc hd) hu hb)
      fun k c hk hcu => hcl k c hk (termConsts_of_subterm hu hcu)
  have hone : (norm (destrTop (rtheory S) D)) (.func S.one []) = .func S.one [] := by
    rw [destrNorm_dh S D (ruleFor_dh S D hd (.inr (.inr (.inr (.inl rfl))))), List.map_nil,
      top_nil]
  have hneu : (norm (destrTop (rtheory S) D)) (.func S.neutral []) = .func S.neutral [] := by
    rw [destrNorm_dh S D (ruleFor_dh S D hd (.inr (.inr (.inr (.inr rfl))))), List.map_nil,
      top_nil]
  match b, hsize, hb, hcl, hsub with
  | .fresh k, _, _, _, _ =>
      rw [GTerm.substFresh_fresh]
      rcases hatom k with ⟨m, hm⟩ | ⟨c, hc'⟩
      · rw [hm, show norm (destrTop (rtheory S) D) (.fresh m) = .fresh m from rfl]
        exact ⟨fun _ => isGAtom_fresh m, fun _ => not_isApp_fresh _ _,
          fun _ _ h => by cases h⟩
      · rw [hc', show norm (destrTop (rtheory S) D) (.const c) = .const c from rfl]
        exact ⟨fun _ => isGAtom_const c, fun _ => not_isApp_const _ _,
          fun _ _ h => by cases h⟩
  | .const c, _, _, _, _ =>
      rw [GTerm.substFresh_const, show norm (destrTop (rtheory S) D) (.const c) = .const c from rfl]
      exact ⟨fun _ => isGAtom_const c, fun _ => not_isApp_const _ _,
        fun _ _ h => by cases h⟩
  | .func g args, hsize, hb, hcl, hsub =>
  have hargs : ∀ a ∈ args, (norm (destrTop (rtheory S) D)) a = a := fun a ha =>
    isNormalized_of_subterm (destrTop_topCanon (rtheory S) D hc hd) (.func ha (.refl _)) hb
  have hmapN : args.map (norm (destrTop (rtheory S) D)) = args := (List.map_congr_left hargs).trans (List.map_id _)
  have hfixL : destrTop (rtheory S) D g args = .func g args := by
    have := hb
    rw [norm_func, hmapN] at this
    exact this
  have hσ : (norm (destrTop (rtheory S) D)) ((GTerm.func g args).substFresh σ) =
      destrTop (rtheory S) D g (args.map fun a => (norm (destrTop (rtheory S) D)) (a.substFresh σ)) := by
    rw [GTerm.substFresh_func, norm_func, List.map_map]
    rfl
  cases hr : D.ruleFor g with
  | some r =>
      obtain ⟨hrm, rfl⟩ := D.ruleFor_some hr
      have hkeep := destrTop_rule_renamed (rtheory S) D hc hd hE hrm hinj hatom hargs
        (fun a ha k c hk hca => hcl k c hk (by
          rw [termConsts_func]; exact List.mem_flatMap.mpr ⟨a, ha, hca⟩)) hfixL
      rw [hσ, hkeep]
      have hop : opaqueGate S r.head = true := by simpa using hd.head_opaque r hrm
      simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not] at hop
      obtain ⟨⟨⟨⟨hne, hnm⟩, hni⟩, hno⟩, -⟩ := hop
      refine ⟨fun _ => isGAtom_func (fun h => hnm h.1) (fun h => hni h.1) (fun h => hno h.1),
        fun _ h => by obtain ⟨_, _, h⟩ := h; exact hne (GTerm.func.inj h).1,
        fun _ _ h => absurd (GTerm.func.inj h).1 hne⟩
  | none =>
  have hfix : top S g args = .func g args := by
    rw [destrTop_of_none _ D hr, rtheory_top] at hfixL; exact hfixL
  rw [hσ, destrTop_of_none _ D hr, rtheory_top S]
  by_cases hexp : g = S.exp ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hexp
    match args, hl, hargs, hfix, hsub, hcl, hb with
    | [c, d], _, hargs, hfix, hsub, hcl, hb =>
    have hcanon : Canon S (.func S.exp [c, d]) := by
      have := canon_c_to_r _ D hd ((isNormalized_iff_canon (destrTop_topCanon _ D hc hd) _).mp hb)
      rwa [rtheory_top] at this
    obtain ⟨-, -, hd1, hcn, hca⟩ := (canon_exp S).mp hcanon
    have hcl' : ∀ u ∈ [c, d], ∀ k c', σ k = .const c' → c' ∉ termConsts u :=
      fun u hu k c' hk hcu => hcl k c' hk (by
        rw [termConsts_func]; exact List.mem_flatMap.mpr ⟨u, hu, hcu⟩)
    have hcleanOne : ∀ k c', σ k = .const c' → c' ∉ termConsts (.func S.one [] : GTerm TSig) :=
      fun _ _ _ h => by simp [termConsts_func] at h
    have hcleanNeu :
        ∀ k c', σ k = .const c' → c' ∉ termConsts (.func S.neutral [] : GTerm TSig) :=
      fun _ _ _ h => by simp [termConsts_func] at h
    have hd' : (norm (destrTop (rtheory S) D)) (d.substFresh σ) ≠ .func S.one [] := by
      intro h
      apply hd1
      have := destrNorm_renamed_inj S D hc hd hE hinj hatom (hcl' d (by simp)) hcleanOne
        (by rw [h, GTerm.substFresh_func, List.map_nil, hone])
      rw [hargs d (by simp), hone] at this
      exact this
    have hc' : (norm (destrTop (rtheory S) D)) (c.substFresh σ) ≠ .func S.neutral [] := by
      intro h
      apply hcn
      have := destrNorm_renamed_inj S D hc hd hE hinj hatom (hcl' c (by simp)) hcleanNeu
        (by rw [h, GTerm.substFresh_func, List.map_nil, hneu])
      rw [hargs c (by simp), hneu] at this
      exact this
    have hca' := ((hsub c (.func (by simp) (.refl _)) (by
      intro h; have := congrArg sizeOf h; simp at this; omega)).2.1 hca)
    have hres : top S S.exp [(norm (destrTop (rtheory S) D)) (c.substFresh σ), (norm (destrTop (rtheory S) D)) (d.substFresh σ)] =
        .func S.exp [(norm (destrTop (rtheory S) D)) (c.substFresh σ), (norm (destrTop (rtheory S) D)) (d.substFresh σ)] := by
      rw [top_exp]; exact DHMonoid.expTop_other hd' hc' hca'
    simp only [List.map_cons, List.map_nil]
    rw [hres]
    refine ⟨fun _ => isGAtom_func (fun h => S.exp_ne_mult h.1) (fun h => S.exp_ne_inv h.1)
      (fun h => S.exp_ne_one h.1), fun h => absurd ⟨c, d, rfl⟩ h, fun c' d' h => ?_⟩
    cases h
    rfl
  by_cases hgrp : (g = S.mult ∧ args.length = 2) ∨ (g = S.inv ∧ args.length = 1)
  · -- a normal product or inverse: no exponentiation after renaming
    have hng : ¬ IsGAtom S.mult S.inv S.one (.func g args) := by
      rintro ⟨h1, h2, -⟩
      rcases hgrp with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
      · match args, hl, h1 with
        | [x, y], _, h1 => exact h1 ⟨x, y, rfl⟩
      · match args, hl, h2 with
        | [x], _, h2 => exact h2 x rfl
    have hgexp : g ≠ S.exp := by
      rcases hgrp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact S.exp_ne_mult.symm
      · exact S.exp_ne_inv.symm
    refine ⟨fun h => absurd h hng, fun _ hz => ?_, fun _ _ h => absurd (GTerm.func.inj h).1 hgexp⟩
    -- the renamed normal form `z` is an exponentiation, an atom of the group
    set z := top S g (args.map fun a => (norm (destrTop (rtheory S) D)) (a.substFresh σ)) with hzdef
    have hzN : (norm (destrTop (rtheory S) D)) ((GTerm.func g args).substFresh σ) = z := by
      rw [hσ, destrTop_of_none _ D hr, rtheory_top]
    obtain ⟨p, q, hzpq⟩ := hz
    have hzatom : IsGAtom S.mult S.inv S.one z := by
      rw [hzpq]
      exact isGAtom_func (fun h => S.exp_ne_mult h.1) (fun h => S.exp_ne_inv h.1)
        (fun h => S.exp_ne_one h.1)
    set X := gflat S.mult S.inv S.one (.func g args) with hX
    -- the atoms of the bag are proper subterms, normal and clean
    have hatoms : ∀ a, InBag a X → IsGAtom S.mult S.inv S.one a ∧ a.IsSubterm (.func g args) :=
      fun a ha => gflat_atoms _ a ha
    have hneb : ∀ a, InBag a X → a ≠ .func g args := fun a ha he =>
      hng (he ▸ (hatoms a ha).1)
    have hcla : ∀ a, InBag a X → ∀ k c, σ k = .const c → c ∉ termConsts a :=
      fun a ha k c hk hca => hcl k c hk (termConsts_of_subterm (hatoms a ha).2 hca)
    have hNa : ∀ a, InBag a X → (norm (destrTop (rtheory S) D)) a = a := fun a ha =>
      isNormalized_of_subterm (destrTop_topCanon (rtheory S) D hc hd) (hatoms a ha).2 hb
    have hIH : ∀ a, InBag a X → IsGAtom S.mult S.inv S.one ((norm (destrTop (rtheory S) D)) (a.substFresh σ)) :=
      fun a ha => (hsub a (hatoms a ha).2 (hneb a ha)).1 (hatoms a ha).1
    have hinjA : ∀ a a', InBag a X → InBag a' X → (norm (destrTop (rtheory S) D)) (a.substFresh σ) = (norm (destrTop (rtheory S) D)) (a'.substFresh σ) →
        a = a' := fun a a' ha ha' h => by
      have := destrNorm_renamed_inj S D hc hd hE hinj hatom (hcla a ha) (hcla a' ha') h
      rwa [hNa a ha, hNa a' ha'] at this
    -- the coefficients of `z`, over the bag
    have hcoef : ∀ x, coef S.mult S.inv S.one x z =
        bsum (fun a => if x = (norm (destrTop (rtheory S) D)) (a.substFresh σ) then 1 else 0) X := by
      intro x
      rw [← hzN, coef_destrNorm S D hd x, gflat_substFresh S hatom, bsum_map]
      refine bsum_congr fun a ha => ?_
      simp only [Function.comp, coef, gflat_atom (hIH a ha), gcoef]
      by_cases hxa : x = (norm (destrTop (rtheory S) D)) (a.substFresh σ)
      · subst hxa; simp
      · simp [hxa, Ne.symm hxa]
    have hcoefz : ∀ x, coef S.mult S.inv S.one x z = if x = z then 1 else 0 := by
      intro x
      simp only [coef, gflat_atom hzatom, gcoef]
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz, Ne.symm hxz]
    -- one atom of the bag is renamed to `z`
    obtain ⟨a₀, ha₀, hz₀⟩ : ∃ a₀, InBag a₀ X ∧ (norm (destrTop (rtheory S) D)) (a₀.substFresh σ) = z := by
      have h1 := (hcoef z).symm.trans (hcoefz z)
      simp only [ite_true] at h1
      obtain ⟨a, ha, hne⟩ := exists_of_bsum_ne_zero (f := fun a =>
        if z = (norm (destrTop (rtheory S) D)) (a.substFresh σ) then (1 : Int) else 0) (by rw [h1]; decide)
      by_cases hza : z = (norm (destrTop (rtheory S) D)) (a.substFresh σ)
      · exact ⟨a, ha, hza.symm⟩
      · simp [hza] at hne
    -- so the bag has the coefficients of that atom alone
    have hcoefX : ∀ y, gcoef y X = gcoef y ([a₀], []) := by
      intro y
      by_cases hy : InBag y X
      · rw [← bsum_indicator y X,
          bsum_congr (g := fun a => if (norm (destrTop (rtheory S) D)) (y.substFresh σ) = (norm (destrTop (rtheory S) D)) (a.substFresh σ) then 1 else 0)
            (fun a ha => by
              by_cases hya : y = a
              · subst hya; simp
              · have hne : (norm (destrTop (rtheory S) D)) (y.substFresh σ) ≠
                    (norm (destrTop (rtheory S) D)) (a.substFresh σ) :=
                  fun h => hya (hinjA y a hy ha h)
                simp [hya, hne]),
          ← hcoef, hcoefz]
        simp only [gcoef, List.count_singleton, List.count_nil]
        by_cases hya : y = a₀
        · subst hya; simp [hz₀]
        · have : (norm (destrTop (rtheory S) D)) (y.substFresh σ) ≠ z := fun h =>
            hya (hinjA y a₀ hy ha₀ (h.trans hz₀.symm))
          simp [this, Ne.symm hya]
      · have hy1 : y ∉ X.1 := fun h => hy (.inl h)
        have hy2 : y ∉ X.2 := fun h => hy (.inr h)
        have hya : y ≠ a₀ := fun h => hy (h ▸ ha₀)
        simp [gcoef, List.count_eq_zero_of_not_mem hy1, List.count_eq_zero_of_not_mem hy2,
          Ne.symm hya]
    have hbX := eq_gNF_of_fix S hgrp hfix
    rw [gNF_congr hcoefX, gNF_single] at hbX
    exact hng (hbX ▸ (hatoms a₀ ha₀).1)
  · -- any other application keeps its head and its number of arguments
    have hid : top S g (args.map fun a => (norm (destrTop (rtheory S) D)) (a.substFresh σ)) =
        .func g (args.map fun a => (norm (destrTop (rtheory S) D)) (a.substFresh σ)) := by
      refine top_id S g _ (fun h => ?_) (fun h => ?_)
      · rcases h with ⟨h1 | h1, h2⟩
        · exact hgrp (.inl ⟨h1, by simpa using h2⟩)
        · exact hexp ⟨h1, by simpa using h2⟩
      · exact hgrp (.inr ⟨h.1, by simpa using h.2⟩)
    rw [hid]
    refine ⟨fun h => isGAtom_func_iff S (by simp) h, fun _ ⟨x, y, h⟩ => ?_,
      fun _ _ h => ?_⟩
    · obtain ⟨rfl, h2⟩ := GTerm.func.inj h
      exact hexp ⟨rfl, by simpa using congrArg List.length h2⟩
    · obtain ⟨rfl, h2⟩ := GTerm.func.inj h
      exact absurd ⟨rfl, by simpa using congrArg List.length h2⟩ hexp

end Kinds

/-! ## The law at `exp`, and the carrier's law -/

section Law

variable (hE : (RTheory.withDestructors (rtheory S) D hc hd).equations.nameFree = true)
  (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false)

include hE hrhs

/-- **Diffie–Hellman with the layer of a model's equations keeps a normal exponentiation under
renaming** (`Normalization.RenamingKeeps` with the identity, at `exp`): the renamed base is no
exponentiation and no `DH-neutral`, and the renamed exponent is not `one` (`renamed_kinds`). -/
theorem withDestructors_renamingKeeps_exp :
    RenamingKeeps (RTheory.withDestructors (rtheory S) D hc hd).rNorm id S.exp := by
  intro σ hinj hatom us _ hcs hfix
  rw [withDestructors_rNorm] at hfix ⊢
  simp only [id] at hfix ⊢
  have hidem : ∀ t, (norm (destrTop (rtheory S) D)) ((norm (destrTop (rtheory S) D)) t) = (norm (destrTop (rtheory S) D)) t :=
    RTheory.rNorm_idempotent (RTheory.withDestructors (rtheory S) D hc hd)
  have hws : (us.map fun u => (norm (destrTop (rtheory S) D)) (u.substFresh σ)) = (us.map (norm (destrTop (rtheory S) D))).map fun v => (norm (destrTop (rtheory S) D)) (v.substFresh σ) := by
    rw [List.map_map]
    exact List.map_congr_left fun u _ => destrNorm_substFresh (rtheory S) D hc hd σ u
  rw [hws]
  by_cases h2 : us.length = 2
  · match us, h2, hcs, hfix with
    | [u₁, u₂], _, hcs, hfix =>
      have hcl : ∀ k c, σ k = .const c →
          c ∉ termConsts (.func S.exp [norm (destrTop (rtheory S) D) u₁,
            norm (destrTop (rtheory S) D) u₂] : GTerm TSig) := by
        intro k c hk hc'
        rw [termConsts_func] at hc'
        obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hcs k c hk (by
            simp [destrNorm_termConsts (rtheory S) D hc hd hrhs hcv])
        · exact hcs k c hk (by
            simp [destrNorm_termConsts (rtheory S) D hc hd hrhs hcv])
      have hk := (renamed_kinds S D hc hd hE hinj hatom _ _ (Nat.le_refl _) hfix hcl).2.2
        (norm (destrTop (rtheory S) D) u₁) (norm (destrTop (rtheory S) D) u₂) rfl
      rw [GTerm.substFresh_func, norm_func] at hk
      rw [norm_func]
      simp only [List.map_cons, List.map_nil] at hk ⊢
      rw [hidem, hidem]
      exact hk
  · rw [norm_func, destrTop_of_none _ D (ruleFor_dh S D hd (.inl rfl)),
      rtheory_top S]
    have hmap : ((us.map (norm (destrTop (rtheory S) D))).map fun v =>
        norm (destrTop (rtheory S) D) (v.substFresh σ)).map (norm (destrTop (rtheory S) D)) =
        (us.map (norm (destrTop (rtheory S) D))).map fun v =>
          norm (destrTop (rtheory S) D) (v.substFresh σ) := by
      rw [List.map_map]
      exact List.map_congr_left fun v _ => hidem _
    rw [hmap]
    exact top_id S S.exp _ (fun h => h2 (by simpa using h.2)) (fun h => S.exp_ne_inv h.1)

end Law

/-- **Diffie–Hellman with the layer of a model's equations keeps a normal application under
renaming at the head of every normal-form pattern of its tables** (`GTheory.TableHeadsKept`): its
own table's are at `exp` (`withDestructors_renamingKeeps_exp`), the ground equations' at their
heads (`RTheory.withDestructors_tableHeadsKept`). -/
theorem withDestructors_tableHeadsKept {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (rtheory S).Composable)
    (hd : D.DisjointFrom (rtheory S))
    (hE : (RTheory.withDestructors (rtheory S) D hc hd).equations.nameFree = true)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D hc hd)).TableHeadsKept := by
  refine RTheory.withDestructors_tableHeadsKept _ D hc hd hE hrhs fun V hV c hc' p hp => ?_
  have hV' : V = expVariants S :=
    List.mem_singleton.mp (rtheory_variants S ▸ (hV : V ∈ (rtheory S).variants))
  subst hV'
  have hlaw := withDestructors_renamingKeeps_exp S D hc hd hE hrhs
  simp only [expVariants, actionTable, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [actionUnitExponent, actionNeutralBase, actionCollapse, actionTower,
      actionIrreducible, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals first
    | (subst hp; exact ⟨_, _, rfl, hlaw⟩)
    | (rcases hp with rfl | rfl <;> exact ⟨_, _, rfl, hlaw⟩)

/-- **The table of exponentiation is headed by `exp`**: every normal-form pattern of its cases is
`exp` applied to two patterns. -/
theorem expVariants_selfHeaded {TSig : GTermSignature} (S : Symbols TSig) :
    (expVariants S).SelfHeaded := by
  intro c hc p hp
  simp only [expVariants, actionTable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [actionUnitExponent, actionNeutralBase, actionCollapse, actionTower,
      actionIrreducible, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals first
    | (subst hp; exact ⟨_, rfl, rfl⟩)
    | (rcases hp with rfl | rfl <;> exact ⟨_, rfl, rfl⟩)

/-- **Diffie–Hellman with the layer of a model's equations has a table at every head of its
tables' normal-form patterns** (`GTheory.TableHeadsTabled`): its own table is headed by `exp`
(`expVariants_selfHeaded`), the ground equations' by their heads
(`RTheory.withDestructors_tableHeadsTabled`). -/
theorem withDestructors_tableHeadsTabled {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : (rtheory S).Composable) (hd : D.DisjointFrom (rtheory S)) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D hc hd)).TableHeadsTabled :=
  RTheory.withDestructors_tableHeadsTabled _ D hc hd fun V hV => by
    obtain rfl : V = expVariants S :=
      List.mem_singleton.mp (rtheory_variants S ▸ (hV : V ∈ (rtheory S).variants))
    exact expVariants_selfHeaded S

end Tamalean.Metatheory.Theories.DHGroup
