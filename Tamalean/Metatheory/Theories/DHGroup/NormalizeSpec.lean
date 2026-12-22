module

public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Tamalean.Metatheory.Theory.VariantsSound
public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Engine.Theory.SymbolNormalizerVariants
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.TermOrderSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The DH group, against the specification

The facts about the DH group's normalizer `top` that its table (`DHGroup/SymbolNormalizer.lean`)
does not prove generically: those of exponentiation, and the search's tables.

* **Canonical forms** (`Canon`: every node a fixed point of `top`, the generic
  `Normalization.Canon`).  The group layer's are the table's group kind's
  (`SymbolNormalizer.canon_gmul`, `SymbolNormalizer.canon_ext_coef`, …).  A canonical `exp` node is
  `exp(b, e)` with `b` canonical, not an `exp` node, not `DH-neutral`, and `e` canonical, not
  `one` (`canon_exp`); the exponent layer maps canonical arguments to canonical terms
  (`canon_expTop`).
* **The tower rule on normal forms** (`expTop_tower_canon`): the group product is associative
  (on all terms, `gmul_assoc`) with `one` as a two-sided unit on canonical terms.
* **The exponent layer's steps** (`eq_exp_one`, `eq_exp_neutral`, `eq_exp_exp`), and the group
  laws (`hasGroup`).
* **The variants of exponentiation**, which the search reads (`expVariants`): the table's, of a
  group's action.
-/

namespace Tamalean.Spec.Theories.DHGroup

open Tamalean.Metatheory.Theories Tamalean.Engine.Theories Tamalean.Metatheory.Theories.DHGroup
  Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)
variable {TSig : GTermSignature}

/-! ## §0  Distinctness -/

namespace Symbols

variable (S : Symbols TSig)

private theorem distinct' : S.exp ≠ S.mult ∧ S.exp ≠ S.inv ∧ S.exp ≠ S.one ∧
    S.exp ≠ S.neutral ∧ S.mult ≠ S.inv ∧ S.mult ≠ S.one ∧ S.mult ≠ S.neutral ∧
    S.inv ≠ S.one ∧ S.inv ≠ S.neutral ∧ S.one ≠ S.neutral := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem exp_ne_mult : S.exp ≠ S.mult := S.distinct'.1
theorem exp_ne_inv : S.exp ≠ S.inv := S.distinct'.2.1
theorem exp_ne_one : S.exp ≠ S.one := S.distinct'.2.2.1
theorem exp_ne_neutral : S.exp ≠ S.neutral := S.distinct'.2.2.2.1
theorem mult_ne_inv : S.mult ≠ S.inv := S.distinct'.2.2.2.2.1
theorem mult_ne_one : S.mult ≠ S.one := S.distinct'.2.2.2.2.2.1
theorem mult_ne_neutral : S.mult ≠ S.neutral := S.distinct'.2.2.2.2.2.2.1
theorem inv_ne_one : S.inv ≠ S.one := S.distinct'.2.2.2.2.2.2.2.1
theorem inv_ne_neutral : S.inv ≠ S.neutral := S.distinct'.2.2.2.2.2.2.2.2.1
theorem one_ne_neutral : S.one ≠ S.neutral := S.distinct'.2.2.2.2.2.2.2.2.2

end Symbols

end Tamalean.Spec.Theories.DHGroup

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)
variable {TSig : GTermSignature}

/-! ## §1  The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_mult (a b : GTerm TSig) :
    top S S.mult [a, b] = gmul S.mult S.inv S.one a b := by
  simp [top]

@[simp] theorem top_exp (a b : GTerm TSig) :
    top S S.exp [a, b] = expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) a b := by
  simp [top, S.exp_ne_mult]

@[simp] theorem top_inv (a : GTerm TSig) : top S S.inv [a] = ginv S.mult S.inv S.one a := by
  simp [top]

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- Away from a binary `mult` or `exp` node and a unary `inv` node, `top` is
`GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h₁ : ¬ ((f = S.mult ∨ f = S.exp) ∧ args.length = 2)) (h₂ : ¬ (f = S.inv ∧ args.length = 1)) :
    top S f args = .func f args := by
  match args with
  | [] => rfl
  | [a] =>
      have hi : f ≠ S.inv := fun hf => h₂ ⟨hf, rfl⟩
      simp [top, hi]
  | [a, b] =>
      have hm : f ≠ S.mult := fun hf => h₁ ⟨Or.inl hf, rfl⟩
      have he : f ≠ S.exp := fun hf => h₁ ⟨Or.inr hf, rfl⟩
      simp [top, hm, he]
  | _ :: _ :: _ :: _ => rfl

end Shape

/-! ## §2  Canonical terms -/

/-- `t` is built entirely out of `top`-fixed applications. -/
abbrev Canon (S : Symbols TSig) : GTerm TSig → Prop := Normalization.Canon (top S)

section Canonical

variable (S : Symbols TSig)

theorem canon_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    Canon S (.func f args) ↔ ((∀ a ∈ args, Canon S a) ∧ top S f args = .func f args) :=
  Normalization.canon_func

/-- Canonical terms are fixed points of the normalizer. -/
theorem canon_norm_eq (t : GTerm TSig) (h : Canon S t) : norm (top S) t = t :=
  Normalization.canon_norm_eq h

theorem canon_one : Canon S (.func S.one []) := (canon_func S _ _).mpr ⟨by simp, rfl⟩

theorem canon_neutral : Canon S (.func S.neutral []) := (canon_func S _ _).mpr ⟨by simp, rfl⟩

/-! The group layer's canonical terms are the group kind's (`SymbolNormalizer/Group.lean`). -/

/-- **Canonical extensionality**: two canonical terms with the same integer coefficient for
every atom are equal. -/
theorem canon_ext_coef {s t : GTerm TSig} (hs : Canon S s) (ht : Canon S t)
    (h : ∀ x, coef S.mult S.inv S.one x s = coef S.mult S.inv S.one x t) : s = t :=
  SymbolNormalizer.canon_ext_coef (top_mult S) (top_inv S) hs ht h

theorem canon_gmul {a b : GTerm TSig} (ha : Canon S a) (hb : Canon S b) :
    Canon S (gmul S.mult S.inv S.one a b) :=
  SymbolNormalizer.canon_gmul (top_mult S) (top_inv S) (top_nil S S.one) ha hb

theorem canon_ginv {a : GTerm TSig} (ha : Canon S a) : Canon S (ginv S.mult S.inv S.one a) :=
  SymbolNormalizer.canon_ginv (top_mult S) (top_inv S) (top_nil S S.one) ha

theorem gmul_one_left_of_canon {a : GTerm TSig} (ha : Canon S a) :
    gmul S.mult S.inv S.one (.func S.one []) a = a :=
  SymbolNormalizer.gmul_one_left_of_canon (top_mult S) (top_inv S) ha

theorem gmul_one_right_of_canon {a : GTerm TSig} (ha : Canon S a) :
    gmul S.mult S.inv S.one a (.func S.one []) = a :=
  SymbolNormalizer.gmul_one_right_of_canon (top_mult S) (top_inv S) ha

private theorem sizeOf_lt_of_mem {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
    (h : a ∈ args) : sizeOf a < sizeOf (GTerm.func f args) := by
  have := List.sizeOf_lt_of_mem h
  simp only [GTerm.func.sizeOf_spec]
  omega

private theorem ne_func_left (f : TSig.FunSym) (t r : GTerm TSig) : t ≠ .func f [t, r] := by
  intro h
  have h1 := sizeOf_lt_of_mem (f := f) (a := t) (args := [t, r]) (by simp)
  rw [← h] at h1
  exact Nat.lt_irrefl _ h1

/-- **The exponentiation invariant**: a canonical `exp` node has a canonical base that is
neither `DH-neutral` nor an `exp` node, and a canonical exponent that is not `one`. -/
theorem canon_exp {b e : GTerm TSig} :
    Canon S (.func S.exp [b, e]) ↔
      Canon S b ∧ Canon S e ∧ e ≠ .func S.one [] ∧ b ≠ .func S.neutral [] ∧
        ¬ Spine.IsApp S.exp b := by
  rw [canon_func, top_exp]
  constructor
  · rintro ⟨hargs, hfix⟩
    have hb := hargs b (by simp)
    have he := hargs e (by simp)
    have he1 : e ≠ .func S.one [] := by
      intro he1
      rw [he1, expTop_one] at hfix
      exact ne_func_left S.exp b _ hfix
    have hbn : b ≠ .func S.neutral [] := by
      intro hbn
      rw [hbn, expTop_neutral he1] at hfix
      simp at hfix
    have hba : ¬ Spine.IsApp S.exp b := by
      rintro ⟨b', e', rfl⟩
      rw [expTop_exp he1] at hfix
      split at hfix
      · have h1 := sizeOf_lt_of_mem (f := S.exp) (a := b') (args := [b', e']) (by simp)
        have h2 := sizeOf_lt_of_mem (f := S.exp) (a := .func S.exp [b', e'])
          (args := [.func S.exp [b', e'], e]) (by simp)
        rw [← hfix] at h2
        omega
      · simp only [GTerm.func.injEq, List.cons.injEq] at hfix
        exact ne_func_left S.exp b' e' hfix.2.1
    exact ⟨hb, he, he1, hbn, hba⟩
  · rintro ⟨hb, he, he1, hbn, hba⟩
    refine ⟨?_, expTop_other he1 hbn hba⟩
    intro a ha
    rcases List.mem_cons.mp ha with h' | h'
    · rw [h']; exact hb
    · rw [List.mem_singleton.mp h']; exact he

/-- The exponent layer maps canonical arguments to canonical terms. -/
theorem canon_expTop {b e : GTerm TSig} (hb : Canon S b) (he : Canon S e) :
    Canon S (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e) := by
  by_cases he1 : e = .func S.one []
  · rw [he1, expTop_one]; exact hb
  by_cases hbn : b = .func S.neutral []
  · rw [hbn, expTop_neutral he1]; exact canon_neutral S
  by_cases hba : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', _, hb'n, hb'a⟩ := (canon_exp S).mp hb
    rw [expTop_exp he1]
    split
    · exact hb'
    · rename_i hm
      exact (canon_exp S).mpr ⟨hb', canon_gmul S he' he, hm, hb'n, hb'a⟩
  · rw [expTop_other he1 hbn hba]
    exact (canon_exp S).mpr ⟨hb, he, he1, hbn, hba⟩

/-- `top` maps canonical arguments to canonical terms. -/
theorem canon_top (f : TSig.FunSym) (args : List (GTerm TSig))
    (hc : ∀ a ∈ args, Canon S a) : Canon S (top S f args) := by
  by_cases h : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl, hc with
    | [a, b], _, hc =>
        have ha := hc a (by simp)
        have hb := hc b (by simp)
        rcases hf with rfl | rfl
        · rw [top_mult]; exact canon_gmul S ha hb
        · rw [top_exp]; exact canon_expTop S ha hb
  · by_cases h' : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h'
      match args, hl, hc with
      | [a], _, hc => rw [top_inv]; exact canon_ginv S (hc a (by simp))
    · rw [top_id S f args h h', canon_func]
      exact ⟨hc, top_id S f args h h'⟩

/-- Every normal form is canonical. -/
theorem canon_norm (t : GTerm TSig) : Canon S (norm (top S) t) := by
  induction t using GTerm.inductionOn with
  | fresh n => exact trivial
  | const s => exact trivial
  | func f args ih =>
      rw [norm_func]
      refine canon_top S f _ ?_
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

theorem canon_of_isNormalized {t : GTerm TSig} (h : IsNormalized (top S) t) : Canon S t :=
  h ▸ canon_norm S t

/-- A subterm of a canonical term is canonical. -/
theorem canon_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t) (ht : Canon S t) :
    Canon S u := by
  induction hsub with
  | refl => exact ht
  | func ha _ ih => exact ih (((canon_func S _ _).mp ht).1 _ ha)

/-- **The subterm law**: a subterm of a normal form is a normal form. -/
theorem top_subtermNormal : SubtermNormal (norm (top S)) :=
  fun _ _ ht hsub => canon_norm_eq S _ (canon_of_subterm S hsub (canon_of_isNormalized S ht))

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) := by
  intro f args h
  exact canon_norm_eq S _ (canon_top S f args (fun a ha => canon_of_isNormalized S (h a ha)))

end Canonical

/-! ## §3  The tower rule -/

section Agree

variable (S : Symbols TSig)

/-- **The tower rule on normal forms**, the group instance of the monoid's generic
`expTop_tower`: the product is associative on all terms and has `one` as a two-sided
unit on canonical ones. -/
theorem expTop_tower_canon {X Y Z : GTerm TSig} (hX : Canon S X) (hY : Canon S Y)
    (hZ : Canon S Z) :
    expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one)
        (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) X Y) Z =
      expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) X
        (gmul S.mult S.inv S.one Y Z) := by
  refine DHMonoid.expTop_tower (Canon S) (fun a ha => gmul_one_left_of_canon S ha)
    (fun a ha => gmul_one_right_of_canon S ha) (fun a b c _ _ _ => gmul_assoc a b c) hY hZ ?_
  intro X' E' hXe
  subst hXe
  obtain ⟨_, hE, hE1, hX'n, hX'a⟩ := (canon_exp S).mp hX
  exact ⟨hE, hE1, hX'n, hX'a⟩

end Agree

/-! ## §4  The steps -/

section Steps

variable (S : Symbols TSig)

private theorem eq_rule {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ eqsWithoutAC S)
    (tv : TermValuation TSig) :
    EquationalEq (EquationalTheory.equations S) (lhs.eval tv) (rhs.eval tv) :=
  .equation (List.mem_append_right _ h) tv

/-- The DH group theory contains AC for `mult`, the unit law, and the four group laws
the group layer uses (rules 8, 4, 13, 5). -/
theorem hasGroup : HasGroup (EquationalTheory.equations S) S.mult S.inv S.one :=
  SymbolNormalizer.hasGroup_of_mem (List.subset_append_left _ _) fun _ he =>
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (SymbolNormalizer.groupEquations_sub_lankford he))))

theorem eq_exp_one (x : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [x, .func S.one []]) x := by
  simpa using eq_rule S (lhs := .func S.exp [.metaVar ⟨0⟩, .func S.one []])
    (rhs := .metaVar ⟨0⟩) (by simp [eqsWithoutAC]) (fun _ => x)

theorem eq_exp_neutral (x : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [.func S.neutral [], x])
      (.func S.neutral []) := by
  simpa using eq_rule S (lhs := .func S.exp [.func S.neutral [], .metaVar ⟨0⟩])
    (rhs := .func S.neutral []) (by simp [eqsWithoutAC]) (fun _ => x)

theorem eq_exp_exp (x y z : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [.func S.exp [x, y], z])
      (.func S.exp [x, .func S.mult [y, z]]) := by
  simpa using eq_rule S
    (lhs := .func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (rhs := .func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (by simp [eqsWithoutAC]) (fun id => if id.val = 0 then x else if id.val = 1 then y else z)

end Steps

/-! ## §5  The search's table -/

/-- The pattern `?i`. -/
abbrev mv (i : Nat) : GTermPattern TSig := .metaVar ⟨i⟩

/-- **The variants of exponentiation**: the table of its group action
(`SymbolNormalizer.actionTable`), with the table's laws (`SymbolNormalizer.actionTable_coverIn`,
`SymbolNormalizer.actionTable_rewrites`). -/
abbrev expVariants (S : Symbols TSig) : SymbolVariants TSig :=
  Tamalean.Engine.SymbolNormalizer.actionTable S.exp S.mult S.one S.neutral

end Tamalean.Metatheory.Theories.DHGroup
