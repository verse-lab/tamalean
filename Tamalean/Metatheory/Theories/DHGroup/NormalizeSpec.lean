module

public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Tamalean.Metatheory.Theory.VariantsSound
public import Tamalean.Engine.Theory.RTheory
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
* **The variants of exponentiation**, **the group of exponents** and **the tower head**, which
  the search reads (`expVariants`, `expGroup`, `top_towerTop`).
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

/-! ## §5  The search's tables -/

section RTheoryObligations

variable (S : Symbols TSig)

/-- `norm (top S)` at a binary `exp` node of two normal forms is the exponent layer. -/
private theorem norm_exp_of_normal {b e : GTerm TSig} (hb : norm (top S) b = b)
    (he : norm (top S) e = e) :
    norm (top S) (.func S.exp [b, e]) =
      expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e := by
  rw [norm_func]; simp [hb, he]

/-! ### The variants of exponentiation -/

section Variants

/-- The pattern `?i` of a variant. -/
abbrev mv (i : Nat) : GTermPattern TSig := .metaVar ⟨i⟩

/-- The exponent is `one`: `exp(?0, one)` is `?0`. -/
def variantUnitExponent : Variant TSig :=
  { args := [mv 0, .func S.one []], result := mv 0 }

/-- The base is `DH-neutral`, and so is the result. -/
def variantNeutralBase : Variant TSig :=
  { args := [.func S.neutral [], mv 1], result := .func S.neutral [] }

/-- The base is the irreducible `exp(?0, ?1)`, and `?1·?2` is `one`: the tower collapses to
`?0`. -/
def variantCollapse : Variant TSig :=
  { args := [.func S.exp [mv 0, mv 1], mv 2]
    eqs := [(.func S.mult [mv 1, mv 2], .func S.one [])]
    normal := [.func S.exp [mv 0, mv 1]]
    result := mv 0 }

/-- The base is the irreducible `exp(?0, ?1)`, and with `?3 = ?1·?2` the result is the
irreducible `exp(?0, ?3)`. -/
def variantTower : Variant TSig :=
  { args := [.func S.exp [mv 0, mv 1], mv 2]
    eqs := [(mv 3, .func S.mult [mv 1, mv 2])]
    normal := [.func S.exp [mv 0, mv 1], .func S.exp [mv 0, mv 3]]
    result := .func S.exp [mv 0, mv 3] }

/-- `exp(?0, ?1)` is irreducible. -/
def variantIrreducible : Variant TSig :=
  { args := [mv 0, mv 1]
    normal := [.func S.exp [mv 0, mv 1]]
    result := .func S.exp [mv 0, mv 1] }

/-- **The variants of exponentiation**: Tamarin's variants of `exp` with its normal-form
condition N1, in five cases (the exponent is `one`; the base is `DH-neutral`; the base is an
irreducible exponentiation and the tower collapses, or does not; `exp(b, e)` is irreducible).
Their law is the exponent layer read case by case (`top_expVariants`). -/
def expVariants : SymbolVariants TSig where
  sym := S.exp
  arity := 2
  cases := [variantUnitExponent S, variantNeutralBase S, variantCollapse S, variantTower S,
    variantIrreducible S]

/-- **The law of the variants of exponentiation**, in every closed set of normal forms: the five
cases of the exponent layer at two normal forms (`canon_expTop`), with the values of the
metavariables subterms of the arguments or the normal form of a product of two of them. -/
theorem top_expVariants :
    (expVariants S).CoverIn (norm (top S)) (fun f => !opaqueGate S f) := by
  intro P hP args hl hargs
  match args, hl with
  | [b, e], _ =>
  have hPb := hargs b (by simp)
  have hPe := hargs e (by simp)
  have hb := hP.normal b hPb
  have he := hP.normal e hPe
  have hcb : Canon S b := hb ▸ canon_norm S b
  have hce : Canon S e := he ▸ canon_norm S e
  have hexp := norm_exp_of_normal S hb he
  by_cases he1 : e = .func S.one []
  · -- the exponent is `one`
    subst he1
    refine ⟨variantUnitExponent S, by simp [expVariants], fun _ => b, fun _ _ => hPb, ?_⟩
    refine ⟨by simp [variantUnitExponent, hb, he], by simp [variantUnitExponent],
      by simp [variantUnitExponent], ?_⟩
    simp only [expVariants, variantUnitExponent, mv, GTermPattern.eval_metaVar]
    rw [hexp, expTop_one, hb]
  by_cases hbn : b = .func S.neutral []
  · -- the base is `DH-neutral`
    subst hbn
    refine ⟨variantNeutralBase S, by simp [expVariants], fun _ => e, fun _ _ => hPe, ?_⟩
    refine ⟨by simp [variantNeutralBase, hb, he], by simp [variantNeutralBase],
      by simp [variantNeutralBase], ?_⟩
    simp only [expVariants, variantNeutralBase, GTermPattern.eval_func, List.map_nil]
    rw [hexp, expTop_neutral he1, hb]
  by_cases hba : Spine.IsApp S.exp b
  · -- the base is an exponentiation
    obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', _, hb'n, hb'a⟩ := (canon_exp S).mp hcb
    have hnb' := canon_norm_eq S b' hb'
    have hPb' : P b' := hP.sub _ _ hPb (.func (by simp) (.refl _))
    have hPe' : P e' := hP.sub _ _ hPb (.func (by simp) (.refl _))
    have hmul : norm (top S) (.func S.mult [e', e]) = gmul S.mult S.inv S.one e' e := by
      rw [norm_func]; simp [canon_norm_eq S e' he', he]
    have hcm := canon_gmul S he' hce
    by_cases hm : gmul S.mult S.inv S.one e' e = .func S.one []
    · -- the tower collapses
      refine ⟨variantCollapse S, by simp [expVariants], fun m => [b', e', e].getD m.val b',
        fun m _ => ?_, ?_⟩
      · rcases m with ⟨_ | _ | _ | i⟩ <;> simp [hPb', hPe', hPe]
      refine ⟨by simp [variantCollapse, hb, he], ?_, by simp [variantCollapse, hb], ?_⟩
      · simp only [variantCollapse, List.mem_singleton, forall_eq, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hmul, hm, canon_norm_eq S _ (canon_one S)]
      · simp only [expVariants, variantCollapse, mv, GTermPattern.eval_metaVar,
          List.getD_cons_zero]
        rw [hexp, expTop_exp he1]
        simp only [hm, ↓reduceIte, hnb']
    · -- the tower is the irreducible `exp(b', e'·e)`
      have hPF : P (gmul S.mult S.inv S.one e' e) :=
        hmul ▸ hP.app S.mult [e', e] (by simp [opaqueGate]) (by simp [hPe', hPe])
      refine ⟨variantTower S, by simp [expVariants],
        fun m => [b', e', e, gmul S.mult S.inv S.one e' e].getD m.val b', fun m _ => ?_, ?_⟩
      · rcases m with ⟨_ | _ | _ | _ | i⟩ <;> simp [hPb', hPe', hPe, hPF]
      refine ⟨by simp [variantTower, hb, he], ?_, ?_, ?_⟩
      · simp only [variantTower, List.mem_singleton, forall_eq, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hmul, canon_norm_eq S _ hcm]
      · simp only [variantTower, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨hb, canon_norm_eq S _ ((canon_exp S).mpr ⟨hb', hcm, hm, hb'n, hb'a⟩)⟩
      · simp only [expVariants, variantTower, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hexp, expTop_exp he1]
        simp only [hm, ↓reduceIte]
        rw [canon_norm_eq S _ ((canon_exp S).mpr ⟨hb', hcm, hm, hb'n, hb'a⟩)]
  · -- `exp(b, e)` is irreducible
    have hirr : norm (top S) (.func S.exp [b, e]) = .func S.exp [b, e] := by
      rw [hexp, expTop_other he1 hbn hba]
    refine ⟨variantIrreducible S, by simp [expVariants], fun m => [b, e].getD m.val b,
      fun m _ => ?_, ?_⟩
    · rcases m with ⟨_ | _ | i⟩ <;> simp [hPb, hPe]
    refine ⟨by simp [variantIrreducible, hb, he], by simp [variantIrreducible], ?_, ?_⟩
    · simp only [variantIrreducible, List.mem_singleton, forall_eq, mv, GTermPattern.eval_func,
        GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact hirr
    · simp only [expVariants, variantIrreducible, mv, GTermPattern.eval_func,
        GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- The normal forms of the DH group are closed under subterms and normalized applications. -/
theorem normalClosed (inTh : TSig.FunSym → Bool) :
    NormalClosed (norm (top S)) inTh (fun t => norm (top S) t = t) where
  normal _ h := h
  sub t u ht hu := canon_norm_eq S u (canon_of_subterm S hu (ht ▸ canon_norm S t))
  app _ _ _ _ := canon_norm_eq S _ (canon_norm S _)

/-- A term is no argument's argument of an application. -/
private theorem ne_func_left_left (f g : TSig.FunSym) (a b c : GTerm TSig) :
    a ≠ .func f [.func g [a, b], c] := by
  intro h
  have := congrArg sizeOf h
  simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this
  omega

/-- **The rewriting law of the variants of exponentiation**: an exponentiation whose exponent is
`one`, whose base is `DH-neutral`, or whose base is an exponentiation is rewritten, to its base,
to `DH-neutral`, or down the tower (`expTop_one`, `expTop_neutral`, `expTop_exp`), and none of
them is the application.  The last case reads that the base is an exponentiation in normal form,
the normal-form condition on the base pattern `exp(?0, ?1)`. -/
theorem expVariants_rewrites : (expVariants S).Rewrites (norm (top S)) := by
  have hidem : ∀ t, norm (top S) (norm (top S) t) = norm (top S) t :=
    fun t => canon_norm_eq S _ (canon_norm S t)
  have hnil : ∀ f, norm (top S) (.func f []) = .func f [] := fun f => by rw [norm_func]; rfl
  -- the base is an exponentiation in normal form: down the tower
  have htower : ∀ c : Variant TSig, c.args = [.func S.exp [mv 0, mv 1], mv 2] →
      .func S.exp [mv 0, mv 1] ∈ c.normal → ∀ σ : TermValuation TSig,
      (∀ p ∈ c.args, p ∈ c.normal → Variant.RootNormal (norm (top S)) σ p) →
      norm (top S) (.func S.exp (c.args.map fun p => norm (top S) (p.eval σ))) ≠
        .func S.exp (c.args.map fun p => norm (top S) (p.eval σ)) := by
    intro c hargs hn σ hroot
    have hr := hroot _ (by simp [hargs]) hn
    simp only [Variant.RootNormal, mv, GTermPattern.eval_func, GTermPattern.eval_metaVar,
      List.map_cons, List.map_nil] at hr
    simp only [hargs, mv, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
      GTermPattern.eval_func, hr]
    generalize norm (top S) (σ ⟨0⟩) = b' at hr ⊢
    generalize norm (top S) (σ ⟨1⟩) = e' at hr ⊢
    have hB : norm (top S) (.func S.exp [b', e']) = .func S.exp [b', e'] := by
      rw [← hr, hidem]
    rw [norm_exp_of_normal S hB (hidem _)]
    by_cases he : norm (top S) (σ ⟨2⟩) = .func S.one []
    · rw [he, expTop_one]
      exact ne_func_left _ _ _
    · rw [expTop_exp he]
      split
      · exact ne_func_left_left _ _ _ _ _
      · intro h
        simp only [GTerm.func.injEq, List.cons.injEq, true_and] at h
        exact ne_func_left _ _ _ h.1
  intro c hc hk σ hroot
  simp only [expVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- the exponent is `one`: the base
    simp only [expVariants, variantUnitExponent, mv, List.map_cons, List.map_nil,
      GTermPattern.eval_metaVar, GTermPattern.eval_func, hnil]
    rw [norm_exp_of_normal S (hidem _) (hnil _), expTop_one]
    exact ne_func_left _ _ _
  · -- the base is `DH-neutral`: `DH-neutral`
    simp only [expVariants, variantNeutralBase, mv, List.map_cons, List.map_nil,
      GTermPattern.eval_metaVar, GTermPattern.eval_func, hnil]
    rw [norm_exp_of_normal S (hnil _) (hidem _)]
    by_cases he : norm (top S) (σ ⟨1⟩) = .func S.one []
    · rw [he, expTop_one]
      exact fun h => by simp at h
    · rw [expTop_neutral he]
      exact fun h => by simp at h
  · -- the tower collapses
    exact htower _ rfl (by simp [variantCollapse]) σ hroot
  · -- the tower stays
    exact htower _ rfl (by simp [variantTower]) σ hroot
  · -- `exp(?0, ?1)` keeps the application
    simp [Variant.keepsApplication, variantIrreducible, expVariants] at hk

end Variants

/-! ### The group of exponents -/

/-- **The group of exponents**: `mult`, with `inv` and `one`. -/
def expGroup : SymbolGroup TSig := ⟨S.mult, some S.inv, S.one⟩

/-- `norm (top S)` at a product is the group's normal form of the normalized factors. -/
theorem norm_mult (a b : GTerm TSig) : norm (top S) (.func S.mult [a, b]) =
    gmul S.mult S.inv S.one (norm (top S) a) (norm (top S) b) := by
  rw [norm_func]
  exact top_mult S _ _

/-- …at an inverse, the group's inverse of the normalized argument… -/
theorem norm_inv (a : GTerm TSig) : norm (top S) (.func S.inv [a]) =
    ginv S.mult S.inv S.one (norm (top S) a) := by
  rw [norm_func]
  exact top_inv S _

/-- …and it fixes `one`. -/
theorem norm_one : norm (top S) (.func S.one []) = .func S.one [] := by
  rw [norm_func]
  rfl

/-- **The law of the group of exponents**: the normal forms of `a·a⁻¹` and `one`, of `(a·b⁻¹)·b`
and `a`, of `one·a` and `a`, of `a·b` and `b·a`, and of `(a·b)·c` and `a·(b·c)` agree, by their
coefficients (`canon_ext_coef`). -/
theorem expGroup_law : (expGroup S).Law (norm (top S)) := by
  have hm := norm_mult S
  have hi := norm_inv S
  have ho := norm_one S
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, SymbolGroup.unitT, expGroup, hm, hi, ho]
    exact canon_ext_coef S (canon_gmul S (canon_norm S a) (canon_ginv S (canon_norm S a)))
      (canon_one S) fun x => by simp only [coef_gmul, coef_ginv, coef_one]; omega
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, expGroup, hm, hi]
    refine canon_ext_coef S (canon_gmul S (canon_gmul S (canon_norm S a)
      (canon_ginv S (canon_norm S b))) (canon_norm S b)) (canon_norm S a) fun x => ?_
    simp only [coef_gmul, coef_ginv]
    omega
  · simp only [SymbolGroup.mulT, SymbolGroup.unitT, expGroup, hm, ho]
    exact gmul_one_left_of_canon S (canon_norm S a)
  · simp only [SymbolGroup.mulT, expGroup, hm]
    exact canon_ext_coef S (canon_gmul S (canon_norm S a) (canon_norm S b))
      (canon_gmul S (canon_norm S b) (canon_norm S a)) fun x => by
        simp only [coef_gmul]; omega
  · simp only [SymbolGroup.mulT, expGroup, hm]
    exact canon_ext_coef S (canon_gmul S (canon_gmul S (canon_norm S a) (canon_norm S b))
      (canon_norm S c)) (canon_gmul S (canon_norm S a) (canon_gmul S (canon_norm S b)
      (canon_norm S c))) fun x => by
        simp only [coef_gmul]; omega

/-- **The degree law of the group of exponents**: a product's degree is the sum of its factors',
an inverse's the negation, `one`'s `0` (`degreeLaw_of_ops`). -/
theorem expGroup_degreeLaw : (expGroup S).DegreeLaw (norm (top S)) :=
  degreeLaw_of_ops (norm_mult S) (norm_inv S) (norm_one S)

/-- **The group of exponents is torsion-free**: the coefficients of `aⁿ⁺¹` are `n + 1` times
those of `a` (`coef_gmul`), so where they are all `0`, those of `a` are, and `a` is `one`
(`canon_ext_coef`). -/
theorem expGroup_torsionFree : (expGroup S).TorsionFree (norm (top S)) := by
  have hm : ∀ a b : GTerm TSig, norm (top S) (.func S.mult [a, b]) =
      gmul S.mult S.inv S.one (norm (top S) a) (norm (top S) b) := by
    intro a b
    rw [norm_func]
    exact top_mult S _ _
  have ho : norm (top S) (.func S.one []) = .func S.one [] := by
    rw [norm_func]
    rfl
  -- the coefficients of a power, and that it is canonical
  have hpow : ∀ (a : GTerm TSig) (n : Nat), Canon S (norm (top S) ((expGroup S).powT a n)) ∧
      ∀ x, coef S.mult S.inv S.one x (norm (top S) ((expGroup S).powT a n)) =
        n * coef S.mult S.inv S.one x (norm (top S) a) := by
    intro a n
    induction n with
    | zero =>
        simp only [SymbolGroup.powT, SymbolGroup.unitT, expGroup, ho]
        exact ⟨canon_one S, fun x => by simp [coef_one]⟩
    | succ n ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, expGroup, hm] at ih ⊢
        refine ⟨canon_gmul S (canon_norm S a) ih.1, fun x => ?_⟩
        rw [coef_gmul, ih.2 x]
        push_cast
        rw [Int.add_mul, Int.one_mul, Int.add_comm]
  intro n a h
  simp only [SymbolGroup.unitT, expGroup, ho] at h ⊢
  refine canon_ext_coef S (canon_norm S a) (canon_one S) fun x => ?_
  have := (hpow a (n + 1)).2 x
  simp only [expGroup] at this
  rw [h, coef_one] at this
  rw [coef_one]
  have hn : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp this.symm).resolve_left hn

/-- **`exp` is a tower head**: over an atom `a`, `a^e` is `a` (where `e` is `one`) or `a^e`, and
`(a^w)^e` is `a^w`, `a` or `a^(w*e)`, whatever `w` and `e`: never a signature, a pair or another
name. -/
theorem top_towerTop : GTermPattern.TowerTop (top S) S.exp := by
  intro a ha w e
  simp only [top_exp, DHMonoid.expTop, GTermPattern.InTower]
  refine ⟨?_, ?_⟩
  · split
    · exact .inl rfl
    · split
      · rename_i h; subst h; cases ha
      · cases a with
        | func _ _ => cases ha
        | _ => exact .inr ⟨e, rfl⟩
  · by_cases he : e = .func S.one []
    · simp only [he, ↓reduceIte]; exact .inr ⟨w, rfl⟩
    · simp only [he, ↓reduceIte, GTerm.func.injEq, List.cons_ne_nil, and_false]
      split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
end RTheoryObligations

end Tamalean.Metatheory.Theories.DHGroup
