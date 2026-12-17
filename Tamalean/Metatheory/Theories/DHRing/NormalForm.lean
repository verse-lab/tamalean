module

public import Tamalean.Engine.Theory.DHRingNormalize
public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
public import Tamalean.Metatheory.Theory.Canon
public import Tamalean.Engine.Theory.Theory
import Tamalean.Metatheory.Theories.ExpRing.RingLaws
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# Exponentiation over the exponent ring: its normal forms

What the normal forms of `DHRing.top` look like, and that `top` returns one: `top` sends canonical
arguments to a canonical result (`top_topCanon`), which gives `NormalizerCert.output_normal`
(`top_output_normal`) and the subterm law (`top_subtermNormal`).  Canonical means the generic
`Normalization.Canon (top S)`: every node a fixed point of `top`.

* §1 — the shape of `top`: the ring's constructor away from a binary `exp` node, so it computes the
  ring's operations (`ringOps`).
* §2 — the exponentiation layer: the DH monoid's layer over the ring's product, after the case
  `exp(b, zero)`.
* §3 — canonical terms are the ring's polynomial normal forms over this constructor
  (`isPoly_of_canon`), and a canonical exponentiation `exp(b, e)` has a canonical base that is
  neither `DH-neutral` nor an exponentiation, and a canonical exponent that is neither `zero` nor
  `one` (`canon_exp`).  The tower's product of two such exponents is never `zero`: integer
  polynomials have no zero divisors (`ExpRing.rmul_ne_zero`).
-/

namespace Tamalean.Spec.Theories.DHModule.DHRing

open Tamalean.Metatheory.Theories Tamalean.Engine.Theories Tamalean.Engine.Theories.DHRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.ExpRing (IsPoly isPoly_gmul isPoly_ginv isPoly_rmul)
open Tamalean.Engine.Theories.ExpRing (rmul)
open Tamalean.Engine.Theories.DHGroup (gmul ginv)
variable {TSig : GTermSignature}

/-! ## §0  Distinctness -/

namespace Symbols

variable (S : Symbols TSig)

theorem exp_ne_add : S.exp ≠ S.add := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem exp_ne_neg : S.exp ≠ S.neg := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem exp_ne_zero : S.exp ≠ S.zero := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem exp_ne_mult : S.exp ≠ S.mult := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem exp_ne_one : S.exp ≠ S.one := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem exp_ne_neutral : S.exp ≠ S.neutral := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem neutral_ne_add : S.neutral ≠ S.add := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem neutral_ne_neg : S.neutral ≠ S.neg := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem neutral_ne_zero : S.neutral ≠ S.zero := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem neutral_ne_mult : S.neutral ≠ S.mult := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem neutral_ne_one : S.neutral ≠ S.one := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem zero_ne_one : S.zero ≠ S.one := S.toRing.zero_ne_one

@[simp] theorem toRing_add : S.toRing.add = S.add := rfl
@[simp] theorem toRing_neg : S.toRing.neg = S.neg := rfl
@[simp] theorem toRing_zero : S.toRing.zero = S.zero := rfl
@[simp] theorem toRing_mult : S.toRing.mult = S.mult := rfl
@[simp] theorem toRing_one : S.toRing.one = S.one := rfl

end Symbols

end Tamalean.Spec.Theories.DHModule.DHRing

namespace Tamalean.Metatheory.Theories.DHRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHRing

open Tamalean.Spec.Theories.DHModule.DHRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.ExpRing (IsPoly isPoly_gmul isPoly_ginv isPoly_rmul)
open Tamalean.Engine.Theories.ExpRing (rmul)
open Tamalean.Engine.Theories.DHGroup (gmul ginv)
variable {TSig : GTermSignature}

/-! ## §1  The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_exp (a b : GTerm TSig) : top S S.exp [a, b] = expTop S a b := by
  simp [top]

/-- Away from a binary `exp` node, `top` is the exponent ring's constructor. -/
theorem top_ring (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = S.exp ∧ args.length = 2)) : top S f args = ExpRing.top S.toRing f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
      have hf : f ≠ S.exp := fun hf => h ⟨hf, rfl⟩
      simp [top, hf]
  | _ :: _ :: _ :: _ => rfl

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- **`top` computes the ring's operations** at the ring's five symbols. -/
theorem ringOps : ExpRing.RingOps S.toRing (top S) where
  add a b := (top_ring S S.add [a, b] (fun h => S.exp_ne_add h.1.symm)).trans
    (ExpRing.top_add S.toRing a b)
  neg a := (top_ring S S.neg [a] (fun h => S.exp_ne_neg h.1.symm)).trans
    (ExpRing.top_neg S.toRing a)
  mult a b := (top_ring S S.mult [a, b] (fun h => S.exp_ne_mult h.1.symm)).trans
    (ExpRing.top_mult S.toRing a b)
  zero := rfl
  one := rfl

@[simp] theorem top_add (a b : GTerm TSig) : top S S.add [a, b] = gmul S.add S.neg S.zero a b :=
  (ringOps S).add a b

@[simp] theorem top_neg (a : GTerm TSig) : top S S.neg [a] = ginv S.add S.neg S.zero a :=
  (ringOps S).neg a

@[simp] theorem top_mult (a b : GTerm TSig) : top S S.mult [a, b] = rmul S.toRing a b :=
  (ringOps S).mult a b

/-- Away from the binary `add`, `mult` and `exp` nodes and the unary `neg` nodes, `top` is
`GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h₁ : ¬ ((f = S.add ∨ f = S.mult ∨ f = S.exp) ∧ args.length = 2))
    (h₂ : ¬ (f = S.neg ∧ args.length = 1)) : top S f args = .func f args := by
  rw [top_ring S f args (fun h => h₁ ⟨Or.inr (Or.inr h.1), h.2⟩)]
  exact ExpRing.top_id _ f args (fun h => h₁ ⟨h.1.elim Or.inl (Or.inr ∘ Or.inl), h.2⟩) h₂

end Shape

/-! ## §2  The exponentiation layer -/

section ExpLayer

variable (S : Symbols TSig)

@[simp] theorem expTop_zero (b : GTerm TSig) : expTop S b (.func S.zero []) = .func S.neutral [] := by
  simp [expTop]

theorem expTop_of_ne {b e : GTerm TSig} (he : e ≠ .func S.zero []) :
    expTop S b e = DHMonoid.expTop S.exp S.one S.neutral (rmul S.toRing) b e := by
  simp [expTop, he]

@[simp] theorem expTop_one (b : GTerm TSig) : expTop S b (.func S.one []) = b := by
  rw [expTop_of_ne S (by simp [S.zero_ne_one.symm])]
  exact DHMonoid.expTop_one b

@[simp] theorem expTop_neutral (e : GTerm TSig) :
    expTop S (.func S.neutral []) e = .func S.neutral [] := by
  by_cases h0 : e = .func S.zero []
  · rw [h0, expTop_zero]
  rw [expTop_of_ne S h0]
  by_cases h1 : e = .func S.one []
  · rw [h1, DHMonoid.expTop_one]
  · exact DHMonoid.expTop_neutral h1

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

/-- **The fixed points of the DH monoid's layer**, for any exponent product: `exp(b, e)` is its own
result exactly when `e` is not `one` and `b` is neither `DH-neutral` nor an exponentiation. -/
theorem dhExpTop_fix {exp one neutral : TSig.FunSym} {mul : GTerm TSig → GTerm TSig → GTerm TSig}
    {b e : GTerm TSig} (h : DHMonoid.expTop exp one neutral mul b e = .func exp [b, e]) :
    e ≠ .func one [] ∧ b ≠ .func neutral [] ∧ ¬ Spine.IsApp exp b := by
  have he1 : e ≠ .func one [] := by
    intro he1
    rw [he1, DHMonoid.expTop_one] at h
    exact ne_func_left exp b _ h
  have hbn : b ≠ .func neutral [] := by
    intro hbn
    rw [hbn, DHMonoid.expTop_neutral he1] at h
    simp at h
  refine ⟨he1, hbn, ?_⟩
  rintro ⟨b', e', rfl⟩
  rw [DHMonoid.expTop_exp he1] at h
  split at h
  · -- `b' = exp(exp(b', e'), e)`: too big
    have h1 := sizeOf_lt_of_mem (f := exp) (a := b') (args := [b', e']) (by simp)
    have h2 := sizeOf_lt_of_mem (f := exp) (a := .func exp [b', e'])
      (args := [.func exp [b', e'], e]) (by simp)
    rw [← h] at h2
    omega
  · simp only [GTerm.func.injEq, List.cons.injEq] at h
    exact ne_func_left exp b' e' h.2.1

end ExpLayer

/-! ## §3  Canonical terms -/

section Canonical

variable (S : Symbols TSig)

/-- **Canonical terms are polynomial normal forms** of the ring over this constructor. -/
theorem isPoly_of_canon {t : GTerm TSig} (h : Canon (top S) t) : IsPoly S.toRing (top S) t :=
  ExpRing.isPoly_of_canon (ringOps S) h

/-- …and polynomial normal forms over it are canonical. -/
theorem canon_of_isPoly {t : GTerm TSig} (h : IsPoly S.toRing (top S) t) : Canon (top S) t :=
  ExpRing.canon_of_isPoly (ringOps S) h

theorem canon_neutral : Canon (top S) (.func S.neutral []) := canon_func.mpr ⟨by simp, rfl⟩
theorem canon_zero : Canon (top S) (.func S.zero []) := canon_func.mpr ⟨by simp, rfl⟩
theorem canon_one : Canon (top S) (.func S.one []) := canon_func.mpr ⟨by simp, rfl⟩

/-- **The exponentiation invariant**: a canonical `exp` node has a canonical base that is neither
`DH-neutral` nor an `exp` node, and a canonical exponent that is neither `zero` nor `one`. -/
theorem canon_exp {b e : GTerm TSig} :
    Canon (top S) (.func S.exp [b, e]) ↔
      Canon (top S) b ∧ Canon (top S) e ∧ e ≠ .func S.zero [] ∧ e ≠ .func S.one [] ∧
        b ≠ .func S.neutral [] ∧ ¬ Spine.IsApp S.exp b := by
  rw [canon_func, top_exp]
  constructor
  · rintro ⟨hargs, hfix⟩
    have h0 : e ≠ .func S.zero [] := by
      intro h0
      rw [h0, expTop_zero] at hfix
      simp at hfix
    rw [expTop_of_ne S h0] at hfix
    obtain ⟨h1, hbn, hba⟩ := dhExpTop_fix hfix
    exact ⟨hargs b (by simp), hargs e (by simp), h0, h1, hbn, hba⟩
  · rintro ⟨hb, he, h0, h1, hbn, hba⟩
    refine ⟨?_, by rw [expTop_of_ne S h0, DHMonoid.expTop_other h1 hbn hba]⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hb
    · exact he

/-- The exponentiation layer maps canonical arguments to a canonical term. -/
theorem canon_expTop {b e : GTerm TSig} (hb : Canon (top S) b) (he : Canon (top S) e) :
    Canon (top S) (expTop S b e) := by
  by_cases h0 : e = .func S.zero []
  · rw [h0, expTop_zero]; exact canon_neutral S
  rw [expTop_of_ne S h0]
  by_cases h1 : e = .func S.one []
  · rw [h1, DHMonoid.expTop_one]; exact hb
  by_cases hbn : b = .func S.neutral []
  · rw [hbn, DHMonoid.expTop_neutral h1]; exact canon_neutral S
  by_cases hba : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', he'0, _, hb'n, hb'a⟩ := (canon_exp S).mp hb
    rw [DHMonoid.expTop_exp h1]
    split
    · exact hb'
    · rename_i hm
      have hpe' := isPoly_of_canon S he'
      have hpe := isPoly_of_canon S he
      exact (canon_exp S).mpr ⟨hb', canon_of_isPoly S (isPoly_rmul hpe' hpe),
        ExpRing.rmul_ne_zero hpe' hpe he'0 h0, hm, hb'n, hb'a⟩
  · rw [DHMonoid.expTop_other h1 hbn hba]
    exact (canon_exp S).mpr ⟨hb, he, h0, h1, hbn, hba⟩

/-- **`top` sends canonical arguments to a canonical result.** -/
theorem top_topCanon : TopCanon (top S) := by
  intro f args hargs
  have hc : ∀ a ∈ args, Canon (top S) a := canonList_iff.mp hargs
  by_cases hx : f = S.exp ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hx
    match args, hl, hc with
    | [b, e], _, hc => rw [top_exp]; exact canon_expTop S (hc b (by simp)) (hc e (by simp))
  have hp : ∀ a ∈ args, IsPoly S.toRing (top S) a := fun a ha => isPoly_of_canon S (hc a ha)
  by_cases h₁ : (f = S.add ∨ f = S.mult) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h₁
    match args, hl, hp with
    | [a, b], _, hp =>
        rcases hf with rfl | rfl
        · rw [top_add]
          exact canon_of_isPoly S (isPoly_gmul (hp a (by simp)) (hp b (by simp)))
        · rw [top_mult]
          exact canon_of_isPoly S (isPoly_rmul (hp a (by simp)) (hp b (by simp)))
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl, hp with
    | [a], _, hp => rw [top_neg]; exact canon_of_isPoly S (isPoly_ginv (hp a (by simp)))
  have hid := top_id S f args (fun h => h.1.elim (fun h' => h₁ ⟨Or.inl h', h.2⟩)
    fun h' => h'.elim (fun h'' => h₁ ⟨Or.inr h'', h.2⟩) fun h'' => hx ⟨h'', h.2⟩) h₂
  rw [hid]
  exact canon_func.mpr ⟨hc, hid⟩

/-- Every normal form is canonical. -/
theorem canon_norm (t : GTerm TSig) : Canon (top S) (norm (top S) t) :=
  Normalization.canon_norm (top_topCanon S) t

/-- **Every normal form is a polynomial normal form** of the ring over this constructor. -/
theorem isPoly_norm (t : GTerm TSig) : IsPoly S.toRing (top S) (norm (top S) t) :=
  isPoly_of_canon S (canon_norm S t)

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) :=
  output_normal_of_topCanon (top_topCanon S)

/-- **The subterm law**: a subterm of a normal form is a normal form. -/
theorem top_subtermNormal : SubtermNormal (norm (top S)) :=
  fun _ _ ht hsub => isNormalized_of_subterm (top_topCanon S) hsub ht

end Canonical

end Tamalean.Metatheory.Theories.DHRing
