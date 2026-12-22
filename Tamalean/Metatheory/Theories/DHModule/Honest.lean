module

public import Tamalean.Metatheory.Theories.DHModule.Polynomial
public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound
public import Tamalean.Metatheory.Proof.Leaves.Realize
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Tamalean.Metatheory.Theories.ACU
-- Privately, as the module's root imports it: it brings Mathlib's `MvPolynomial` notation.
import Tamalean.Metatheory.Theories.ExpRing.ZMod

/-!
# What the attacker can know of honest exponents, over the module

A forward invariant of every trace over the module of group elements over the ring of exponents,
for the framework of `InvariantCover`: every term the attacker knows is **good** for the honest
names, the fresh names the rules a model lists draw.  Read through the module's polynomial
reading (`Polynomial.lean`), a good term

* holds no honest name in the clear, nor in a ring element: every variable of its polynomial
  (`ExpRing.den`) is good;
* holds an honest name only in the exponent of a group element, at degree at most 1 in every
  monomial: every base of its element of the free module (`gden`) is good, and every coefficient
  has degree at most 1 in the honest names (weight 1 on an honest name, 0 elsewhere), with good
  or honest variables.

Both readings hold of every term (`good_iff_den`, `good_iff_gden`), so the law at the module's
symbols (`good_top`: good arguments give a good result) is Mathlib's bounds for the variables and
the weighted degrees of sums and products.  `'g'^~x` is good for an honest `~x`
(`good_exp_honest`); `'g'^(~x * ~y)` is not, for honest `~x` and `~y`, equal or not
(`not_good_key`): its coefficient has degree 2.

The domain (`domain`) has five classes: `pub` (a constant), `eph` (an honest name), `good`, and
`bot` and `top`; `exp(pub, eph)` and every application of the module's symbols, or of a head the
carrier keeps or sends to a constant, to good arguments is good.  It is sound for every carrier
that is the module with destructor and ground equations on top (`Carrier.ofWithDestructors`), so
`good_of_inState`, from `InvariantCover.invariant`, holds for every such model whose table passes
`coverCheck`.

**Keyed heads.**  A model names heads `kh` whose last argument the invariant does not read: an
application of such a head is good when its other arguments are (`Good.keyed`), and a premise's
pattern at it gives only those.  A symmetric encryption is such a head: its key may be a secret
key, while the attacker knows the ciphertext.  Soundness asks nothing of `kh`: the cover check
still checks every rule, the attacker's deconstructions included.

**Keys whose other factors the attacker chooses.**  `not_weight_le_one_mul`: a product
`(E + b * m₁) * (F + a * m₂)`, with `a` and `b` honest and `m₁` not a variable of `E` nor `m₂` one
of `F`, has a monomial of weight 2, through the grading `wgrade`, which turns the weights into the
degree in `T` of a polynomial over the ring; and a term with such a coefficient is not good
(`not_good_of_weight`).  A variable of a term's polynomial is a subterm of it
(`isSubterm_of_mem_vars_den`, `isSubterm_of_mem_vars_gden`), so a hash of a power of `'g'^e` is no
variable of `e`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule.Honest
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.InvariantCover Tamalean.Engine.InvariantCover
  MvPolynomial
open Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory.Theories.ExpRing (den IsPoly)
open Tamalean.Engine.Theories.Xor (xflat)

variable {TSig : GTermSignature}

/-! ## Good terms -/

section Good

variable (S : Symbols TSig) (kh : TSig.FunSym → Bool) (hon : ℕ → Prop)

/-- An honest name. -/
def Hon (v : GTerm TSig) : Prop := ∃ n, v = .fresh n ∧ hon n

/-- The weight of a variable: 1 on an honest name, 0 elsewhere. -/
noncomputable def wt (v : GTerm TSig) : ℕ := by classical exact if Hon hon v then 1 else 0

/-- Every monomial of `p` has degree at most `k` in the honest names. -/
def HDeg (k : ℕ) (p : MvPolynomial (GTerm TSig) ℤ) : Prop :=
  ∀ s ∈ p.support, Finsupp.weight (wt hon) s ≤ k

/-- The ring's five symbols. -/
def RingSym (f : TSig.FunSym) : Prop := f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one

/-- The group's three symbols. -/
def GrpSym (f : TSig.FunSym) : Prop := f = S.exp ∨ f = S.gmult ∨ f = S.neutral

/-- **A good term**, by its head: a fresh name that is not honest; a constant; an application of
a symbol outside the module to good arguments; a ring element whose polynomial's variables are
good; a group element whose bases are good and whose coefficients have degree at most 1 in the
honest names, with good or honest variables. -/
inductive Good : GTerm TSig → Prop
  | fresh {n : ℕ} : ¬ hon n → Good (.fresh n)
  | const {c : String} : Good (.const c)
  | alien {f : TSig.FunSym} {args : List (GTerm TSig)} :
      opaqueGate S f = true → (∀ a ∈ args, Good a) → Good (.func f args)
  | keyed {f : TSig.FunSym} {args : List (GTerm TSig)} :
      opaqueGate S f = true → kh f = true → (∀ a ∈ args.dropLast, Good a) → Good (.func f args)
  | ring {f : TSig.FunSym} {args : List (GTerm TSig)} : RingSym S f →
      (∀ v ∈ (den S.toRing (.func f args)).vars, Good v) → Good (.func f args)
  | grp {f : TSig.FunSym} {args : List (GTerm TSig)} : GrpSym S f →
      (∀ b ∈ (gden S (.func f args)).support, Good b) →
      (∀ b, ∀ v ∈ (gden S (.func f args) b).vars, ¬ Hon hon v → Good v) →
      (∀ b, HDeg hon 1 (gden S (.func f args) b)) → Good (.func f args)

/-- The reading of a ring element: its variables are good. -/
def GoodP (p : MvPolynomial (GTerm TSig) ℤ) : Prop := ∀ v ∈ p.vars, Good S kh hon v

/-- The reading of a group element. -/
def GoodM (m : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) : Prop :=
  (∀ b ∈ m.support, Good S kh hon b) ∧ (∀ b, ∀ v ∈ (m b).vars, ¬ Hon hon v → Good S kh hon v) ∧
    ∀ b, HDeg hon 1 (m b)

end Good

variable {S : Symbols TSig} {kh : TSig.FunSym → Bool} {hon : ℕ → Prop}

/-! ### The symbols -/

theorem ringSym_grpSym {f : TSig.FunSym} (h₁ : RingSym S f) (h₂ : GrpSym S f) : False := by
  have hd := S.distinct
  rcases h₁ with rfl | rfl | rfl | rfl | rfl <;> rcases h₂ with h | h | h <;> rw [h] at hd <;>
    simp at hd

theorem opaque_ringSym {f : TSig.FunSym} (h₁ : opaqueGate S f = true) (h₂ : RingSym S f) :
    False := by
  rcases h₂ with rfl | rfl | rfl | rfl | rfl <;> simp [opaqueGate] at h₁

theorem opaque_grpSym {f : TSig.FunSym} (h₁ : opaqueGate S f = true) (h₂ : GrpSym S f) :
    False := by
  rcases h₂ with rfl | rfl | rfl <;> simp [opaqueGate] at h₁

theorem good_not_hon {v : GTerm TSig} (h : Good S kh hon v) : ¬ Hon hon v := by
  rintro ⟨n, rfl, hn⟩
  cases h with
  | fresh h => exact h hn

/-- The arguments of a good application of a head outside the module, but the last at a head of
`kh`, are good. -/
theorem good_alien_args {f : TSig.FunSym} {args : List (GTerm TSig)} (hf : opaqueGate S f = true)
    (h : Good S kh hon (.func f args)) :
    ∀ a ∈ (if kh f then args.dropLast else args), Good S kh hon a := by
  cases h with
  | alien _ h =>
      intro a ha
      split at ha <;> first | exact h a ha | exact h a (List.mem_of_mem_dropLast ha)
  | keyed _ hk h => simpa [hk] using h
  | ring h₂ => exact (opaque_ringSym hf h₂).elim
  | grp h₂ => exact (opaque_grpSym hf h₂).elim

/-! ### The two readings -/

/-- Away from the ring's symbols, a term's polynomial is its variable. -/
theorem den_atom {t : GTerm TSig} (ht : ∀ f args, t = .func f args → ¬ RingSym S f) :
    den S.toRing t = X t := by
  have hX : (X t : MvPolynomial (GTerm TSig) ℤ) = monomial (Finsupp.single t 1) 1 := rfl
  have hmono : ExpRing.monoD S.toRing t = X t := by
    rw [hX, ExpRing.monoD, ExpRing.expo]
    congr 1
    match t, ht with
    | .fresh _, _ | .const _, _ => simp [xflat]
    | .func f args, ht =>
        have h := ht f args rfl
        simp only [RingSym, not_or] at h
        obtain ⟨-, -, -, hm, ho⟩ := h
        match args with
        | [] => simp [xflat, ho]
        | [_] => simp [xflat]
        | [_, _] => simp [xflat, hm]
        | _ :: _ :: _ :: _ => simp [xflat]
  rw [den, ← hmono]
  match t, ht with
  | .fresh _, _ | .const _, _ => simp [DHGroup.gflat, ExpRing.bagD]
  | .func f args, ht =>
      have h := ht f args rfl
      simp only [RingSym, not_or] at h
      obtain ⟨ha, hn, hz, -, -⟩ := h
      match args with
      | [] => simp [DHGroup.gflat, ExpRing.bagD, hz]
      | [_] => simp [DHGroup.gflat, ExpRing.bagD, hn]
      | [_, _] => simp [DHGroup.gflat, ExpRing.bagD, ha]
      | _ :: _ :: _ :: _ => simp [DHGroup.gflat, ExpRing.bagD]

/-- Away from the group's symbols, a term's element is the term at coefficient 1. -/
theorem gden_atom {t : GTerm TSig} (ht : ∀ f args, t = .func f args → ¬ GrpSym S f) :
    gden S t = Finsupp.single t 1 := by
  have hne : ¬ Spine.IsApp S.exp t := by
    rintro ⟨a, b, rfl⟩
    exact ht _ _ rfl (.inl rfl)
  have hx : xflat S.gmult S.neutral t = [t] := by
    match t, ht with
    | .fresh _, _ | .const _, _ => simp [xflat]
    | .func f args, ht =>
        have h := ht f args rfl
        simp only [GrpSym, not_or] at h
        obtain ⟨-, hg, hn⟩ := h
        match args with
        | [] => simp [xflat, hn]
        | [_] => simp [xflat]
        | [_, _] => simp [xflat, hg]
        | _ :: _ :: _ :: _ => simp [xflat]
  rw [gden, hx, List.map_singleton, List.sum_singleton, fden, fbase_of_not hne,
    fexp_of_not hne, den_one']

theorem goodP_X {v : GTerm TSig} : GoodP S kh hon (X v) ↔ Good S kh hon v := by
  simp [GoodP, vars_X]

theorem hdeg_zero_one : HDeg hon 0 (1 : MvPolynomial (GTerm TSig) ℤ) := by
  intro s hs
  rw [support_one, Finset.mem_singleton] at hs
  simp [hs]

theorem hdeg_zero_zero : HDeg hon 0 (0 : MvPolynomial (GTerm TSig) ℤ) := by
  intro s hs; simp at hs

theorem hdeg_mono {a b : ℕ} (hab : a ≤ b) {p : MvPolynomial (GTerm TSig) ℤ} (h : HDeg hon a p) :
    HDeg hon b p := fun s hs => (h s hs).trans hab

theorem goodM_single {t : GTerm TSig} : GoodM S kh hon (Finsupp.single t 1) ↔ Good S kh hon t := by
  have hcoef : ∀ b, (Finsupp.single t (1 : MvPolynomial (GTerm TSig) ℤ) b = 1 ∨
      Finsupp.single t (1 : MvPolynomial (GTerm TSig) ℤ) b = 0) := by
    intro b; rw [Finsupp.single_apply]; split <;> simp
  constructor
  · intro h; exact h.1 t (by simp)
  · intro h
    refine ⟨fun b hb => ?_, fun b v hv => ?_, fun b => ?_⟩
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hb
      exact hb ▸ h
    · rcases hcoef b with hb | hb <;> rw [hb] at hv <;> simp [vars_one, vars_0] at hv
    · rcases hcoef b with hb | hb <;> rw [hb]
      · exact hdeg_mono (Nat.zero_le _) hdeg_zero_one
      · exact hdeg_mono (Nat.zero_le _) hdeg_zero_zero

/-- **The ring's reading**: a term is good exactly when the variables of its polynomial are. -/
theorem good_iff_den (t : GTerm TSig) : Good S kh hon t ↔ GoodP S kh hon (den S.toRing t) := by
  by_cases hr : ∃ f args, t = .func f args ∧ RingSym S f
  · obtain ⟨f, args, rfl, hf⟩ := hr
    constructor
    · intro h
      cases h with
      | alien hop _ => exact (opaque_ringSym hop hf).elim
      | keyed hop _ _ => exact (opaque_ringSym hop hf).elim
      | ring _ h => exact h
      | grp hg => exact (ringSym_grpSym hf hg).elim
    · exact Good.ring hf
  · rw [den_atom (fun f args h hf => hr ⟨f, args, h, hf⟩), goodP_X]

/-- **The group's reading**: a term is good exactly when its element is. -/
theorem good_iff_gden (t : GTerm TSig) : Good S kh hon t ↔ GoodM S kh hon (gden S t) := by
  by_cases hg : ∃ f args, t = .func f args ∧ GrpSym S f
  · obtain ⟨f, args, rfl, hf⟩ := hg
    constructor
    · intro h
      cases h with
      | alien hop _ => exact (opaque_grpSym hop hf).elim
      | keyed hop _ _ => exact (opaque_grpSym hop hf).elim
      | ring hr => exact (ringSym_grpSym hr hf).elim
      | grp _ h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
    · exact fun ⟨h₁, h₂, h₃⟩ => Good.grp hf h₁ h₂ h₃
  · rw [gden_atom (fun f args h hf => hg ⟨f, args, h, hf⟩), goodM_single]

/-! ### Degrees, variables and supports -/

theorem hdeg_add {k : ℕ} {p q : MvPolynomial (GTerm TSig) ℤ} (hp : HDeg hon k p)
    (hq : HDeg hon k q) : HDeg hon k (p + q) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (support_add hs) with h | h
  · exact hp s h
  · exact hq s h

theorem hdeg_mul {a b : ℕ} {p q : MvPolynomial (GTerm TSig) ℤ} (hp : HDeg hon a p)
    (hq : HDeg hon b q) : HDeg hon (a + b) (p * q) := by
  classical
  intro s hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  rw [map_add]
  exact Nat.add_le_add (hp u hu) (hq v hv)

theorem hdeg_zero_of_goodP {p : MvPolynomial (GTerm TSig) ℤ} (h : GoodP S kh hon p) :
    HDeg hon 0 p := by
  classical
  intro s hs
  rw [Finsupp.weight_apply, Nat.le_zero, Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hv : i ∈ p.vars := (mem_vars_iff_mem_support i).mpr ⟨s, hs, hi⟩
  have hw : wt hon i = 0 := by
    simp only [wt, good_not_hon (h i hv), ite_false]
  simp [hw]

theorem hdeg_X (v : GTerm TSig) : HDeg hon 1 (X v : MvPolynomial (GTerm TSig) ℤ) := by
  classical
  intro s hs
  rw [support_X, Finset.mem_singleton] at hs
  subst hs
  rw [Finsupp.weight_single, one_smul, wt]
  split <;> simp

theorem goodP_add {p q : MvPolynomial (GTerm TSig) ℤ} (hp : GoodP S kh hon p)
    (hq : GoodP S kh hon q) :
    GoodP S kh hon (p + q) := by
  classical
  intro v hv
  rcases Finset.mem_union.mp (vars_add_subset p q hv) with h | h
  · exact hp v h
  · exact hq v h

theorem goodP_mul {p q : MvPolynomial (GTerm TSig) ℤ} (hp : GoodP S kh hon p)
    (hq : GoodP S kh hon q) :
    GoodP S kh hon (p * q) := by
  classical
  intro v hv
  rcases Finset.mem_union.mp (vars_mul p q hv) with h | h
  · exact hp v h
  · exact hq v h

theorem goodP_neg {p : MvPolynomial (GTerm TSig) ℤ} (hp : GoodP S kh hon p) : GoodP S kh hon (-p) := by
  intro v hv; rw [vars_neg] at hv; exact hp v hv

theorem goodP_zero : GoodP S kh hon (0 : MvPolynomial (GTerm TSig) ℤ) := by
  intro v hv; simp [vars_0] at hv

theorem goodP_one : GoodP S kh hon (1 : MvPolynomial (GTerm TSig) ℤ) := by
  intro v hv; simp [vars_one] at hv

theorem goodM_add {m n : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ} (hm : GoodM S kh hon m)
    (hn : GoodM S kh hon n) : GoodM S kh hon (m + n) := by
  classical
  refine ⟨fun b hb => ?_, fun b v hv => ?_, fun b => ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hb) with h | h
    · exact hm.1 b h
    · exact hn.1 b h
  · rw [add_apply] at hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h | h
    · exact hm.2.1 b v h
    · exact hn.2.1 b v h
  · rw [add_apply]; exact hdeg_add (hm.2.2 b) (hn.2.2 b)

theorem goodM_zero : GoodM S kh hon (0 : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) :=
  ⟨by simp, fun b v hv => by simp [vars_0] at hv, fun b => by
    simpa using hdeg_mono (Nat.zero_le 1) (hdeg_zero_zero (hon := hon))⟩

/-- **The scalar action**: a coefficient `p` with good or honest variables and of honest degree
at most `a` scales an element whose coefficients have honest degree at most `b`, and the
variables of both are good or honest. -/
theorem goodM_smul' {a b : ℕ} (hab : a + b ≤ 1) {p : MvPolynomial (GTerm TSig) ℤ}
    {m : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ}
    (hpv : ∀ v ∈ p.vars, ¬ Hon hon v → Good S kh hon v) (hpd : HDeg hon a p)
    (hms : ∀ c ∈ m.support, Good S kh hon c) (hmv : ∀ c, ∀ v ∈ (m c).vars, ¬ Hon hon v → Good S kh hon v)
    (hmd : ∀ c, HDeg hon b (m c)) : GoodM S kh hon (p • m) := by
  classical
  refine ⟨fun c hc => hms c (Finsupp.support_smul hc), fun c v hv => ?_, fun c => ?_⟩
  · rw [smul_apply, smul_eq_mul] at hv
    rcases Finset.mem_union.mp (vars_mul _ _ hv) with h | h
    · exact hpv v h
    · exact hmv c v h
  · rw [smul_apply, smul_eq_mul]
    exact hdeg_mono hab (hdeg_mul hpd (hmd c))

theorem goodM_smul {p : MvPolynomial (GTerm TSig) ℤ} {m : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ}
    (hp : GoodP S kh hon p) (hm : GoodM S kh hon m) : GoodM S kh hon (p • m) :=
  goodM_smul' (a := 0) (b := 1) (by omega) (fun v hv _ => hp v hv)
    (hdeg_zero_of_goodP hp) hm.1 hm.2.1 hm.2.2

/-! ### The law at the module's symbols -/

/-- The module's symbols at their arities. -/
def ModArity (S : Symbols TSig) (f : TSig.FunSym) (k : ℕ) : Prop :=
  ((f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ k = 2) ∨ (f = S.neg ∧ k = 1) ∨
    ((f = S.zero ∨ f = S.one ∨ f = S.neutral) ∧ k = 0)

instance (S : Symbols TSig) (f : TSig.FunSym) (k : ℕ) : Decidable (ModArity S f k) := by
  unfold ModArity; infer_instance

/-- **The law**: at one of the module's symbols, at its arity, good canonical arguments give a
good result. -/
theorem good_top {f : TSig.FunSym} {args : List (GTerm TSig)} (hf : ModArity S f args.length)
    (h : ∀ a ∈ args, Good S kh hon a ∧ Canon (top S) a) : Good S kh hon (top S f args) := by
  have hP : ∀ a ∈ args, GoodP S kh hon (den S.toRing a) := fun a ha => (good_iff_den a).mp (h a ha).1
  have hM : ∀ a ∈ args, GoodM S kh hon (gden S a) := fun a ha => (good_iff_gden a).mp (h a ha).1
  have hC : ∀ a ∈ args, Canon (top S) a := fun a ha => (h a ha).2
  rcases hf with ⟨hf, hl⟩ | ⟨rfl, hl⟩ | ⟨hf, hl⟩
  · match args, hl with
    | [a, b], _ =>
      rcases hf with rfl | rfl | rfl | rfl
      · rw [good_iff_den, top_add, den_gmul']
        exact goodP_add (hP a (by simp)) (hP b (by simp))
      · rw [good_iff_den, top_mult, ExpRing.den_rmul (isPoly_of_canon S (hC a (by simp)))
          (isPoly_of_canon S (hC b (by simp)))]
        exact goodP_mul (hP a (by simp)) (hP b (by simp))
      · rw [good_iff_gden, top_exp, gden_expTop (isGrp_of_canon S (hC a (by simp)))
          (isPoly_of_canon S (hC b (by simp)))]
        exact goodM_smul (hP b (by simp)) (hM a (by simp))
      · rw [good_iff_gden, top_gmult, gden_gmultTop (isGrp_of_canon S (hC a (by simp)))
          (isGrp_of_canon S (hC b (by simp)))]
        exact goodM_add (hM a (by simp)) (hM b (by simp))
  · match args, hl with
    | [a], _ =>
      have hneg : den S.toRing (DHGroup.ginv S.add S.neg S.zero a) = - den S.toRing a :=
        ExpRing.den_ginv a
      rw [good_iff_den, top_neg, hneg]
      exact goodP_neg (hP a (by simp))
  · match args, hl with
    | [], _ =>
      rcases hf with rfl | rfl | rfl
      · rw [good_iff_den, top_nil, den_zero']; exact goodP_zero
      · rw [good_iff_den, top_nil, den_one']; exact goodP_one
      · rw [good_iff_gden, top_nil, gden_neutral]; exact goodM_zero

/-- **The share law**: a constant to the power of an honest name is good. -/
theorem good_exp_honest {c : String} {n : ℕ} (hn : hon n) :
    Good S kh hon (top S S.exp [.const c, .fresh n]) := by
  have hb : IsGrp S (.const c : GTerm TSig) := isGrp_of_canon S (by simp)
  have he : IsPoly S.toRing (top S) (.fresh n : GTerm TSig) := isPoly_of_canon S (by simp)
  rw [good_iff_gden, top_exp, gden_expTop hb he,
    den_atom (fun _ _ h => by cases h), gden_atom (fun _ _ h => by cases h)]
  refine goodM_smul' (a := 1) (b := 0) le_rfl (fun v hv => ?_) (hdeg_X _) (fun b hb => ?_)
    (fun b v hv => ?_) (fun b => ?_)
  · rw [vars_X, Finset.mem_singleton] at hv
    exact absurd ⟨n, hv, hn⟩
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hb
    exact hb ▸ Good.const
  · rw [Finsupp.single_apply] at hv
    split at hv <;> simp [vars_one, vars_0] at hv
  · rw [Finsupp.single_apply]
    split
    · exact hdeg_zero_one
    · exact hdeg_zero_zero

/-- **The key law**: a constant to the power of the product of two honest names, equal or not,
is not good: the coefficient has degree 2 in the honest names. -/
theorem not_good_key {c : String} {a b : ℕ} (ha : hon a) (hb : hon b) :
    ¬ Good S kh hon (top S S.exp [.const c, top S S.mult [.fresh a, .fresh b]]) := by
  classical
  have hp : IsPoly S.toRing (top S) (top S S.mult [.fresh a, .fresh b] : GTerm TSig) :=
    isPoly_of_canon S ((top_topCanon S) _ _ (by simp [CanonList]))
  have hden : den S.toRing (top S S.mult [.fresh a, .fresh b] : GTerm TSig) =
      monomial (Finsupp.single (.fresh a) 1 + Finsupp.single (.fresh b) 1) 1 := by
    rw [top_mult, ExpRing.den_rmul (isPoly_of_canon S (by simp)) (isPoly_of_canon S (by simp)),
      den_atom (fun _ _ h => by cases h), den_atom (fun _ _ h => by cases h)]
    simp [X, monomial_mul_monomial]
  rw [good_iff_gden, top_exp, gden_expTop (isGrp_of_canon S (by simp)) hp, hden,
    gden_atom (fun _ _ h => by cases h)]
  intro h
  have h2 := h.2.2 (.const c) (Finsupp.single (.fresh a) 1 + Finsupp.single (.fresh b) 1)
    (by simp [support_monomial])
  have hw : ∀ n, hon n → wt hon (.fresh n : GTerm TSig) = 1 := fun n hn => by
    have : Hon hon (.fresh n : GTerm TSig) := ⟨n, rfl, hn⟩
    simp only [wt, this, ite_true]
  rw [map_add, Finsupp.weight_single, Finsupp.weight_single, hw a ha, hw b hb] at h2
  simp at h2

/-! ## The carrier -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What the domain needs of a carrier: the module's normalizer at its symbols, canonical normal
forms, the heads it keeps the arguments of (`argwise`) outside the module, and the heads `fl` at
which it keeps the application or returns a constant or a nullary symbol outside the module. -/
structure Carrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) (fl : Sig.FunSym → Bool) :
    Prop where
  mod : ∀ f, opaqueGate S f = false → ∀ ts : List Sig.GTerm,
    T.normTerm (.func f ts) = top S f (ts.map T.normTerm)
  canon : ∀ t, Canon (top S) (T.normTerm t)
  argw : ∀ f, T.argwise f = true → opaqueGate S f = true
  flat : ∀ f, fl f = true → opaqueGate S f = true ∧ ∀ ts : List Sig.GTerm,
    T.normTerm (.func f ts) = .func f (ts.map T.normTerm) ∨ (∃ s, T.normTerm (.func f ts) = .const s) ∨
      ∃ c, opaqueGate S c = true ∧ T.normTerm (.func f ts) = .func c []
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c

/-- The heads outside the module without a rule, or with a rule whose right-hand side is
ground. -/
def flatHeads (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature) :
    Sig.FunSym → Bool :=
  fun f => opaqueGate S f && (D.ruleFor f).all (fun r => GRewriteRule.publicGround r.rhs)

/-- **Every carrier of the module with destructor and ground equations on top is one.** -/
theorem Carrier.ofWithDestructors (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (DHModule.rtheory S).Composable)
    (hd : D.DisjointFrom (DHModule.rtheory S)) :
    Carrier (GTheory.ofRTheory (RTheory.withDestructors (DHModule.rtheory S) D hc hd)) S (flatHeads S D) where
  mod f hf ts := by
    show norm (destrTop (DHModule.rtheory S) D) (.func f ts) = _
    rw [norm_func, destrTop_of_none _ _ (ruleFor_of_inTheory (DHModule.rtheory S) D hd hf)]
    rfl
  canon t := canon_c_to_r (DHModule.rtheory S) D hd
    (Normalization.canon_norm (destrTop_topCanon (DHModule.rtheory S) D hc hd) t)
  argw f hf := ((destrOpaque_iff (DHModule.rtheory S) D).mp hf).1
  flat f hf := by
    simp only [flatHeads, Bool.and_eq_true] at hf
    obtain ⟨hop, hg⟩ := hf
    refine ⟨hop, fun ts => ?_⟩
    show norm (destrTop (DHModule.rtheory S) D) (.func f ts) = _ ∨
      (∃ s, norm (destrTop (DHModule.rtheory S) D) (.func f ts) = _) ∨
      ∃ c, _ ∧ norm (destrTop (DHModule.rtheory S) D) (.func f ts) = _
    have hcs : ∀ c ∈ ts.map (norm (destrTop (DHModule.rtheory S) D)), Canon (DHModule.rtheory S).top c := by
      intro c hc'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
      exact canon_c_to_r (DHModule.rtheory S) D hd
        (Normalization.canon_norm (destrTop_topCanon (DHModule.rtheory S) D hc hd) a)
    rw [norm_func]
    cases hr : D.ruleFor f with
    | none =>
        rw [destrTop_of_none (DHModule.rtheory S) D hr, top_opaque_id (DHModule.rtheory S) hop hcs]
        exact .inl rfl
    | some r =>
        rw [hr] at hg
        cases hm : dmatchList r.args (ts.map (norm (destrTop (DHModule.rtheory S) D))) [] with
        | none =>
            rw [destrTop_of_nomatch (DHModule.rtheory S) D hr hm, top_opaque_id (DHModule.rtheory S) hop hcs]
            exact .inl rfl
        | some σ =>
            rw [destrTop_of_match (DHModule.rtheory S) D hr hm]
            rcases ground_result_cases (DHModule.rtheory S) D hd (D.ruleFor_some hr).1 (by simpa using hg)
              (DBind.toVal σ) with ⟨s, hs⟩ | ⟨c, -, hv, hco, -, -⟩
            · exact .inr (.inl ⟨s, hs⟩)
            · exact .inr (.inr ⟨c, hco, hv⟩)
  fresh _ := rfl
  const _ := rfl

/-! ## The domain -/

/-- The classes: a constant, an honest name, a good term, and none or every term. -/
inductive Cls | bot | pub | eph | good | top
  deriving DecidableEq

def Cls.le : Cls → Cls → Bool
  | .bot, _ | _, .top | .pub, .good => true
  | a, b => decide (a = b)

def Cls.meet (a b : Cls) : Cls := if a.le b then a else if b.le a then b else .bot

def Cls.join (a b : Cls) : Cls := if a.le b then b else if b.le a then a else .top

section Domain

variable (S : Symbols Sig.toGTermSignature) (fl aw kh : Sig.FunSym → Bool)

/-- An application: `exp(pub, eph)` is good, and so is a good application of the module's
symbols at their arities or of a head of `fl`, and an application of a head of `fl` and `kh`
whose arguments but the last are good. -/
def evF (f : Sig.FunSym) (cs : List Cls) : Cls :=
  if decide (f = S.exp) && decide (cs = [.pub, .eph]) then .good
  else if cs.all (·.le .good) && (decide (ModArity S f cs.length) || fl f) then .good
  else if kh f && fl f && cs.dropLast.all (·.le .good) then .good
  else .top

variable (env : TermMetaId → Cls)

mutual
def ev : Sig.GTermPattern → Cls
  | .metaVar m => env m
  | .const _ => .pub
  | .fresh _ => .top
  | .func f ps => evF S fl kh f (evL ps)
def evL : List Sig.GTermPattern → List Cls
  | [] => []
  | p :: ps => ev p :: evL ps
end

mutual
/-- A premise's pattern: a good application of a head the carrier keeps gives its arguments, but
the last at a head of `kh`. -/
def dec (a : Cls) : Sig.GTermPattern → List (TermMetaId × Cls)
  | .metaVar m => [(m, a)]
  | .func f ps => if a.le .good && aw f then decL (kh f) ps else []
  | _ => []
/-- The arguments, without the last when `skip` is set. -/
def decL (skip : Bool) : List Sig.GTermPattern → List (TermMetaId × Cls)
  | [] => []
  | p :: ps => (if skip && ps.isEmpty then [] else dec .good p) ++ decL skip ps
end

def domain : CoverDomain Sig Cls where
  top := .top
  bot := .bot
  le := Cls.le
  meet := Cls.meet
  join := Cls.join
  know := .good
  pubC := .pub
  frIn := .eph
  frOut := .good
  eval := ev S fl kh
  dec := fun p a => dec aw kh a p

/-- The meaning of a class. -/
def γ (hon : ℕ → Prop) : Cls → Sig.GTerm → Prop
  | .bot, _ => False
  | .pub, t => t.IsConst
  | .eph, t => Hon hon t
  | .good, t => Good S kh hon t
  | .top, _ => True

end Domain

section Soundness

variable {S : Symbols Sig.toGTermSignature} {fl aw kh : Sig.FunSym → Bool} {hon : ℕ → Prop}
  {T : GTheory Sig}

theorem evL_eq (env : TermMetaId → Cls) :
    ∀ ps : List Sig.GTermPattern, evL S fl kh env ps = ps.map (ev S fl kh env)
  | [] => rfl
  | p :: ps => by simp [evL, evL_eq env ps]

theorem decL_mem {skip : Bool} : ∀ {ps : List Sig.GTermPattern} {e : TermMetaId × Cls},
    e ∈ decL aw kh skip ps → ∃ q ∈ (if skip then ps.dropLast else ps), e ∈ dec aw kh .good q
  | [], _, h => by simp [decL] at h
  | p :: ps, e, h => by
      simp only [decL, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp at h
        · rename_i hs
          refine ⟨p, ?_, h⟩
          cases skip
          · simp
          · cases ps with
            | nil => simp at hs
            | cons q qs => simp
      · obtain ⟨q, hq, he⟩ := decL_mem h
        refine ⟨q, ?_, he⟩
        cases skip
        · simp_all
        · cases ps with
          | nil => simp at hq
          | cons r rs =>
              simp only [ite_true] at hq ⊢
              rw [List.dropLast_cons_cons]
              exact List.mem_cons_of_mem _ hq

theorem good_of_le {a : Cls} {t : Sig.GTerm} (ha : a.le .good = true) (h : γ S kh hon a t) :
    Good S kh hon t := by
  cases a with
  | pub => cases t <;> simp_all [γ, GTerm.IsConst]; exact Good.const
  | good => exact h
  | bot => exact h.elim
  | eph | top => simp [Cls.le] at ha

theorem γ_le (a b : Cls) (t : Sig.GTerm) (hab : a.le b = true) (h : γ S kh hon a t) :
    γ S kh hon b t := by
  cases a <;> cases b <;> simp [Cls.le] at hab <;> first | exact h | trivial |
    exact good_of_le (by rfl) h

theorem γ_meet (a b : Cls) (t : Sig.GTerm) (ha : γ S kh hon a t) (hb : γ S kh hon b t) :
    γ S kh hon (Cls.meet a b) t := by
  cases a <;> cases b <;> simp only [Cls.meet, Cls.le] <;> simp <;> try assumption
  all_goals first
    | (obtain ⟨n, rfl, -⟩ := ha; exact hb)
    | (obtain ⟨n, rfl, -⟩ := hb; exact ha)
    | exact good_not_hon ha hb
    | exact good_not_hon hb ha

variable (hcar : Carrier T S fl) (ρ : Sig.TermValuation)
include hcar

theorem ev_sound {env : TermMetaId → Cls} (henv : ∀ m, γ S kh hon (env m) (T.normTerm (ρ m))) :
    ∀ p : Sig.GTermPattern, γ S kh hon (ev S fl kh env p) (T.normTerm (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => simpa [ev] using henv m
  | const c => simp [ev, γ, GTermPattern.eval_const, hcar.const, GTerm.IsConst]
  | fresh _ => trivial
  | func f ps ih =>
      rw [ev, evL_eq, GTermPattern.eval_func, evF]
      split_ifs with h1 h2 h3
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨rfl, hcs⟩ := h1
        match ps, hcs, ih with
        | [p₁, p₂], hcs, ih =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
            have g₁ := ih p₁ (by simp)
            have g₂ := ih p₂ (by simp)
            rw [hcs.1] at g₁
            rw [hcs.2] at g₂
            obtain ⟨n, hn, hh⟩ := g₂
            obtain ⟨c, hc⟩ : ∃ c, T.normTerm (p₁.eval ρ) = .const c := by
              revert g₁; cases T.normTerm (p₁.eval ρ) <;> simp [γ, GTerm.IsConst]
            show Good S kh hon _
            rw [hcar.mod S.exp (by simp [opaqueGate])]
            simp only [List.map_cons, List.map_nil, hc, hn]
            exact good_exp_honest hh
        | [], hcs, _ | [_], hcs, _ | _ :: _ :: _ :: _, hcs, _ => simp at hcs
      · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          List.length_map] at h2
        obtain ⟨hle, hf⟩ := h2
        have hg : ∀ q ∈ ps, Good S kh hon (T.normTerm (q.eval ρ)) := fun q hq =>
          good_of_le (hle _ (List.mem_map_of_mem hq)) (ih q hq)
        show Good S kh hon _
        by_cases hop : opaqueGate S f = true
        · have hfl : fl f = true := hf.resolve_left fun hm => by
            rcases hm with ⟨hm, -⟩ | ⟨rfl, -⟩ | ⟨hm, -⟩
            · rcases hm with rfl | rfl | rfl | rfl <;> simp [opaqueGate] at hop
            · simp [opaqueGate] at hop
            · rcases hm with rfl | rfl | rfl <;> simp [opaqueGate] at hop
          rcases (hcar.flat f hfl).2 (ps.map (·.eval ρ)) with h | ⟨s, h⟩ | ⟨c, hc, h⟩ <;> rw [h]
          · refine Good.alien hop fun a ha => ?_
            simp only [List.map_map, List.mem_map, Function.comp_apply] at ha
            obtain ⟨q, hq, rfl⟩ := ha
            exact hg q hq
          · exact Good.const
          · exact Good.alien hc (by simp)
        · have hm : ModArity S f ps.length := hf.resolve_right fun hfl => hop (hcar.flat f hfl).1
          rw [hcar.mod f (by simpa using hop)]
          refine good_top (by simpa using hm) fun a ha => ?_
          simp only [List.map_map, List.mem_map, Function.comp_apply] at ha
          obtain ⟨q, hq, rfl⟩ := ha
          exact ⟨hg q hq, hcar.canon _⟩
      · simp only [Bool.and_eq_true, List.all_eq_true] at h3
        obtain ⟨⟨hk, hfl⟩, hle⟩ := h3
        rw [← List.map_dropLast] at hle
        have hg : ∀ q ∈ ps.dropLast, Good S kh hon (T.normTerm (q.eval ρ)) := fun q hq =>
          good_of_le (hle _ (List.mem_map_of_mem hq)) (ih q (List.mem_of_mem_dropLast hq))
        show Good S kh hon _
        rcases (hcar.flat f hfl).2 (ps.map (·.eval ρ)) with h | ⟨s, h⟩ | ⟨c, hc, h⟩ <;> rw [h]
        · refine Good.keyed (hcar.flat f hfl).1 hk fun a ha => ?_
          rw [List.map_map, ← List.map_dropLast] at ha
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          exact hg q hq
        · exact Good.const
        · exact Good.alien hc (by simp)
      · trivial

theorem dec_sound (haw : aw = T.argwise) : ∀ (p : Sig.GTermPattern) (a : Cls),
    γ S kh hon a (T.normTerm (p.eval ρ)) → ∀ e ∈ dec aw kh a p, γ S kh hon e.2 (T.normTerm (ρ e.1)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro a h e he
      simp only [dec, List.mem_singleton] at he
      subst he; simpa using h
  | fresh _ | const _ => intro a h e he; simp [dec] at he
  | func f ps ih =>
      intro a h e he
      simp only [dec] at he
      split_ifs at he with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨hle, hw⟩ := hc
        have hta : T.argwise f = true := haw ▸ hw
        have hgood := good_of_le hle h
        rw [GTermPattern.eval_func, T.argwise_sound f hta] at hgood
        have hargs := good_alien_args (hcar.argw f hta) hgood
        obtain ⟨q, hq, he⟩ := decL_mem he
        have hq' : q ∈ ps := by split at hq; exacts [List.mem_of_mem_dropLast hq, hq]
        refine ih q hq' .good ?_ e he
        refine hargs _ ?_
        split
        · rename_i hk
          simp only [hk, ite_true] at hq
          rw [← List.map_dropLast, ← List.map_dropLast]
          exact List.mem_map_of_mem (List.mem_map_of_mem hq)
        · exact List.mem_map_of_mem (List.mem_map_of_mem hq')
      · simp at he

omit hcar in
theorem domain_sound (hcar : Carrier T S fl) (haw : aw = T.argwise) :
    Sound (domain S fl aw kh) T (γ S kh hon) where
  top _ := trivial
  bot _ h := h
  le a b t hab h := γ_le a b t hab h
  meet a b t ha hb := γ_meet a b t ha hb
  pubC _ h := h
  eval _ ρ p henv := ev_sound hcar ρ henv p
  dec p a ρ h e he := dec_sound hcar ρ haw p a h e he

end Soundness

/-! ## Over every trace -/

/-- **Every term the attacker knows is good** for the names the rules `names` draw, in every
model over a carrier of the module whose table passes the cover check. -/
theorem good_of_inState (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
    {fl aw kh : Sig.FunSym → Bool} (hcar : Carrier registry.theory S fl)
    (haw : aw = registry.theory.argwise) {names : List String} {P : PosTable Sig Cls}
    (hcheck : coverCheck (domain S fl aw kh) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTerm} {k : ℕ} (h : Refutation.Leaf.InState registry dt (.KU t) k) :
    Good S kh (EphUse names dt) t := by
  obtain ⟨s, hs, ht⟩ := h
  exact invariant (D := domain S fl aw kh) (names := names) (P := P)
    (γ := γ S kh (EphUse names dt)) registry hcheck hpayload hwf htr hfu (domain_sound hcar haw)
    (fun n hn => ⟨n, rfl, hn⟩) (fun n hn => Good.fresh hn) k hs _ ht

/-- A fresh name a step of a rule of `names` consumes is honest. -/
theorem ephUse_of_step {dt : GDetailedTrace Sig} {names : List String}
    {R : GLawfulProtocolRule Sig} {i : ℕ} {x : Sig.GTerm} (hR : Refutation.Leaf.RuleAt dt R i)
    (hn : names.contains R.rule.name = true) (hx : Refutation.Leaf.LinPremAt dt (.Fr x) i)
    (hf : x.IsFresh) : ∃ n, x = .fresh n ∧ EphUse names dt n := by
  obtain ⟨hi, hRi⟩ := hR
  obtain ⟨hi', hmem⟩ := hx
  cases x with
  | metaVar e => exact e.elim
  | fresh n => exact ⟨n, rfl, i, hi, hmem, by rw [hRi]; exact hn⟩
  | const _ | func _ _ => exact hf.elim

/-- **The key of two honest names is never known**: in every model over a carrier of the module
whose table passes the cover check, no state holds `KU` of a constant to the power of the product
of two fresh names that steps of the rules `names` consumed. -/
theorem key_unknown (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
    {fl aw kh : Sig.FunSym → Bool} (hcar : Carrier registry.theory S fl)
    (haw : aw = registry.theory.argwise) {names : List String} {P : PosTable Sig Cls}
    (hcheck : coverCheck (domain S fl aw kh) names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {R₁ R₂ : GLawfulProtocolRule Sig} {i j k : ℕ} {x y : Sig.GTerm} {c : String}
    (h₁ : Refutation.Leaf.RuleAt dt R₁ i) (hn₁ : names.contains R₁.rule.name = true)
    (hx : Refutation.Leaf.LinPremAt dt (.Fr x) i) (hxf : x.IsFresh)
    (h₂ : Refutation.Leaf.RuleAt dt R₂ j) (hn₂ : names.contains R₂.rule.name = true)
    (hy : Refutation.Leaf.LinPremAt dt (.Fr y) j) (hyf : y.IsFresh)
    (hk : Refutation.Leaf.InState registry dt (.KU (registry.theory.normTerm
      (.func S.exp [.const c, registry.theory.normTerm (.func S.mult [x, y])]))) k) : False := by
  obtain ⟨a, rfl, ha⟩ := ephUse_of_step h₁ hn₁ hx hxf
  obtain ⟨b, rfl, hb⟩ := ephUse_of_step h₂ hn₂ hy hyf
  have hg := good_of_inState registry hcar haw hcheck hpayload hwf htr hfu hk
  have e₁ : registry.theory.normTerm (.func S.mult [.fresh a, .fresh b]) =
      top S S.mult [.fresh a, .fresh b] := by
    rw [hcar.mod S.mult (by simp [opaqueGate]), List.map_cons, List.map_cons, List.map_nil,
      hcar.fresh, hcar.fresh]
  rw [hcar.mod S.exp (by simp [opaqueGate]), List.map_cons, List.map_cons, List.map_nil,
    hcar.const, registry.theory.normTerm_idempotent, e₁] at hg
  exact not_good_key ha hb hg

/-! ## A coefficient of honest degree 2 -/

section Weight

variable {σ : Type*} (w : σ → ℕ)

/-- The grading of a polynomial by the weights of its variables. -/
noncomputable def wgrade : MvPolynomial σ ℤ →ₐ[ℤ] Polynomial (MvPolynomial σ ℤ) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ w v

theorem wgrade_X (v : σ) : wgrade w (X v) = Polynomial.C (X v) * Polynomial.X ^ w v := by
  simp [wgrade]

theorem wgrade_monomial (s : σ →₀ ℕ) (c : ℤ) :
    wgrade w (monomial s c) = Polynomial.C (monomial s c) * Polynomial.X ^ Finsupp.weight w s := by
  classical
  induction s using Finsupp.induction with
  | zero =>
      rw [← C_apply, wgrade, aeval_C]
      simp
  | single_add v k s hv hk ih =>
      have hsplit : monomial (Finsupp.single v k + s) c = X v ^ k * monomial s c := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm]
      rw [hsplit, map_mul, map_pow, wgrade_X, ih, map_add, Finsupp.weight_single, smul_eq_mul,
        mul_pow, ← pow_mul, map_mul, map_pow, pow_add]
      ring

/-- **The coefficients of the grading**: the part of weight `k`. -/
theorem coeff_wgrade (p : MvPolynomial σ ℤ) (k : ℕ) (s : σ →₀ ℕ) :
    ((wgrade w p).coeff k).coeff s = if Finsupp.weight w s = k then p.coeff s else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial t c =>
      rw [wgrade_monomial, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
      by_cases hts : t = s
      · subst hts; by_cases hk : k = Finsupp.weight w t <;> simp [hk, eq_comm]
      · have hst : ¬ s = t := fun h => hts h.symm
        by_cases hk : k = Finsupp.weight w t <;> simp [hk, hst]
  | add p q hp hq =>
      have e : ((wgrade w (p + q)).coeff k).coeff s =
          ((wgrade w p).coeff k).coeff s + ((wgrade w q).coeff k).coeff s := by simp
      rw [e, hp, hq]
      split <;> simp

theorem natDegree_wgrade_le {p : MvPolynomial σ ℤ} {k : ℕ}
    (h : ∀ s ∈ p.support, Finsupp.weight w s ≤ k) : (wgrade w p).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  ext s
  rw [coeff_wgrade]
  split_ifs with hw
  · have hz : p.coeff s = 0 := by
      by_contra hc
      have := h s (mem_support_iff.mpr hc)
      omega
    simp [hz]
  · simp

/-- The part of weight 1 of `G + c * d`, with `c` of weight 1, `d` of weight 0 and not a variable
of `G`, is not zero: its coefficient at `c * d` is 1. -/
theorem wgrade_coeff_one_ne_zero {G : MvPolynomial σ ℤ} {c d : σ} (hc : w c = 1) (hd : w d = 0)
    (hcd : c ≠ d) (hG : d ∉ G.vars) : (wgrade w (G + X c * X d)).coeff 1 ≠ 0 := by
  classical
  intro hz
  have h := congrArg (fun q => q.coeff (Finsupp.single c 1 + Finsupp.single d 1)) hz
  simp only [coeff_wgrade] at h
  have hw : Finsupp.weight w (Finsupp.single c 1 + Finsupp.single d 1) = 1 := by
    rw [map_add, Finsupp.weight_single, Finsupp.weight_single, hc, hd]; rfl
  simp only [hw, ↓reduceIte] at h
  have e : (G + X c * X d).coeff (Finsupp.single c 1 + Finsupp.single d 1) =
      G.coeff (Finsupp.single c 1 + Finsupp.single d 1) +
        (X c * X d : MvPolynomial σ ℤ).coeff (Finsupp.single c 1 + Finsupp.single d 1) := by simp
  rw [e] at h
  have hG0 : G.coeff (Finsupp.single c 1 + Finsupp.single d 1) = 0 := by
    by_contra hne
    exact hG ((MvPolynomial.mem_vars_iff_mem_support d).mpr ⟨_, mem_support_iff.mpr hne, by
      simp [Finsupp.mem_support_iff, hcd]⟩)
  have hX : (X c * X d : MvPolynomial σ ℤ).coeff (Finsupp.single c 1 + Finsupp.single d 1) = 1 := by
    rw [X, X, monomial_mul_monomial, MvPolynomial.coeff_monomial]; simp
  rw [hG0, hX] at h
  simp at h

/-- **A product of two such sums has a monomial of weight 2.** -/
theorem not_weight_le_one_mul {E F : MvPolynomial σ ℤ} {a b m₁ m₂ : σ} (ha : w a = 1)
    (hb : w b = 1) (hm₁ : w m₁ = 0) (hm₂ : w m₂ = 0) (hbm : b ≠ m₁) (ham : a ≠ m₂)
    (hE : m₁ ∉ E.vars) (hF : m₂ ∉ F.vars) :
    ¬ ∀ s ∈ ((E + X b * X m₁) * (F + X a * X m₂)).support, Finsupp.weight w s ≤ 1 := by
  intro h
  have h1 := natDegree_wgrade_le w h
  rw [map_mul] at h1
  have hP := wgrade_coeff_one_ne_zero w hb hm₁ hbm hE
  have hQ := wgrade_coeff_one_ne_zero w ha hm₂ ham hF
  have hP0 : wgrade w (E + X b * X m₁) ≠ 0 := fun h0 => hP (by rw [h0, Polynomial.coeff_zero])
  have hQ0 : wgrade w (F + X a * X m₂) ≠ 0 := fun h0 => hQ (by rw [h0, Polynomial.coeff_zero])
  have dP := Polynomial.le_natDegree_of_ne_zero hP
  have dQ := Polynomial.le_natDegree_of_ne_zero hQ
  rw [Polynomial.natDegree_mul hP0 hQ0] at h1
  omega

end Weight

/-- A term with a coefficient of honest degree more than 1 is not good. -/
theorem not_good_of_weight {TSig : GTermSignature} {S : Symbols TSig} {kh : TSig.FunSym → Bool}
    {hon : ℕ → Prop} {t b : GTerm TSig}
    (h : ¬ ∀ s ∈ (gden S t b).support, Finsupp.weight (wt hon) s ≤ 1) : ¬ Good S kh hon t :=
  fun hg => h (((good_iff_gden t).mp hg).2.2 b)

/-- The atoms of a group expression are subterms of it. -/
theorem isSubterm_of_mem_gflat {TSig : GTermSignature} (mult inv one : TSig.FunSym) :
    ∀ (t : GTerm TSig) {m : GTerm TSig},
      m ∈ (DHGroup.gflat mult inv one t).1 ++ (DHGroup.gflat mult inv one t).2 → m.IsSubterm t := by
  intro t
  induction t using DHGroup.gflat.induct mult inv one with
  | case1 a b iha ihb =>
      intro m hm
      simp only [DHGroup.gflat, ite_true, DHGroup.gadd, List.mem_append] at hm
      rcases hm with (h | h) | (h | h)
      · exact .func (by simp) (iha (List.mem_append_left _ h))
      · exact .func (by simp) (ihb (List.mem_append_left _ h))
      · exact .func (by simp) (iha (List.mem_append_right _ h))
      · exact .func (by simp) (ihb (List.mem_append_right _ h))
  | case2 f a b hf =>
      intro m hm
      simp [DHGroup.gflat, hf] at hm; rw [hm]; exact .refl _
  | case3 a iha =>
      intro m hm
      simp only [DHGroup.gflat, ite_true, Prod.fst_swap, Prod.snd_swap, List.mem_append] at hm
      exact .func (by simp) (iha (List.mem_append.mpr hm.symm))
  | case4 f a hf =>
      intro m hm
      simp [DHGroup.gflat, hf] at hm; rw [hm]; exact .refl _
  | case5 =>
      intro m hm
      simp [DHGroup.gflat] at hm
  | case6 f hf =>
      intro m hm
      simp [DHGroup.gflat, hf] at hm; rw [hm]; exact .refl _
  | case7 t h₂ h₁ h₀ =>
      intro m hm
      have : DHGroup.gflat mult inv one t = ([t], []) := by
        match t, h₂, h₁, h₀ with
        | .fresh _, _, _, _ | .const _, _, _, _ => rfl
        | .metaVar e, _, _, _ => exact e.elim
        | .func f [], _, _, h₀ => exact (h₀ f rfl).elim
        | .func f [a], _, h₁, _ => exact (h₁ f a rfl).elim
        | .func f [a, b], h₂, _, _ => exact (h₂ f a b rfl).elim
        | .func f (_ :: _ :: _ :: _), _, _, _ => rfl
      rw [this] at hm
      simp at hm; rw [hm]; exact .refl _

/-- The variables of a term's polynomial are subterms of it. -/
theorem isSubterm_of_mem_vars_den {TSig : GTermSignature} {S : Symbols TSig} {t v : GTerm TSig}
    (hv : v ∈ (den S.toRing t).vars) : v.IsSubterm t := by
  obtain ⟨m, hm, hvm⟩ := ExpRing.mem_vars_bagD hv
  exact (ACU.isSubterm_of_mem_xflat hvm).trans (isSubterm_of_mem_gflat _ _ _ t hm)

/-- A factor's exponent is a subterm of it, or `one`. -/
theorem fexp_isSubterm_or {TSig : GTermSignature} (exp one : TSig.FunSym) (f : GTerm TSig) :
    (fexp exp one f).IsSubterm f ∨ fexp exp one f = .func one [] := by
  match f with
  | .func g [x, p] =>
      by_cases hg : g = exp
      · left; simp only [fexp, hg, ite_true]; exact .func (by simp) (.refl _)
      · right; simp [fexp, hg]
  | .func _ [] | .func _ [_] | .func _ (_ :: _ :: _ :: _) | .fresh _ | .const _ => right; rfl
  | .metaVar e => exact e.elim

/-- The variables of a coefficient of a term's element are subterms of it. -/
theorem isSubterm_of_mem_vars_gden {TSig : GTermSignature} {S : Symbols TSig} {t b v : GTerm TSig}
    (hv : v ∈ ((gden S t) b).vars) : v.IsSubterm t := by
  classical
  have key : ∀ L : List (GTerm TSig), (∀ f ∈ L, f.IsSubterm t) →
      v ∈ (((L.map (fden S)).sum) b).vars → v.IsSubterm t := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons f L ih =>
        intro hL h
        rw [List.map_cons, List.sum_cons, FunLike.coe_add, Pi.add_apply] at h
        rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h | h
        · rw [fden, Finsupp.single_apply] at h
          split at h
          · rcases fexp_isSubterm_or S.exp S.one f with hs | he
            · exact ((isSubterm_of_mem_vars_den h).trans hs).trans (hL f (by simp))
            · rw [he, den_one'] at h; simp [vars_one] at h
          · simp [vars_0] at h
        · exact ih (fun g hg => hL g (by simp [hg])) h
  exact key _ (fun f hf => ACU.isSubterm_of_mem_xflat hf) hv

section CarrierLaws

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}
  {S : Symbols Sig.toGTermSignature} {fl : Sig.FunSym → Bool}

theorem Carrier.den_add (hcar : Carrier T S fl) (a b : Sig.GTerm) :
    den S.toRing (T.normTerm (.func S.add [a, b])) =
      den S.toRing (T.normTerm a) + den S.toRing (T.normTerm b) := by
  rw [hcar.mod S.add (by simp [opaqueGate])]
  simp only [List.map_cons, List.map_nil, top_add]
  exact ExpRing.den_gmul _ _

theorem Carrier.den_mult (hcar : Carrier T S fl) (a b : Sig.GTerm) :
    den S.toRing (T.normTerm (.func S.mult [a, b])) =
      den S.toRing (T.normTerm a) * den S.toRing (T.normTerm b) := by
  rw [hcar.mod S.mult (by simp [opaqueGate])]
  simp only [List.map_cons, List.map_nil, top_mult]
  exact ExpRing.den_rmul (isPoly_of_canon S (hcar.canon a)) (isPoly_of_canon S (hcar.canon b))

theorem Carrier.gden_exp (hcar : Carrier T S fl) (b e : Sig.GTerm) :
    gden S (T.normTerm (.func S.exp [b, e])) =
      den S.toRing (T.normTerm e) • gden S (T.normTerm b) := by
  rw [hcar.mod S.exp (by simp [opaqueGate])]
  simp only [List.map_cons, List.map_nil, top_exp]
  exact gden_expTop (isGrp_of_canon S (hcar.canon b)) (isPoly_of_canon S (hcar.canon e))

end CarrierLaws

/-- Over the module with destructor and ground equations on top, a head outside the module with no
rule keeps its application. -/
theorem normTerm_kept {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : (DHModule.rtheory S).Composable) (hd : D.DisjointFrom (DHModule.rtheory S))
    {f : Sig.FunSym} (hop : opaqueGate S f = true) (hr : D.ruleFor f = none) (ts : List Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withDestructors (DHModule.rtheory S) D hc hd)).normTerm (.func f ts) =
      .func f (ts.map (GTheory.ofRTheory
        (RTheory.withDestructors (DHModule.rtheory S) D hc hd)).normTerm) := by
  have hcs : ∀ c ∈ ts.map (norm (destrTop (DHModule.rtheory S) D)), Canon (DHModule.rtheory S).top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r (DHModule.rtheory S) D hd
      (Normalization.canon_norm (destrTop_topCanon (DHModule.rtheory S) D hc hd) a)
  show norm (destrTop (DHModule.rtheory S) D) (.func f ts) = _
  rw [norm_func, destrTop_of_none (DHModule.rtheory S) D hr, top_opaque_id (DHModule.rtheory S) hop hcs]
  rfl

end Tamalean.Metatheory.Theories.DHModule.Honest
