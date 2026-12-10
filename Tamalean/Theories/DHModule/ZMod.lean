module

public import Tamalean.Theories.DHModule.Polynomial
public import Tamalean.Theories.ExpRing.ZMod
import Tamalean.Theories.DHModule.NormalizeSpec
import Tamalean.Core.Theory.NormalizationSpecSound

@[expose] public section

open Tamalean.Core

/-!
# The module's reading in every module over a commutative ring, and its soundness

The module's terms read as values in a commutative ring `R` (the exponents) and an `R`-module `M`
(the group elements), and how that reading relates to equality modulo the module's equations
(`eqs S`).  The intended reading is `R = ZMod q` and `M` a cyclic group of order `q`, written
additively: `exp(g, x)` is `x • g`, `gmult` is `+` and `DH-neutral` is `0`.

**The reading.**  An assignment gives each ring atom a value in `R` (`ρ`) and each base a value in
`M` (`β`).  Every term has two values: as an exponent (`rval S ρ t : R`) and as a group element
(`gval S ρ β t : M`).  Both are read off the term's normal form, which is at once a polynomial over
ring atoms and a combination of bases with polynomial exponents (`NormalForm.lean`):

* `rval`: the normal form's polynomial (`ExpRing.den`) evaluated at `ρ`.  So `add`, `neg`, `zero`,
  `mult` and `one` are the ring's operations (`rval_add`, …).
* `gval`: the sum, over the normal form's factors, of the exponent's value times the base's value,
  `Σ rval(p) • β(b)` (the free-module denotation `gden` read in `M`).  So `gmult` is `+`, `exp` is
  the scalar action and `DH-neutral` is `0` (`gval_gmult`, `gval_exp`, `gval_neutral`).
* A name, or an application of any other symbol, is a ring atom and a base, valued `ρ` and `β` at
  its normal form (`rval_fresh`, `gval_func_atom`, …): atoms equal modulo the theory get the same
  value.

**Untyped terms.**  The terms are not sorted, and the choice for a term in the wrong position is as
liberal as the normal form allows:

* a **group element in a ring position** (a term headed by `gmult`, `exp` or `DH-neutral` under
  `add`, `mult` or `neg`, or as an exponent) is a ring atom, valued freely by `ρ` at its normal
  form, unless its normal form is a ring term: `exp(x, one)` reads as `x`;
* a **ring element in a group position** (a term headed by `add`, `neg`, `zero`, `mult` or `one`
  under `gmult` or as the base of `exp`) is a base, valued freely by `β` at its normal form, with
  no relation to the values of its ring atoms: `exp(x + y, z)` is `ρ z • β (x + y)`.

`ρ` and `β` are arbitrary functions on terms, independent of each other.

**What is proved.**

* **Soundness** (`rval_eq_of_eqs`, `gval_eq_of_eqs`): terms equal modulo the theory have the same
  values in every commutative ring and every module over it, under every assignment.

Importing this module puts Mathlib's `MvPolynomial` notation in scope, so the root
`Tamalean.Theories.DHModule` imports it privately (see `ExpRing/ZMod.lean`).
-/

namespace Tamalean.Theories.DHModule

open Tamalean.Core.Normalization
open Tamalean.Theories.Xor (xflat)
open Tamalean.Theories.ExpRing (den)
open MvPolynomial

variable {TSig : GTermSignature}

/-! ## §1  The reading -/

section Reading

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The value of an element of the free module: each base's exponent, evaluated at `ρ`, times the
base's value. -/
noncomputable def lift (ρ : GTerm TSig → R) (β : GTerm TSig → M)
    (f : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) : M :=
  f.sum fun b p => aeval ρ p • β b

variable (S : Symbols TSig)

/-- **The value of a term as an exponent**, in `R`: its normal form's polynomial, evaluated at the
assignment `ρ` of the ring atoms. -/
noncomputable def rval (ρ : GTerm TSig → R) (t : GTerm TSig) : R :=
  aeval ρ (den S.toRing (modNorm S t))

/-- **The free-module denotation of a term**: its normal form's bases, each with its exponent's
polynomial. -/
noncomputable def gpoly (t : GTerm TSig) : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ :=
  gden S (modNorm S t)

/-- **The value of a term as a group element**, in `M`: over its normal form's factors, the value
of the exponent at `ρ` times the value of the base at `β`. -/
noncomputable def gval (ρ : GTerm TSig → R) (β : GTerm TSig → M) (t : GTerm TSig) : M :=
  lift ρ β (gpoly S t)

variable {S}

section Lift

variable (ρ : GTerm TSig → R) (β : GTerm TSig → M)

theorem lift_zero : lift ρ β 0 = 0 := Finsupp.sum_zero_index

theorem lift_add (f g : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) :
    lift ρ β (f + g) = lift ρ β f + lift ρ β g :=
  Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_smul])
    (fun _ _ _ => by rw [map_add, add_smul])

theorem lift_smul (P : MvPolynomial (GTerm TSig) ℤ)
    (f : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) :
    lift ρ β (P • f) = aeval ρ P • lift ρ β f := by
  rw [lift, Finsupp.sum_smul_index' (fun _ => by rw [map_zero, zero_smul]), lift,
    Finsupp.smul_sum]
  simp only [smul_eq_mul, map_mul, mul_smul]

theorem lift_single (b : GTerm TSig) (p : MvPolynomial (GTerm TSig) ℤ) :
    lift ρ β (Finsupp.single b p) = aeval ρ p • β b :=
  Finsupp.sum_single_index (by rw [map_zero, zero_smul])

end Lift

variable (ρ : GTerm TSig → R) (β : GTerm TSig → M)

/-! ### The operations -/

@[simp] theorem rval_add (a b : GTerm TSig) :
    rval S ρ (.func S.add [a, b]) = rval S ρ a + rval S ρ b := by
  rw [rval, modNorm, den_norm_add, map_add]
  rfl

@[simp] theorem rval_neg (a : GTerm TSig) : rval S ρ (.func S.neg [a]) = - rval S ρ a := by
  rw [rval, modNorm, den_norm_neg, map_neg]
  rfl

@[simp] theorem rval_mult (a b : GTerm TSig) :
    rval S ρ (.func S.mult [a, b]) = rval S ρ a * rval S ρ b := by
  rw [rval, modNorm, den_norm_mult, map_mul]
  rfl

@[simp] theorem rval_zero : rval S ρ (.func S.zero []) = 0 := by
  rw [rval, modNorm, den_norm_zero, map_zero]

@[simp] theorem rval_one : rval S ρ (.func S.one []) = 1 := by
  rw [rval, modNorm, den_norm_one, map_one]

@[simp] theorem gval_gmult (a b : GTerm TSig) :
    gval S ρ β (.func S.gmult [a, b]) = gval S ρ β a + gval S ρ β b := by
  rw [gval, gpoly, modNorm, gden_norm_gmult, lift_add]
  rfl

@[simp] theorem gval_exp (b e : GTerm TSig) :
    gval S ρ β (.func S.exp [b, e]) = rval S ρ e • gval S ρ β b := by
  rw [gval, gpoly, modNorm, gden_norm_exp, lift_smul]
  rfl

@[simp] theorem gval_neutral : gval S ρ β (.func S.neutral []) = 0 := by
  rw [gval, gpoly, modNorm, gden_norm_neutral, lift_zero]

/-! ### Atoms -/

/-- A term whose normal form is a ring atom has `ρ` of its normal form as its ring value. -/
theorem rval_of_atom {t : GTerm TSig} (hg : DHGroup.IsGAtom S.add S.neg S.zero (modNorm S t))
    (ha : ACU.IsAtom S.mult S.one (modNorm S t)) : rval S ρ t = ρ (modNorm S t) := by
  rw [rval, ExpRing.den_atom (S := S.toRing) hg ha, aeval_X]

/-- A base is its own denotation, with exponent `1`. -/
theorem gden_base {v : GTerm TSig} (ha : ACU.IsAtom S.gmult S.neutral v)
    (he : ¬ Spine.IsApp S.exp v) : gden S v = Finsupp.single v 1 := by
  rw [gden, ACU.xflat_atom ha, List.map_singleton, List.sum_singleton, fden, fbase_of_not he,
    fexp_of_not he, den_one']

/-- A term whose normal form is a base has `β` of its normal form as its group value. -/
theorem gval_of_base {t : GTerm TSig} (ha : ACU.IsAtom S.gmult S.neutral (modNorm S t))
    (he : ¬ Spine.IsApp S.exp (modNorm S t)) : gval S ρ β t = β (modNorm S t) := by
  rw [gval, gpoly, gden_base ha he, lift_single, map_one, one_smul]

theorem modNorm_fresh (n : Nat) : modNorm S (.fresh n : GTerm TSig) = .fresh n :=
  norm_fresh _ n

theorem modNorm_const (s : String) : modNorm S (.const s : GTerm TSig) = .const s :=
  norm_const _ s

/-- Away from the eight symbols at their arities, the normal form keeps the head. -/
theorem modNorm_func_atom {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ ((f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2))
    (h₂ : ¬ (f = S.neg ∧ args.length = 1)) :
    modNorm S (.func f args) = .func f (args.map (modNorm S)) := by
  rw [modNorm, norm_func, top_id S f _ (by simpa using h₁) (by simpa using h₂)]

@[simp] theorem rval_fresh (n : Nat) : rval S ρ (.fresh n) = ρ (.fresh n) := by
  rw [rval_of_atom ρ (by rw [modNorm_fresh]; exact DHGroup.isGAtom_fresh n)
    (by rw [modNorm_fresh]; exact ACU.isAtom_fresh n), modNorm_fresh]

@[simp] theorem rval_const (s : String) : rval S ρ (.const s) = ρ (.const s) := by
  rw [rval_of_atom ρ (by rw [modNorm_const]; exact DHGroup.isGAtom_const s)
    (by rw [modNorm_const]; exact ACU.isAtom_const s), modNorm_const]

@[simp] theorem gval_fresh (n : Nat) : gval S ρ β (.fresh n) = β (.fresh n) := by
  rw [gval_of_base ρ β (by rw [modNorm_fresh]; exact ACU.isAtom_fresh n)
    (by rw [modNorm_fresh]; exact Spine.not_expApp_fresh n), modNorm_fresh]

@[simp] theorem gval_const (s : String) : gval S ρ β (.const s) = β (.const s) := by
  rw [gval_of_base ρ β (by rw [modNorm_const]; exact ACU.isAtom_const s)
    (by rw [modNorm_const]; exact Spine.not_expApp_const s), modNorm_const]

/-- An application of any other symbol, or of one of the eight at another arity, is a ring atom. -/
theorem rval_func_atom {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ ((f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2))
    (h₂ : ¬ (f = S.neg ∧ args.length = 1)) (hz : ¬ (f = S.zero ∧ args = []))
    (ho : ¬ (f = S.one ∧ args = [])) :
    rval S ρ (.func f args) = ρ (.func f (args.map (modNorm S))) := by
  have hn := modNorm_func_atom (S := S) h₁ h₂
  rw [rval_of_atom ρ (hn ▸ DHGroup.isGAtom_func (by simpa using fun h h' => h₁ ⟨Or.inl h, h'⟩)
    (by simpa using h₂) (by simpa using hz))
    (hn ▸ ACU.isAtom_func (by simpa using fun h h' => h₁ ⟨Or.inr (Or.inl h), h'⟩)
      (by simpa using ho)), hn]

/-- …and a base. -/
theorem gval_func_atom {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ ((f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2))
    (h₂ : ¬ (f = S.neg ∧ args.length = 1)) (hn' : ¬ (f = S.neutral ∧ args = [])) :
    gval S ρ β (.func f args) = β (.func f (args.map (modNorm S))) := by
  have hn := modNorm_func_atom (S := S) h₁ h₂
  rw [gval_of_base ρ β
    (hn ▸ ACU.isAtom_func (by simpa using fun h h' => h₁ ⟨Or.inr (Or.inr (Or.inr h)), h'⟩)
      (by simpa using hn'))
    (hn ▸ Spine.not_expApp_func S.exp f _
      (by simpa using fun h h' => h₁ ⟨Or.inr (Or.inr (Or.inl h)), h'⟩)), hn]

end Reading

/-! ## §2  Soundness -/

section Sound

variable {S : Symbols TSig}

/-- Two terms are equal modulo the theory exactly when their free-module denotations are equal. -/
theorem eqs_iff_gpoly (s t : GTerm TSig) : EquationalEq (eqs S) s t ↔ gpoly S s = gpoly S t :=
  ⟨fun h => by rw [gpoly, gpoly, (modNorm_isNormalizingFor S s t).mp h],
    fun h => (modNorm_isNormalizingFor S s t).mpr
      (gden_injective (isGrp_norm S s) (isGrp_norm S t) h)⟩

/-- **Soundness for exponents**: terms equal modulo the theory have the same ring value in every
commutative ring, under every assignment. -/
theorem rval_eq_of_eqs {s t : GTerm TSig} (h : EquationalEq (eqs S) s t) {R : Type*} [CommRing R]
    (ρ : GTerm TSig → R) : rval S ρ s = rval S ρ t := by
  rw [rval, rval, (modNorm_isNormalizingFor S s t).mp h]

/-- **Soundness for group elements**: terms equal modulo the theory have the same group value in
every module over every commutative ring, under every assignment. -/
theorem gval_eq_of_eqs {s t : GTerm TSig} (h : EquationalEq (eqs S) s t) {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (ρ : GTerm TSig → R) (β : GTerm TSig → M) :
    gval S ρ β s = gval S ρ β t := by
  rw [gval, gval, (eqs_iff_gpoly s t).mp h]

end Sound

end Tamalean.Theories.DHModule
