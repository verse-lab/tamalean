module

public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
import Tamalean.Metatheory.ModuloE.EquationsSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The exponent ring: every step of `top` is an equation of the ring

`NormalizerCert.stays_equal` for `ExpRing.top` (`top_stays_equal`): each node `top` rewrites equals
its result modulo `eqs S`, the axioms of a commutative ring.

* The four group laws DH-group's signed bags need (`DHGroup.HasGroup` at `(add, neg, zero)`) are
  derived from AC, the unit law and the inverse law (`hasGroup`).  With them, `add` and `neg` nodes
  are DH-group's steps (`DHGroup.eq_gmul`, `DHGroup.eq_ginv`).
* `x * zero = zero` and `x * neg(y) = neg(x * y)` are derived from distributivity
  (`eq_mult_zero`, `eq_mult_neg`).
* A `mult` node: both arguments equal the signed encodings of their bags of monomials
  (`DHGroup.eq_senc_gflat`), whose product distributes over the four parts (`eq_mult_senc`, by
  distributivity over lists, `eq_mult_encode`), and a signed encoding equals its group normal form
  (`DHGroup.eq_senc_gNF`).
-/

namespace Tamalean.Metatheory.Theories.ExpRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing

open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (encode)
open Tamalean.Engine.Theories.DHGroup (SBag)
open Tamalean.Metatheory.Theories.DHGroup (senc congr1)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature}

/-- `(a ∘ b) ∘ (c ∘ d) = (a ∘ c) ∘ (b ∘ d)` for an AC symbol `∘`. -/
theorem eq_middle_four {E : Equations TSig} {op u : TSig.FunSym} (h : ACU.HasACU E op u)
    (a b c d : GTerm TSig) :
    EquationalEq E (.func op [.func op [a, b], .func op [c, d]])
      (.func op [.func op [a, c], .func op [b, d]]) := by
  refine (ACU.eq_assoc h a b _).symm.trans ?_
  refine (ACU.congr2 op (.refl a) ?_).trans (ACU.eq_assoc h a c _)
  refine (ACU.eq_assoc h b c d).trans ?_
  refine (ACU.congr2 op (ACU.eq_comm h b c) (.refl d)).trans ?_
  exact (ACU.eq_assoc h c b d).symm

section Steps

variable (S : Symbols TSig)

private theorem eq_rule {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ eqsWithoutAC S)
    (tv : TermValuation TSig) : EquationalEq (eqs S) (lhs.eval tv) (rhs.eval tv) :=
  .equation (List.mem_append_right _ h) tv

/-- The ring contains AC for `add` with unit `zero`. -/
theorem hasACU_add : ACU.HasACU (eqs S) S.add S.zero where
  ac := fun _ he => List.mem_append_left _ (List.mem_append_left _ he)
  unit := List.mem_append_right _ (by simp [eqsWithoutAC, ACU.unitEq])

/-- The ring contains AC for `mult` with unit `one`. -/
theorem hasACU_mult : ACU.HasACU (eqs S) S.mult S.one where
  ac := fun _ he => List.mem_append_left _ (List.mem_append_right _ he)
  unit := List.mem_append_right _ (by simp [eqsWithoutAC, ACU.unitEq])

/-- The inverse law `x + neg(x) = zero`. -/
theorem eq_add_neg (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.add [x, .func S.neg [x]]) (.func S.zero []) := by
  simpa using eq_rule S (lhs := .func S.add [.metaVar ⟨0⟩, .func S.neg [.metaVar ⟨0⟩]])
    (rhs := .func S.zero []) (by simp [eqsWithoutAC]) (fun _ => x)

/-- Distributivity `x * (y + z) = x * y + x * z`. -/
theorem eq_distrib (x y z : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [x, .func S.add [y, z]])
      (.func S.add [.func S.mult [x, y], .func S.mult [x, z]]) := by
  simpa using eq_rule S
    (lhs := .func S.mult [.metaVar ⟨0⟩, .func S.add [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (rhs := .func S.add [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
      .func S.mult [.metaVar ⟨0⟩, .metaVar ⟨2⟩]])
    (by simp [eqsWithoutAC]) (fun id => if id.val = 0 then x else if id.val = 1 then y else z)

/-! ### The group laws, derived -/

theorem eq_neg_zero : EquationalEq (eqs S) (.func S.neg [.func S.zero []]) (.func S.zero []) :=
  (ACU.eq_unit_left (hasACU_add S) _).symm.trans (eq_add_neg S _)

theorem eq_neg_neg (x : GTerm TSig) : EquationalEq (eqs S) (.func S.neg [.func S.neg [x]]) x := by
  have hA := hasACU_add S
  -- `--x = --x + (x + -x) = x + (-x + --x) = x`
  refine (ACU.eq_unit hA _).symm.trans ?_
  refine (ACU.congr2 S.add (.refl _) (eq_add_neg S x).symm).trans ?_
  refine (ACU.eq_comm hA _ _).trans ?_
  refine (ACU.eq_assoc hA _ _ _).symm.trans ?_
  refine (ACU.congr2 S.add (.refl _) (eq_add_neg S _)).trans ?_
  exact ACU.eq_unit hA x

theorem eq_neg_add (x y : GTerm TSig) :
    EquationalEq (eqs S) (.func S.add [.func S.neg [x], .func S.neg [y]])
      (.func S.neg [.func S.add [x, y]]) := by
  have hA := hasACU_add S
  -- `-x + -y = ((-x + -y) + (x + y)) + -(x + y) = ((x + -x) + (y + -y)) + -(x + y) = -(x + y)`
  refine (ACU.eq_unit hA _).symm.trans ?_
  refine (ACU.congr2 S.add (.refl _) (eq_add_neg S (.func S.add [x, y])).symm).trans ?_
  refine (ACU.eq_assoc hA _ _ _).trans ?_
  refine (ACU.congr2 S.add ((eq_middle_four hA _ _ _ _).trans
    (ACU.congr2 S.add ((ACU.eq_comm hA _ _).trans (eq_add_neg S x))
      ((ACU.eq_comm hA _ _).trans (eq_add_neg S y)))) (.refl _)).trans ?_
  refine (ACU.congr2 S.add (ACU.eq_unit hA _) (.refl _)).trans ?_
  exact ACU.eq_unit_left hA _

/-- **The ring's additive part is an abelian group** in the sense of DH-group's signed bags. -/
theorem hasGroup : DHGroup.HasGroup (eqs S) S.add S.neg S.zero where
  acu := hasACU_add S
  inv_right := eq_add_neg S
  inv_inv := eq_neg_neg S
  inv_mult := eq_neg_add S
  inv_one := eq_neg_zero S

/-! ### The product, derived laws -/

theorem eq_mult_zero (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [x, .func S.zero []]) (.func S.zero []) := by
  have hA := hasACU_add S
  -- `x0 = (x0 + x0) + -x0 = x(0 + 0) + -x0 = x0 + -x0 = 0`
  refine (ACU.eq_unit hA _).symm.trans ?_
  refine (ACU.congr2 S.add (.refl _)
    (eq_add_neg S (.func S.mult [x, .func S.zero []])).symm).trans ?_
  refine (ACU.eq_assoc hA _ _ _).trans ?_
  refine (ACU.congr2 S.add ((eq_distrib S x _ _).symm.trans
    (ACU.congr2 S.mult (.refl x) (ACU.eq_unit hA _))) (.refl _)).trans ?_
  exact eq_add_neg S _

theorem eq_mult_neg (x y : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [x, .func S.neg [y]]) (.func S.neg [.func S.mult [x, y]]) := by
  have hA := hasACU_add S
  -- `x(-y) = (x(-y) + xy) + -(xy) = x(-y + y) + -(xy) = x0 + -(xy) = -(xy)`
  refine (ACU.eq_unit hA _).symm.trans ?_
  refine (ACU.congr2 S.add (.refl _) (eq_add_neg S (.func S.mult [x, y])).symm).trans ?_
  refine (ACU.eq_assoc hA _ _ _).trans ?_
  refine (ACU.congr2 S.add ((eq_distrib S x _ _).symm.trans
    (ACU.congr2 S.mult (.refl x) ((ACU.eq_comm hA _ _).trans (eq_add_neg S y)))) (.refl _)).trans ?_
  refine (ACU.congr2 S.add (eq_mult_zero S x) (.refl _)).trans ?_
  exact ACU.eq_unit_left hA _

theorem eq_neg_mult (x y : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [.func S.neg [x], y]) (.func S.neg [.func S.mult [x, y]]) :=
  (ACU.eq_comm (hasACU_mult S) _ _).trans
    ((eq_mult_neg S y x).trans (congr1 S.neg (ACU.eq_comm (hasACU_mult S) _ _)))

theorem eq_distrib_left (x y z : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [.func S.add [y, z], x])
      (.func S.add [.func S.mult [y, x], .func S.mult [z, x]]) :=
  (ACU.eq_comm (hasACU_mult S) _ _).trans ((eq_distrib S x y z).trans
    (ACU.congr2 S.add (ACU.eq_comm (hasACU_mult S) _ _) (ACU.eq_comm (hasACU_mult S) _ _)))

/-- A monomial product is a product: `mult(a, b) = mulN a b`, by AC and the unit law of `mult`. -/
theorem eq_mulN (a b : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [a, b]) (mulN S.mult S.one a b) :=
  ACU.eq_encode_insertAll (hasACU_mult S) a b

/-- **Distributivity over a sum**: `p * (q₁ + … + qₙ) = p q₁ + … + p qₙ`. -/
theorem eq_mult_encode_right (p : GTerm TSig) : ∀ Q : List (GTerm TSig),
    EquationalEq (eqs S) (.func S.mult [p, encode S.add S.zero Q])
      (encode S.add S.zero (Q.map (mulN S.mult S.one p)))
  | [] => eq_mult_zero S p
  | q :: qs => by
      have hA := hasACU_add S
      rw [List.map_cons]
      refine (ACU.congr2 S.mult (.refl p) (ACU.eq_encode_cons hA q qs)).trans ?_
      refine (eq_distrib S p q _).trans ?_
      refine (ACU.congr2 S.add (eq_mulN S p q) (eq_mult_encode_right p qs)).trans ?_
      exact (ACU.eq_encode_cons hA _ _).symm

/-- **Distributivity over two sums**: their product is the sum of the pairwise products. -/
theorem eq_mult_encode : ∀ P Q : List (GTerm TSig),
    EquationalEq (eqs S) (.func S.mult [encode S.add S.zero P, encode S.add S.zero Q])
      (encode S.add S.zero (pairs S.mult S.one P Q))
  | [], _ => (ACU.eq_comm (hasACU_mult S) _ _).trans (eq_mult_zero S _)
  | p :: ps, Q => by
      have hA := hasACU_add S
      rw [show pairs S.mult S.one (p :: ps) Q =
          Q.map (mulN S.mult S.one p) ++ pairs S.mult S.one ps Q from List.flatMap_cons ..]
      refine (ACU.congr2 S.mult (ACU.eq_encode_cons hA p ps) (.refl _)).trans ?_
      refine (eq_distrib_left S _ _ _).trans ?_
      refine (ACU.congr2 S.add (eq_mult_encode_right S p Q) (eq_mult_encode ps Q)).trans ?_
      exact ACU.eq_encode_append hA _ _

/-- **The product of two signed encodings** is the signed encoding of the product of their bags:
`(A - B)(C - D) = (AC + BD) - (AD + BC)`. -/
theorem eq_mult_senc (X Y : SBag TSig) :
    EquationalEq (eqs S) (.func S.mult [senc S.add S.neg S.zero X, senc S.add S.neg S.zero Y])
      (senc S.add S.neg S.zero (bagMul S.mult S.one X Y)) := by
  have hA := hasACU_add S
  -- `(A - B)(C - D) = (AC - BC) + (-(AD) + BD)`
  refine (eq_distrib S _ _ _).trans ?_
  refine (ACU.congr2 S.add (eq_distrib_left S _ _ _) (eq_distrib_left S _ _ _)).trans ?_
  refine (ACU.congr2 S.add (ACU.congr2 S.add (.refl _) (eq_neg_mult S _ _))
    (ACU.congr2 S.add (eq_mult_neg S _ _) ((eq_neg_mult S _ _).trans
      ((congr1 S.neg (eq_mult_neg S _ _)).trans (eq_neg_neg S _))))).trans ?_
  refine (ACU.congr2 S.add
    (ACU.congr2 S.add (eq_mult_encode S _ _) (congr1 S.neg (eq_mult_encode S _ _)))
    (ACU.congr2 S.add (congr1 S.neg (eq_mult_encode S _ _)) (eq_mult_encode S _ _))).trans ?_
  -- the right-hand side, written as `(AC + BD) + (-(AD) + -(BC))`
  refine .trans ?_ (ACU.congr2 S.add (ACU.eq_encode_append hA _ _)
    (congr1 S.neg (ACU.eq_encode_append hA _ _)))
  refine .trans ?_ (ACU.congr2 S.add (.refl _) (eq_neg_add S _ _))
  refine (ACU.congr2 S.add (.refl _) (ACU.eq_comm hA _ _)).trans ?_
  refine (eq_middle_four hA _ _ _ _).trans ?_
  exact ACU.congr2 S.add (.refl _) (ACU.eq_comm hA _ _)

/-- A `mult` node equals the product `rmul` computes. -/
theorem eq_rmul (a b : GTerm TSig) : EquationalEq (eqs S) (.func S.mult [a, b]) (rmul S a b) := by
  have hG := hasGroup S
  refine (ACU.congr2 S.mult (DHGroup.eq_senc_gflat hG a) (DHGroup.eq_senc_gflat hG b)).trans ?_
  refine (eq_mult_senc S _ _).trans ?_
  exact DHGroup.eq_senc_gNF hG _

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal : ∀ f args, EquationalEq (eqs S) (.func f args) (top S f args) := by
  intro f args
  by_cases h : (f = S.add ∨ f = S.mult) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl
        · rw [top_add]; exact DHGroup.eq_gmul (hasGroup S) a b
        · rw [top_mult]; exact eq_rmul S a b
  · by_cases h' : f = S.neg ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h'
      match args, hl with
      | [a], _ => rw [top_neg]; exact DHGroup.eq_ginv (hasGroup S) a
    · rw [top_id S f args h h']; exact .refl _

end Steps

end Tamalean.Metatheory.Theories.ExpRing
