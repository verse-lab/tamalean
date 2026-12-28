module

public import Tamalean.Metatheory.Theories.DHModule.NormalForm
import Tamalean.Metatheory.Theories.DHRing.Steps
import Tamalean.Metatheory.Theories.ExpRing.Steps
import Tamalean.Metatheory.Theory.BagCountSound
import Tamalean.Metatheory.ModuloE.EquationsSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec Tamalean.Spec.Theories

/-!
# The module: every step of `top` is an equation

`NormalizerCert.stays_equal` for `DHModule.top` (`top_stays_equal`).  A node of a ring symbol is
the ring's step, and the ring's equations and those of exponentiation over it are among the
module's (`dhrEqs_subset`).

* A `gmult` node: both arguments equal the combs of their factors (`ACU.eq_encode_xflat`), each
  factor equals the exponentiation of its base (`eq_factor`), two factors over one base merge by the
  equation `gmult(exp(x, y), exp(x, z)) = exp(x, y + z)` and the ring's sum (`eq_ins`), and sorting
  is AC.
* An `exp` node: `exp(x, zero) = DH-neutral`, or the comb of the base's factors, through which
  `exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))` distributes the exponent
  (`eq_exp_encode`), each factor then being a step of exponentiation over the ring
  (`DHRing.eq_expTop`).
-/

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (gmul)

variable {TSig : GTermSignature}

section Steps

variable (S : Symbols TSig)

/-- The equations of exponentiation over the ring are among the module's: AC for `add` and `mult`
are the first two declarations of `acSpec S`, and its rules come first among the rules. -/
theorem dhrEqs_subset : DHRing.eqs S.toDHRing ⊆ EquationalTheory.equations S := by
  intro e he
  simp only [DHRing.eqs_eq, DHRing.acSpec, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at he
  simp only [eqs_eq, eqsWithoutAC, acSpec, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append]
  rcases he with (he | he) | he
  · exact Or.inl (Or.inl he)
  · exact Or.inl (Or.inr (Or.inl he))
  · exact Or.inr (Or.inl he)

/-- The exponent ring's equations are among the module's. -/
theorem ringEqs_subset : ExpRing.eqs S.toRing ⊆ EquationalTheory.equations S :=
  fun _ he => dhrEqs_subset S (DHRing.ringEqs_subset S.toDHRing he)

/-- The module contains AC for `gmult` with unit `DH-neutral`. -/
theorem hasACU_gmult : ACU.HasACU (EquationalTheory.equations S) S.gmult S.neutral where
  ac := fun e he => by
    simp only [AC.acSpec₁, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at he
    simp only [eqs_eq, acSpec, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append]
    exact Or.inl (Or.inr (Or.inr he))
  unit := List.mem_append_right _ (List.mem_append_right _ (by simp [modRules, ACU.unitEq]))

private theorem eq_modRule {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ modRules S)
    (tv : TermValuation TSig) :
    EquationalEq (EquationalTheory.equations S) (lhs.eval tv) (rhs.eval tv) :=
  .equation (List.mem_append_right _ (List.mem_append_right _ h)) tv

/-- `exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))`. -/
theorem eq_exp_gmult (x y z : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [.func S.gmult [x, y], z])
      (.func S.gmult [.func S.exp [x, z], .func S.exp [y, z]]) := by
  simpa using eq_modRule S
    (lhs := .func S.exp [.func S.gmult [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (rhs := .func S.gmult [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩],
      .func S.exp [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (by simp [modRules]) (fun id => if id.val = 0 then x else if id.val = 1 then y else z)

/-- `gmult(exp(x, y), exp(x, z)) = exp(x, y + z)`. -/
theorem eq_gmult_exp (x y z : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S)
      (.func S.gmult [.func S.exp [x, y], .func S.exp [x, z]])
      (.func S.exp [x, .func S.add [y, z]]) := by
  simpa using eq_modRule S
    (lhs := .func S.gmult [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
      .func S.exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩]])
    (rhs := .func S.exp [.metaVar ⟨0⟩, .func S.add [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (by simp [modRules]) (fun id => if id.val = 0 then x else if id.val = 1 then y else z)

theorem eq_exp_one (x : GTerm TSig) : EquationalEq (EquationalTheory.equations S)
    (.func S.exp [x, .func S.one []]) x :=
  (DHRing.eq_exp_one S.toDHRing x).mono (dhrEqs_subset S)

theorem eq_exp_zero (x : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [x, .func S.zero []])
      (.func S.neutral []) :=
  (DHRing.eq_exp_zero S.toDHRing x).mono (dhrEqs_subset S)

theorem eq_exp_neutral (x : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [.func S.neutral [], x])
      (.func S.neutral []) :=
  (DHRing.eq_exp_neutral S.toDHRing x).mono (dhrEqs_subset S)

/-- An `add` node equals the ring's sum. -/
theorem eq_add (a b : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.add [a, b]) (gmul S.add S.neg S.zero a b) :=
  (DHGroup.eq_gmul (ExpRing.hasGroup S.toRing) a b).mono (ringEqs_subset S)

/-- A factor is the exponentiation of its base by its exponent. -/
theorem eq_factor (t : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) t (.func S.exp [fbase S.exp t, fexp S.exp S.one t]) :=
      by
  by_cases h : Spine.IsApp S.exp t
  · obtain ⟨b, p, rfl⟩ := h
    rw [fbase_exp, fexp_exp]
    exact .refl _
  · rw [fbase_of_not h, fexp_of_not h]
    exact (eq_exp_one S t).symm

theorem eq_mkF (b p : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [b, p]) (mkF S.exp S.one b p) := by
  unfold mkF; split
  · rename_i h; subst h; exact eq_exp_one S b
  · exact .refl _

/-- **Inserting a factor is a product**: `gmult(f, comb L)` equals the comb of `ins f L`. -/
theorem eq_ins (f : GTerm TSig) : ∀ L : List (GTerm TSig),
    EquationalEq (EquationalTheory.equations S) (.func S.gmult [f, encode S.gmult S.neutral L])
      (encode S.gmult S.neutral (ins S f L))
  | [] => ACU.eq_unit (hasACU_gmult S) f
  | g :: gs => by
      have hA := hasACU_gmult S
      refine (ACU.congr2 S.gmult (.refl f) (ACU.eq_encode_cons hA g gs)).trans ?_
      refine (ACU.eq_assoc hA f g _).trans ?_
      by_cases hb : fbase S.exp f = fbase S.exp g
      · simp only [ins, ite_eq_left hb]
        -- the two factors merge: `gmult(exp(B, p), exp(B, q)) = exp(B, p + q)`
        have hm : EquationalEq (EquationalTheory.equations S) (.func S.gmult [f, g])
            (.func S.exp [fbase S.exp g, gmul S.add S.neg S.zero (fexp S.exp S.one f)
              (fexp S.exp S.one g)]) := by
          refine (ACU.congr2 S.gmult (eq_factor S f) (eq_factor S g)).trans ?_
          rw [hb]
          exact (eq_gmult_exp S _ _ _).trans (ACU.congr2 S.exp (.refl _) (eq_add S _ _))
        split
        · rename_i h0
          rw [h0] at hm
          exact (ACU.congr2 S.gmult (hm.trans (eq_exp_zero S _)) (.refl _)).trans
            (ACU.eq_unit_left hA _)
        · exact (ACU.congr2 S.gmult (hm.trans (eq_mkF S _ _)) (.refl _)).trans
            (ACU.eq_encode_cons hA _ gs).symm
      · simp only [ins, ite_eq_right hb]
        refine (ACU.congr2 S.gmult (ACU.eq_comm hA f g) (.refl _)).trans ?_
        refine (ACU.eq_assoc hA g f _).symm.trans ?_
        exact (ACU.congr2 S.gmult (.refl g) (eq_ins f gs)).trans (ACU.eq_encode_cons hA g _).symm

/-- Merging a list of factors into another is a product. -/
theorem eq_foldr (L : List (GTerm TSig)) : ∀ M : List (GTerm TSig),
    EquationalEq (EquationalTheory.equations S)
      (.func S.gmult [encode S.gmult S.neutral L, encode S.gmult S.neutral M])
      (encode S.gmult S.neutral (M.foldr (ins S) L))
  | [] => ACU.eq_unit (hasACU_gmult S) _
  | m :: ms => by
      have hA := hasACU_gmult S
      refine (ACU.congr2 S.gmult (.refl _) (ACU.eq_encode_cons hA m ms)).trans ?_
      refine (ACU.eq_assoc hA _ m _).trans ?_
      refine (ACU.congr2 S.gmult (ACU.eq_comm hA _ m) (.refl _)).trans ?_
      refine (ACU.eq_assoc hA m _ _).symm.trans ?_
      exact (ACU.congr2 S.gmult (.refl m) (eq_foldr L ms)).trans (eq_ins S m _)

/-- **A `gmult` node equals the product `gmultTop` computes.** -/
theorem eq_gmultTop (a b : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.gmult [a, b]) (gmultTop S a b) := by
  have hA := hasACU_gmult S
  refine (ACU.congr2 S.gmult (ACU.eq_encode_xflat hA a) (ACU.eq_encode_xflat hA b)).trans ?_
  exact (eq_foldr S _ _).trans (ACU.eq_encode_perm hA (perm_insertAll_nil _).symm)

/-- **The exponent distributes over a comb of factors.** -/
theorem eq_exp_encode (e : GTerm TSig) : ∀ L : List (GTerm TSig),
    EquationalEq (EquationalTheory.equations S) (.func S.exp [encode S.gmult S.neutral L, e])
      (encode S.gmult S.neutral (L.map fun c => DHRing.expTop S.toDHRing c e))
  | [] => eq_exp_neutral S e
  | c :: cs => by
      have hA := hasACU_gmult S
      refine (ACU.congr2 S.exp (ACU.eq_encode_cons hA c cs) (.refl e)).trans ?_
      refine (eq_exp_gmult S _ _ _).trans ?_
      refine (ACU.congr2 S.gmult ((DHRing.eq_expTop S.toDHRing c e).mono (dhrEqs_subset S))
        (eq_exp_encode e cs)).trans ?_
      exact (ACU.eq_encode_cons hA _ _).symm

/-- **An `exp` node equals the scalar action `expTop` computes.** -/
theorem eq_expTop (b e : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [b, e]) (expTop S b e) := by
  have hA := hasACU_gmult S
  by_cases h0 : e = .func S.zero []
  · rw [expTop, ite_eq_left h0, h0]; exact eq_exp_zero S b
  rw [expTop, ite_eq_right h0]
  refine (ACU.congr2 S.exp (ACU.eq_encode_xflat hA b) (.refl e)).trans ?_
  exact (eq_exp_encode S e _).trans (ACU.eq_encode_perm hA (perm_insertAll_nil _).symm)

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal : ∀ f args, EquationalEq (EquationalTheory.equations S) (.func f args)
    (top S f args) := by
  intro f args
  by_cases hx : (f = S.gmult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := hx
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl
        · rw [top_gmult]; exact eq_gmultTop S a b
        · rw [top_exp]; exact eq_expTop S a b
  · rw [top_ring S f args hx]
    exact (ExpRing.top_stays_equal S.toRing f args).mono (ringEqs_subset S)

end Steps

end Tamalean.Metatheory.Theories.DHModule
