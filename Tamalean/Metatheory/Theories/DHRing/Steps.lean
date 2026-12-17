module

public import Tamalean.Metatheory.Theories.DHRing.NormalForm
import Tamalean.Metatheory.Theories.ExpRing.Steps
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.ModuloE.EquationsSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec Tamalean.Spec.Theories

/-!
# Exponentiation over the exponent ring: every step of `top` is an equation

`NormalizerCert.stays_equal` for `DHRing.top` (`top_stays_equal`).  A node of a ring symbol is the
ring's step (`ExpRing.top_stays_equal`), and the ring's equations are among this theory's
(`ringEqs_subset`).  A binary `exp` node is one instance of `exp(x, zero) = DH-neutral`, or the
DH monoid's exponent layer, whose steps are the other three `exp` equations and the ring's product
(`DHMonoid.expTop_stays_equal`).
-/

namespace Tamalean.Metatheory.Theories.DHRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHRing

open Tamalean.Spec.Theories.DHModule.DHRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

section Steps

variable (S : Symbols TSig)

/-- The ring's equations are among the theory's: AC for `add` and for `mult` are the two
declarations of `acSpec S`, and the ring's four rules come first among the rules. -/
theorem ringEqs_subset : ExpRing.eqs S.toRing ⊆ eqs S := by
  intro e he
  simp only [ExpRing.eqs_eq, AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at he
  simp only [eqs_eq, eqsWithoutAC, acSpec, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append]
  rcases he with (he | he) | he
  · exact Or.inl (Or.inl he)
  · exact Or.inl (Or.inr he)
  · exact Or.inr (Or.inl he)

/-- Every equation of the theory is one of the ring's or one of exponentiation's. -/
theorem mem_eqs {e : GTermPattern TSig × GTermPattern TSig} (h : e ∈ eqs S) :
    e ∈ ExpRing.eqs S.toRing ∨ e ∈ expRules S := by
  simp only [eqs_eq, eqsWithoutAC, acSpec, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at h
  simp only [ExpRing.eqs_eq, AC.ACSpec.equations, AC.acSpec₁, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append]
  rcases h with (h | h) | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem eq_expRule {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ expRules S)
    (tv : TermValuation TSig) : EquationalEq (eqs S) (lhs.eval tv) (rhs.eval tv) :=
  .equation (List.mem_append_right _ (List.mem_append_right _ h)) tv

theorem eq_exp_one (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.exp [x, .func S.one []]) x := by
  simpa using eq_expRule S (lhs := .func S.exp [.metaVar ⟨0⟩, .func S.one []])
    (rhs := .metaVar ⟨0⟩) (by simp [expRules]) (fun _ => x)

theorem eq_exp_neutral (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.exp [.func S.neutral [], x]) (.func S.neutral []) := by
  simpa using eq_expRule S (lhs := .func S.exp [.func S.neutral [], .metaVar ⟨0⟩])
    (rhs := .func S.neutral []) (by simp [expRules]) (fun _ => x)

theorem eq_exp_exp (x y z : GTerm TSig) :
    EquationalEq (eqs S) (.func S.exp [.func S.exp [x, y], z])
      (.func S.exp [x, .func S.mult [y, z]]) := by
  simpa using eq_expRule S
    (lhs := .func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (rhs := .func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (by simp [expRules]) (fun id => if id.val = 0 then x else if id.val = 1 then y else z)

theorem eq_exp_zero (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.exp [x, .func S.zero []]) (.func S.neutral []) := by
  simpa using eq_expRule S (lhs := .func S.exp [.metaVar ⟨0⟩, .func S.zero []])
    (rhs := .func S.neutral []) (by simp [expRules]) (fun _ => x)

/-- A `mult` node equals the ring's product. -/
theorem eq_rmul (a b : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [a, b]) (ExpRing.rmul S.toRing a b) :=
  (ExpRing.eq_rmul S.toRing a b).mono (ringEqs_subset S)

/-- The exponentiation layer stays in the class. -/
theorem eq_expTop (b e : GTerm TSig) : EquationalEq (eqs S) (.func S.exp [b, e]) (expTop S b e) := by
  by_cases h0 : e = .func S.zero []
  · rw [h0, expTop_zero]; exact eq_exp_zero S b
  · rw [expTop_of_ne S h0]
    exact DHMonoid.expTop_stays_equal (eq_exp_one S) (eq_exp_neutral S) (eq_exp_exp S)
      (eq_rmul S) b e

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal : ∀ f args, EquationalEq (eqs S) (.func f args) (top S f args) := by
  intro f args
  by_cases hx : f = S.exp ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hx
    match args, hl with
    | [b, e], _ => rw [top_exp]; exact eq_expTop S b e
  · rw [top_ring S f args hx]
    exact (ExpRing.top_stays_equal S.toRing f args).mono (ringEqs_subset S)

end Steps

end Tamalean.Metatheory.Theories.DHRing
