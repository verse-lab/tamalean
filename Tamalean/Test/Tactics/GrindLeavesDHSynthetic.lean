module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Diffie–Hellman leaves the corpus does not have yet

Leaves of shapes the plans of the corpus do not produce as leaves (the cases the nonce split
drops: terms over distinct nonces whose normal forms differ by the independence of atoms or by
cancellation; three factors), stated over the DH model's carrier as the prelude of the leaf
tactics states a realized leaf, with the facts of the model's `Leaf.LeafTheory` instance as
hypotheses, and closed by `grind` with the translation lemmas and the DH group's lemma set
(`Metatheory/Theories/DHGroup/Leaves.lean`).  The `fail_if_success` checks pin what each needs: the
coefficient map for terms that differ, the AC module for terms that are equal.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.GrindLeavesDHSynthetic

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH Tamalean.Metatheory.Theories.DHGroup
  Tamalean.Engine.Theories.DHGroup Tamalean.Metatheory.Refutation.Leaf
  Tamalean.Engine.Refutation.Leaf

set_option linter.unusedVariables false

/-- The normal form, as a realized leaf writes it. -/
local notation "N" => Dh.registry.theory.normTerm

/-- The facts of the model's `LeafTheory` instance, as the prelude states them. -/
local notation "Facts" => DHCarrier Dh.registry.theory Dh.Fun.exp Dh.Fun.mult Dh.Fun.inv
  Dh.Fun.one Dh.Fun.DH_neutral

/-- `(g^y₁)^x₁ = (g^y₂)^x₂` with `y₁` distinct from `y₂` and `x₂`: the exponents' coefficients at
`y₁` are 1 and 0. -/
theorem distinct_nonces (nv : Dh.protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hdh : Facts) (hac : ACAt Dh.registry.theory Dh.Fun.mult)
    (hassoc : Std.Associative (opN Dh.registry.theory Dh.Fun.mult))
    (hcomm : Std.Commutative (opN Dh.registry.theory Dh.Fun.mult))
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (h4 : (nv ⟨4⟩).IsFresh) (d13 : ¬ nv ⟨1⟩ = nv ⟨3⟩) (d14 : ¬ nv ⟨1⟩ = nv ⟨4⟩)
    (h : N (.func Dh.Fun.exp [N (.func Dh.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]) =
      N (.func Dh.Fun.exp [N (.func Dh.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨4⟩])) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_dh, tamalean_ac,
    -Tamalean.Metatheory.Theories.DHGroup.dh_coef_seed_l, -Tamalean.Metatheory.Theories.DHGroup.dh_coef_seed_r]
  grind only [tamalean_leaf, tamalean_dh, tamalean_ac]

/-- `(g^x)^(y⁻¹) = g` with `x ≠ y`: the exponent's coefficient at `x` is 1. -/
theorem inverse (nv : Dh.protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hdh : Facts) (hac : ACAt Dh.registry.theory Dh.Fun.mult)
    (hassoc : Std.Associative (opN Dh.registry.theory Dh.Fun.mult))
    (hcomm : Std.Commutative (opN Dh.registry.theory Dh.Fun.mult))
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (d12 : ¬ nv ⟨1⟩ = nv ⟨2⟩)
    (h : N (.func Dh.Fun.exp [N (.func Dh.Fun.exp [.const "g", nv ⟨1⟩]),
      N (.func Dh.Fun.inv [nv ⟨2⟩])]) = .const "g") : False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_ac]

/-- `((g^a)^b)^c` and `((g^c)^b)^a` against a negated equation: equal, by the tower law and the
AC module. -/
theorem three_factors_equal (nv : Dh.protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hdh : Facts) (hac : ACAt Dh.registry.theory Dh.Fun.mult)
    (hassoc : Std.Associative (opN Dh.registry.theory Dh.Fun.mult))
    (hcomm : Std.Commutative (opN Dh.registry.theory Dh.Fun.mult))
    (h : ¬ N (.func Dh.Fun.exp [N (.func Dh.Fun.exp
          [N (.func Dh.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]), nv ⟨3⟩]) =
        N (.func Dh.Fun.exp [N (.func Dh.Fun.exp
          [N (.func Dh.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨2⟩]), nv ⟨1⟩])) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_dh]
  grind only [tamalean_leaf, tamalean_dh, tamalean_ac]

/-- `((g^a)^b)^c = ((g^a)^b)^d` with `c` distinct from `a`, `b`, `d`: different. -/
theorem three_factors_distinct (nv : Dh.protocolSig.TermValuation)
    (hnv : ∀ x, N (nv x) = nv x) (hdh : Facts) (hac : ACAt Dh.registry.theory Dh.Fun.mult)
    (hassoc : Std.Associative (opN Dh.registry.theory Dh.Fun.mult))
    (hcomm : Std.Commutative (opN Dh.registry.theory Dh.Fun.mult))
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (h4 : (nv ⟨4⟩).IsFresh) (d31 : ¬ nv ⟨3⟩ = nv ⟨1⟩) (d32 : ¬ nv ⟨3⟩ = nv ⟨2⟩)
    (d34 : ¬ nv ⟨3⟩ = nv ⟨4⟩)
    (h : N (.func Dh.Fun.exp [N (.func Dh.Fun.exp
          [N (.func Dh.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]), nv ⟨3⟩]) =
        N (.func Dh.Fun.exp [N (.func Dh.Fun.exp
          [N (.func Dh.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]), nv ⟨4⟩])) : False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_ac]

/--
info: 'Tamalean.Test.Tactics.GrindLeavesDHSynthetic.three_factors_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_factors_distinct

end Tamalean.Test.Tactics.GrindLeavesDHSynthetic
