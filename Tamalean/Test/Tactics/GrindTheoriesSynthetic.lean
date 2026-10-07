import Tamalean.Examples.DH.Model
import Tamalean.Theories.DHGroup.Leaves

/-!
# Synthetic leaves modulo the DH group (experiment)

Leaves of shapes the plans of the corpus do not expose as leaves (the nonce split's dropped
cases: terms over distinct nonces whose normal forms differ by cancellation and independence of
atoms; three-factor products), stated over the DH model's carrier as the prelude of the leaf
tactics states a realized leaf, and closed by `grind` with the generic set and the DH group's
lemma sets.  Each `fail_if_success` pins that a lemma set is needed: the coefficient map for
terms that differ, commutativity (by E-matching or by the AC module) for terms that are equal.
-/

namespace Tamalean.Test.Tactics.GrindTheoriesSynthetic

set_option linter.unusedVariables false

open Tamalean.Core Tamalean.Examples.DH Tamalean.Theories.DHGroup Tamalean.Core.Refutation.Leaf

theorem dhBase_carrier : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv
    DH.Fun.one DH.Fun.DH_neutral :=
  withDestructors_dhCarrier DH.theorySymbols DH.destructors _ _


/-- (a) `(g^y₁)^x₁ = (g^y₂)^x₂` with `y₁` distinct from `y₂` and `x₂`: different modulo DH. -/
theorem syn_a (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (h4 : (nv ⟨4⟩).IsFresh) (d13 : ¬ nv ⟨1⟩ = nv ⟨3⟩) (d14 : ¬ nv ⟨1⟩ = nv ⟨4⟩)
    (h : DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]) =
        DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨4⟩])) :
    False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_dh_comm, tamalean_dh_coef]

/-- (a') the same without the coefficient set: expected to fail. -/
example (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (h4 : (nv ⟨4⟩).IsFresh) (d13 : ¬ nv ⟨1⟩ = nv ⟨3⟩) (d14 : ¬ nv ⟨1⟩ = nv ⟨4⟩)
    (h : DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]) =
        DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨4⟩])) :
    False := by
  fail_if_success grind only [tamalean_leaf, tamalean_dh, tamalean_dh_comm]
  exact syn_a nv hnv hdh h1 h2 h3 h4 d13 d14 h

/-- (b) `(g^x)^(y⁻¹) = g` with `x ≠ y`: different (an inverse). -/
theorem syn_b (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (d12 : ¬ nv ⟨1⟩ = nv ⟨2⟩)
    (h : DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]),
            DH.baseRegistry.theory.normTerm (.func DH.Fun.inv [nv ⟨2⟩])]) = .const "g") :
    False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_dh_comm, tamalean_dh_coef]

/-- (c) `((g^a)^b)^c` against `((g^c)^b)^a` under a negation: equal (comm + assoc, E-matching). -/
theorem syn_c (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h : ¬ DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]),
            nv ⟨3⟩]) =
        DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨2⟩]),
            nv ⟨1⟩])) :
    False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_dh_comm]

/-- (c-ac) the same through the AC module. -/
theorem syn_c_ac (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (hac : ACAt DH.baseRegistry.theory DH.Fun.mult)
    [Std.Associative (opN DH.baseRegistry.theory DH.Fun.mult)]
    [Std.Commutative (opN DH.baseRegistry.theory DH.Fun.mult)]
    (h : ¬ DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]),
            nv ⟨3⟩]) =
        DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨2⟩]),
            nv ⟨1⟩])) :
    False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_ac]

/-- (c-coef) the same with coefficients only (no comm/assoc, no AC): expected to fail. -/
example (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h : ¬ DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]),
            nv ⟨3⟩]) =
        DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨3⟩]), nv ⟨2⟩]),
            nv ⟨1⟩])) :
    False := by
  fail_if_success grind only [tamalean_leaf, tamalean_dh, tamalean_dh_coef]
  exact syn_c nv hnv hdh h

/-- (d) `((g^a)^b)^c = ((g^a)^b)^d` with `c` distinct from `a`, `b`, `d`: different. -/
theorem syn_d (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (h4 : (nv ⟨4⟩).IsFresh) (d31 : ¬ nv ⟨3⟩ = nv ⟨1⟩) (d32 : ¬ nv ⟨3⟩ = nv ⟨2⟩)
    (d34 : ¬ nv ⟨3⟩ = nv ⟨4⟩)
    (h : DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]),
            nv ⟨3⟩]) =
        DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
          [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp
            [DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]), nv ⟨2⟩]),
            nv ⟨4⟩])) :
    False := by
  grind only [tamalean_leaf, tamalean_dh, tamalean_dh_comm, tamalean_dh_coef]

/-- (e) `(g^x)^y = ~n` with a fresh `n`: the weak freshness law alone (no DH lemma). -/
theorem syn_e (nv : DH.protocolSig.TermValuation)
    (hnv : ∀ x, DH.baseRegistry.theory.normTerm (nv x) = nv x)
    (hop : DH.baseRegistry.theory.openSubst = true)
    (hdh : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral)
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (d : ¬ nv ⟨3⟩ = nv ⟨1⟩)
    (h : DH.baseRegistry.theory.normTerm (.func DH.Fun.exp [.const "g", nv ⟨1⟩]) = nv ⟨3⟩) :
    False := by
  grind only [tamalean_leaf]

/-- info: 'Tamalean.Test.Tactics.GrindTheoriesSynthetic.syn_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms syn_d

end Tamalean.Test.Tactics.GrindTheoriesSynthetic
