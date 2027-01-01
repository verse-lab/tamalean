module

public import Tamalean.Engine.Theory.DHMonoidNormalize
import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Metatheory.Theories.ACU
import Tamalean.Metatheory.Theory.BagCountSound

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The DH monoid's product and exponent layer

The normalizers of the DH group and of the other exponent theories reuse the monoid's exponent
product `mulN` and exponent layer `expTop`; this module proves what they read about them.

* **`mulN`** is a function of the multiset of atoms (`mulN_congr`: `insertAll_canon`), hence
  associative and commutative.
* **`expTop`** is proved generically in the product `mul`: the unit and absorption rules by
  computation, the tower rule `exp(exp(x, y), z) = exp(x, mult(y, z))` by the case split of
  `expTop_tower`, and each `expTop` step as one rule instance (`expTop_stays_equal`).
-/

namespace Tamalean.Metatheory.Theories.DHMonoid
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHMonoid

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
variable {TSig : GTermSignature}

/-! ## The exponent product `mulN`

Everything here holds for arbitrary symbols `mult`, `one`: `mulN` is a function of the
*multiset* of its arguments' atoms. -/

section Mul

variable {mult one : TSig.FunSym}

/-- The atoms of a product are the sorted union of the factors' atoms — for any two
terms. -/
theorem xflat_mulN (a b : GTerm TSig) :
    xflat mult one (mulN mult one a b) = insertAll (xflat mult one a ++ xflat mult one b) [] :=
  ACU.xflat_encode_insertAll a b

/-- `mulN` depends on its arguments only through the multiset of their atoms. -/
theorem mulN_congr {a b a' b' : GTerm TSig}
    (h : (xflat mult one a ++ xflat mult one b).Perm (xflat mult one a' ++ xflat mult one b')) :
    mulN mult one a b = mulN mult one a' b' := by
  unfold mulN; rw [insertAll_canon h]

theorem mulN_comm (a b : GTerm TSig) : mulN mult one a b = mulN mult one b a :=
  mulN_congr List.perm_append_comm

theorem mulN_assoc (a b c : GTerm TSig) :
    mulN mult one (mulN mult one a b) c = mulN mult one a (mulN mult one b c) := by
  apply mulN_congr
  rw [xflat_mulN, xflat_mulN]
  refine ((perm_insertAll_nil _).append_right _).trans ?_
  rw [List.append_assoc]
  exact (perm_insertAll_nil _).symm.append_left _

end Mul

/-! ## The exponent layer, generic in the exponent product

Nothing in this section depends on `mul` beyond the hypotheses stated: the group theory
reuses it with a product that can return `one`. -/

section ExpLayer

variable {exp one neutral : TSig.FunSym} {mul : GTerm TSig → GTerm TSig → GTerm TSig}

theorem expTop_one (b : GTerm TSig) : expTop exp one neutral mul b (.func one []) = b := by
  simp [expTop]

theorem expTop_neutral {e : GTerm TSig} (he : e ≠ .func one []) :
    expTop exp one neutral mul (.func neutral []) e = .func neutral [] := by
  simp [expTop, he]

theorem expTop_exp {b' e' e : GTerm TSig} (he : e ≠ .func one []) :
    expTop exp one neutral mul (.func exp [b', e']) e =
      if mul e' e = .func one [] then b' else .func exp [b', mul e' e] := by
  simp [expTop, he]

theorem expTop_other {b e : GTerm TSig} (he : e ≠ .func one []) (hb : b ≠ .func neutral [])
    (hna : ¬ Spine.IsApp exp b) : expTop exp one neutral mul b e = .func exp [b, e] := by
  unfold expTop
  rw [ite_eq_right he, ite_eq_right hb]
  match b, hna with
  | .fresh _, _ => rfl
  | .const _, _ => rfl
  | .func _ [], _ => rfl
  | .func _ [_], _ => rfl
  | .func g [b', e'], hna =>
      have hg : g ≠ exp := fun hg => hna ⟨b', e', by rw [hg]⟩
      simp [hg]
  | .func _ (_ :: _ :: _ :: _), _ => rfl

/-- **The tower rule, on normal forms.**  `exp(exp(X, Y), Z)` and `exp(X, Y·Z)` normalize
alike, by cases: `Y = one`; `Z = one`; `X = DH-neutral`; `X = exp(X', E')`; otherwise.
The product need only be associative, with `one` as a two-sided unit, on the terms `P`
singles out; `X`, if an `exp` node, must have a `P`, non-`one` exponent over a base that
is neither `DH-neutral` nor an `exp` node (what canonical forms guarantee). -/
theorem expTop_tower (P : GTerm TSig → Prop)
    (hl : ∀ a, P a → mul (.func one []) a = a) (hr : ∀ a, P a → mul a (.func one []) = a)
    (hassoc : ∀ a b c, P a → P b → P c → mul (mul a b) c = mul a (mul b c))
    {X Y Z : GTerm TSig} (hY : P Y) (hZ : P Z)
    (hX : ∀ X' E', X = .func exp [X', E'] →
      P E' ∧ E' ≠ .func one [] ∧ X' ≠ .func neutral [] ∧ ¬ Spine.IsApp exp X') :
    expTop exp one neutral mul (expTop exp one neutral mul X Y) Z =
      expTop exp one neutral mul X (mul Y Z) := by
  -- `Y = one`
  by_cases hY1 : Y = .func one []
  · subst hY1; rw [expTop_one, hl Z hZ]
  -- `Z = one`
  by_cases hZ1 : Z = .func one []
  · subst hZ1; rw [expTop_one, hr Y hY]
  -- `X = DH-neutral`
  by_cases hXn : X = .func neutral []
  · subst hXn
    rw [expTop_neutral hY1, expTop_neutral hZ1]
    by_cases hm : mul Y Z = .func one []
    · rw [hm, expTop_one]
    · rw [expTop_neutral hm]
  -- `X = exp(X', E')`
  by_cases hXa : Spine.IsApp exp X
  · obtain ⟨X', E', rfl⟩ := hXa
    obtain ⟨hE, hE1, hX'n, hX'a⟩ := hX X' E' rfl
    rw [expTop_exp hY1]
    by_cases hm1 : mul E' Y = .func one []
    · -- `E'·Y = one`: dead in a monoid, live in a group
      rw [ite_eq_left hm1, expTop_other hZ1 hX'n hX'a]
      have hZE : mul E' (mul Y Z) = Z := by
        rw [← hassoc E' Y Z hE hY hZ, hm1, hl Z hZ]
      by_cases hm : mul Y Z = .func one []
      · rw [hm, expTop_one]
        have hEZ : E' = Z :=
          calc E' = mul E' (.func one []) := (hr E' hE).symm
            _ = mul E' (mul Y Z) := by rw [hm]
            _ = Z := hZE
        rw [hEZ]
      · rw [expTop_exp hm, hZE, ite_eq_right hZ1]
    · rw [ite_eq_right hm1, expTop_exp hZ1, hassoc E' Y Z hE hY hZ]
      by_cases hm : mul Y Z = .func one []
      · rw [hm, expTop_one, hr E' hE, ite_eq_right hE1]
      · rw [expTop_exp hm]
  -- otherwise: `X` is a plain base
  · rw [expTop_other hY1 hXn hXa, expTop_exp hZ1]
    by_cases hm : mul Y Z = .func one []
    · rw [ite_eq_left hm, hm, expTop_one]
    · rw [ite_eq_right hm, expTop_other hm hXn hXa]

/-- **The exponent layer stays in the class**: each branch is one instance of a rule
(the tower rule followed by the product's own step, then the unit rule if the product is
`one`). -/
theorem expTop_stays_equal {E : Equations TSig} {mult : TSig.FunSym}
    (h1 : ∀ x, EquationalEq E (.func exp [x, .func one []]) x)
    (h2 : ∀ x, EquationalEq E (.func exp [.func neutral [], x]) (.func neutral []))
    (h3 : ∀ x y z, EquationalEq E (.func exp [.func exp [x, y], z])
      (.func exp [x, .func mult [y, z]]))
    (hmul : ∀ a b, EquationalEq E (.func mult [a, b]) (mul a b))
    (b e : GTerm TSig) :
    EquationalEq E (.func exp [b, e]) (expTop exp one neutral mul b e) := by
  by_cases he : e = .func one []
  · subst he; rw [expTop_one]; exact h1 b
  by_cases hb : b = .func neutral []
  · subst hb; rw [expTop_neutral he]; exact h2 e
  by_cases hna : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [expTop_exp he]
    have step : EquationalEq E (.func exp [.func exp [b', e'], e]) (.func exp [b', mul e' e]) :=
      (h3 b' e' e).trans (ACU.congr2 exp (.refl b') (hmul e' e))
    split
    · rename_i hm
      rw [hm] at step
      exact step.trans (h1 b')
    · exact step
  · rw [expTop_other he hb hna]; exact .refl _

end ExpLayer

end Tamalean.Metatheory.Theories.DHMonoid
