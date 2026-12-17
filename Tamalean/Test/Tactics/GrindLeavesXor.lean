module

public import Tamalean.Examples.Xor.Model
public import Tamalean.Test.Reuse.LemmasXor
public import Tamalean.Test.Redundancy.NormalConstruction
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.Xor.Model
meta import Tamalean.Test.Reuse.LemmasXor
meta import Tamalean.Test.Redundancy.NormalConstruction
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Metatheory.Theories.Xor.LeafAttr
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories.Xor.LeafAttr
meta import Tamalean.Metatheory.Theories

/-!
# xor: leaves in Lean's context

The frontend emits xor's `Leaf.LeafTheory` instance for every model over `xor` (`Xor.leafTheory`).
Every leaf of the plans `certify` finds for the xor lemmas of the tests, which `certify` closes by
the reflected closer of its test, closes in Lean's context too (`#grind_leaves`); they need no more
than the translation lemmas, so xor's lemmas are pinned on
leaves stated by hand over LAK06's model, with the facts of its instance as hypotheses: sums
distinct by a summand's multiplicity modulo 2 (`~a ⊕ ~b` is not `~a ⊕ ~c`, not `zero`, not a third
name), equal by association and order (the AC module), and equal by nilpotence or the unit (a
sum's polynomial over `BitVec 1`, in `grind`'s ring solver of characteristic 2).  Each
`fail_if_success` pins that the lemmas are needed.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.GrindLeavesXor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Leaf
  Tamalean.Engine.Refutation.Leaf Tamalean.Metatheory.Theories.Xor Tamalean.Engine.Theories.Xor
open Tamalean.Examples.Xor.LAK06

set_option linter.unusedVariables false

/--
info: Tamalean.Test.Redundancy.NormalConstruction.XorCase.ku_pair_component: 1 leaf; 1 by a reflected closer (syntactic ×1), all closed by the leaf tactics too
Tamalean.Test.Reuse.LemmasXor.create_unique: 1 leaf; 1 by a reflected closer (syntactic ×1), all closed by the leaf tactics too
total: 2 leaves; 0 in Lean's context, all closed; 2 by a reflected closer, of which the leaf tactics close 2; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [Tamalean.Test.Redundancy.NormalConstruction.XorCase.ku_pair_component,
  Tamalean.Test.Reuse.LemmasXor.create_unique]

/- The frontend's instance, on LAK06's model. -/
example : (inferInstance : LeafTheory registry).attrs = ["tamalean_xor", "tamalean_ac"] := rfl

/-- The normal form, as a realized leaf writes it. -/
local notation "N" => registry.theory.normTerm

/-- `~a ⊕ ~b = ~a ⊕ ~c` with `~b`, `~c` distinct: the multiplicities of `~b`. -/
theorem cancellation (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hx : XorCarrier registry.theory Fun.xor Fun.zero) (hac : ACAt registry.theory Fun.xor)
    (hassoc : Std.Associative (opN registry.theory Fun.xor))
    (hcomm : Std.Commutative (opN registry.theory Fun.xor))
    (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh) (d23 : ¬ nv ⟨2⟩ = nv ⟨3⟩)
    (h : N (.func Fun.xor [nv ⟨1⟩, nv ⟨2⟩]) = N (.func Fun.xor [nv ⟨1⟩, nv ⟨3⟩])) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_ac]
  grind only [tamalean_leaf, tamalean_xor, tamalean_ac]

/-- `~a ⊕ ~b` with `~a`, `~b` distinct is not `zero`, nor a third name. -/
theorem not_zero_nor_third (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hx : XorCarrier registry.theory Fun.xor Fun.zero) (hac : ACAt registry.theory Fun.xor)
    (hassoc : Std.Associative (opN registry.theory Fun.xor))
    (hcomm : Std.Commutative (opN registry.theory Fun.xor))
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (d12 : ¬ nv ⟨1⟩ = nv ⟨2⟩) (d13 : ¬ nv ⟨3⟩ = nv ⟨1⟩) (d23 : ¬ nv ⟨3⟩ = nv ⟨2⟩)
    (h : N (.func Fun.xor [nv ⟨1⟩, nv ⟨2⟩]) = .func Fun.zero [] ∨
      N (.func Fun.xor [nv ⟨1⟩, nv ⟨2⟩]) = nv ⟨3⟩) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_ac]
  grind only [tamalean_leaf, tamalean_xor, tamalean_ac]

/-- `(a ⊕ b) ⊕ c` and `a ⊕ (c ⊕ b)` are one sum, by the AC module (the polynomials of
`tamalean_xor` decide it too). -/
theorem assoc_comm (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hx : XorCarrier registry.theory Fun.xor Fun.zero) (hac : ACAt registry.theory Fun.xor)
    (hassoc : Std.Associative (opN registry.theory Fun.xor))
    (hcomm : Std.Commutative (opN registry.theory Fun.xor))
    (h : ¬ N (.func Fun.xor [N (.func Fun.xor [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨3⟩]) =
      N (.func Fun.xor [nv ⟨1⟩, N (.func Fun.xor [nv ⟨3⟩, nv ⟨2⟩])])) : False := by
  fail_if_success grind only [tamalean_leaf]
  grind only [tamalean_leaf, tamalean_ac]

/-- `(a ⊕ b) ⊕ b` and `a` are one sum, by nilpotence: the sums' polynomials over `BitVec 1` are
equal (`Xor.xpoly`, characteristic 2), and a normal form is determined by its polynomial. -/
theorem nilpotence (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hx : XorCarrier registry.theory Fun.xor Fun.zero) (hac : ACAt registry.theory Fun.xor)
    (hassoc : Std.Associative (opN registry.theory Fun.xor))
    (hcomm : Std.Commutative (opN registry.theory Fun.xor))
    (h : ¬ N (.func Fun.xor [N (.func Fun.xor [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨2⟩]) = nv ⟨1⟩) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_ac, -Tamalean.Metatheory.Theories.Xor.xor_xpoly]
  grind only [tamalean_leaf, tamalean_xor, tamalean_ac]

/-- `a ⊕ zero` and `a` are one sum, by the unit. -/
theorem unit (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hx : XorCarrier registry.theory Fun.xor Fun.zero) (hac : ACAt registry.theory Fun.xor)
    (hassoc : Std.Associative (opN registry.theory Fun.xor))
    (hcomm : Std.Commutative (opN registry.theory Fun.xor))
    (h : ¬ N (.func Fun.xor [nv ⟨1⟩, N (.func Fun.zero [])]) = nv ⟨1⟩) : False := by
  grind only [tamalean_leaf, tamalean_xor, tamalean_ac]

/-- `(a ⊕ b) ⊕ (c ⊕ a)` and `c ⊕ b`, against a negated universal over a logged action. -/
theorem four_summands (nv : protocolSig.TermValuation) (dt : GDetailedTrace protocolSig)
    (hnv : ∀ x, N (nv x) = nv x)
    (hx : XorCarrier registry.theory Fun.xor Fun.zero) (hac : ACAt registry.theory Fun.xor)
    (hassoc : Std.Associative (opN registry.theory Fun.xor))
    (hcomm : Std.Commutative (opN registry.theory Fun.xor))
    (h1 : dt.actionAtIdx (.KU (N (.func Fun.xor [N (.func Fun.xor [nv ⟨1⟩, nv ⟨2⟩]),
      N (.func Fun.xor [nv ⟨3⟩, nv ⟨1⟩])]))) 4)
    (h2 : ∀ k, ¬ dt.actionAtIdx (.KU (N (.func Fun.xor [nv ⟨3⟩, nv ⟨2⟩]))) k) : False := by
  grind only [tamalean_leaf, tamalean_xor, tamalean_ac]

/--
info: 'Tamalean.Test.Tactics.GrindLeavesXor.not_zero_nor_third' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_zero_nor_third

end Tamalean.Test.Tactics.GrindLeavesXor
