module

public import Tamalean.Test.Redundancy.UnionElements
public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Test.Redundancy.UnionElements
meta import Tamalean.Test.Redundancy.Pairing
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Metatheory.Theories.Multiset.LeafAttr
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories.Multiset.LeafAttr
meta import Tamalean.Metatheory.Theories

/-!
# Multiset union: leaves in Lean's context

The frontend emits multiset union's `Leaf.LeafTheory` instance for every model over `multiset`
(`Multiset.leafTheory`).  Every leaf of the plans `certify` finds for the multiset lemmas of the
tests, which `certify` closes by the reflected closer of its test, closes in Lean's context too
(`#grind_leaves`); the corpus's multiset leaves need no more than the translation lemmas, so the theory's lemmas are pinned on leaves stated by hand over the model
of `union_elements.spthy`, with the facts of its instance as hypotheses: two unions equal by
association and order (the AC module), and a union distinct from another union (the
multiplicities: cancellation), from one of its parts (the sizes), from a pair or a fresh name
(`headOf`).  Each `fail_if_success` pins that the lemmas are needed.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.GrindLeavesMultiset

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Leaf
  Tamalean.Engine.Refutation.Leaf Tamalean.Metatheory.Theories.Multiset
  Tamalean.Engine.Theories.Multiset
open Tamalean.Test.Redundancy.UnionElements

set_option linter.unusedVariables false

/--
info: Tamalean.Test.Redundancy.UnionElements.element_before_union: 1 leaf; 1 by a reflected closer (timeGuardClash ×1), all closed by the leaf tactics too
Tamalean.Test.Redundancy.UnionElements.public_element_before_union: 1 leaf; 1 by a reflected closer (timeGuardClash ×1), all closed by the leaf tactics too
Tamalean.Test.Redundancy.Pairing.mset_ku_pair_component: 1 leaf; 1 by a reflected closer (syntactic ×1), all closed by the leaf tactics too
total: 3 leaves; 0 in Lean's context, all closed; 3 by a reflected closer, of which the leaf tactics close 3; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [Tamalean.Test.Redundancy.UnionElements.element_before_union,
  Tamalean.Test.Redundancy.UnionElements.public_element_before_union,
  Tamalean.Test.Redundancy.Pairing.mset_ku_pair_component]

/- The frontend's instance, on the model of `union_elements.spthy`. -/
example : (inferInstance : LeafTheory registry).attrs = ["tamalean_mset", "tamalean_ac"] := rfl

/-- The normal form, as a realized leaf writes it. -/
local notation "N" => registry.theory.normTerm

/-- `(a ++ b) ++ c` and `a ++ (c ++ b)` are one union. -/
theorem assoc_comm (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hms : MsetCarrier registry.theory Fun.mun) (hac : ACAt registry.theory Fun.mun)
    (hassoc : Std.Associative (opN registry.theory Fun.mun))
    (hcomm : Std.Commutative (opN registry.theory Fun.mun))
    (h : ¬ N (.func Fun.mun [N (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨3⟩]) =
      N (.func Fun.mun [nv ⟨1⟩, N (.func Fun.mun [nv ⟨3⟩, nv ⟨2⟩])])) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_mset]
  grind only [tamalean_leaf, tamalean_mset, tamalean_ac]

/-- Five elements in two associations and orders, as a negated universal against a logged `KU`. -/
theorem five_elements (nv : protocolSig.TermValuation) (dt : GDetailedTrace protocolSig)
    (hnv : ∀ x, N (nv x) = nv x)
    (hms : MsetCarrier registry.theory Fun.mun) (hac : ACAt registry.theory Fun.mun)
    (hassoc : Std.Associative (opN registry.theory Fun.mun))
    (hcomm : Std.Commutative (opN registry.theory Fun.mun))
    (h1 : dt.actionAtIdx (.KU (N (.func Fun.mun
      [N (.func Fun.mun [N (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨3⟩]),
        N (.func Fun.mun [nv ⟨4⟩, .const "c"])]))) 7)
    (h2 : ∀ k, ¬ dt.actionAtIdx (.KU (N (.func Fun.mun [.const "c", N (.func Fun.mun
      [nv ⟨4⟩, N (.func Fun.mun [nv ⟨3⟩, N (.func Fun.mun [nv ⟨2⟩, nv ⟨1⟩])])])]))) k) :
    False := by
  grind only [tamalean_leaf, tamalean_mset, tamalean_ac]

/-- `a ++ b = a ++ c` with `b` and `c` distinct fresh names: cancellation, by the multiplicities
of `b`. -/
theorem cancellation (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hms : MsetCarrier registry.theory Fun.mun) (hac : ACAt registry.theory Fun.mun)
    (hassoc : Std.Associative (opN registry.theory Fun.mun))
    (hcomm : Std.Commutative (opN registry.theory Fun.mun))
    (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh) (d23 : ¬ nv ⟨2⟩ = nv ⟨3⟩)
    (h : N (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]) = N (.func Fun.mun [nv ⟨1⟩, nv ⟨3⟩])) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_ac]
  grind only [tamalean_leaf, tamalean_mset, tamalean_ac]

/-- `a ++ b = a`: the sizes. -/
theorem part (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hms : MsetCarrier registry.theory Fun.mun) (hac : ACAt registry.theory Fun.mun)
    (hassoc : Std.Associative (opN registry.theory Fun.mun))
    (hcomm : Std.Commutative (opN registry.theory Fun.mun))
    (h : N (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]) = nv ⟨1⟩) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_ac]
  grind only [tamalean_leaf, tamalean_mset, tamalean_ac]

/-- A union is no pair and no fresh name. -/
theorem no_confusion (nv : protocolSig.TermValuation) (hnv : ∀ x, N (nv x) = nv x)
    (hms : MsetCarrier registry.theory Fun.mun) (hac : ACAt registry.theory Fun.mun)
    (hassoc : Std.Associative (opN registry.theory Fun.mun))
    (hcomm : Std.Commutative (opN registry.theory Fun.mun))
    (h5 : (nv ⟨5⟩).IsFresh)
    (h : N (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]) = .func Fun.pair [nv ⟨3⟩, nv ⟨4⟩] ∨
      N (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]) = nv ⟨5⟩) : False := by
  fail_if_success grind only [tamalean_leaf, tamalean_ac]
  grind only [tamalean_leaf, tamalean_mset, tamalean_ac]

/--
info: 'Tamalean.Test.Tactics.GrindLeavesMultiset.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cancellation

end Tamalean.Test.Tactics.GrindLeavesMultiset
