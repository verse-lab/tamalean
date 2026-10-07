import Tamalean.Test.Redundancy.UnionElements
import Tamalean.Core.Proof.Leaves.Lemmas

/-!
# A multiset union for `grind`'s AC module (experiment)

Over the model of `union_elements.spthy` (`builtins: multiset`: `mun`, associative and
commutative, without unit), the carrier is sound for AC at the union (`ACAt`, from the model's
`ModuloTheory`), so the union's normal form is an associative-commutative operation
(`Leaf.opN`) and `grind`'s AC module identifies realized unions that differ by association and
order.  The corpus has no multiset leaf the generic set leaves open; these are synthetic.
-/

namespace Tamalean.Test.Tactics.GrindTheoriesMultiset

set_option linter.unusedVariables false

open Tamalean.Core Tamalean.Core.Refutation.Leaf Tamalean.Test.Redundancy UnionElements

/-- The model's carrier is sound for AC at the union. -/
theorem ms_acAt : ACAt registry.theory Fun.mun :=
  ACAt.of_sound (E := ModuloTheory.equations registry) (by decide +kernel)
    (fun s t h => (ModuloTheory.faithful s t).mp h)


/-- (a) `(a ++ b) ++ c` and `a ++ (c ++ b)` are one union. -/
theorem ms_a (nv : protocolSig.TermValuation) (hac : ACAt registry.theory Fun.mun)
    [Std.Associative (opN registry.theory Fun.mun)] [Std.Commutative (opN registry.theory Fun.mun)]
    (h : ¬ registry.theory.normTerm (.func Fun.mun
          [registry.theory.normTerm (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨3⟩]) =
        registry.theory.normTerm (.func Fun.mun
          [nv ⟨1⟩, registry.theory.normTerm (.func Fun.mun [nv ⟨3⟩, nv ⟨2⟩])])) : False := by
  grind only [tamalean_leaf, tamalean_ac]

/-- (a') the same without the AC module: expected to fail. -/
example (nv : protocolSig.TermValuation)
    (h : ¬ registry.theory.normTerm (.func Fun.mun
          [registry.theory.normTerm (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨3⟩]) =
        registry.theory.normTerm (.func Fun.mun
          [nv ⟨1⟩, registry.theory.normTerm (.func Fun.mun [nv ⟨3⟩, nv ⟨2⟩])])) : False := by
  fail_if_success grind only [tamalean_leaf]
  exact @ms_a nv ms_acAt (opN_assoc ms_acAt) (opN_comm ms_acAt) h

/-- (b) five elements, two association orders, under a negated action atom as a leaf states it:
the KU of one union is logged, the KU of the reordered union is not. -/
theorem ms_b (nv : protocolSig.TermValuation) (dt : GDetailedTrace protocolSig)
    (hac : ACAt registry.theory Fun.mun)
    [Std.Associative (opN registry.theory Fun.mun)] [Std.Commutative (opN registry.theory Fun.mun)]
    (h1 : dt.actionAtIdx (.KU (registry.theory.normTerm (.func Fun.mun
          [registry.theory.normTerm (.func Fun.mun
            [registry.theory.normTerm (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]), nv ⟨3⟩]),
            registry.theory.normTerm (.func Fun.mun [nv ⟨4⟩, .const "c"])]))) 7)
    (h2 : ∀ k, ¬ dt.actionAtIdx (.KU (registry.theory.normTerm (.func Fun.mun
          [.const "c", registry.theory.normTerm (.func Fun.mun
            [nv ⟨4⟩, registry.theory.normTerm (.func Fun.mun
              [nv ⟨3⟩, registry.theory.normTerm (.func Fun.mun [nv ⟨2⟩, nv ⟨1⟩])])])]))) k) :
    False := by
  grind only [tamalean_leaf, tamalean_ac]

/-- (c) a union is no fresh name (the weak freshness law over two atoms, generic). -/
theorem ms_c (nv : protocolSig.TermValuation) (hop : registry.theory.openSubst = true)
    (h1 : (nv ⟨1⟩).IsFresh) (h2 : (nv ⟨2⟩).IsFresh) (h3 : (nv ⟨3⟩).IsFresh)
    (d1 : ¬ nv ⟨3⟩ = nv ⟨1⟩) (d2 : ¬ nv ⟨3⟩ = nv ⟨2⟩)
    (h : registry.theory.normTerm (.func Fun.mun [nv ⟨1⟩, nv ⟨2⟩]) = nv ⟨3⟩) : False := by
  grind only [tamalean_leaf]

/-- info: 'Tamalean.Test.Tactics.GrindTheoriesMultiset.ms_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ms_b

end Tamalean.Test.Tactics.GrindTheoriesMultiset
