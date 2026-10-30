module

public import Lean

/-!
# Multiset union's lemma set for the leaf tactics

The `grind` attribute of the lemmas in `Leaves.lean`.  A model hands it to the leaf tactics with
its `Leaf.LeafTheory` instance (`Multiset.leafTheory`), together with `tamalean_ac` for the union.
-/

@[expose] public section

namespace Tamalean.Theories.Multiset

/-- Multiset union's lemmas for the leaf tactics: a union is a union (no atom, no other
constructor), and the multiplicities and the size of its elements add up. -/
register_grind_attr tamalean_mset

end Tamalean.Theories.Multiset
