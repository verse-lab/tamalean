module

public import Lean

/-!
# xor's lemma set for the leaf tactics

The `grind` attributes of the lemmas in `Leaves.lean`.  A model hands them to the leaf tactics with
its `Leaf.LeafTheory` instance (`Xor.leafTheory`), together with `tamalean_ac` for `⊕`; the second
only for a leaf the search judged closed by the degrees of the group of xor.
-/

@[expose] public section

namespace Tamalean.Theories.Xor

/-- xor's lemmas for the leaf tactics: the multiplicity of a summand in an xor-sum is the sum of
its multiplicities in the parts, modulo 2. -/
register_grind_attr tamalean_xor

/-- The degrees of the group of xor, of all summands and at a head. -/
register_grind_attr tamalean_xor_degree

end Tamalean.Theories.Xor
