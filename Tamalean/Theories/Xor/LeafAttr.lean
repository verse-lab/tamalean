import Lean

/-!
# xor's lemma set for the leaf tactics

The `grind` attribute of the lemmas in `Leaves.lean`.  A model hands it to the leaf tactics with
its `Leaf.LeafTheory` instance (`Xor.leafTheory`), together with `tamalean_ac` for `⊕`.
-/

namespace Tamalean.Theories.Xor

/-- xor's lemmas for the leaf tactics: the multiplicity of a summand in an xor-sum is the sum of
its multiplicities in the parts, modulo 2. -/
register_grind_attr tamalean_xor

end Tamalean.Theories.Xor
