import Lean

/-!
# The Diffie–Hellman group's lemma set for the leaf tactics

The `grind` attribute of the lemmas in `Leaves.lean`.  A model hands it to the leaf tactics with
its `Leaf.LeafTheory` instance (`DHGroup.leafTheory`), together with `tamalean_ac` for `mult`.
-/

namespace Tamalean.Theories.DHGroup

/-- The Diffie–Hellman group's lemmas for the leaf tactics: the tower law, an `exp` node over an
atom, and the coefficients of the exponent group. -/
register_grind_attr tamalean_dh

end Tamalean.Theories.DHGroup
