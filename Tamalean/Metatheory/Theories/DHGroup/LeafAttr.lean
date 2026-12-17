module

public import Lean

/-!
# The Diffie–Hellman group's lemma set for the leaf tactics

The `grind` attributes of the lemmas in `Leaves.lean`.  A model hands them to the leaf tactics with
its `Leaf.LeafTheory` instance (`DHGroup.leafTheory`), together with `tamalean_ac` for `mult`; the
second only for a leaf the search judged closed by the degrees of the group of exponents.
-/

public section

namespace Tamalean.Metatheory.Theories.DHGroup

/-- The Diffie–Hellman group's lemmas for the leaf tactics: the tower law, an `exp` node over an
atom, and the coefficients of the exponent group. -/
register_grind_attr tamalean_dh

/-- The degrees of the group of exponents, of all atoms and at a head. -/
register_grind_attr tamalean_dh_degree

end Tamalean.Metatheory.Theories.DHGroup
