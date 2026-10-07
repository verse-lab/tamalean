import Lean

/-!
# The DH group's lemma sets for the leaf tactics (experiment)

`grind` attributes of the theory's own; the lemmas are in `Leaves.lean`.  A model hands them to
the leaf tactics with a `Leaf.LeafTheory` instance (its `attrs`).

* `tamalean_dh`: the tower law and the shape of an `exp` node over an atom;
* `tamalean_dh_comm`: commutativity and associativity of `mult`, by E-matching;
* `tamalean_dh_coef`: the coefficient map of the exponent group (sums, negation, atoms), for
  terms that differ modulo the theory.
-/

namespace Tamalean.Theories.DHGroup

/-- The DH group: the tower law and the shape of `exp` over an atom. -/
register_grind_attr tamalean_dh

/-- The DH group: commutativity and associativity of `mult`, by E-matching. -/
register_grind_attr tamalean_dh_comm

/-- The DH group: the coefficient map of the exponent group. -/
register_grind_attr tamalean_dh_coef

end Tamalean.Theories.DHGroup
