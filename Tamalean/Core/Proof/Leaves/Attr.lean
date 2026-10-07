import Lean

/-!
# The lemma set of the leaf tactics

`tamalean_leaf` is a `grind` attribute of its own.  The translation lemmas of `Lemmas.lean`
carry it, and the leaf tactics (`grind_leaf`, `check_open`) call `grind only [tamalean_leaf]`,
so that what closes a leaf is this explicit list, the leaf's hypotheses and `grind`'s built-in
theories, and nothing `grind` happens to know from Lean's or Mathlib's own `@[grind]` lemmas.
-/

namespace Tamalean.Core.Refutation.Leaf

/-- The translation lemmas of the leaf tactics: facts about traces, stated over the predicates
a realized leaf's hypotheses use (`Leaf.realC`). -/
register_grind_attr tamalean_leaf

end Tamalean.Core.Refutation.Leaf
