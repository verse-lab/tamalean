module

public import Lean

/-!
# The lemma set of the leaf tactics

`tamalean_leaf` is a `grind` attribute of its own.  The translation lemmas of `Lemmas.lean`
carry it, and the leaf tactics (`grind_leaf`, `check_open_partial`) call
`grind only [tamalean_leaf]`, so that what closes a leaf is this explicit list, the leaf's
hypotheses and `grind`'s built-in theories, and nothing `grind` happens to know from Lean's or
Mathlib's own `@[grind]` lemmas.
-/

public section

namespace Tamalean.Metatheory.Refutation.Leaf

/-- The translation lemmas of the leaf tactics: facts about traces, stated over the predicates
a realized leaf's hypotheses use (`Leaf.realC`). -/
register_grind_attr tamalean_leaf

/-- An AC symbol's normal form as an operation for `grind`'s AC module (`ACOp.lean`): the bridge
`opN_eq`, for a theory whose `LeafTheory` fact states `ACAt`. -/
register_grind_attr tamalean_ac

end Tamalean.Metatheory.Refutation.Leaf
