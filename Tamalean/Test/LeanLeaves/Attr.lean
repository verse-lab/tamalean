import Lean

/-!
# Experiment: the lemma set of the leaf closers

`tamaleaf` is a `grind` attribute of its own: the translation lemmas of `Lemmas.lean` carry
it, and the leaf closers call `grind only [tamaleaf]`, so that what closes a leaf is this
explicit list and nothing `grind` happens to know.
-/

register_grind_attr tamaleaf
