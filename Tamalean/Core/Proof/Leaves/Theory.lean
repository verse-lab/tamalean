import Tamalean.Core.Proof.Leaves.Realize

/-!
# A theory's facts for the leaf tactics

The translation lemmas of `Lemmas.lean` know of an equational theory only what every carrier has
(the alien-head and weak freshness laws).  A contradiction **modulo the theory** needs lemmas
about the theory itself: that `(g^x)^y` and `(g^y)^x` are one term needs Diffie–Hellman's tower
law and the commutativity of `mult`.  Such lemmas live with the theory, under a `grind`
attribute of its own, and read the carrier through one fact about it, proved once from the
theory's certificate.

A model hands that fact to the leaf tactics with a `LeafTheory` instance (the frontend emits one
for every model over a builtin that has a lemma set):

* `fact`, a proposition about `registry.theory`, which the prelude of the leaf tactics states as
  hypotheses, one per conjunct, so that a class among the conjuncts (`Std.Associative op`) is a
  local instance;
* `proof`, its proof;
* `attrs`, the names of the `grind` attributes of the theory's lemmas, which the closer adds to
  `tamalean_leaf`;
* `groupAttrs`, those of its lemmas on the degrees of the groups the carrier records
  (`SymbolGroup.DegreeLaw`), which the closer adds only on a leaf the search judged closed by
  them (`Search.groupConflict`): on the other leaves they would only cost `grind` instances.

The instance also says whether the search substitutes definitions over the theory
(`eagerSubstitution`): a switch of the search, not a fact about the carrier, kept with the one
thing a theory hands the tactics until every theory is switched over.

Each of the theory's lemmas takes the fact as a hypothesis and starts its pattern with it, so it
fires only on a leaf whose prelude states it.
-/

namespace Tamalean.Core.Refutation.Leaf

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A theory's facts for the leaf tactics**: a fact about the registry's carrier, its proof,
and the `grind` attributes of the lemmas that read it. -/
class LeafTheory (registry : GRuleRegistry Sig) where
  /-- What the theory's lemmas need of the carrier; the prelude states each conjunct. -/
  fact : Prop
  /-- Its proof, from the theory's certificate. -/
  proof : fact
  /-- The `grind` attributes of the theory's lemmas, by name. -/
  attrs : List String
  /-- The `grind` attributes of the theory's lemmas on the degrees of its groups, by name: for a
  leaf the search judged closed by them (`Search.groupConflict`). -/
  groupAttrs : List String := []
  /-- The search substitutes a context's definitions as soon as it has them
  (`Refutation.Reduction.substitute`, `CriteriaData.eagerSubstitution`), over this theory.  The
  reduction is sound for every carrier and a plan may use it under any; the search is switched
  over to it theory by theory, Diffie–Hellman first, and the tactics read here whether a model's
  theory is. -/
  eagerSubstitution : Bool := false

end Tamalean.Core.Refutation.Leaf
