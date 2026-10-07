import Tamalean.Core.Proof.Leaves.Realize

/-!
# A theory's facts for the leaf tactics (experiment)

The translation lemmas of `Lemmas.lean` are generic: they know of an equational theory only what
every carrier has (the alien-head law, the weak freshness law).  A contradiction **modulo the
theory** (two terms equal, or distinct, by the algebra of Diffie–Hellman) needs lemmas about the
theory itself.  They live with the theory, in a `grind` attribute of the theory's own, and they
read the theory through one fact about the registry's carrier, proved once from the theory's
certificate.

`LeafTheory registry` is how a model hands that fact to the prelude of the leaf tactics:

* `fact` is a proposition about `registry.theory` (a conjunction is split into its conjuncts,
  so a class among them, such as `Std.Associative op`, becomes a local instance);
* `proof` proves it;
* `attrs` names the `grind` attributes of the theory's lemma sets, which the closer adds to
  `tamalean_leaf`.

The prelude (`Leaf.registryFacts`) states `fact` when an instance is found, and the closer then
runs `grind only [tamalean_leaf, attrs…]`.
-/

namespace Tamalean.Core.Refutation.Leaf

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A theory's facts for the leaf tactics**: a fact about the registry's carrier, its proof,
and the `grind` attributes of the lemmas that read it. -/
class LeafTheory (registry : GRuleRegistry Sig) where
  /-- What the theory's lemmas need of the carrier (a conjunction is split by the prelude). -/
  fact : Prop
  /-- Its proof, from the theory's certificate. -/
  proof : fact
  /-- The `grind` attributes of the theory's lemma sets, by name. -/
  attrs : List String

end Tamalean.Core.Refutation.Leaf
