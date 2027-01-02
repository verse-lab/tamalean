module

import Tamalean.Metatheory.Proof.Leaves.Realize
public import Tamalean.Engine.Normalized.Carrier
public import Mathlib.Data.Finset.Basic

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
  (`SymbolGroup.DegreeLaw`), which the closer adds only on a leaf of a plan by hand that no test
  of the search closes (`check_open_partial`), or one of a group conflict
  (`Checker.groupConflict`) that a test tries in Lean's context: on the other leaves they would
  only cost `grind` instances.

Each of the theory's lemmas takes the fact as a hypothesis and starts its pattern with it, so it
fires only on a leaf whose prelude states it.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Leaf
open Tamalean.Engine Tamalean.Engine.Refutation

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A theory's facts for the leaf tactics**: a fact about the registry's carrier, its proof,
and the `grind` attributes of the lemmas that read it. -/
class LeafTheory (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  /-- What the theory's lemmas need of the carrier; the prelude states each conjunct. -/
  fact : Prop
  /-- Its proof, from the theory's certificate. -/
  proof : fact
  /-- The `grind` attributes of the theory's lemmas, by name. -/
  attrs : List String
  /-- The `grind` attributes of the theory's lemmas on the degrees of its groups, by name: for a
  leaf of a group conflict (`Checker.groupConflict`), or of a plan by hand. -/
  groupAttrs : List String := []

/-- **Two theories' facts together**, for a model over both.  A name in both lists is there
twice; the leaf tactics read it once. -/
@[expose, instance_reducible]
def LeafTheory.and {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (A B : LeafTheory registry) : LeafTheory registry where
  fact := A.fact ∧ B.fact
  proof := ⟨A.proof, B.proof⟩
  attrs := A.attrs ++ B.attrs
  groupAttrs := A.groupAttrs ++ B.groupAttrs

end Tamalean.Metatheory.Refutation.Leaf
