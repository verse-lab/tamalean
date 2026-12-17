module

public import Tamalean.Metatheory.Proof.Checker.RedundancyFreshSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyNormal
public import Tamalean.Metatheory.NonRedundant.Merges
public import Tamalean.Metatheory.NonRedundant.DeconstructionFirst

/-!
# The built-in redundancy criteria: what they share

Every model the frontend generates declares one set of built-in redundancy criteria
(`HasRedundancyCriteria`), and a hand-written model can declare it too: Tamarin's normal-form
conditions, as far as their redundancy eliminations are proved, assembled in the canonical order,
a criterion whose elimination inserts steps before those that only remove steps, so that each
elimination keeps the criteria before it.  The set is `Builtin.criteria`
(`RedundancyForbidden.lean`), with its evidence `Builtin.evidence`:

* **normal construction** (`normalConstruction`, the root of Tamarin's N1 for construction steps)
  and **normal deduction** (Tamarin's restriction of the attacker's steps at a theory's symbols),
  at the symbols of the model's theory, which hold of every trace on a model without theory
  symbols (`DeductionOrder.Requirements.ofEmpty`);
* **pairing** (`pairingStep`, Tamarin's N2), with eager splitting of a logged `KU` of a pair
  (`Reduction.kuImplicit`), as Tamarin's `insertAction` does;
* **the merges** (`kuMerges`, `kdMerges`, Tamarin's N5↑ and N5↓), with the checker's merges of
  two slots that log one `KU` or conclude one `KD`, as Tamarin's `enforceNodeUniqueness` does;
* **deconstruction at the first argument of a commutative symbol**
  (`CommutativeDeconstruction.step`);
* **deconstruction before construction with fresh names** (`DeductionOrder.freshStep`,
  Tamarin's N6 and its forbidden-`KD` condition), with the checker's ordering of a
  deconstruction before a construction of one term, as Tamarin's `exploitUniqueMsgOrder` does;
* **the product split** (`GroupSplit.criterion`), on the groups the theory supplies;
* **no forbidden deconstruction** (`DeductionOrder.forbiddenStep`, Tamarin's forbidden
  exponentiation under Diffie–Hellman).

A model over multiset union is the one exception: its criteria are pairing and the merges with
one element out, union elements and fresh names on top (`Builtin.unionCriteria`,
`RedundancyOneElementOut.lean`, `RedundancyUnion.lean`), until
deconstruction before construction is proved under a union.  A model that fails a requirement of
the set gets an error from the frontend and no criteria.

This file has what the set and the union criteria share: what the merges' evidence needs of a
registry (`MergeFacts`), and that `pub` is no construction.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `pub` is no construction. -/
theorem pub_not_construction {g : Sig.FunSym} :
    (AttackerRules.pub Sig).rule ≠ AttackerRules.kuApplyRule Sig g := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [AttackerRules.pub, AttackerRules.kuApplyRule, GTermPattern.x] at this

/-- **What the merges' evidence needs of the registry**: its rules derive the knowledge they log
or conclude alone.  Tamalean's attacker rules do, and protocol rules log no `KU` and conclude no
`KD`, so every model passes; decided once per model. -/
structure MergeFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  ku : registry.kuLogDerivesB = true
  kd : registry.kdDerivesB = true

end Tamalean.Metatheory
