module

import Tamalean.Engine.Theory.RTheoryFresh
import Tamalean.Engine.Normalized.DestructorFree
import Tamalean.Engine.Theory.DestructorConservative
import Tamalean.Engine.Proof.Sources.AtomicSources
public import Tamalean.Engine.Theory.Theory

/-! # The freshness law a destructor carrier *does* satisfy

`GTheory.FreshSafe` ("a function application never normalizes to a fresh atom") is
genuinely false once a model's `equations:` are folded into the carrier:
`normTerm (sdec (senc ~n k) k) = ~n`.  So `GTheory.ofRTheory` sets `freshSafe := false`
and every consumer written as `GTheory.freshSafe_of_flag _ rfl` stops elaborating.

The law survives **at every constructor head**, which is all the attacker's construction
rules ever use: `AttackerRules.kuApplyRules` is generated only for symbols with
`Sig.isDestructor f = false` (`Attacker.lean:197-198`), and a step's own `valid` certificate
re-derives that from its `constructorOnly` conjunct.  So the whole `FreshSafe` hypothesis
of the `KU` source analysis can be replaced by the weaker

    ∀ f, Sig.isDestructor f = false → ∀ args, ¬ (normTerm (.func f args)).IsFresh

with *no* side condition at the call site, and no reachability argument: the
destructor-freeness that `DestructorFree.lean` supplies is not even needed, because the
head alone decides the branch.

Two carriers discharge it:

* a `ConstructorStructural` carrier (`GTheory.ofRTheoryCS`, MinimalPSK) — normalization is
  argument-wise at a constructor head, so the normal form is still headed by that symbol;
* `GTheory.ofRTheory (R.withDestructors D)` over a base whose `top` is never fresh (an AC
  base, `RTheory.ofAC`) — at a head carrying no destructor rule `destrTop` *is* the base's
  `top`.

Nothing here helps a base with a collapsing constructor law (`exp(x, one) = x`,
`x ⊕ 0 = x`): there `KU(~n)` really can be concluded by a construction step, and the
one-disjunct source lemma is false, not merely unproved.

The proofs about these definitions are in `FreshSafeOnConstructorsSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

/-! ## §1 The predicate and its two providers -/

/-- **The strong freshness law, restricted to constructor heads.**  Weaker than
`GTheory.FreshSafe`, and strong enough for every `kuApply` rule-out. -/
def GTheory.FreshSafeOnConstructors {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (T : GTheory Sig) : Prop :=
  ∀ f : Sig.FunSym, Sig.isDestructor f = false →
    ∀ args : List Sig.GTerm, ¬ (T.normTerm (.func f args)).IsFresh

end Tamalean.Engine
