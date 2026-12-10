module

public import Tamalean.Examples.DHModule.Sources
meta import Tamalean.Examples.DHModule.Sources

/-!
# Agreement for the initiator, over every trace

`ni_agreement_init` and `i_agreement_init` of `dh.spthy`, over the module of group elements over
the ring of exponents, against the registry's attacker, over every trace and modulo every equation
of the model, proved by `certify_all_traces` with the two sources of `Sources.lean` and no
redundancy criteria.

The plan for `ni_agreement_init` has 56 nodes and 10 leaves:

* the search follows Alice's commit back to the signature she received, and the signature source
  splits it into Bob's output and the attacker knowing Bob's key;
* Bob's output: Alice's key `Y^x` and Bob's `X^y`, with `Y = 'g'^y` and `X = 'g'^x`, are one term
  modulo the module (both normalize to `'g'^(x * y)`), so Bob's `Running` is the one the lemma
  asks for (`openContra` compares the closed normal forms);
* the attacker knowing Bob's key: the source of a fresh name gives the key's one way out,
  `Corrupt_Ltk`'s output, before the attacker knew it, whose `Corrupt(B)` the lemma's conclusion
  has.  Over the module, besides a `coerce`, a construction of `add`, `neg`, `mult`, `exp` or
  `gmult` can log the name (`exp(~k, one)` normalizes to `~k`, and so on), each with
  `Corrupt_Ltk`'s output before it.

Without the source of a fresh name, the search follows the key from a received `pk(~k)` through
the theory's deconstructions (`d_add_0` and the others), which over every trace no criterion ends,
until the fuel runs out.

`i_agreement_init` takes the same path, and a second commit on the same key besides; its plan has
287 nodes and 52 leaves, and one of its paths is longer than the default fuel bound of 26 steps.
-/

@[expose] public section

namespace Tamalean.Examples.DHModule.Agreement

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.DHModule.Sources

/-- **`lemma ni_agreement_init`, over every trace, modulo the module and the model's equations**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> (Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify_all_traces using [freshSource] with [ReusableLemma.ofHolds sigSource]

/-- Without the source of a fresh name the search runs out of fuel on a chain of the theory's
deconstructions. -/
example : Lemmas.ni_agreement_init := by
  fail_if_success certify_all_traces with [ReusableLemma.ofHolds sigSource]
  exact ni_agreement_init

/-- **`lemma i_agreement_init`, over every trace, modulo the module and the model's equations**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> ((Ex #j. Running('I', 'R', <A, B, x>)@j) & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify_all_traces 52 using [freshSource] with [ReusableLemma.ofHolds sigSource]

/-- info: 'Tamalean.Examples.DHModule.Agreement.ni_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ni_agreement_init

/-- info: 'Tamalean.Examples.DHModule.Agreement.i_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i_agreement_init

end Tamalean.Examples.DHModule.Agreement
