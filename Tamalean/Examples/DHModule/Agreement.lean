module

public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model

/-!
# Agreement, over every trace

The four agreement lemmas of `dh.spthy`, for the initiator and for the responder, over the module
of group elements over the ring of exponents, against the textbook attacker, over every trace
and modulo every equation of the model, each proved by one `certify_all_traces` call at the default
fuel, which crosses the bridge from the textbook attacker to the registry's attacker
(`registryTextbook`) and searches there, over every trace, where no criterion applies, with the
sources the frontend registers for the model: the exposure analysis with a fresh name as its
target (`registry_exposureGraphSource`) and with each protocol symbol, `sign`, `pk` and `format`
(`registry_headSources`), certified from the module's layer-atom law.  `certify` proves
`ni_agreement_init` over the traces the model's criteria keep too.

The plan for `ni_agreement_init` has 72 nodes and 24 leaves:

* the search follows Alice's commit back to the signature she received, and the source of `sign`
  splits it into Alice's or Bob's signed output before a step that logs it, and the attacker's
  construction of it, which needs Bob's key; Alice's own output, of the other format, clashes
  with the signature she accepts;
* Bob's output: Alice's key `Y^x` and Bob's `X^y`, with `Y = 'g'^y` and `X = 'g'^x`, are one term
  modulo the module (both normalize to `'g'^(x * y)`), so Bob's `Running` is the one the lemma
  asks for (`openContra` compares the closed normal forms);
* the attacker knowing Bob's key: the source of a fresh name gives the key's one way out,
  `Corrupt_Ltk`'s output, before the attacker knew it, whose `Corrupt(B)` the lemma's conclusion
  has.  Over the module, besides a `coerce`, a construction of `add`, `neg`, `mult`, `exp` or
  `gmult` can log the name or the signature (`exp(~k, one)` normalizes to `~k`, and so on), each
  with the same output before it.

Without the source of a fresh name, the search follows the key from a received `pk(~k)` through
the theory's deconstructions (`d_add_0` and the others), which over every trace no criterion ends,
until the fuel runs out.

`i_agreement_init` takes the same path, and a second commit on the same key besides; its plan has
776 nodes and 258 leaves.

The responder's lemmas take the same path with the roles swapped: Bob's commit goes back to the
signature on a message of Alice's format he received, which the source of `sign` splits into
Alice's output, whose `Running` agrees with Bob's commit modulo the module, Bob's own output, of
the other format, and the attacker's construction, which needs Alice's key, whose one way out is
`Corrupt_Ltk`'s output.  The plan for `ni_agreement_resp` has 72 nodes and 24 leaves, the one for
`i_agreement_resp` 816 nodes and 258 leaves.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.Agreement

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Examples.DHModule.Dh

/-- **`lemma ni_agreement_init`, over every trace, modulo the module and the model's equations**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> (Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify_all_traces

/-- Over the model's non-redundant traces, with the module's criteria, `certify` proves it too. -/
example : Lemmas.ni_agreement_init := by
  certify

section HeadSourcesOnly

/-- The sources of the protocol symbols alone, with their certificate. -/
local instance (priority := high) : DefaultGraphSources registry := ⟨registry_headSources⟩

local instance : CertifiedGraphSources registry registry_headSources :=
  ⟨registry_headSources_extendsOn⟩

/-- Without the source of a fresh name the search runs out of fuel on a chain of the theory's
deconstructions. -/
example : Lemmas.ni_agreement_init := by
  fail_if_success certify_all_traces
  exact ni_agreement_init

end HeadSourcesOnly

/-- **`lemma i_agreement_init`, over every trace, modulo the module and the model's equations**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> ((Ex #j. Running('I', 'R', <A, B, x>)@j) & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify_all_traces

/-- **`lemma ni_agreement_resp`, over every trace, modulo the module and the model's equations**:

    All A B x #i. Commit('R', 'I', <A, B, x>)@i
      ==> (Ex #j. Running('R', 'I', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_resp : Lemmas.ni_agreement_resp := by
  certify_all_traces

/-- **`lemma i_agreement_resp`, over every trace, modulo the module and the model's equations**:

    All A B x #i. Commit('R', 'I', <A, B, x>)@i
      ==> ((Ex #j. Running('R', 'I', <A, B, x>)@j) & (All #ii. Commit('R', 'I', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_resp : Lemmas.i_agreement_resp := by
  certify_all_traces

/-- info: 'Tamalean.Examples.DHModule.Agreement.ni_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ni_agreement_init

/-- info: 'Tamalean.Examples.DHModule.Agreement.i_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i_agreement_init

/-- info: 'Tamalean.Examples.DHModule.Agreement.ni_agreement_resp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ni_agreement_resp

/-- info: 'Tamalean.Examples.DHModule.Agreement.i_agreement_resp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i_agreement_resp

end Tamalean.Examples.DHModule.Agreement
