import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The corpus, proved automatically **and** kernel-checked

`certify` states the property and nothing else — the plan is synthesized, not
written — and the sources are the ones the frontend derives from the registry
(`RegistrySources.derivedDefaultSources…`, registered as the registry's `DefaultSources` in
`MinimalPSK.lean`): no proof below has a `using` clause.  Yet the proofs carry only Lean's own
axioms:

| tactic     | search runs        | plan checked by | axioms    |
|------------|--------------------|-----------------|-----------|
| `check`    | you wrote the plan | kernel          | clean     |
| `certify`  | **elaborator**     | **kernel**      | **clean** |

The search runs compiled during elaboration, where computation leaves no trace
in the proof term; only its *result* — a plan — reaches the kernel, which
re-derives and checks every step with `checkPlanR`.  A plan is untrusted data, so
a wrong one cannot yield a theorem, only a failure.

The lemmas are stated against the full attacker, which applies every function symbol,
destructors included, as Tamarin's does (`tamarinProperty`:
`ModuloTheory.Holds registry.withDestructorConstructions φ`).  `certify` searches and checks over
the non-redundant traces of the registry's attacker, and takes a lemma there through the two
bridges: from the full attacker to the registry's, and from every trace to the non-redundant
ones.

The three lemmas on the attacker's knowledge at the end mention `KU`, the action of the steps
that conclude the attacker's knowledge fact, which neither bridge takes: the two attackers do
not log it alike, and a redundant step logs it too.  They are stated explicitly against the
registry's attacker, over every trace (`ModuloTheory.Holds registry (tamarinFormula …)`), and
proved there as they are stated, by `certify_all_traces`: the same search without the redundancy
criteria, and the checker over every trace.  Stated over `K` instead, the action of the attacker
sending a message, they would be other lemmas, and false: their consequent says that the
attacker knows the payload, not that he sends it
(`Tamalean/Test/FullAttacker/Frontend.lean` has the attacks).

Timings (plan search, then kernel check): the two small properties under 0.1 s each; the
agreement lemmas and the full `runningImpliesFreshLemma` 0.2–0.35 s and 0.75–1.5 s; nonce
secrecy 5.4 s and 11 s.  Every lemma of `minimal.spthy` that holds is here, and so are both
statements of `Properties.lean`.  The exists-trace lemma `executable` is among them: `certify`
searches for a proof of its negation, builds the 17-step happy path from a leaf of the failed
search, and the kernel checks that trace (under 0.1 s).  This file is the regression of the
derived sources: a lemma that needed a hand-written source, plan or trace would fail here.
-/

namespace Tamalean.Examples.Minimal.CertifiedProofs

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty nonceSecrecyWoHonestyProperty)

set_option maxRecDepth 8000 in
/-- Reachability: a `Running` claim implies the protocol's `Fresh` action for the nonce,
which the initiator logs when it draws the nonce. -/
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify

set_option maxRecDepth 8000 in
/-- Freshness collision: two registrations of the same nonce are the same step. -/
theorem register_fresh_unique :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  certify

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **Injective agreement (initiator)** — agreement plus commit uniqueness. -/
theorem injective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify

set_option maxRecDepth 8000 in
/-- **Non-injective agreement (initiator).** -/
theorem noninjective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify

set_option maxRecDepth 8000 in
/-- **Non-injective agreement (responder).** -/
theorem noninjective_agreement_B :
    tamarinProperty
      All A B t #i.
        Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify

set_option maxRecDepth 8000 in
/-- `runningImpliesFreshLemma` in `minimal.spthy`'s full form: any roles, and the compromise
escape. -/
theorem running_implies_fresh_full :
    tamarinProperty
      All S1 S2 I R n #i.
        Running(S1, S2, ⟨⟨I, R⟩, n⟩) @ #i
          ==> (Ex #j. Fresh(n) @ #j)
            | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- Commit uniqueness in Tamarin's native injective shape: the consequent is itself a
universal, `All #ii. Commit(…) @ #ii ==> #i = #ii`.  Entering the goal introduces the
outer binders and the antecedent only; the nested universal stays part of the consequent
that the plan refutes. -/
theorem commit_injective_forall :
    tamarinProperty
      All I R n #i.
        Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i
          ==> All #ii. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #ii ==> #i = #ii := by
  certify

set_option maxRecDepth 8000 in
/-- **Ordering**: a `Running` the commit agrees with happens before it.  The commit's `St_I_1`
producer consumes the same fresh nonce as the antecedent's `Running`, so the two steps are one
(`freshUnique`), and the producer edge orders it before the commit: the negated `#j < #i` is
refuted by the context's ordering (`orderClash`). -/
theorem running_before_commit :
    tamarinProperty
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> #j < #i := by
  certify

set_option maxRecDepth 8000 in
/-- The payload of a first-message ciphertext the attacker knows is an initiator's nonce, or
known to him.  Constructing the ciphertext leaves `KU(<'1', x>)`, which is split as Tamarin
splits it, into `KU('1')` and `KU(x)`, or was coerced from the pair decrypted out of an
initiator's first message (`compoundKUSchemas`, among the derived default sources).

It is about `KU`, so it is stated against the registry's attacker, over every trace: see the
module documentation. -/
theorem first_message_payload :
    ModuloTheory.Holds registry (tamarinFormula
      All x k #i. KU(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. KU(x) @ #j)) := by
  certify_all_traces

set_option maxRecDepth 8000 in
/-- A first-message payload the attacker knows as a pair: he built it from the nonce, or took it
out of an initiator's first message.  The antecedent's `KU(<'1', x>)` is split directly by the
constructor source.  Against the registry's attacker, as `first_message_payload`. -/
theorem first_payload_pair :
    ModuloTheory.Holds registry (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  certify_all_traces

set_option maxRecDepth 8000 in
/-- The same for the reply's payload: built from the hash, or taken out of a responder's reply,
whose `Running` carries the hashed nonce.  Against the registry's attacker, as
`first_message_payload`. -/
theorem reply_payload_pair :
    ModuloTheory.Holds registry (tamarinFormula
      All y #i. KU(⟨"2", h(y)⟩) @ #i
        ==> (Ex #j. KU(h(y)) @ #j) | (Ex I R #j. Running("I", "R", ⟨⟨I, R⟩, y⟩) @ #j)) := by
  certify_all_traces

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **Nonce secrecy** — the headline property, stated and discharged in one
tactic, with no `native_decide` anywhere in its footprint. -/
theorem nonce_secrecy : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- Nonce secrecy with the weaker escape, `Ex X #r. Reveal(X) @ #r`. -/
theorem nonce_secrecy_wo_honesty : nonceSecrecyWoHonestyProperty := by
  unfold nonceSecrecyWoHonestyProperty
  certify

/-- `minimal.spthy`'s `executable`: `exists-trace "Ex #i. Finish() @ i"`, against the full
attacker and modulo the model's equations (`ModuloTheory.Sat`, the statement the `.spthy` reader
emits for it).  The witness is the trace `certify` builds against the registry's attacker, which
is one of the full attacker's: key registration, both session setups, the two messages, each
relayed by the attacker, and the initiator's `Finish`. -/
theorem executable :
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

-- All depend on Lean's axioms alone: no `ofReduceBool`, no `trustCompiler`.
#print axioms running_implies_fresh
#print axioms register_fresh_unique
#print axioms injective_agreement_A
#print axioms commit_injective_forall
#print axioms nonce_secrecy
#print axioms nonce_secrecy_wo_honesty
#print axioms noninjective_agreement_A
#print axioms noninjective_agreement_B
#print axioms running_implies_fresh_full
#print axioms running_before_commit
#print axioms first_message_payload
#print axioms first_payload_pair
#print axioms reply_payload_pair
#print axioms executable

end Tamalean.Examples.Minimal.CertifiedProofs
