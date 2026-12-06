module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The source of a signature in a model where the attacker takes signatures apart

`spthy/signed_reveal.spthy`, over a free carrier, with `getMessage(sign(m, k)) = m` and
`sdec(senc(m, k), k) = m`: a sender signs a nonce and a payload encrypted under a shared key; a
receiver accepts the message by matching the signature against the sender's public key.  The
attacker reads every signed message.

`certify` reads the model's source tables, which the frontend computes (their entry of
`KU(sign(?0, ?1))` is the signature's source), and:

* proves `authentic`: a signature comes from its signer, since the signer's key stays secret;
* proves `payload_secret`: the attacker takes the signature apart and projects the ciphertext,
  but cannot decrypt it without the shared key;
* finds the attack on `nonce_secret`, which the kernel checks: the attacker receives the signed
  message, applies `getMessage` and projects the nonce.
-/

@[expose] public section

namespace Tamalean.Test.Sources.SignatureSource

tamarin_theory_file "../Spthy/spthy/signed_reveal.spthy"

namespace SignedReveal

/-! ## The lemmas -/

/-- **A signature comes from its signer.** -/
theorem authentic : Lemmas.authentic := by
  certify

/-- **The payload stays secret**, although the attacker takes the signature apart. -/
theorem payload_secret : Lemmas.payload_secret := by
  certify

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (12 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~1)]-> [Fr(~1)]
   1. fr: [] --[FreshBuiltin(~7)]-> [Fr(~7)]
   2. fr: [] --[FreshBuiltin(~10)]-> [Fr(~10)]
   3. Register_key: [Fr(~10)] --[]-> [Ltk($A', ~10), Pk($A', pk(~10)), Out(pk(~10))]
   4. fr: [] --[FreshBuiltin(~12)]-> [Fr(~12)]
   5. Register_shared: [Fr(~12)] --[]-> [Shared($A', $B', ~12)]
   6. Send: [Ltk($A', ~10), Shared($A', $B', ~12), Fr(~1), Fr(~7)] --[Sent($A', ~1), Secret(~7)]-> [Out(sign(pair(~1, senc(~7, ~12)), ~10))]
   7. irecv: [Out(sign(pair(~1, senc(~7, ~12)), ~10))] --[]-> [KD(sign(pair(~1, senc(~7, ~12)), ~10))]
   8. kd_getMessage: [KD(sign(pair(~1, senc(~7, ~12)), ~10))] --[]-> [KD(pair(~1, senc(~7, ~12)))]
   9. kd_fst: [KD(pair(~1, senc(~7, ~12)))] --[]-> [KD(~1)]
  10. coerce: [KD(~1)] --[KU(~1)]-> [KU(~1)]
  11. isend: [KU(~1)] --[K(~1)]-> [In(~1)]
-/
#guard_msgs in
/-- **`certify` finds the attack on `nonce_secret`**: the attacker receives the signed message,
takes it apart with `getMessage` and projects the nonce. -/
example : Lemmas.nonce_secret := by
  certify

/--
info: 'Tamalean.Test.Sources.SignatureSource.SignedReveal.authentic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms authentic

/--
info: 'Tamalean.Test.Sources.SignatureSource.SignedReveal.payload_secret' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms payload_secret

end SignedReveal

end Tamalean.Test.Sources.SignatureSource
