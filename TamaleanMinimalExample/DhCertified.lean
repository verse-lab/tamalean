import TamaleanMinimalExample.DhSources
import TamaleanMinimalExample.DhProperties
import TamaleanEngine.Tactics.RefutationInteractive

/-!
# `dh.spthy`'s security lemmas over `DhTranslated`'s model, found by the plan search

`certify` finds the refutation plans of the five security lemmas stated in `DhProperties.lean`
and the kernel checks them.  The model is `DhTranslated.lean`'s: `dh.spthy`'s rules over the
exponent-commutation fragment (`builtins: diffie-hellman-commutation`) with the six destructor
equations, so these are theorems **modulo the fragment**, not modulo Tamarin's DH theory.
`TamaleanDHExample.Certified` proves the same five lemmas over the full theory.

The only input is the model's default sources (`DhSources.lean`): the signature source, the
counterpart of the protocol-specific sources lemma `types` that `dh.spthy` gives Tamarin, and
the generic `KU` refinement for honest fresh names and honest DH keys.  All three are derived
from the rules by generic analyses, the model supplying tables that `decide` checks.

The contradiction closing each agreement proof is Alice's key `Y^x` against Bob's key `X^y`, with
`Y = 'g'^y` and `X = 'g'^x` among the branch's equations: the same normal form.  The injective
proofs split on the ways of identifying the two sessions' nonces, and close each case by nonce
uniqueness and the linear session state.  `forward_secrecy` closes on `KU(('g'^~x)^~y)`, which
has no source at all.
-/

namespace TamaleanMinimalExample.DhCertified

open TamaleanCore TamaleanMinimalExample.DhProperties

set_option maxHeartbeats 1000000 in
/-- **`lemma ni_agreement_init`** of `dh.spthy`, modulo the fragment. -/
theorem ni_agreement_init : niAgreementInit := by
  unfold niAgreementInit
  certify

set_option maxHeartbeats 1000000 in
/-- **`lemma ni_agreement_resp`** of `dh.spthy`, modulo the fragment. -/
theorem ni_agreement_resp : niAgreementResp := by
  unfold niAgreementResp
  certify

set_option maxHeartbeats 4000000 in
/-- **`lemma i_agreement_init`** of `dh.spthy`, modulo the fragment. -/
theorem i_agreement_init : iAgreementInit := by
  unfold iAgreementInit
  certify 60

set_option maxHeartbeats 4000000 in
/-- **`lemma i_agreement_resp`** of `dh.spthy`, modulo the fragment. -/
theorem i_agreement_resp : iAgreementResp := by
  unfold iAgreementResp
  certify 60

set_option maxHeartbeats 1000000 in
/-- **`lemma forward_secrecy`** of `dh.spthy`, modulo the fragment. -/
theorem forward_secrecy : forwardSecrecy := by
  unfold forwardSecrecy
  certify

end TamaleanMinimalExample.DhCertified
