module

public import Tamalean.Core
public import Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The signature source in a model where the attacker takes signatures apart

The signature source (`Tamalean.Core.KeyedOrigin`, `dh.spthy`'s in
`Tamalean/Examples/DH/SignatureCheck.lean`) covers `KU` of a signature only.  This file sets it
up for a model whose attacker reads every signed message: `spthy/signed_reveal.spthy`, over a
free carrier, with `getMessage(sign(m, k)) = m` and `sdec(senc(m, k), k) = m`.  A sender signs
a nonce and a payload encrypted under a shared key; a receiver accepts the message by matching
the signature against the sender's public key.

The signature source is a graph source of `KU(sign(?0, ?1))` (`KeyedOrigin.graphSource`), with
its certificate; `certify` reads the model's source tables, which the frontend computes, and:

* proves `authentic`: a signature comes from its signer, since the signer's key stays secret;
* proves `payload_secret`: the attacker takes the signature apart and projects the ciphertext,
  but cannot decrypt it without the shared key;
* finds the attack on `nonce_secret`, which the kernel checks: the attacker receives the signed
  message, applies `getMessage` and projects the nonce.

The model supplies data only: the view, the positions that never hold a signature (printed by
`InvariantCover.leastTable (KeyedOrigin.domain view) [] registry.rules`), and the carrier, the
frontend's (`KeyedOrigin.Carrier.ofWithDestructors` over the empty theory).  Every check is
decided.
-/

@[expose] public section

namespace Tamalean.Test.Sources.SignatureSource

tamarin_theory_file "../Spthy/spthy/signed_reveal.spthy"

namespace SignedReveal

open Tamalean.Core Tamalean.Core.InvariantCover

/-! ## The signature source -/

/-- The view: `sign`, the carrier's argument-wise heads, and no head of a theory. -/
def view : KeyedOrigin.View protocolSig :=
  ⟨Fun.sign, rtheory.isOpaque, fun f => !(RTheory.ofAC (AC.ACSpec.empty _)).isOpaque f⟩

/-- The protocol-fact positions that never hold a signature, printed by
`leastTable (KeyedOrigin.domain view) [] registry.rules`. -/
def table : PosTable protocolSig KeyedOrigin.SF :=
  [((Fact.Ltk, 0), .free), ((Fact.Ltk, 1), .free), ((Fact.Pk, 0), .free), ((Fact.Pk, 1), .free),
   ((Fact.Shared, 0), .free), ((Fact.Shared, 1), .free), ((Fact.Shared, 2), .free)]

example : leastTable (KeyedOrigin.domain view) [] registry.rules = table := by decide

/-- **The signature analysis passes**, every part by `decide`. -/
theorem checked :
    KeyedOrigin.Checked view registry [] axioms
      [Register_key, Register_shared, Send, Receive] table where
  std := ⟨by decide, axioms, [Register_key, Register_shared, Send, Receive], rfl, by decide,
    by decide⟩
  split := ⟨rfl, by decide⟩
  carrier :=
    have h := KeyedOrigin.Carrier.ofWithDestructors (RTheory.ofAC (AC.ACSpec.empty _))
      destructors (AC.ofAC_composable _) ⟨by decide, by decide⟩ Fun.sign (by decide)
    ⟨h.argw, h.alien, h.sym_argw, h.fresh, h.const⟩
  funs := by
    intro f hf
    cases f <;> first | exact .inl (by decide) | exact absurd hf (by decide)
  thys_ok := by decide
  axioms_ok := by decide
  frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)
  table := by decide
  outs := by decide

open Tamalean.Core.Refutation.Checker in
/-- The signature source: a graph source of `KU(sign(?0, ?1))`. -/
def graphSources : List (GraphSource protocolSig) := [KeyedOrigin.graphSource registry view]

open Tamalean.Core.Refutation.Checker in
/-- Its certificate over every trace: the analysis is an invariant of the model's rules. -/
instance : CertifiedGraphSources registry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_singleton, forall_eq]
    exact KeyedOrigin.graphSource_extendsOn checked (fun _ => True)⟩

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
   2. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
   3. Register_key: [Fr(~3)] --[]-> [Ltk($A', ~3), Pk($A', pk(~3)), Out(pk(~3))]
   4. fr: [] --[FreshBuiltin(~5)]-> [Fr(~5)]
   5. Register_shared: [Fr(~5)] --[]-> [Shared($A', $B', ~5)]
   6. Send: [Ltk($A', ~3), Shared($A', $B', ~5), Fr(~1), Fr(~7)] --[Sent($A', ~1), Secret(~7)]-> [Out(sign(pair(~1, senc(~7, ~5)), ~3))]
   7. irecv: [Out(sign(pair(~1, senc(~7, ~5)), ~3))] --[]-> [KD(sign(pair(~1, senc(~7, ~5)), ~3))]
   8. kd_getMessage: [KD(sign(pair(~1, senc(~7, ~5)), ~3))] --[]-> [KD(pair(~1, senc(~7, ~5)))]
   9. kd_fst: [KD(pair(~1, senc(~7, ~5)))] --[]-> [KD(~1)]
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
