import Tamalean.Core
import Tamalean.Test.Sources.DerivedFamilies
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The signature source in a model where the attacker takes signatures apart

The signature source (`Tamalean.Core.KeyedOrigin`, `dh.spthy`'s in
`Tamalean/Examples/DH/SignatureCheck.lean`) refines `KU` of a signature only.  This file sets it
up for a model whose attacker reads every signed message: `spthy/signed_reveal.spthy`, over a
free carrier, with `getMessage(sign(m, k)) = m` and `sdec(senc(m, k), k) = m`.  A sender signs
a nonce and a payload encrypted under a shared key; a receiver accepts the message by matching
the signature against the sender's public key.

The model's sources are the signature source, then the sources derived from the registry
(`derived`); `certify` reads the model's source tables instead, which the frontend computes.  A `KD` of a signature falls to the derived ones, whose anchored schema for
`sign` and whose cases for a fresh name record their derivations, through `getMessage` and the
pair's projections.  So the list is exact, records its steps and keeps a context without
destructors, each by instance search over the two parts, and `certify`:

* proves `authentic`: a signature comes from its signer, since the signer's key stays secret;
* proves `payload_secret`: the attacker takes the signature apart and projects the ciphertext,
  but cannot decrypt it without the shared key;
* finds the attack on `nonce_secret`, which the kernel checks: the attacker receives the signed
  message, applies `getMessage` and projects the nonce.

The model supplies data only: the view, the positions that never hold a signature (printed by
`InvariantCover.leastTable (KeyedOrigin.domain view) [] registry.rules`), and the carrier, the
frontend's (`KeyedOrigin.Carrier.ofWithDestructors` over the empty theory).  Every check is
decided.

The frontend derives no sources for a model whose outputs echo a received variable where the
attacker's deconstructions reach it: the receiver of an earlier draft of this model sent back
`<'ack', sign(n, sk)>`, and the registry check that every such variable holds a name failed.
-/

namespace Tamalean.Test.Sources.SignatureSource

tamarin_theory_file "../Spthy/spthy/signed_reveal.spthy"

namespace SignedReveal

open Tamalean.Core Tamalean.Core.InvariantCover

-- the sources derived from the model's registry, with the anchored heads `pk` and `sign`
derived_families registry [Register_key, Register_shared, Send, Receive]
  ([Fun.pk, Fun.sign] : List Fun)

/-- The sources derived for the model, with the anchored heads `pk` and `sign`. -/
abbrev derived : List (SourceRefinement registry) :=
  RegistrySources.derivedDefaultSourcesStructural registry axioms
    [Register_key, Register_shared, Send, Receive] ([Fun.pk, Fun.sign] : List Fun) rfl
    registry_sourcesCheck

/-- `derived_families` registered them as the model's default. -/
example : (DefaultSources.sources : List (SourceRefinement registry)) = derived := rfl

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

/-- The signature source: `KU` of `sign(?0, ?1)`. -/
def sources : List (SourceRefinement registry) := KeyedOrigin.sources checked

instance : CertifiedSources sources := ⟨KeyedOrigin.sources_sound checked⟩

/-- Over the model's structural carrier the signature source is exact. -/
instance : ExactSources sources :=
  ⟨KeyedOrigin.sources_exact checked (GTheory.constructorStructural_spec _ rfl)⟩

instance : StepRecordingSources sources := ⟨KeyedOrigin.sources_recordsSteps checked⟩

instance : DestructorFreeSources sources := ⟨KeyedOrigin.sources_keepsNoDestructor checked⟩

/-! ## The model's sources -/

/-- The model's sources: the signature source, then the derived ones. -/
instance : DefaultSources registry := ⟨sources ++ derived⟩

/-- Their patterns: the signature source's, then the derived ones, among them the anchored
schema for `KD` of the signed message. -/
example : (sources ++ derived).map (toString ·.pattern) =
    ["KU(sign(?0, ?1))", "KU(pk(?0))", "KU(sign(?0, ?1))", "KD(pk(?0))",
     "KD(sign(pair(?4, senc(?5, ?3)), ?1))", "KU(sign(?0, ?1))", "KU(pk(?0))", "KU(senc(?0, ?1))",
     "KU(pair(?0, ?1))", "KU(?0)", "KD(?0)"] := by decide +kernel

example : CertifiedSources (sources ++ derived) := inferInstance
example : ExactSources (sources ++ derived) := inferInstance
example : StepRecordingSources (sources ++ derived) := inferInstance
example : DestructorFreeSources (sources ++ derived) := inferInstance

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
