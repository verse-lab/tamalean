module

public import Tamalean.Examples.Minimal.ExampleTraces
meta import Tamalean.Examples.Minimal.ExampleTraces

/-!
# The redundancy criteria, decided on a witness

`Witness.nonRedundantB` (`Tamalean/Engine/Search/SolvedForm.lean`) decides the built-in redundancy
criteria on a witness, with the data read off a model's criteria: pairing, fresh names, the
merges, and deconstruction before construction.  On MinimalPSK, whose criteria include all four:

* the happy path passes, and so its trace is one the model's criteria keep
  (`Builtin.nonRedundant_of_checkerData`);
* a repeated derivation, a coerced pair, a `KD` of a public name and a construction after a
  deconstruction are rejected, each a trace of the model, and `Witness.redundancy?` names the
  step.

`certify` runs the check, in the kernel, on an attack it builds for a lemma stated over
non-redundant traces (`Tamalean/Test/Search/AttackExtraction.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NonRedundantWitness

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Witness Tamalean.Engine.Witness
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.ExampleTraces.HappyPath

/-- MinimalPSK's criteria, as the frontend declares them, and the data read off them. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData protocolSig := criteria.checkerData

example : D.transparent = [(Fun.pair, 2)] ∧ D.freshNames = true ∧ D.kuUnique = true ∧
    D.kdUnique = true ∧ D.kdBeforeKu = true := by decide +kernel

private def A : Term := .const "A"
private def B : Term := .const "B"
private def one : Term := .const "1"
private def psk : Term := .fresh 0
private def n : Term := .fresh 3
private def payload : Term := pairT one n
private def m1 : Term := sencT payload psk

/-! ## A witness that passes -/

/-- The happy path passes the criteria, so its trace is one the model's criteria keep. -/
example : nonRedundantB registry D happyRun = true := by decide +kernel

example : criteria.NonRedundant (traceOfD registry happyRun) :=
  Builtin.nonRedundant_of_nonRedundantB (D := D) rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel)

/-! ## Witnesses that are rejected -/

/-- A repeated derivation: `pub` of one name twice. -/
private def twice : List (StepD protocolSig) :=
  Witness.ofNamed registry [("pub", [one]), ("pub", [one])]

example : (replayD registry twice).isSome = true := by decide +kernel
example : nonRedundantB registry D twice = false := by decide +kernel
example : redundancy? registry D twice =
    some "step 1 (pub) derives KU($1), which step 0 (pub) concluded" := by decide +kernel

/-- The first message is sent and its key revealed; the attacker learns the key, receives the
message and decrypts it: he has `KD(<'1', ~n>)`. -/
private def decrypted : List (StepD protocolSig) :=
  happyRun.take 4 ++ (happyRun.drop 6).take 2 ++ Witness.ofNamed registry
    [("revealPsk", [A, B, psk]), ("irecv", [psk]), ("coerce", [psk]),
     ("irecv", [m1]), ("kd_sdec", [payload, psk])]

example : (replayD registry decrypted).isSome = true := by decide +kernel
example : nonRedundantB registry D decrypted = true := by decide +kernel

/-- A coerced pair. -/
private def coercedPair : List (StepD protocolSig) :=
  decrypted ++ Witness.ofNamed registry [("coerce", [payload])]

example : (replayD registry coercedPair).isSome = true := by decide +kernel
example : nonRedundantB registry D coercedPair = false := by decide +kernel
example : redundancy? registry D coercedPair =
    some "step 11 (coerce) coerces a transparent application: KU(pair($1, ~3))" := by
  decide +kernel

/-- A `KD` of a public name: the first projection of the payload. -/
private def publicKD : List (StepD protocolSig) :=
  decrypted ++ Witness.ofNamed registry [("kd_fst", [one, n])]

example : (replayD registry publicKD).isSome = true := by decide +kernel
example : nonRedundantB registry D publicKD = false := by decide +kernel
example : redundancy? registry D publicKD =
    some "step 11 (kd_fst) concludes KD($1), a term without a fresh name" := by decide +kernel

/-- A construction after a deconstruction: the nonce is projected and coerced, the payload
rebuilt, and the ciphertext, which was received, encrypted again. -/
private def rebuilt : List (StepD protocolSig) :=
  decrypted ++ Witness.ofNamed registry
    [("kd_snd", [one, n]), ("coerce", [n]), ("pub", [one]), ("ku_pair", [one, n]),
     ("ku_senc", [payload, psk])]

example : (replayD registry rebuilt).isSome = true := by decide +kernel
example : nonRedundantB registry D rebuilt = false := by decide +kernel
example : redundancy? registry D rebuilt =
    some "step 15 (ku_senc) concludes KU(senc(pair($1, ~3), ~0)) after step 9 (irecv) concluded \
      KD(senc(pair($1, ~3), ~0)): deconstruction comes before construction" := by decide +kernel

/-- Without the criteria's data nothing but a coerced transparent application is checked, and
there is no transparent head: every witness passes. -/
example : nonRedundantB registry {} rebuilt = true := by decide +kernel

end Tamalean.Test.Redundancy.NonRedundantWitness
