module

public import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Examples.HEncMonoid.Secrecy

/-!
# The lemmas of `henc_tally.spthy`, modulo the theory

The model has no redundancy criteria (none of the built-in ones covers the theory), so
`tally_executable` is proved by a trace and `tally_integrity` over every trace.

`tally_executable`'s trace is written by hand (`honestRun`) and checked by `witness`: `certify`'s
search follows the attacker's knowledge of a ballot into chains through the theory's
deconstructions before it tries the ballot's own output, and runs out of fuel.

`tally_integrity` needs no step by hand: the search binds the tally's ballots to the two cast
ciphertexts, and the normal form of `hdec(hadd(henc(~v1, pk(~k)), henc(~v2, pk(~k))), ~k)` is
`padd(~v1, ~v2)`.  It says what the tally computes from two ballots cast under its key; a tally
of a ballot the attacker posts is outside its premise.

`vote_secrecy` is proved by a forward invariant (`Secrecy.lean`).  `certify_all_traces` stops at
a leaf where a step of a chain through the theory's deconstructions makes a vote's fresh name a
ciphertext, which the leaf's check does not refute.  The invariant closes the attacker's knowledge
of a vote in Lean's context: every term the attacker knows holds an honest vote only under
encryption with the key of a tallier that is never corrupted.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

open Tamalean.Metatheory Tamalean.Engine HEncTally

abbrev Term := HEncTally.protocolSig.GTerm

/-- **The honest run**: a tallier's setup, two votes cast under its key, each ballot relayed by the
attacker, and the tally of the two. -/
def honestRun : List (Witness.StepD HEncTally.protocolSig) := Witness.ofNamed registry
  [("fr", [sk]), ("Setup_Tallier", [sk]),
   ("fr", [v₁]), ("Cast_Vote", [pkT, v₁]),
   ("irecv", [ballot₁]), ("coerce", [ballot₁]), ("isend", [ballot₁]),
   ("fr", [v₂]), ("Cast_Vote", [pkT, v₂]),
   ("irecv", [ballot₂]), ("coerce", [ballot₂]), ("isend", [ballot₂]),
   ("Tally", [sk, ballot₁, ballot₂])]
where
  sk : Term := .fresh 0
  v₁ : Term := .fresh 1
  v₂ : Term := .fresh 2
  pkT : Term := .func .pk [sk]
  ballot₁ : Term := .func .henc [v₁, pkT]
  ballot₂ : Term := .func .henc [v₂, pkT]

/-- **`lemma tally_executable: exists-trace`**, by the honest run:

    Ex pkT c1 c2 t v1 v2 #i #j #k.
      Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v1, c1) @ #j & Cast(pkT, v2, c2) @ #k
        & not (v1 = v2)
-/
theorem tally_executable : Lemmas.tally_executable := by
  witness honestRun

/-- **`lemma tally_integrity`**, over every trace:

    All pkT c1 c2 t v1 v2 #i #j #k.
      Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v1, c1) @ #j & Cast(pkT, v2, c2) @ #k
        ==> t = padd(v1, v2)
-/
theorem tally_integrity : Lemmas.tally_integrity := by
  certify_all_traces

/-- **`lemma vote_secrecy`**, over every trace:

    All pkT v c #i. Cast(pkT, v, c) @ #i
      ==> (not (Ex #j. K(v) @ #j)) | (Ex #r. Corrupt(pkT) @ #r)
-/
theorem vote_secrecy : Lemmas.vote_secrecy := HEncTally.Secrecy.vote_secrecy

/-- info: 'Tamalean.Examples.HEncMonoid.tally_executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_executable

/-- info: 'Tamalean.Examples.HEncMonoid.tally_integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_integrity

/-- info: 'Tamalean.Examples.HEncMonoid.vote_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_secrecy

end Tamalean.Examples.HEncMonoid
