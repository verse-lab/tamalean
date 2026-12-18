module

public import Tamalean.Examples.HEncGroup.Model
meta import Tamalean.Examples.HEncGroup.Model

/-!
# The lemmas of `henc_group_tally.spthy`, modulo the builtin

The model has its table's exempt slice of the redundancy criteria.  The exists-trace lemmas are
proved by traces, and `tally_integrity` over every trace.

Both traces are written by hand and checked by `witness`.  For `tally_executable`, `certify`'s
search follows the attacker's knowledge of a ballot into chains through the theory's
deconstructions before it tries the ballot's own output, and runs out of fuel: the exempt slice cuts
none of those chains.
For `vote_cancelled`, it splits the tally's equation `hdec(hadd(c2, henc(~v, hpk(~s))), ~s) = pzero`
on `hdec`'s table of variants, and reaches `hadd(c2, henc(~v, hpk(~s))) = hzero` with `c2` open:
the carrier records no group at `hadd`, whose sum merges the ciphertexts under one key, so the
search never makes `c2` the inverse ballot.

`tally_integrity` needs no step by hand, as over the monoid.  `vote_secrecy` is not proved here.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncGroup

open Tamalean.Metatheory Tamalean.Engine HEncGroupTally

abbrev Term := HEncGroupTally.protocolSig.GTerm

/-- **The honest run**: a tallier's setup, two votes cast under its key, each ballot relayed by the
attacker, and the tally of the two. -/
def honestRun : List (Witness.StepD HEncGroupTally.protocolSig) := Witness.ofNamed registry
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
  pkT : Term := .func Fun.hpk [sk]
  ballot₁ : Term := .func Fun.henc [v₁, pkT]
  ballot₂ : Term := .func Fun.henc [v₂, pkT]

/-- **The cancellation**: a vote cast under the tallier's key, its ballot relayed by the attacker
together with the ballot's inverse, and the tally of the two, which decrypts `hzero` to
`pzero`. -/
def cancelRun : List (Witness.StepD HEncGroupTally.protocolSig) := Witness.ofNamed registry
  [("fr", [sk]), ("Setup_Tallier", [sk]),
   ("fr", [v]), ("Cast_Vote", [pkT, v]),
   ("irecv", [ballot]), ("coerce", [ballot]), ("isend", [ballot]),
   ("ku_hneg", [ballot]), ("isend", [inverse]),
   ("Tally", [sk, ballot, inverse])]
where
  sk : Term := .fresh 0
  v : Term := .fresh 1
  pkT : Term := .func Fun.hpk [sk]
  ballot : Term := .func Fun.henc [v, pkT]
  inverse : Term := .func Fun.hneg [ballot]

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

/-- **`lemma vote_cancelled: exists-trace`**, by the cancellation:

    Ex pkT c1 c2 v #i #j. Tally(pkT, c1, c2, pzero) @ #i & Cast(pkT, v, c1) @ #j
-/
theorem vote_cancelled : Lemmas.vote_cancelled := by
  witness cancelRun

/-- info: 'Tamalean.Examples.HEncGroup.tally_executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_executable

/-- info: 'Tamalean.Examples.HEncGroup.tally_integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_integrity

/-- info: 'Tamalean.Examples.HEncGroup.vote_cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_cancelled

end Tamalean.Examples.HEncGroup
