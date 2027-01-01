module

public import Tamalean.Examples.HEncGroup.Model
meta import Tamalean.Examples.HEncGroup.Model

/-!
# The lemmas of `henc_group_tally.spthy`, modulo the builtin

The model has the built-in redundancy criteria from its table's slices.  The exists-trace lemmas
are proved by traces, and `tally_integrity` over every trace.

Both traces are written by hand and checked by `witness`.  `certify` finds neither.  In both, its
search derives a cast ballot `c` by the deconstruction at `hadd` from a tallier's public key
`hpk(~t)` with the key `hadd(c, hneg(hpk(~t)))`, and derives that key the same way, with one more
`hpk` under `hneg` at each step, until the fuel runs out.  The criteria rule these steps out, as
each key cancels all of the received term, but no pattern of theirs reads the key.

`tally_integrity` needs no step by hand, as over the monoid.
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
