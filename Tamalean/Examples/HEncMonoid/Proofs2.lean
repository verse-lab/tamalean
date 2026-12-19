module

public import Tamalean.Examples.HEncMonoid.Model2
meta import Tamalean.Examples.HEncMonoid.Model2
public import Tamalean.Examples.HEncMonoid.Secrecy2

/-!
# The lemmas of `henc_tally2.spthy`, modulo the theory

The tally publishes the sum it decrypts.  `tally_executable` is proved by the honest run and
`tally_integrity` over every trace, as for `henc_tally.spthy` (`Proofs.lean`).

`vote_secrecy` is proved by a forward invariant (`Secrecy2.lean`).  Its premise makes every tally
sum two ballots cast under the tallier's key and excludes corruption, so that what a tally
publishes is the sum of two votes, which holds no vote alone.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid.HEncTally2

open Tamalean.Metatheory Tamalean.Engine

abbrev Term := protocolSig.GTerm

/-- **The honest run**: a tallier's setup, two votes cast under its key, each ballot relayed by the
attacker, and the tally of the two. -/
def honestRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry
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
      & (All pk c1 c2 t #k. Tally(pk, c1, c2, t) @ #k ==>
           (Ex v1 #j1. Cast(pk, v1, c1) @ #j1) & (Ex v2 #j2. Cast(pk, v2, c2) @ #j2))
      & not (Ex pk #r. Corrupt(pk) @ #r)
      ==> not (Ex #j. K(v) @ #j)
-/
theorem vote_secrecy : Lemmas.vote_secrecy := Secrecy.vote_secrecy

/-- info: 'Tamalean.Examples.HEncMonoid.HEncTally2.tally_executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_executable

/-- info: 'Tamalean.Examples.HEncMonoid.HEncTally2.tally_integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_integrity

/-- info: 'Tamalean.Examples.HEncMonoid.HEncTally2.vote_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_secrecy

end Tamalean.Examples.HEncMonoid.HEncTally2
