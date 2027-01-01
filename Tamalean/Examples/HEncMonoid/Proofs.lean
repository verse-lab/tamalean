module

public import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Examples.HEncMonoid.Model

/-!
# The lemmas of `henc_tally.spthy`, modulo the theory

The model has the built-in redundancy criteria (`hdec`'s rule extracts the plaintext), and
`certify` proves the three lemmas.  Under the criteria `hdec`'s deconstruction is admitted only
where its rule fires, so the search drops the chains that decrypt a public key or a name.

`tally_integrity`: the search binds the tally's ballots to the two cast ciphertexts, and the
normal form of `hdec(hadd(henc(~v1, pk(~k)), henc(~v2, pk(~k))), ~k)` is `padd(~v1, ~v2)`.  It
says what the tally computes from two ballots cast under its key; a tally of a ballot the attacker
posts is outside its premise.

`vote_counted`: the search binds the tally's first ballot to the cast one and splits
`hdec(hadd(c2, henc(~v, pk(~s))), ~s) = pzero` on `hdec`'s variants.  Where the rule fires, the sum
equals `henc(pzero, pk(~s))`, and it keeps `~v` in a plaintext, where `pzero` has no name: neither
sum cancels (`sumAtomClash`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

open HEncTally

/-- **`lemma tally_executable: exists-trace`**:

    Ex pkT c1 c2 t v1 v2 #i #j #k.
      Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v1, c1) @ #j & Cast(pkT, v2, c2) @ #k
        & not (v1 = v2)
-/
theorem tally_executable : Lemmas.tally_executable := by
  certify

/-- **`lemma tally_integrity`**:

    All pkT c1 c2 t v1 v2 #i #j #k.
      Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v1, c1) @ #j & Cast(pkT, v2, c2) @ #k
        ==> t = padd(v1, v2)
-/
theorem tally_integrity : Lemmas.tally_integrity := by
  certify

/-- **`lemma vote_counted`**:

    All pkT c1 c2 t v #i #j. Tally(pkT, c1, c2, t) @ #i & Cast(pkT, v, c1) @ #j
      ==> not (t = pzero)
-/
theorem vote_counted : Lemmas.vote_counted := by
  certify

/-- info: 'Tamalean.Examples.HEncMonoid.tally_executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_executable

/-- info: 'Tamalean.Examples.HEncMonoid.tally_integrity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_integrity

/-- info: 'Tamalean.Examples.HEncMonoid.vote_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vote_counted

end Tamalean.Examples.HEncMonoid
