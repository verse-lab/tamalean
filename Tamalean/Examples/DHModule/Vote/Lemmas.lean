module

public import Tamalean.Examples.DHModule.Vote.Model
meta import Tamalean.Examples.DHModule.Vote.Model

/-!
# The election: the whole run, and the ballots the tally counts

* `executable`, by the honest election that `witness` replays: two trustees register, both
  voters vote, the tally multiplies the two ballots, each trustee decrypts the product with its
  share, and the published tally `'g'^(v1 + v2)` is the product of the two votes.
* `recorded_as_cast`, by `certify`: the ballot counted for an honest voter is the one it cast, as
  each voter has one slot on the board.
* `tally_correct`, by `certify`: with two honest votes on the board, the published tally is their
  product, whoever the trustees are, honest or not: each trustee decrypts with the share its
  registration's handle binds to the election key.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.DHModule.VoteCase.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DHModule.VoteCase.Vote

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry.theory.normTerm

def g : Term := .const "g"
def T1 : Term := .const "T1"
def T2 : Term := .const "T2"
def V1 : Term := .const "V1"
def V2 : Term := .const "V2"
def s1 : Term := .fresh 0
def s2 : Term := .fresh 1
def eid : Term := .fresh 2
def v1 : Term := .fresh 3
def r1 : Term := .fresh 4
def v2 : Term := .fresh 5
def r2 : Term := .fresh 6
def id1 : Term := .fresh 7
def id2 : Term := .fresh 8
def exp (a b : Term) : Term := .func .exp [a, b]
def gmult (a b : Term) : Term := .func .gmult [a, b]

namespace Run

def pk1 : Term := N (exp g s1)
def pk2 : Term := N (exp g s2)
def pk : Term := N (gmult pk1 pk2)
def c11 : Term := N (exp g r1)
def c12 : Term := N (gmult (exp g v1) (exp pk r1))
def c21 : Term := N (exp g r2)
def c22 : Term := N (gmult (exp g v2) (exp pk r2))
def C1 : Term := N (gmult c11 c21)
def C2 : Term := N (gmult c12 c22)
def D1 : Term := N (exp C1 s1)
def D2 : Term := N (exp C1 s2)

/-- **The election**: both trustees register, the election opens, both voters vote, the board's
ballots are multiplied, each trustee decrypts the product with its share, and the tally is
published. -/
def run : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [id1]), ("fr", [s1]), ("Trustee_Register", [id1, s1, T1]),
   ("fr", [id2]), ("fr", [s2]), ("Trustee_Register", [id2, s2, T2]),
   ("fr", [eid]), ("Setup", [T1, id1, pk1, T2, id2, pk2, eid, V1, V2]),
   ("fr", [v1]), ("fr", [r1]), ("Vote", [eid, T1, T2, pk, V1, v1, r1]),
   ("fr", [v2]), ("fr", [r2]), ("Vote", [eid, T1, T2, pk, V2, v2, r2]),
   ("Tally_Aggregate", [eid, V1, c11, c12, V2, c21, c22]),
   ("Trustee_Decrypt", [T1, id1, s1, eid, C1, C2]), ("Trustee_Decrypt", [T2, id2, s2, eid, C1, C2]),
   ("Tally_Publish", [eid, T1, T2, pk, C1, C2, D1, D2])]

end Run

/-- **`lemma executable: exists-trace`**: the whole election, by the honest run.
    Ex eid V1 V2 x1 x2 t #i #j #k. Vote(eid, V1, x1)@i & Vote(eid, V2, x2)@j & Tally(eid, t)@k
      & not (V1 = V2) & t = gmult(x1, x2) & no trustee nor voter corrupted
-/
theorem executable : Lemmas.executable := by
  witness Run.run

/-- **`lemma recorded_as_cast`**:
    All eid V c1 c2 d1 d2 #i #j. Cast(eid, V, c1, c2)@i & Counted(eid, V, d1, d2)@j
      ==> c1 = d1 & c2 = d2
-/
theorem recorded_as_cast : Lemmas.recorded_as_cast := by
  certify 40

/-- **`lemma tally_correct`**:
    All eid V1 V2 x1 x2 t #i #j #k. Vote(eid, V1, x1)@i & Vote(eid, V2, x2)@j & Tally(eid, t)@k
      & not (V1 = V2) ==> t = gmult(x1, x2)
-/
theorem tally_correct : Lemmas.tally_correct := by
  certify 30

/-- info: 'Tamalean.Examples.DHModule.VoteCase.Proofs.executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms executable

/-- info: 'Tamalean.Examples.DHModule.VoteCase.Proofs.recorded_as_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recorded_as_cast

/-- info: 'Tamalean.Examples.DHModule.VoteCase.Proofs.tally_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tally_correct

end Tamalean.Examples.DHModule.VoteCase.Proofs
