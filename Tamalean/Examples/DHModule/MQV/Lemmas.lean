module

public import Tamalean.Examples.DHModule.MQV.Model
meta import Tamalean.Examples.DHModule.MQV.Model

/-!
# MQV: the honest run and an unknown key-share attack on `agreementI`

Both lemmas are settled by traces that `witness` replays in the kernel, modulo the module.

* `executable`: Alice initiates with Bob, both keys agree (`keyR`), and the two confirmations
  pass.
* `agreementI` is false: the attacker registers `E` with the key `DH_zero`, whose public key is
  `DH_neutral`, and opens a session with Bob as `E` with the share `Z = X * pkA^mu(X)`, from
  Alice's share `X`.  Bob's key with `E`, `(Z * DH_neutral)^(y + b * mu(Y))`, is Alice's key with
  Bob, so Alice accepts Bob's confirmation and agrees on a key that Bob shares with `E`.  This is
  Kaliski's unknown key-share attack with Eve's random exponent zero, the instance Tamarin finds
  first; the attack with a nonzero exponent needs the inverse of exponents, which the module lacks.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.DHModule.MQVCase.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DHModule.MQVCase.MQV

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry.theory.normTerm

def A : Term := .const "A"
def B : Term := .const "B"
def E : Term := .const "E"
def g : Term := .const "g"
def a : Term := .fresh 0
def b : Term := .fresh 1
def x : Term := .fresh 2
def y : Term := .fresh 3
def mR : Term := .fresh 4
def mI : Term := .fresh 5
def exp (s t : Term) : Term := .func .exp [s, t]
def mult (s t : Term) : Term := .func .mult [s, t]
def add (s t : Term) : Term := .func .add [s, t]
def gmult (s t : Term) : Term := .func .gmult [s, t]
def mu (s : Term) : Term := .func .mu [s]
def pair (s t : Term) : Term := .func .pair [s, t]
def senc (s t : Term) : Term := .func .senc [s, t]
def zero : Term := .func .DH_zero []

/-- The responder's key from the initiator's share `X`, the initiator's public key `pkI`, its
own share's exponent `er` and long-term key `skr`. -/
def keyR (X pkI er skr : Term) : Term :=
  N (exp (gmult X (exp pkI (mu X))) (add er (mult skr (mu (exp g er)))))

namespace Run

def gx : Term := exp g x
def gy : Term := exp g y
def key : Term := keyR gx (exp g a) y b
def cR : Term := N (senc (pair mR (.const "R")) key)
def cI : Term := N (senc (pair mI (.const "I")) key)

/-- **The honest run**, each message relayed by the attacker. -/
def run : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [a]), ("GenKey", [a, A]), ("fr", [b]), ("GenKey", [b, B]),
   ("fr", [x]), ("InitiatorRole", [A, a, B, b, x]),
   ("irecv", [gx]), ("coerce", [gx]), ("isend", [gx]),
   ("fr", [y]), ("fr", [mR]), ("ReceiverRole", [B, b, A, a, x, y, mR]),
   ("irecv", [gy]), ("coerce", [gy]), ("isend", [gy]),
   ("irecv", [cR]), ("coerce", [cR]), ("isend", [cR]),
   ("fr", [mI]), ("InitiatorRole2", [y, A, B, a, x, b, mI, mR]),
   ("irecv", [cI]), ("coerce", [cI]), ("isend", [cI]),
   ("ReceiverRole2", [mI, key, B, A, mR])]

end Run

/-- **`lemma executable: exists-trace`**:
    Ex I R k #i #j. AgreeKeyI(I, R, k)@i & AgreeKeyR(R, I, k)@j & not (Ex #c C. Compromised(C)@c)
-/
theorem executable : Lemmas.executable := by
  witness Run.run

namespace Attack

def gx : Term := exp g x
def ga : Term := exp g a
def gy : Term := exp g y
def mask : Term := N (exp ga (mu gx))
/-- The attacker's share for its own session with Bob: `X · pkA^mu(X)`. -/
def Z : Term := N (gmult gx mask)
def ez : Term := N (add x (mult a (mu gx)))
def key : Term := keyR gx ga y b
def cR : Term := N (senc (pair mR (.const "R")) key)

/-- The attacker registers `E` with the trivial key `DH_zero`, sends Bob `Z` as `E`'s share and
passes Bob's answer to Alice, who agrees with `B` on the key Bob shares with `E`. -/
def attack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [a]), ("GenKey", [a, A]), ("fr", [b]), ("GenKey", [b, B]),
   ("ku_DH_zero", []), ("isend", [zero]), ("GenKeyCompromised", [zero, E]),
   ("fr", [x]), ("InitiatorRole", [A, a, B, b, x]),
   ("irecv", [gx]), ("coerce", [gx]), ("irecv", [ga]), ("coerce", [ga]),
   ("ku_mu", [gx]), ("ku_exp", [ga, mu gx]), ("ku_gmult", [gx, mask]), ("isend", [Z]),
   ("fr", [y]), ("fr", [mR]), ("ReceiverRole", [B, b, E, zero, ez, y, mR]),
   ("irecv", [gy]), ("coerce", [gy]), ("isend", [gy]),
   ("irecv", [cR]), ("coerce", [cR]), ("isend", [cR]),
   ("fr", [mI]), ("InitiatorRole2", [y, A, B, a, x, b, mI, mR])]

end Attack

/-- **`lemma agreementI` is false**:
    All I R k #i. AgreeKeyI(I, R, k)@i & not (Ex #c. Compromised(I)@c)
      & not (Ex #c. Compromised(R)@c) ==> Ex #j. RunningR(R, I, k)@j
-/
theorem agreementI_falsified : ¬ Lemmas.agreementI := by
  witness Attack.attack

/-- info: 'Tamalean.Examples.DHModule.MQVCase.Proofs.executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms executable

/-- info: 'Tamalean.Examples.DHModule.MQVCase.Proofs.agreementI_falsified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms agreementI_falsified

end Tamalean.Examples.DHModule.MQVCase.Proofs
