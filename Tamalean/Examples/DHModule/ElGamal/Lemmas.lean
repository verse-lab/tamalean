module

public import Tamalean.Examples.DHModule.ElGamal.Model
meta import Tamalean.Examples.DHModule.ElGamal.Model

/-!
# ElGamal: the honest run and the attack on `secrecyA`

Both lemmas are settled by traces that `witness` replays in the kernel, modulo the module.

* `executable`: Bob encrypts for Alice, the attacker relays both messages, and Alice decrypts
  `'g'^(m + ska * y) * ('g'^y)^-ska`, which is `'g'^m`, the message Bob sent.
* `secrecyA` is false, as Tamarin finds: Bob is not authenticated, so the attacker sends Alice
  `<B, 'g'^'r'>` and `'g'^'t'` for public `'r'` and `'t'`, and computes what she decrypts,
  `'g'^'t' * pkA^-'r'`, from her public key.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.DHModule.ElGamalCase.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DHModule.ElGamalCase.ElGamal

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry.theory.normTerm

def A : Term := .const "A"
def B : Term := .const "B"
def g : Term := .const "g"
def ska : Term := .fresh 0
def y : Term := .fresh 1
def m : Term := .fresh 2
def exp (a b : Term) : Term := .func .exp [a, b]
def mult (a b : Term) : Term := .func .mult [a, b]
def add (a b : Term) : Term := .func .add [a, b]
def neg (a : Term) : Term := .func .neg [a]
def gmult (a b : Term) : Term := .func .gmult [a, b]
def pair (a b : Term) : Term := .func .pair [a, b]

namespace Run

def c1 : Term := pair B (exp g y)
def c2 : Term := N (gmult (exp g m) (exp (exp g ska) y))

/-- **The honest run**, each message relayed by the attacker. -/
def run : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [ska]), ("GenKey", [ska, A]),
   ("fr", [y]), ("fr", [m]), ("BobEncrypts", [A, ska, y, m, B]),
   ("irecv", [c1]), ("coerce", [c1]), ("isend", [c1]),
   ("irecv", [c2]), ("coerce", [c2]), ("isend", [c2]),
   ("AliceReceives", [A, ska, B, y, N (add m (mult ska y))])]

end Run

/-- **`lemma executable: exists-trace`**:
    Ex Gm A B #i #j. BobSent(B, A, Gm)@i & ReceivedA(A, B, Gm)@j & not (Ex #l X. Compromised(X)@l)
-/
theorem executable : Lemmas.executable := by
  witness Run.run

namespace Attack

def r : Term := .const "r"
def t : Term := .const "t"
def pk : Term := exp g ska
def c1 : Term := pair B (exp g r)
def c2 : Term := exp g t
def mask : Term := N (exp pk (neg r))
/-- What Alice decrypts: `'g'^('t' - 'r' * ~ska)`, which the attacker computes from her key. -/
def msg : Term := N (gmult c2 mask)

/-- **The attack**: the attacker's ciphertext, and the knowledge of what Alice decrypts. -/
def attack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [ska]), ("GenKey", [ska, A]),
   ("pub", [g]), ("pub", [r]), ("pub", [t]), ("pub", [B]),
   ("ku_exp", [g, r]), ("ku_pair", [B, exp g r]), ("isend", [c1]),
   ("ku_exp", [g, t]), ("isend", [c2]),
   ("AliceReceives", [A, ska, B, r, t]),
   ("irecv", [pk]), ("coerce", [pk]), ("ku_neg", [r]), ("ku_exp", [pk, neg r]),
   ("ku_gmult", [c2, mask]), ("isend", [msg])]

end Attack

/-- **`lemma secrecyA` is false**:
    All Gm A B #i. ReceivedA(A, B, Gm)@i & not (Ex #l. Compromised(A)@l) ==> not (Ex #k. K(Gm)@k)
-/
theorem secrecyA_falsified : ¬ Lemmas.secrecyA := by
  witness Attack.attack

/-- info: 'Tamalean.Examples.DHModule.ElGamalCase.Proofs.executable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms executable

/-- info: 'Tamalean.Examples.DHModule.ElGamalCase.Proofs.secrecyA_falsified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms secrecyA_falsified

end Tamalean.Examples.DHModule.ElGamalCase.Proofs
