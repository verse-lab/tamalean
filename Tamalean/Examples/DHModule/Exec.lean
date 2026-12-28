module

public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model

/-!
# The honest run, and `exec`

`honestRun` is the honest run of the protocol, written out as for the Diffie–Hellman example
(`Examples/DH/Modulo.lean`): two key registrations, both session setups, Alice's share, Bob's
signed response and Alice's signed confirmation, each relayed by the attacker's `irecv`, `coerce`
and `isend`.  Alice computes `('g'^~y)^~x` and Bob `('g'^~x)^~y`; the module identifies the two
(both normalize to `'g'^(~x * ~y)`), so both commits carry the one key and the run satisfies
`exec`.  `witness` has the kernel replay the run and evaluate the formula on it, transports
the result to the statement modulo the model's equations (`ModuloTheory.sat_of_witness`), through
the carrier's faithfulness, and takes it to the textbook attacker by the bridge one way
(`TextbookAttacker.sat_of_moduloSat`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.Exec

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DHModule.Dh

abbrev Term := protocolSig.GTerm

/-- The registry's normalizer. -/
abbrev nrm : Term → Term := registry.theory.normTerm

private def A : Term := .const "A"
private def B : Term := .const "B"
private def g : Term := .const "g"
private def skA : Term := .fresh 0
private def skB : Term := .fresh 1
private def ridA : Term := .fresh 2
private def ridB : Term := .fresh 3
private def x : Term := .fresh 4
private def y : Term := .fresh 5

private def exp (a b : Term) : Term := .func Fun.exp [a, b]
private def mult (a b : Term) : Term := .func Fun.mult [a, b]
private def add (a b : Term) : Term := .func Fun.add [a, b]
private def gmult (a b : Term) : Term := .func Fun.gmult [a, b]
private def sign (m k : Term) : Term := .func Fun.sign [m, k]
private def format (a b c d e : Term) : Term := .func Fun.format [a, b, c, d, e]

/-! ## The key, modulo the model's equations -/

/-- **The two spellings of the key are one term in the model's carrier**:
`('g'^x)^y` and `('g'^y)^x` both normalize to `'g'^(x * y)`. -/
example : nrm (exp (exp g x) y) = nrm (exp (exp g y) x) := by decide +kernel

example : nrm (exp (exp g x) y) = exp g (mult x y) := by decide +kernel

/-- The module's own equation: the product of two shares is the power of the sum. -/
example : nrm (gmult (exp g x) (exp g y)) = exp g (add x y) := by decide +kernel

/-- …which is not the key. -/
example : nrm (gmult (exp g x) (exp g y)) ≠ nrm (exp (exp g x) y) := by decide +kernel

/-! ## The honest run -/

private def gx : Term := exp g x
private def gy : Term := exp g y
private def bobSignature : Term := sign (format (.const "0") B A gx gy) skB
private def aliceSignature : Term := sign (format (.const "1") A B gy gx) skA

/-- **The honest run**, each message relayed by the attacker. -/
def honestRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [skA]), ("Register_key", [skA, A]), ("fr", [skB]), ("Register_key", [skB, B]),
   ("fr", [ridA]), ("Alice_init", [ridA, A, skA, B, skB]),
   ("fr", [ridB]), ("Bob_init", [ridB, B, skB, A, skA]),
   ("fr", [x]), ("Alice_send", [ridA, A, B, skA, skB, x]),
   ("irecv", [gx]), ("coerce", [gx]), ("isend", [gx]),
   ("fr", [y]), ("Bob_recvAndSend", [ridB, B, A, skB, skA, y, gx]),
   ("irecv", [bobSignature]), ("coerce", [bobSignature]), ("isend", [bobSignature]),
   ("Alice_recvAndSend", [ridA, A, B, skA, skB, x, gy]),
   ("irecv", [aliceSignature]), ("coerce", [aliceSignature]), ("isend", [aliceSignature]),
   ("Bob_recv", [ridB, B, A, skB, skA, y, gx])]

/-- **`lemma exec: exists-trace`**, by the honest run:

    Ex #i #j A B k. Commit('R', 'I', <A, B, k>)@i & Commit('I', 'R', <A, B, k>)@j
-/
theorem exec : Lemmas.exec := by
  witness honestRun

end Tamalean.Examples.DHModule.Exec
