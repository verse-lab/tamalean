module

public import Tamalean.Examples.Native.WireGuardAdditive.Oracle
meta import Tamalean.Examples.Native.WireGuardAdditive.Oracle

/-!
# The lemmas of WireGuard over additive Diffie–Hellman that `certify` proves

Each theorem below is a lemma of `wireguard_additive.spthy`, as the reader states it
(`WireGuard.Lemmas`): against the textbook attacker and modulo every equation of the file.
`certify` proves it as it proves the same lemma of WireGuard
(`Examples/Native/WireGuard/Lemmas.lean`): by Tamarin's induction, at WireGuard's fuel, ranked by
WireGuard's oracle (`Oracle.lean`), over the model's raw tables, which the frontend registers.
The kernel checks the plans.

These are the two loop lemmas.  `first_message_exec` is proved by a trace written by hand
(`witness`), as its search for a trace runs out of fuel at WireGuard's fuel.  The model's other
lemmas are not proved here: the sources lemma is proved in `Sources.lean`, one theorem per step
case, and the security lemmas run out of fuel at WireGuard's fuel.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.Native.WireGuardAdditive.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.WireGuardAdditive.WireGuard

/-- **`lemma loop_induction_resp [use_induction, reuse]`**: a responder's step of the transport
loop comes after the responder received the first transport message of its session.  By Tamarin's
induction, as the attribute asks (`certify by_induction`). -/
theorem loop_induction_resp : Lemmas.loop_induction_resp := by
  certify by_induction 26 ranked_by oracle

/-- **`lemma loop_induction_init [use_induction, reuse]`**: an initiator's step of the transport
loop comes after the initiator sent the first transport message of its session.  By Tamarin's
induction, as the attribute asks (`certify by_induction`). -/
theorem loop_induction_init : Lemmas.loop_induction_init := by
  certify by_induction 26 ranked_by oracle

/-! ## `first_message_exec`, by a trace written by hand -/

namespace Run

abbrev T := protocolSig.GTerm

def pub (s : String) : T := .const s
def ex (b e : T) : T := .func Fun.exp [b, e]
def kdf1 (a b : T) : T := .func Fun.kdf1 [a, b]
def kdf2 (a b : T) : T := .func Fun.kdf2 [a, b]
def h (a b : T) : T := .func Fun.h [a, b]
def aead (k n p a : T) : T := .func Fun.aead [k, n, p, a]

-- the long-term keys of `$A` and `$B`, the session ids, the ephemeral keys and the four MACs
def kA : T := .fresh 0
def kB : T := .fresh 1
def sidI : T := .fresh 2
def sidR : T := .fresh 3
def ekI : T := .fresh 4
def ekR : T := .fresh 5
def mac1 : T := .fresh 6
def mac2 : T := .fresh 7
def mac3 : T := .fresh 8
def mac4 : T := .fresh 9
def pkI : T := ex (pub "g") kA
def pkR : T := ex (pub "g") kB
def epkI : T := ex (pub "g") ekI
def epkR : T := ex (pub "g") ekR
def c0 : T := .func Fun.h_ [pub "i"]
def psk : T := pub "00"

/-- The first message's chaining key `c1`, hash `h2` and ciphertexts, as `Handshake_St_Init_1`
computes them, from the two Diffie–Hellman values `dhE` (`pkR^~ekI`) and `dhS` (`pkR^~kI`); the
responder computes the same from the same values, written the other way round (`epkI^~kR`,
`pkI^~kR`). -/
def c1 : T := kdf1 c0 epkI
def h2 : T := h (h (h c0 (pub "p")) pkR) epkI
def cpk (dhE : T) : T := aead (kdf2 c1 dhE) (pub "0") pkI h2
def cts (dhE dhS : T) : T := aead (kdf2 (kdf1 c1 dhE) dhS) (pub "0") (pub "t") (h h2 (cpk dhE))
def c3 (dhE dhS : T) : T := kdf1 (kdf1 c1 dhE) dhS
def h4 (dhE dhS : T) : T := h (h h2 (cpk dhE)) (cts dhE dhS)
def mI : T := .func Fun.format1
  [pub "1", sidI, epkI, cpk (ex pkR ekI), cts (ex pkR ekI) (ex pkR kA), mac1, mac2]

/-- The initiator's and the responder's view of the first message's `c3` and `h4`. -/
def c3I : T := c3 (ex pkR ekI) (ex pkR kA)
def h4I : T := h4 (ex pkR ekI) (ex pkR kA)
def c3R : T := c3 (ex epkI kB) (ex pkI kB)
def h4R : T := h4 (ex epkI kB) (ex pkI kB)

/-- The chaining key `c6` of the second message, from `c3` and its two Diffie–Hellman values. -/
def c6 (c3 ee se : T) : T := kdf1 (kdf1 (kdf1 c3 epkR) ee) se
def c6R : T := c6 c3R (ex epkI ekR) (ex pkI ekR)
def c6I : T := c6 c3I (ex epkR ekI) (ex epkR kA)
def mR : T := .func Fun.format2 [pub "2", sidR, sidI, epkR,
  aead (.func Fun.kdf3 [c6R, psk]) (pub "0") (pub "e") (h (h h4R epkR) (kdf2 c6R psk)), mac3, mac4]
def kIR (c6 : T) : T := .func Fun.kdf1_ [kdf1 c6 psk]
def kRI (c6 : T) : T := .func Fun.kdf2_ [kdf1 c6 psk]
def m4 : T := .func Fun.format4 [pub "4", sidR, pub "0", aead (kIR c6I) (pub "0") (pub "m") (pub "e")]

/-- The attacker passes `x` from an `Out` to an `In`. -/
def fwd (x : T) : List (String × List T) := [("irecv", [x]), ("coerce", [x]), ("isend", [x])]

/-- The attacker sends the public name `x`. -/
def send (x : T) : List (String × List T) := [("pub", [x]), ("isend", [x])]

/-- The parties' parameters: `$A`, `$B`, the prologue and the info. -/
def ab : List T := [pub "A", pub "B", pub "p", pub "i"]

end Run

open Run in
/-- **The honest run of one session**, neither party corrupted: key generation, the setup of both
parties, the two handshake messages and the first transport message, each passed on by the
attacker, and the timestamp and the message the attacker sends. -/
def firstMessageRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry <|
  [("fr", [kA]), ("LtKGen", [kA, pub "A"]), ("fr", [kB]), ("LtKGen", [kB, pub "B"]),
   ("PsKGen", [pub "A", pub "B"]), ("fr", [sidI]), ("InitGen", [sidI, pub "A", pub "B"]),
   ("fr", [sidR]), ("RespGen", [sidR, pub "A", pub "B"])] ++ send (pub "t") ++
  [("TimestampGen", [pub "t"]), ("fr", [mac1]), ("MACGen", [mac1]), ("fr", [mac2]),
   ("MACGen", [mac2]), ("fr", [ekI]),
   ("Handshake_St_Init_1", sidI :: ab ++ [kA, pkR, psk, ekI, pub "t", mac1, mac2])] ++ fwd mI ++
  [("Handshake_St_Resp_1", sidR :: ab ++ [kB, pkI, psk, sidI, epkI, pub "t", mac1, mac2]),
   ("fr", [ekR]), ("fr", [mac3]), ("MACGen", [mac3]), ("fr", [mac4]), ("MACGen", [mac4]),
   ("Handshake_St_Resp_2", sidR :: ab ++ [pkI, kB, epkI, psk, c3R, h4R, sidI, ekR, mac3, mac4])]
  ++ fwd mR ++
  [("Handshake_St_Init_2", sidI :: ab ++ [kA, pkR, ekI, psk, c3I, h4I, sidR, epkR, mac3, mac4])]
  ++ send (pub "m") ++
  [("MessageGen", [pub "m"]),
   ("Send_First_Init", sidI :: ab ++ [sidR, kIR c6I, kRI c6I, pub "m"])] ++ fwd m4 ++
  [("Receive_First_Resp", sidR :: ab ++ [sidI, kIR c6R, kRI c6R, sidR, pub "0", pub "m"])]

/-- **`lemma first_message_exec`**: the transport phase can start, the responder receiving the
initiator's first message, with neither party corrupted.  By the honest run of one session
(`firstMessageRun`), which the kernel replays. -/
theorem first_message_exec : Lemmas.first_message_exec := by
  witness firstMessageRun

end Tamalean.Examples.Native.WireGuardAdditive.Proofs
