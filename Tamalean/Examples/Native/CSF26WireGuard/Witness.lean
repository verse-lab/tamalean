module

public import Tamalean.Examples.Native.CSF26WireGuard.Model
meta import Tamalean.Examples.Native.CSF26WireGuard.Model

/-! The two exists-trace lemmas of `wireguard_csf26.spthy` by honest runs written out by hand
(`witness`), where `certify` finds no trace (scratch).  Each message is relayed by the attacker's
`irecv`, `coerce` and `isend`. -/

public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard.Witnesses

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.CSF26WireGuard.WireGuard

abbrev Term := protocolSig.GTerm

/-- The registry's normalizer. -/
abbrev nrm : Term → Term := registry.theory.normTerm

private def c (s : String) : Term := .const s
private def p (a b : Term) : Term := .func Fun.pair [a, b]
private def tup : List Term → Term
  | [] => c ""
  | [a] => a
  | a :: as => p a (tup as)
private def h (a : Term) : Term := .func Fun.h [a]
private def aead (k m a : Term) : Term := .func Fun.aead [k, m, a]
private def exp (a b : Term) : Term := .func Fun.exp [a, b]
private def g : Term := c "g"

/-- One handshake of the initiator with the long-term key `ltkI` and the responder with `ltkR`,
on the pairings `idI` and `idR`, whose states before it are `stI` and `stR`: the steps, and the
states after it. -/
private def session (ltkI ltkR psk idI idR stI stR sidI ekI surr ekR sidR : Term) :
    List (String × List Term) × Term × Term :=
  let pkI := exp g ltkI
  let pkR := exp g ltkR
  let sisr := nrm (exp pkR ltkI)
  let pekI := exp g ekI
  let pekR := exp g ekR
  let eisr := nrm (exp pkR ekI)
  -- the initiator's first message
  let cii := h (c "noise")
  let hii := h (tup [cii, c "id", pkR, pekI])
  let ci0 := h (tup [cii, pekI, c "1"])
  let ci1 := h (tup [ci0, eisr, c "1"])
  let ki1 := h (tup [ci0, eisr, c "2"])
  let astat := aead ki1 (p pkI surr) hii
  let hi0 := h (p hii astat)
  let ci2 := h (tup [ci1, sisr, c "1"])
  let ki2 := h (tup [ci1, sisr, c "2"])
  let ats := aead ki2 (c "ts") hi0
  let hi1 := h (p hi0 ats)
  let m1 := tup [c "1", sidI, pekI, astat, ats, c "mac1", c "mac2"]
  -- the responder's answer
  let eier := nrm (exp pekI ekR)
  let sier := nrm (exp pkI ekR)
  let cr3 := h (tup [ci2, pekR, c "1"])
  let hr2 := h (p hi1 pekR)
  let cr4 := h (tup [cr3, eier, c "1"])
  let cr5 := h (tup [cr4, sier, c "1"])
  let cr6 := h (tup [cr5, psk, c "1"])
  let hrt := h (tup [cr5, psk, c "2"])
  let kr6 := h (tup [cr5, psk, c "3"])
  let hr3 := h (p hr2 hrt)
  let aempt := aead kr6 (c "e") hr3
  let m2 := tup [c "2", sidI, sidR, pekR, aempt, c "mac1", c "mac2"]
  -- the initiator's first transport message
  let data := aead cr6 (c "message") (c "0")
  let mtr := tup [c "4", sidR, data]
  let relay (m : Term) : List (String × List Term) :=
    [("irecv", [m]), ("coerce", [m]), ("isend", [m])]
  ([("fr", [sidI]), ("fr", [ekI]), ("fr", [surr]),
    ("Handshake_Init", [idI, stI, psk, ltkI, pkR, sisr, sidI, ekI, surr, c "ts", c "mac1",
      c "mac2"])] ++ relay m1 ++
   [("fr", [ekR]), ("fr", [sidR]),
    ("Handshake_Resp", [idR, stR, psk, ltkR, pkI, sisr, ekR, sidR, sidI, pekI, surr, c "ts",
      c "mac1", c "mac2"])] ++ relay m2 ++
   [("Handshake_Complete", [idI, sidI, ekI, ci2, ki2, hi1, psk, ltkI, pkR, sisr, sidR, pekR,
      c "mac1", c "mac2"])] ++ relay mtr ++
   [("R_ConfirmedTransportMessage", [idR, sidR, pekI, pekR, cr6, psk, ltkR, pkI, sisr, sidR,
      data])],
   tup [c "transport", sidI, cr6], tup [c "transport", sidR, cr6])

private def ltkA : Term := .fresh 0
private def ltkB : Term := .fresh 1
private def psk : Term := .fresh 2
private def idI : Term := .fresh 3
private def idR : Term := .fresh 4

/-- The set-up: both agents' keys, the pre-shared key, and the two pairings. -/
private def setup : List (String × List Term) :=
  [("fr", [ltkA]), ("AgentKeyGen", [ltkA]), ("fr", [ltkB]), ("AgentKeyGen", [ltkB]),
   ("fr", [psk]), ("PSKKeyGen", [psk]),
   ("fr", [idI]), ("AddPublicKey", [ltkA, ltkB, psk, idI]),
   ("fr", [idR]), ("AddPublicKey", [ltkB, ltkA, psk, idR])]

private def first :=
  session ltkA ltkB psk idI idR (c "no_message_state") (c "no_message_state")
    (.fresh 5) (.fresh 6) (.fresh 7) (.fresh 8) (.fresh 9)

private def second :=
  session ltkA ltkB psk idI idR first.2.1 first.2.2
    (.fresh 10) (.fresh 11) (.fresh 12) (.fresh 13) (.fresh 14)

/-- **One honest session.** -/
def oneRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry (setup ++ first.1)

/-- **Two honest sessions** between the same two agents, the second after the first. -/
def twoRuns : List (Witness.StepD protocolSig) :=
  Witness.ofNamed registry (setup ++ first.1 ++ second.1)

theorem exists_session : Lemmas.exists_session := by
  witness oneRun

/-- Through the model's bridge by hand: `witness` runs a compiled check of the run first, for its
error message, and on this run that check, interpreted, spends the elaboration's budget. -/
theorem exists_two_sessions : Lemmas.exists_two_sessions :=
  (model_sat_iff (by decide +kernel) (by decide +kernel)).mpr
    (Witness.sat_of_check (w := twoRuns) (by decide +kernel))

end Tamalean.Examples.Native.CSF26WireGuard.Witnesses
