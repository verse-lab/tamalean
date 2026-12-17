module

public import Tamalean.Metatheory.Normalized.Semantics
public import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Metatheory.Normalized.Semantics
meta import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: the happy path

A complete run of the protocol, written out by hand.  The tests of the witness check, of the
built-in `Fresh` label and of the redundancy criteria run on it
(`Tamalean/Test/Semantics/WitnessChecks.lean`, `FreshLabel.lean`,
`Tamalean/Test/Redundancy/NonRedundantWitness.lean`).  `minimal.spthy`'s `executable` is not
proved by it: `certify` builds a run of its own (`CertifiedProofs.lean`).  The smoke tests of the
attacker's `fr` step are in `Tamalean/Test/Semantics/FrStep.lean`.
-/

@[expose] public section

-- ============================================================================
-- The happy path: a complete protocol run
-- ============================================================================

/-!
The full protocol execution, with the attacker relaying the two messages
(`irecv → coerce → isend`): key registration, both session setups, the
initiator's send, the responder's receive and reply, and the initiator's
finish.  It is written as a witness (`Witness.StepD`): the rules and their parameters, and
nothing else.  The witness check replays it (`Witness.check`, which the tactic `witness` has
the kernel run): the linear facts are consumed (`Setup_I`, `Fr`, …), the persistent `!Psk` is
checked twice but never consumed, and attacker knowledge (`KD`/`KU`) accumulates persistently.
-/

open Tamalean.Spec

namespace Tamalean.Examples.Minimal.ExampleTraces.HappyPath

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

def A : Term := .const "A"
def B : Term := .const "B"
def psk : Term := .fresh 0
def sidA : Term := .fresh 1
def sidB : Term := .fresh 2
def n : Term := .fresh 3
/-- First protocol message: `senc(<$1, n>, psk)`. -/
def m1 : Term := sencT (pairT (.const "1") n) psk
/-- Second protocol message: `senc(<$2, h(n)>, psk)`. -/
def m2 : Term := sencT (pairT (.const "2") (hashT n)) psk

/-- **The seventeen steps**, each a rule of the registry and the values of its parameters. -/
def happyRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [psk]), ("registerPsk", [psk, A, B]),
   ("fr", [sidA]), ("initA", [sidA, A, B, psk]),
   ("fr", [sidB]), ("initB", [sidB, A, B, psk]),
   ("fr", [n]), ("i1Send", [A, sidA, B, psk, n]),
   ("irecv", [m1]), ("coerce", [m1]), ("isend", [m1]),
   ("r1Receive", [B, sidB, A, psk, n]), ("b2Send", [B, sidB, A, psk, n]),
   ("irecv", [m2]), ("coerce", [m2]), ("isend", [m2]),
   ("a2Receive", [A, sidA, B, psk, n])]

/-- The complete run. -/
def happyPath : GDetailedTrace protocolSig := Witness.traceOfD registry happyRun

end Tamalean.Examples.Minimal.ExampleTraces.HappyPath
