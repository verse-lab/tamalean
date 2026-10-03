import Tamalean.Core.Normalized.Semantics
import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: the happy path

A complete run of the protocol, the witness of `minimal.spthy`'s `executable`.  The smoke
tests of the attacker's `fr` step are in `Tamalean/Examples/Minimal/FrStep.lean`.
-/

-- ============================================================================
-- The happy path: a complete protocol run
-- ============================================================================

/-!
The full protocol execution, with the attacker relaying the two messages
(`irecv → coerce → isend`): key registration, both session setups, the
initiator's send, the responder's receive and reply, and the initiator's
finish.  It is written as a witness (`Witness.StepD`): the rules and their parameters, and
nothing else.  `witness` replays it in the kernel, where the linear facts are consumed
(`Setup_I`, `Fr`, …), the persistent `!Psk` is checked twice but never consumed, and attacker
knowledge (`KD`/`KU`) accumulates persistently.
-/

namespace Tamalean.Examples.Minimal.ExampleTraces.HappyPath

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sidA : Term := .fresh 1
private def sidB : Term := .fresh 2
private def n : Term := .fresh 3
/-- First protocol message: `senc(<$1, n>, psk)`. -/
private def m1 : Term := sencT (pairT (.const "1") n) psk
/-- Second protocol message: `senc(<$2, h(n)>, psk)`. -/
private def m2 : Term := sencT (pairT (.const "2") (hashT n)) psk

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

/-- `minimal.spthy`'s `executable` lemma: `exists-trace "Ex #i. Finish() @ i"`.
The 17-step happy path is the witness (it reaches `Finish` at step 16).  The statement is the
checker's reading of the exists-trace formula, which `witness` proves. -/
theorem executable :
    registry.existsTrace (fun dt => ∃ i, dt.actionAtIdx (GAction.ProtoAction .Finish []) i) :=
  show TraceFormula.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) by
    witness happyRun

end Tamalean.Examples.Minimal.ExampleTraces.HappyPath
