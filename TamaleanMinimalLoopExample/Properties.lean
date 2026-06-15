import TamaleanCore.CertChecker
import TamaleanMinimalLoopExample.Registry

/-!
# LoopChannel: fuel scales with the iteration count

The counter makes the search depth observable.  Backward-chasing the sender
state at sequence number `N` walks the `send` loop `N` times — peeling one `s(·)`
off the counter each step — down to sequence number `0`, where `initSend` and
`genKey` close it by reaching `Setup` (the zeroth iteration).  So the fuel needed
to reach the zeroth iteration is exactly `N + 1`, and `N` fuel is one short.

This is the example where fuel is *meaningful*: it equals the iteration count in
the property.  (Contrast `TamaleanMinimalExample`, whose acyclic rule graph makes
the search depth — and hence the fuel — a small constant.)
-/

namespace TamaleanMinimalLoopExample.Properties

open TamaleanCore TamaleanMinimalLoopExample.Signature TamaleanMinimalLoopExample.Pattern
  TamaleanMinimalLoopExample.Registry

/-- The consequent: a `Setup` happened (the zeroth iteration / session start). -/
def setupReached : GActionPattern protocolSig := .ProtoAction .setup [mv 0, mv 1, mv 2]

/-- The query: the sender's state at sequence number `N`. -/
def senderAt (N : Nat) : GFactPattern protocolSig :=
  .ProtoFact .stSend [mv 0, mv 1, mv 2, seqP N]

-- Reaching the zeroth iteration from sequence number `N` needs exactly `N + 1`
-- fuel: each backward `send` step peels one `s(·)` off the counter, then
-- `initSend`/`genKey` close at the setup.
example : checkFactQuery registry setupReached 1 (senderAt 0) = true := by decide
example : checkFactQuery registry setupReached 2 (senderAt 1) = true := by decide
example : checkFactQuery registry setupReached 4 (senderAt 3) = true := by decide
example : checkFactQuery registry setupReached 6 (senderAt 5) = true := by decide

-- One unit short of `N + 1` does *not* reach the zeroth iteration.
example : checkFactQuery registry setupReached 0 (senderAt 0) = false := by decide
example : checkFactQuery registry setupReached 1 (senderAt 1) = false := by decide
example : checkFactQuery registry setupReached 3 (senderAt 3) = false := by decide
example : checkFactQuery registry setupReached 5 (senderAt 5) = false := by decide

end TamaleanMinimalLoopExample.Properties
