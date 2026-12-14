module

import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Pattern

/-!
# Linear facts

`GFactPattern.isLinear`: a fact pattern whose head is a linear fact, decided structurally.  The
proofs about these definitions are in `LinearitySound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {Sig : GProtocolSignature}

/-- A fact pattern whose head is a linear fact (`In`/`Out`/`Fr`, or a
non-persistent `ProtoFact`).  Decided structurally; persistence is head-only. -/
def GFactPattern.isLinear : GFactPattern Sig → Bool
  | .In _ | .Out _ | .Fr _ => true
  | .KD _ | .KU _ | .K _ => false
  | .ProtoFact s _ => ! Sig.persistent s

end Tamalean.Spec.Syntax
