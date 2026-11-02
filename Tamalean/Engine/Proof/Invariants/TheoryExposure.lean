module

import Tamalean.Engine.Theory.LayerAtoms
public import Tamalean.Engine.Proof.Invariants.InvariantCover
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# The open table of a theory with destructors

`theoryOpen`: every argument position of a symbol of a certified theory, and every position on a
destructor rule's way to its result (`DestructorRules.openPositions`), the table a model checks its
exposure table against by `decide`.  The proofs about these definitions are in
`TheoryExposureSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.InvariantCover

variable {Sig : GProtocolSignature}

/-! ## Destructor paths -/

section Paths

variable {TSig : GTermSignature}

/-- The positions through which some destructor rule reaches its result. -/
def _root_.Tamalean.Core.DestructorRules.openPositions (D : DestructorRules TSig) :
    List (TSig.FunSym × Nat × Nat) :=
  D.rules.flatMap ruleOpenPositions

end Paths

/-! ## The law -/

section Law

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)

/-- **The open table of a theory with destructors**: every argument position of a symbol of
`R`, and every position on a destructor rule's way to its result. -/
def theoryOpen : OpenTable Sig := fun f i k =>
  !R.isOpaque f || D.openPositions.contains (f, i, k)

end Law

end Tamalean.Core.Exposure
