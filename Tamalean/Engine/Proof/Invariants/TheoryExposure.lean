module

import Tamalean.Engine.Theory.LayerAtoms
public import Tamalean.Engine.Proof.Invariants.InvariantCover
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Engine.Theory.GroundLayer

/-!
# The open table of a theory with destructors

`theoryOpen`: every argument position of a symbol of a certified theory, and every position on a
destructor rule's way to its result (`DestructorRules.openPositions`), the table a model checks its
exposure table against by `decide`.  Over ground equations (`RTheory.withGround`), the heads the
analysis reads as argument-wise (`groundArgwise`): the carrier's, and the head of a ground equation
that the table closes at every position (`theoryClosed`).  The proofs about these definitions are
in `TheoryExposureSound.lean`.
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

/-- **The heads `theoryOpen R D` closes at every position**: no symbol of `R`, and on no
destructor rule's way to its result. -/
def theoryClosed (f : Sig.FunSym) : Bool :=
  R.isOpaque f && D.openPositions.all fun e => decide (e.1 ≠ f)

/-- **The heads the analysis reads as argument-wise over ground equations `G`**, with the table
`theoryOpen R D`: the heads `argw` names (the carrier's argument-wise heads), and the head of a
ground equation that the table closes at every position, such as `verify`.  The carrier is not
argument-wise there (`verify(sign(m, k), m, pk(k))` is `true`), but its normal form exposes no
name either way (`argwiseExposure_withGround`), so the analysis opens none of its positions. -/
def groundArgwise (argw : Sig.FunSym → Bool) (G : GroundRules Sig.toGTermSignature) :
    Sig.FunSym → Bool :=
  fun f => argw f || (G.hasRule f && theoryClosed R D f)

end Law

end Tamalean.Core.Exposure
