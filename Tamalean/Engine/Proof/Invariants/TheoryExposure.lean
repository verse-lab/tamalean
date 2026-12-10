module

import Tamalean.Engine.Theory.LayerAtoms
public import Tamalean.Engine.Proof.Invariants.InvariantCover
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# The open table of a theory with destructors

`theoryOpen`: every argument position of a symbol of a certified theory, and every position on a
destructor rule's way to its result (`DestructorRules.openPositions`), the table a model checks its
exposure table against by `decide`.  `theoryOpenExcept`: the same with some positions of the
theory's symbols closed, where the theory's per-position law (`TopPositionExposure`) allows it,
such as the exponent of Diffie–Hellman's `exp`.  `groundArgwise`: the heads the analysis reads as
argument-wise, the carrier's and the head of a ground equation that the table closes at every
position (`theoryClosed`).  `theoryGraphSource`: the analysis as a graph source over such a
carrier.  The proofs about these definitions are in `TheoryExposureSound.lean`, and those about the
graph source in `ExposureGraphSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.InvariantCover

variable {Sig : GProtocolSignature}

/-! ## Destructor paths -/

section Paths

variable {TSig : GTermSignature}

/-- The positions through which some destructor rule reaches its result, from the rule's head
on: `fst(pair(x, y)) = x` opens the argument of `fst` and the first argument of `pair`.  The head's
position is what makes the exposure law hold per position at the head (`PositionExposureLaw`):
the normal form of `fst(t)` can be a part of `t`. -/
def _root_.Tamalean.Core.DestructorRules.openPositions (D : DestructorRules TSig) :
    List (TSig.FunSym × Nat × Nat) :=
  D.rules.flatMap fun r => match r.rhs with
    | .metaVar x => pathToL x r.head r.args.length 0 r.args
    | _ => []

end Paths

/-! ## The law -/

section Law

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)

/-- **The open table of a theory with destructors**: every argument position of a symbol of
`R`, and every position on a destructor rule's way to its result. -/
def theoryOpen : OpenTable Sig := fun f i k =>
  !R.isOpaque f || D.openPositions.contains (f, i, k)

/-- **The open table of a theory with destructors, with closed positions of the theory's
symbols**: `theoryOpen R D` but for the positions `closed` lists, such as the exponent of
Diffie–Hellman's `exp`.  The theory says which of its positions it may close
(`TopPositionExposure`); `theoryOpen R D` is the table with none closed
(`theoryOpenExcept_nil`). -/
def theoryOpenExcept (closed : List (Sig.FunSym × Nat × Nat)) : OpenTable Sig := fun f i k =>
  (!R.isOpaque f && !closed.contains (f, i, k)) || D.openPositions.contains (f, i, k)

/-- **The heads `theoryOpen R D` closes at every position**: no symbol of `R`, and on no
destructor rule's way to its result. -/
def theoryClosed (f : Sig.FunSym) : Bool :=
  R.isOpaque f && D.openPositions.all fun e => decide (e.1 ≠ f)

/-- **The heads the analysis reads as argument-wise**, with the table `theoryOpen R D`: the heads
`argw` names (the carrier's argument-wise heads), and the head of a ground equation of `D` that
the table closes at every position, such as `verify` of `builtins: signing`.  The carrier is not
argument-wise there (`verify(sign(m, k), m, pk(k))` is `true`), but its normal form exposes no
name either way (`argwiseExposure_groundArgwise`), so the analysis opens none of its positions,
as it opens none of a constructor's. -/
def groundArgwise (argw : Sig.FunSym → Bool) : Sig.FunSym → Bool :=
  fun f => argw f ||
    ((D.ruleFor f).any (fun r => GRewriteRule.publicGround r.rhs) && theoryClosed R D f)

/-- **The per-position exposure law of a theory, at its own symbols**: where `R`'s normalizer
step at a symbol of `R` exposes a name through the open positions of `opn`, an argument at an
open position of the symbol exposes it.  A theory states it once for its table; every carrier
over the theory with a layer of equations whose paths the table opens then has
`PositionExposureLaw` (`positionExposureLaw_withDestructors`).  Every theory with a layer-atom
law has it for a table that opens every position of its symbols
(`topPositionExposure_of_layerAtoms`). -/
def TopPositionExposure (opn : OpenTable Sig) : Prop :=
  ∀ f, R.isOpaque f = false → ∀ (cs : List Sig.GTerm) n, exposes opn n (R.top f cs) = true →
      ∃ j c, cs[j]? = some c ∧ opn f j cs.length = true ∧ exposes opn n c = true

end Law

/-! ## The analysis as a graph source -/

/-- **The exposure analysis as a graph source, over a carrier of a certified theory `R` with a
layer of equations `D`**, from a table of the analysis with the open table `theoryOpen R D` and
the heads `groundArgwise` reads as argument-wise: at `KU(?0)` of a name a protocol rule drew, a
step that can log the name and an output of the rule's entry before it.  The steps are the
`coerce`s and the constructions of the symbols the analysis does not read as argument-wise, the
theory's and the heads of the model's destructor equations: the carrier may collapse their
applications to names (Diffie–Hellman's `inv(inv(~n)) = ~n`), and no other.  Its certificate over
every trace is `graphSource_extendsOn_theoryOpen` (`ExposureGraphSound.lean`), from the theory's
layer-atom law. -/
def theoryGraphSource (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) : Refutation.Checker.GraphSource Sig :=
  graphSource registry (fun f => !groundArgwise R D registry.theory.argwise f) table

end Tamalean.Core.Exposure
