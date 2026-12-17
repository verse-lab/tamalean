module

import Tamalean.Engine.Theory.LayerAtoms
public import Tamalean.Engine.Proof.Invariants.InvariantCover
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# The open table of a theory with destructors

`theoryOpen`: every argument position of a symbol of a certified theory, and every position on a
destructor rule's way to its result (`DestructorRules.openPositions`), the table a model checks its
exposure table against by `decide`.  `groundArgwise`: the heads the analysis reads as
argument-wise, the carrier's and the head of a ground equation that the table closes at every
position (`theoryClosed`).  `theoryGraphSource` and `theoryHeadSources`: the analysis as graph
sources over such a carrier, of names and of the terms headed by a protocol symbol.  The proofs
about these definitions are in `TheoryExposureSound.lean`, and those about the graph source in
`ExposureGraphSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Exposure

open Tamalean.Engine Tamalean.Engine.Normalization Tamalean.Engine.InvariantCover

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Destructor paths -/

section Paths

variable {TSig : GTermSignature} [Destructors TSig]

/-- The positions through which some destructor rule reaches its result. -/
def _root_.Tamalean.Engine.DestructorRules.openPositions (D : DestructorRules TSig) :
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

/-- **The heads the analysis reads as argument-wise**, with the table `theoryOpen R D`: the heads
`argw` names (the carrier's argument-wise heads), and the head of a ground equation of `D` that
the table closes at every position, such as `verify` of `builtins: signing`.  The carrier is not
argument-wise there (`verify(sign(m, k), m, pk(k))` is `true`), but its normal form exposes no
name either way (`argwiseExposure_groundArgwise`), so the analysis opens none of its positions,
as it opens none of a constructor's. -/
def groundArgwise (argw : Sig.FunSym → Bool) : Sig.FunSym → Bool :=
  fun f => argw f ||
    ((D.ruleFor f).any (fun r => GRewriteRule.publicGround r.rhs) && theoryClosed R D f)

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
def theoryGraphSource (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) : Refutation.Checker.GraphSource Sig :=
  graphSource registry (fun f => !groundArgwise R D registry.theory.argwise f) table

/-- **The analysis of the terms headed by a protocol symbol as graph sources, over a carrier of a
certified theory `R` with a layer of equations `D`**: one per entry of a table of such symbols
(`headGraphSource`), at `KU(f(?0, …, ?k-1))`, with the same steps at the goal as the source of
names.  Their certificate over every trace is `headGraphSources_extendsOn_theoryNorm`
(`ExposureGraphSound.lean`), from the theory's layer-atom law. -/
def theoryHeadSources (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) : List (Refutation.Checker.GraphSource Sig) :=
  table.map (headGraphSource registry fun f => !groundArgwise R D registry.theory.argwise f)

end Tamalean.Engine.Exposure
