import Tamalean.Examples.Xor.Carrier
import Tamalean.Theories.Xor.Exposure
import Tamalean.Theories.Xor.Extraction
import Tamalean.Core.Proof.Invariants.ExposureGraphSound

/-!
# LAK06's carrier, for the generic exposure analysis

`Tamalean.Engine.Proof.Invariants.ExposureCover` derives where an honest fresh name can reach the attacker from
the rules alone, given which argument positions expose (`OpenTable`) and one law of the
carrier (`ExposureLaw`: normalization never invents exposure).  For this model's carrier —
Tamarin's xor theory with the two pair projections — both are generic: the table is
`theoryOpen`, read off the theory and the destructor equations (both arguments of `xor`, both
arguments of `pair`), and the law is `Tamalean.Theories.Xor.exposureLaw_withDestructors`, which
holds for xor with any destructors.  Every other position is closed; in particular `h` hides
its argument, which is why the key `~k`, output only under `h`, stays secret.

Nothing here is a proof about the protocol: the model supplies the analysis's result as data,
checked by `decide`, and registers the resulting source as its default.

The analysis's cases cover, and say only that an output exposes the name.  In front of them the
source has the cases extracted from the outputs of the step that generated the name
(`TheoryExtraction.ownOutputCases`, with xor's moves `Xor.cancelMoves`): they record how the
attacker gets the name out of the output, for the trace `certify` builds from a leaf.  The
reader's challenge is its own output, and the tag's nonce is projected out of the tag's reply.
-/

namespace Tamalean.Examples.Xor.LAK06.ExposureLaw

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.TheoryExtraction
open Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

/-- The open positions, read off the theory and the destructor equations: both arguments of
`xor` (`zero` has none), and the positions `fst(pair(x, y)) = x` and `snd(pair(x, y)) = y`
project through. -/
def xorOpen : OpenTable protocolSig := theoryOpen xorR destructors

/-- **The carrier's exposure law**, the xor theory's (`Xor.exposureLaw_withDestructors`). -/
theorem law : ExposureLaw registry.theory xorOpen :=
  Tamalean.Theories.Xor.exposureLaw_withDestructors (Sig := protocolSig) Fun.xor Fun.zero
    destructors _ _

theorem consts : ConstsFixed registry.theory :=
  fun c => registry.theory.atomsFixed.2 c

theorem payload : registry.freshPayloadCheck = true := by decide

/-- The model has no union symbol: no rule takes a union apart. -/
theorem noUnion : UnionExposure registry.theory xorOpen [] := unionExposure_nil _ _

/-- **The analysis for this model**, computed once: per rule consuming a fresh name, the
outputs through which the attacker can learn that name.  The key `~k` drawn by `setup` has
**none**: every honest output carries it under `h`.  The reader's challenge `~r0` is its own
output, and the tag's nonce `~r1` the first component of the tag's reply.  Checked against the
analysis by `decide` (`table_valid`), like Tamarin's precomputed sources. -/
def table : List (ExposureEntry protocolSig) :=
  let mv (i : Nat) : protocolSig.GTermPattern := .metaVar ⟨i⟩
  [⟨setup, []⟩,
   ⟨initiatereader, [(initiatereader, mv 1, ⟨1⟩)]⟩,
   ⟨tag1, [(tag1, .func Fun.pair [mv 1, .func Fun.h [.func Fun.xor [.func Fun.xor [mv 2, mv 1],
      mv 0]]], ⟨1⟩)]⟩]

theorem table_valid :
    table.all (entryValid registry.theory.argwise xorOpen [] registry.rules) = true := by
  decide

/-- **The exposure source** for this model: every `KU` query, refined when its term is an
honest fresh name, by the cases extracted from its step's outputs and then the analysis's. -/
def source : SourceRefinement registry :=
  (tableSources registry xorOpen law noUnion consts payload registry_frFromFresh table
    table_valid).withCases
    (ownOutputCasesKU registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor))

theorem source_sound : source.Sound :=
  (tableSources_sound registry xorOpen law noUnion consts payload registry_frFromFresh table
    table_valid).withCases _

/-- The default sources for LAK06's registry: the exposure source, which matches every `KU`
fact. -/
instance : DefaultSources registry := ⟨[source]⟩

instance : CertifiedSources [source] := ⟨by simp only [List.mem_singleton, forall_eq]; exact source_sound⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for LAK06's registry**: the exposure analysis as a graph source of `KU`
actions, whose collapsing symbols are those the carrier does not normalize argument-wise (`xor`
and the projections), with the extraction from the name's own outputs in front
(`TheoryExtraction.ownOutputGraphCasesKU`), as the source above has. -/
def graphSources : List (GraphSource protocolSig) :=
  [(Exposure.graphSource registry (fun f => !registry.theory.argwise f) table).withCases
    (ownOutputGraphCasesKU registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor))]

open Tamalean.Core.Refutation.Checker in
/-- The graph sources are `certify_all_traces`'s, in place of the default sources. -/
instance : DefaultGraphSources registry := ⟨graphSources, []⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources' certificate**: the analysis is an invariant of the model's rules, and
the cases in front of its own need none. -/
instance : CertifiedGraphSources registry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_singleton, forall_eq]
    intro _ hv hn
    exact GraphSource.ExtendsOn.withCases (Exposure.graphSource_extendsOn registry xorOpen law
      noUnion consts payload registry_frFromFresh
      (Exposure.collapseLaw_of_argwise (collapse := fun f => !registry.theory.argwise f) _
        fun f hf => by simpa using hf) table_valid (fun _ => True)) _ hv hn⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for the traces the model's criteria keep**, which `certify` reads: the
same, without the construction of `⊕` at the goal, which normal construction rules out there of a
name. -/
def graphSourcesUnderCriteria : List (GraphSource protocolSig) :=
  [(Exposure.graphSource registry (fun _ => false) table).withCases
    (ownOutputGraphCasesKU registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor))]

open Tamalean.Core.Refutation.Checker in
instance : DefaultGraphSourcesUnderCriteria registry := ⟨graphSourcesUnderCriteria, []⟩

/-- **The model's criteria have normal construction**, for the theory's symbols. -/
theorem normalConstruction_of_nonRedundant (dt : GDetailedTrace protocolSig)
    (h : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    normalConstructionCriterion registryNormalConstruction.inT dt :=
  (Builtin.nonRedundant_iff_commutative.mp h).1

open Tamalean.Core.Refutation.Checker in
/-- **Their certificate over the traces the criteria keep**, from the certificate above: the
construction left out is at a symbol of the theory (`stepsAreTheoryConstructions`, decided). -/
instance : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    graphSourcesUnderCriteria :=
  ⟨by
    simp only [graphSourcesUnderCriteria, List.mem_singleton, forall_eq]
    intro _ hv hn
    exact GraphSource.ExtendsOn.withCases (Exposure.graphSource_optimized_extendsOn registry
      xorOpen law noUnion consts payload registry_frFromFresh
      (Exposure.collapseLaw_of_argwise (collapse := fun f => !registry.theory.argwise f) _
        fun f hf => by simpa using hf) table_valid (by decide +kernel) _
      normalConstruction_of_nonRedundant) _ hv hn⟩

end Tamalean.Examples.Xor.LAK06.ExposureLaw
