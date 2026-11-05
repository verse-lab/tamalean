module

public import Tamalean.Examples.Xor.Carrier
public import Tamalean.Theories.Xor.Exposure
public import Tamalean.Core.Proof.Invariants.ExposureGraphSound
meta import Tamalean.Examples.Xor.Carrier
meta import Tamalean.Theories.Xor.Exposure
meta import Tamalean.Core.Proof.Invariants.ExposureGraphSound
import Tamalean.Theories
meta import Tamalean.Theories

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
checked by `decide`, and registers the resulting graph source as its default over every trace.
For the traces its criteria keep it registers the table entry of `KU` of a fresh name instead
(`freshTable`), Tamarin's precomputed source, whose cases lay out how the attacker gets the name
out of an output: the reader's challenge is its own output, and the tag's nonce is projected out
of the tag's reply.
-/

@[expose] public section

namespace Tamalean.Examples.Xor.LAK06.ExposureLaw

open Tamalean.Core Tamalean.Core.Exposure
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

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for LAK06's registry over every trace**: the exposure analysis as a graph
source of `KU` actions, whose collapsing symbols are those the carrier does not normalize
argument-wise (`xor` and the projections). -/
def graphSources : List (GraphSource protocolSig) :=
  [Exposure.graphSource registry (fun f => !registry.theory.argwise f) table]

open Tamalean.Core.Refutation.Checker in
/-- The graph sources over every trace, which `certify_all_traces` reads. -/
instance : DefaultGraphSources registry := ⟨graphSources⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources' certificate**: the analysis is an invariant of the model's rules. -/
instance : CertifiedGraphSources registry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_singleton, forall_eq]
    exact Exposure.graphSource_extendsOn registry xorOpen law noUnion consts payload
      registry_frFromFresh
      (Exposure.collapseLaw_of_argwise (collapse := fun f => !registry.theory.argwise f) _
        fun f hf => by simpa using hf) table_valid (fun _ => True)⟩

/-! **The source of a fresh name for the traces the model's criteria keep**, Tamarin's
precomputed source of `KU(~t.1)`: the table `freshTable` with the entry of `KU(?0)` for a fresh
name, computed with the model's criteria (normal deduction for xor among them).  Its cases are
the reader's challenge `~r0` received, the tag's nonce `~r1` projected out of its reply, and the
attacker's generation of the name.  LAK06 sends no sum at the root, every sum is under `h`, so no
chain takes `d_xor`, and the entry has no partial deconstruction. -/

source_table freshTable for registry goals [.metaVar ⟨0⟩]

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for the traces the model's criteria keep**, which `certify` reads: the
source of a fresh name (`freshTable`). -/
def graphSourcesUnderCriteria : List (GraphSource protocolSig) :=
  SourceEntry.graphSources freshTable

open Tamalean.Core.Refutation.Checker in
instance : DefaultGraphSourcesUnderCriteria registry := ⟨graphSourcesUnderCriteria⟩

open Tamalean.Core.Refutation.Checker in
/-- **Their certificate over the traces the criteria keep**: the table's (`freshTable.checked`). -/
instance : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    graphSourcesUnderCriteria :=
  ⟨SourceEntry.graphSourcesExtendOn registry _ freshTable.checked⟩

end Tamalean.Examples.Xor.LAK06.ExposureLaw
