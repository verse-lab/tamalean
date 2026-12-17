module

public import Tamalean.Examples.Xor.Carrier
public import Tamalean.Metatheory.Theories.Xor.Exposure
meta import Tamalean.Examples.Xor.Carrier
meta import Tamalean.Metatheory.Theories.Xor.Exposure
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06's carrier, for the generic exposure analysis

`Tamalean.Engine.Proof.Invariants.ExposureCover` derives where an honest fresh name can reach the attacker from
the rules alone, given which argument positions expose (`OpenTable`) and one law of the
carrier (`ExposureLaw`: normalization never invents exposure).  For this model's carrier —
Tamarin's xor theory with the two pair projections — both are generic: the table is
`theoryOpen`, read off the theory and the destructor equations (both arguments of `xor`, both
arguments of `pair`), and the law is `Tamalean.Metatheory.Theories.Xor.exposureLaw_withDestructors`, which
holds for xor with any destructors.  Every other position is closed; in particular `h` hides
its argument, which is why the key `~k`, output only under `h`, stays secret.

Nothing here is a proof about the protocol: the model supplies the analysis's result as data,
checked by `decide`.  The hand proof of `noninjectiveagreementTAG` reads it as an invariant of
the attacker's knowledge (`secrecy_invariant`, `Secrecy.lean`); it is no source of a tactic.

The model's graph sources for the traces its criteria keep, which `certify` reads, are its source
table, which the frontend computes with the model's criteria (normal deduction for xor among
them) and registers (`LAK06.registry_sourceTable`): the entries of `KU(h(?0))` and of `KU` of a
fresh name, Tamarin's precomputed sources.  The fresh name's cases lay out how the attacker gets
the name out of an output: the reader's challenge is its own output, and the tag's nonce is
projected out of the tag's reply.  Over every trace, which `certify_all_traces` reads, the
frontend registers the analysis as the model's graph source (`LAK06.registry_exposureGraphSource`),
computed with this open table: its table is the one below.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Xor.LAK06.ExposureLaw

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure
open Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

/-- The open positions, read off the theory and the destructor equations: both arguments of
`xor` (`zero` has none), and the positions `fst(pair(x, y)) = x` and `snd(pair(x, y)) = y`
project through. -/
def xorOpen : OpenTable protocolSig := theoryOpen xorR destructors

/-- **The carrier's exposure law**, the xor theory's (`Xor.exposureLaw_withDestructors`). -/
theorem law : ExposureLaw registry.theory xorOpen :=
  Tamalean.Metatheory.Theories.Xor.exposureLaw_withDestructors (Sig := protocolSig) Fun.xor Fun.zero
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
  [⟨.name setup, []⟩,
   ⟨.name initiatereader, [(initiatereader, .mvar ⟨1⟩)]⟩,
   ⟨.name tag1, [(tag1, .mvar ⟨1⟩)]⟩]

theorem table_valid :
    table.all (entryValid registry.theory.argwise xorOpen [] registry.rules) = true := by
  decide

end Tamalean.Examples.Xor.LAK06.ExposureLaw
