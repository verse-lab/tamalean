import Tamalean.Examples.DH.Types
import Tamalean.Theories.DHGroup.Exposure

/-!
# The model's carrier, for the generic exposure analysis

`Tamalean.Engine.Proof.Invariants.ExposureCover` derives where an honest fresh name can reach the attacker from
the rules alone, given which argument positions expose (`OpenTable`) and one law of the
carrier (`ExposureLaw`: normalization never invents exposure).  For this model's carrier —
Tamarin's DH group with the model's six destructor equations — both are generic: the table is
`theoryOpen`, read off the theory and the destructor equations (every argument of a DH symbol,
the message of `sign`, every field of a five-field `format`), and the law is
`Tamalean.Theories.DHGroup.exposureLaw_withDestructors`, which holds for DH with any destructors.

The law is a fact about the equational theory, not about the protocol's rules; nothing here
is a proof: the model supplies the analysis's result as data, checked by `decide`.
-/

namespace Tamalean.Examples.DH.ExposureLaw

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Examples.DH
open Tamalean.Examples.DH.DH hiding registry rtheory
open Tamalean.Examples.DH.DH renaming baseRegistry → registry, baseRtheory → rtheory

/-- The open positions, read off the theory and the destructor equations: every argument of a
DH symbol, and the positions the destructors project through (`extract(sign(m, k)) = m`,
`exᵢ(format(x₁, …, x₅)) = xᵢ`). -/
def dhOpen : OpenTable protocolSig :=
  theoryOpen (Tamalean.Theories.DHGroup.rtheory theorySymbols) destructors

/-- **The carrier's exposure law**, the DH theory's (`DHGroup.exposureLaw_withDestructors`). -/
theorem law : ExposureLaw registry.theory dhOpen :=
  Tamalean.Theories.DHGroup.exposureLaw_withDestructors theorySymbols destructors _ _

theorem consts : ConstsFixed registry.theory :=
  fun c => (registry.theory.openAtoms_sound (by decide)).2 c

theorem payload : registry.freshPayloadCheck = true := by decide

/-- The model has no union symbol: no rule takes a union apart. -/
theorem noUnion : UnionExposure registry.theory dhOpen [] := unionExposure_nil _ _

/-- The registry produces `Fr` facts only through `fr`. -/
theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

/-- **The analysis for this model**, computed once: per rule consuming a fresh name, the
outputs through which the attacker can learn that name.  A registered key only through
`Corrupt_Ltk`; an ephemeral through `'g'^~x` and the signed message carrying it (every DH
position counts as exposing, an over-approximation that costs nothing for keys).  Checked
against the analysis by `decide` (`table_valid`), like Tamarin's precomputed sources. -/
def table : List (ExposureEntry protocolSig) :=
  let mv (i : Nat) : protocolSig.GTermPattern := .metaVar ⟨i⟩
  let gx : protocolSig.GTermPattern := .func Fun.exp [.concrete (.const "g"), mv 5]
  let signed (tag : String) : protocolSig.GTermPattern :=
    .func Fun.sign [.func Fun.format [.concrete (.const tag), mv 1, mv 2, mv 6, gx], mv 3]
  [⟨Register_key, [(Corrupt_Ltk, mv 1, ⟨1⟩)]⟩,
   ⟨Alice_init, []⟩,
   ⟨Alice_send, [(Alice_send, gx, ⟨5⟩), (Alice_recvAndSend, signed "1", ⟨5⟩)]⟩,
   ⟨Bob_init, []⟩,
   ⟨Bob_recvAndSend, [(Bob_recvAndSend, signed "0", ⟨5⟩)]⟩]

theorem table_valid :
    table.all (entryValid registry.theory.argwise dhOpen [] registry.rules) = true := by
  decide

/-- **The exposure refinement** for this model. -/
def refined (t : protocolSig.GTermPattern) : RefinedSources registry (.KU t) :=
  tableRefined registry dhOpen law noUnion consts payload frFromFresh table table_valid t

theorem refined_sound (t : protocolSig.GTermPattern) : (refined t).Sound :=
  tableRefined_sound registry dhOpen law noUnion consts payload frFromFresh table table_valid t

/-- **The exposure source** for this model: every `KU` query, refined when its term is an
honest fresh name.  (The model's default sources combine this refinement with the DH-key
one, in `PossibilityLaw.lean`.) -/
def source : SourceRefinement registry :=
  tableSources registry dhOpen law noUnion consts payload frFromFresh table table_valid

theorem source_sound : source.Sound :=
  tableSources_sound registry dhOpen law noUnion consts payload frFromFresh table table_valid

end Tamalean.Examples.DH.ExposureLaw
