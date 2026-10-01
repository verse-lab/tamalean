import TamaleanMinimalExample.DhTranslated
import TamaleanCore.Proof.Invariants.KeyedOriginSound
import TamaleanCore.Proof.Invariants.ACLayerAtoms
import Theories.DH.PossCover

/-!
# The sources of `DhTranslated`'s model, derived from its rules

`DhProperties.lean` states `dh.spthy`'s lemmas over the model of `DhTranslated.lean`, whose
carrier is the exponent-commutation fragment (`builtins: diffie-hellman-commutation`) with the
model's six destructor equations.  The plan search proves the security lemmas over it
(`DhCertified.lean`) from three source refinements.  Each is an instance of a generic analysis,
and the model supplies only data, checked by `decide`; nothing here is a proof about the
protocol.

* **Signatures** (`TamaleanCore.KeyedOrigin`): a known `sign(m, k)` was sent by an honest role,
  or the attacker knew `m` and `k`.  Tamarin gets this from `dh.spthy`'s protocol-specific sources
  lemma `types`, which it proves by induction; here it is derived from the rules.  The data is
  the view (the symbol `sign`, the carrier's argument-wise heads and the fragment's heads) and a
  table of the protocol-fact positions that never hold a signature, printed by
  `InvariantCover.leastTable`.  The analysis checks that `sign` occurs in a protocol output only
  at its root, and that elsewhere a signature can sit only inside parts the sender received or
  that hold no signature.
* **Honest fresh names** (`TamaleanCore.Exposure`): a registered key reaches the attacker only
  through `Corrupt_Ltk`, as in Tamarin's precomputed source.  The carrier's exposure law is the
  AC engine's (`AC.ofAC_exposureLaw`), and the table is the analysis' own result.
* **Honest DH keys** (`Theories.DH.PossCover`): `KU(('g'^~x)^~y)` has no source at all,
  by the fragment's possibility invariant over every rule.  The data is the view, the rules
  whose fresh names are honest, and a position table printed by `leastTable`.

`TamaleanDHExample`'s model has the same rules over Tamarin's full DH theory.  Its exposure and
possibility tables (`ExposureLaw.table`, `PossibilityLaw.table`) coincide with `expTable` and
`possTable` here, and its signature table (`SignatureCheck.table`) coincides with `sigTable`.
-/

namespace TamaleanMinimalExample.DhSources

open TamaleanCore TamaleanCore.InvariantCover Dh
open Theories.DHGroup.PossCover (PC)

/-- The builtin, before the model's destructor equations are layered on. -/
abbrev fragment : RTheory protocolSig.toGTermSignature := RTheory.ofAC (AC.towerSpec₁ Fun.exp)

/-- The model's protocol rules, in the order of `dh.spthy`. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend,
   Bob_init, Bob_recvAndSend, Bob_recv]

/-- The registry is the default attacker, with the fragment's deconstruction rules, followed by
the protocol rules. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

theorem payload : registry.freshPayloadCheck = true := by decide

/-- The registry produces `Fr` facts only through `fr`. -/
theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

/-! ## Signatures -/

/-- The view: `sign`, the carrier's argument-wise heads, and the fragment's heads. -/
def sigView : KeyedOrigin.View protocolSig :=
  ⟨Fun.sign, rtheory.isOpaque, fun f => !fragment.isOpaque f⟩

/-- The protocol-fact positions that never hold a signature (unlisted positions read `top`),
printed by `leastTable (KeyedOrigin.domain sigView) [] registry.rules`. -/
def sigTable : PosTable protocolSig KeyedOrigin.SF :=
  [((Fact.Sk, 0), .free), ((Fact.Sk, 1), .free),
   ((Fact.Pubk, 0), .free), ((Fact.Pubk, 1), .free),
   ((Fact.Setup_Alice, 0), .free), ((Fact.Setup_Alice, 1), .free),
   ((Fact.Setup_Alice, 2), .free), ((Fact.Setup_Alice, 3), .free),
   ((Fact.St_Alice_1, 0), .free), ((Fact.St_Alice_1, 1), .free),
   ((Fact.St_Alice_1, 2), .free), ((Fact.St_Alice_1, 3), .free),
   ((Fact.St_Alice_1, 5), .free),
   ((Fact.St_Alice_2, 0), .free), ((Fact.St_Alice_2, 1), .free),
   ((Fact.St_Alice_2, 2), .free), ((Fact.St_Alice_2, 3), .free),
   ((Fact.St_Alice_2, 5), .free),
   ((Fact.Setup_Bob, 0), .free), ((Fact.Setup_Bob, 1), .free),
   ((Fact.Setup_Bob, 2), .free), ((Fact.Setup_Bob, 3), .free),
   ((Fact.St_Bob_1, 0), .free), ((Fact.St_Bob_1, 1), .free),
   ((Fact.St_Bob_1, 2), .free), ((Fact.St_Bob_1, 3), .free),
   ((Fact.St_Bob_1, 5), .free),
   ((Fact.St_Bob_2, 0), .free), ((Fact.St_Bob_2, 1), .free),
   ((Fact.St_Bob_2, 2), .free), ((Fact.St_Bob_2, 3), .free),
   ((Fact.St_Bob_2, 5), .free)]

set_option maxRecDepth 100000 in
/-- **The signature analysis passes** for this model, every part by `decide`. -/
theorem sigChecked :
    KeyedOrigin.Checked sigView registry builtinSymbols axioms protocolRules sigTable where
  std := registry_standard
  split := ⟨rfl, by decide⟩
  carrier := KeyedOrigin.Carrier.ofWithDestructors fragment destructors
    (AC.ofAC_composable _) ⟨by decide, by decide⟩ Fun.sign (by decide)
  funs := by
    intro f hf
    cases f <;>
      first | exact .inl (by decide) | exact .inr (by decide) | exact absurd hf (by decide)
  thys_ok := by decide
  axioms_ok := by decide
  frFromFresh := frFromFresh
  table := by decide
  outs := by decide

/- Alice's echoed `Y` (`?6` of `Alice_recvAndSend`) may hold anything, signatures included
(`top`), but it is safe: she received it inside her input. -/
example : envOf (KeyedOrigin.domain sigView) [] sigTable Alice_recvAndSend ⟨6⟩ = .top := by
  decide
example : KeyedOrigin.safe sigView sigTable Alice_recvAndSend ⟨6⟩ = true := by decide

/- The check is not vacuous: a signature below the root of an output fails it, whatever the
metavariables, since the output is then not exactly that signature. -/
example : KeyedOrigin.outOK sigView (fun _ => true)
    (.func Fun.pair [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩]) = false := by
  decide

/-! ## Honest fresh names -/

/-- The open positions, read off the theory and the destructor equations: both arguments of
`exp`, the message of `sign`, and every field of a `format`. -/
def dhOpen : Exposure.OpenTable protocolSig := Exposure.theoryOpen fragment destructors

/-- The carrier's exposure law, the AC engine's. -/
theorem law : Exposure.ExposureLaw registry.theory dhOpen :=
  AC.ofAC_exposureLaw _ destructors _ _

theorem consts : Exposure.ConstsFixed registry.theory := fun _ => rfl

/-- **The analysis for this model**: per rule consuming a fresh name, the outputs through which
the attacker can learn that name.  A registered key only through `Corrupt_Ltk`; an ephemeral
through `'g'^~x` and the signed message carrying it.  Checked against the analysis by `decide`
(`expTable_valid`). -/
def expTable : List (Exposure.ExposureEntry protocolSig) :=
  let mv (i : Nat) : protocolSig.GTermPattern := .metaVar ⟨i⟩
  let gx : protocolSig.GTermPattern := .func Fun.exp [.concrete (.const "g"), mv 5]
  let signed (tag : String) : protocolSig.GTermPattern :=
    .func Fun.sign [.func Fun.format [.concrete (.const tag), mv 1, mv 2, mv 6, gx], mv 3]
  [⟨Register_key, [(Corrupt_Ltk, mv 1, ⟨1⟩)]⟩,
   ⟨Alice_init, []⟩,
   ⟨Alice_send, [(Alice_send, gx, ⟨5⟩), (Alice_recvAndSend, signed "1", ⟨5⟩)]⟩,
   ⟨Bob_init, []⟩,
   ⟨Bob_recvAndSend, [(Bob_recvAndSend, signed "0", ⟨5⟩)]⟩]

theorem expTable_valid :
    expTable.all (Exposure.entryValid registry.theory.argwise dhOpen registry.rules) = true := by
  decide

/-- The exposure refinement of `KU(t)`, for an honest fresh name `t`. -/
def expRefined (t : protocolSig.GTermPattern) : RefinedSources registry (.KU t) :=
  Exposure.tableRefined registry dhOpen law consts payload frFromFresh expTable expTable_valid t

theorem expRefined_sound (t : protocolSig.GTermPattern) : (expRefined t).Sound :=
  Exposure.tableRefined_sound registry dhOpen law consts payload frFromFresh expTable
    expTable_valid t

/-! ## Honest DH keys -/

/-- The view: `exp`, the carrier's argument-wise heads, and the destructors' open positions. -/
def possView : Theories.DH.PossCover.View protocolSig :=
  ⟨Fun.exp, registry.theory.argwise, destructorOpen axioms⟩

/-- The rules whose fresh names are honest: the ephemerals and the session identifiers. -/
def names : List String := ["Alice_init", "Alice_send", "Bob_init", "Bob_recvAndSend"]

/-- The class of each protocol-fact position (unlisted positions read `top`), printed by
`leastTable (DH.PossCover.domain possView) names registry.rules`. -/
def possTable : PosTable protocolSig PC :=
  [((Fact.Sk, 0), .pub), ((Fact.Sk, 1), .poss),
   ((Fact.Pubk, 0), .pub), ((Fact.Pubk, 1), .poss),
   ((Fact.Setup_Alice, 0), .eph), ((Fact.Setup_Alice, 1), .pub),
   ((Fact.Setup_Alice, 2), .pub), ((Fact.Setup_Alice, 3), .poss),
   ((Fact.St_Alice_1, 0), .eph), ((Fact.St_Alice_1, 1), .pub),
   ((Fact.St_Alice_1, 2), .pub), ((Fact.St_Alice_1, 3), .poss),
   ((Fact.St_Alice_1, 5), .eph),
   ((Fact.St_Alice_2, 0), .eph), ((Fact.St_Alice_2, 1), .pub),
   ((Fact.St_Alice_2, 2), .pub), ((Fact.St_Alice_2, 3), .poss),
   ((Fact.St_Alice_2, 5), .eph), ((Fact.St_Alice_2, 6), .poss),
   ((Fact.Setup_Bob, 0), .eph), ((Fact.Setup_Bob, 1), .pub),
   ((Fact.Setup_Bob, 2), .pub), ((Fact.Setup_Bob, 3), .poss),
   ((Fact.St_Bob_1, 0), .eph), ((Fact.St_Bob_1, 1), .pub),
   ((Fact.St_Bob_1, 2), .pub), ((Fact.St_Bob_1, 3), .poss),
   ((Fact.St_Bob_1, 5), .eph), ((Fact.St_Bob_1, 6), .poss),
   ((Fact.St_Bob_2, 0), .eph), ((Fact.St_Bob_2, 1), .pub),
   ((Fact.St_Bob_2, 2), .pub), ((Fact.St_Bob_2, 3), .poss),
   ((Fact.St_Bob_2, 5), .eph), ((Fact.St_Bob_2, 6), .poss)]

set_option maxRecDepth 100000 in
/-- **The cover check**, over every rule of the model, attacker rules included. -/
theorem possTable_valid :
    coverCheck (Theories.DH.PossCover.domain possView) names possTable
      registry.rules = true := by
  decide

/-- The carrier: the fragment with the model's destructor equations. -/
theorem carrier : Theories.DH.Possible.TowerCarrier registry.theory Fun.exp :=
  Theories.DH.Possible.TowerCarrier.ofWithDestructors (Sig := protocolSig) Fun.exp
    destructors (AC.ofAC_composable _) ⟨by decide, by decide⟩

/-- The DH-key refinement of `KU(t)`: no case for an honest key. -/
def keyRefined (t : protocolSig.GTermPattern) : RefinedSources registry (.KU t) :=
  Theories.DH.PossCover.keyRefined registry possView carrier rfl names possTable
    possTable_valid payload frFromFresh t

theorem keyRefined_sound (t : protocolSig.GTermPattern) : (keyRefined t).Sound :=
  Theories.DH.PossCover.keyRefined_sound registry possView carrier rfl names possTable
    possTable_valid payload frFromFresh t

/-! ## The default sources -/

/-- The `KU` source: the exposure analysis for an honest name, then the possibility analysis
for an honest DH key, then the raw sources. -/
def kuSource : SourceRefinement registry :=
  Exposure.kuSources registry fun t => (expRefined t).orElse (keyRefined t)

theorem kuSource_sound : kuSource.Sound :=
  Exposure.kuSources_sound registry fun t =>
    RefinedSources.orElse_sound (expRefined_sound t) (keyRefined_sound t)

/-- The default sources for `Dh.registry`: the signature source, then the generic `KU` source,
which matches every `KU` fact and so comes last. -/
instance : DefaultSources registry := ⟨KeyedOrigin.sources sigChecked ++ [kuSource]⟩

instance : CertifiedSources (KeyedOrigin.sources sigChecked ++ [kuSource]) :=
  ⟨by simpa [or_imp, forall_and] using ⟨KeyedOrigin.sources_sound sigChecked, kuSource_sound⟩⟩

end TamaleanMinimalExample.DhSources
