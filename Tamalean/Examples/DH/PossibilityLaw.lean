module

public import Tamalean.Examples.DH.SignatureCheck
public import Tamalean.Examples.DH.Types
public import Tamalean.Theories.DHGroup.PossCover
public import Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound
meta import Tamalean.Examples.DH.SignatureCheck
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Theories.DHGroup.PossCover
meta import Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The model's DH exponents, for the generic possibility analysis

`Tamalean.Theories.DHGroup.PossCover` shows, for any carrier made of Tamarin's DH theory and
destructor equations, that what the attacker knows stays *possible*: an honest ephemeral occurs
only as a single exponent, so `'g'^~x` may be known but `('g'^~y)^~x` never is.  The model
supplies data only, checked by `decide`:

* the view: the DH symbols the frontend emitted, the carrier's argument-wise heads, and the open
  positions read off the model's destructor equations (`destructorOpen`);
* the rules whose fresh names are honest ephemerals: every rule consuming a fresh name except
  `Register_key`, whose key `Corrupt_Ltk` outputs (with it, the check fails there);
* the class of each protocol-fact position, printed by `InvariantCover.leastTable` and checked
  by `table_valid`.

Nothing here is a proof about the protocol.  The resulting graph source (`keyGraphSource`)
closes `KU` of an honest DH key with no case, where Tamarin splits `KU('g'^(~x*~y))` into 35 precomputed source
cases per role and closes each.

The file registers the model's graph sources.  For the traces its criteria keep, which `certify`
reads, the sources of a signature and of a fresh name are Tamarin's refined sources: the table
entries of `KU(sign(?0, ?1))` and of `KU(?0)` for a fresh name, refined by the sources lemma
`types` (`signatureTable`, `freshTable`); then the possibility analysis; then the model's raw
table, which the frontend computes and which answers the other goals (`DH.baseRegistry_sourceTable`).
The two refined entries stay here: the raw entries of a signature and of a fresh name have a
partial deconstruction, Alice's echoed `Y` read out of her signed output, which a use follows into
another signature of Alice's, and so on without end (the search gives no verdict on
`ni_agreement_init` in five minutes with them); `types` closes it, as Tamarin's refinement by
`types [sources]` does.  Over every trace, which `certify_all_traces` reads, the tables have no
entry (they need the criteria), and the signature source of `SignatureCheck.lean` answers
instead; no source there answers `KU` of a fresh name.
-/

public section

namespace Tamalean.Examples.DH.PossibilityLaw

open Tamalean.Core Tamalean.Core.InvariantCover Tamalean.Examples.DH Tamalean.Examples.DH.DH
open Tamalean.Theories.DHGroup.Possible Tamalean.Theories.DHGroup.PossCover

/-- The view: DH symbols, argument-wise heads, and the destructors' open positions. -/
@[expose] def view : View protocolSig :=
  ⟨theorySymbols, baseRegistry.theory.argwise, destructorOpen axioms⟩

/-- The rules whose fresh names are honest: the ephemerals and the session identifiers. -/
@[expose] def names : List String := ["Alice_init", "Alice_send", "Bob_init", "Bob_recvAndSend"]

/-- The class of each protocol-fact position (unlisted positions read `top`), printed by
`leastTable (domain view) names baseRegistry.rules`. -/
def table : PosTable protocolSig PC :=
  [((Fact.Sk, 0), .pub),
   ((Fact.Sk, 1), .poss),
   ((Fact.Pubk, 0), .pub),
   ((Fact.Pubk, 1), .poss),
   ((Fact.Setup_Alice, 0), .eph),
   ((Fact.Setup_Alice, 1), .pub),
   ((Fact.Setup_Alice, 2), .pub),
   ((Fact.Setup_Alice, 3), .poss),
   ((Fact.St_Alice_1, 0), .eph),
   ((Fact.St_Alice_1, 1), .pub),
   ((Fact.St_Alice_1, 2), .pub),
   ((Fact.St_Alice_1, 3), .poss),
   ((Fact.St_Alice_1, 5), .eph),
   ((Fact.St_Alice_2, 0), .eph),
   ((Fact.St_Alice_2, 1), .pub),
   ((Fact.St_Alice_2, 2), .pub),
   ((Fact.St_Alice_2, 3), .poss),
   ((Fact.St_Alice_2, 5), .eph),
   ((Fact.St_Alice_2, 6), .poss),
   ((Fact.Setup_Bob, 0), .eph),
   ((Fact.Setup_Bob, 1), .pub),
   ((Fact.Setup_Bob, 2), .pub),
   ((Fact.Setup_Bob, 3), .poss),
   ((Fact.St_Bob_1, 0), .eph),
   ((Fact.St_Bob_1, 1), .pub),
   ((Fact.St_Bob_1, 2), .pub),
   ((Fact.St_Bob_1, 3), .poss),
   ((Fact.St_Bob_1, 5), .eph),
   ((Fact.St_Bob_1, 6), .poss),
   ((Fact.St_Bob_2, 0), .eph),
   ((Fact.St_Bob_2, 1), .pub),
   ((Fact.St_Bob_2, 2), .pub),
   ((Fact.St_Bob_2, 3), .poss),
   ((Fact.St_Bob_2, 5), .eph),
   ((Fact.St_Bob_2, 6), .poss)]

/-- **The cover check**, over every rule of the model, attacker rules included. -/
theorem table_valid : coverCheck (domain view) names table baseRegistry.rules = true := by
  decide

/-- Every `Fr` conclusion of the registry carries the side condition that its payload is a fresh
name. -/
theorem payload : baseRegistry.freshPayloadCheck = true := by decide

/-- The carrier: Tamarin's DH theory with the model's destructor equations. -/
theorem carrier : DHCarrier baseRegistry.theory view.S :=
  DHCarrier.ofWithDestructors theorySymbols _ _ _

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for `DH.baseRegistry` over every trace**, of `KU` actions: the signature
source (`SignatureCheck`) and the possibility analysis.  No proof runs `certify_all_traces` on
this model, so nothing reads this list today.  The keyed origin stays in it all the same: it is
the model's only source of a signature over every trace, and no other model registers that
kind of source, so taking it out of this list retires the kind, which is a step of its own. -/
@[expose] def graphSources : List (GraphSource protocolSig) :=
  [KeyedOrigin.graphSource baseRegistry SignatureCheck.view,
   keyGraphSource baseRegistry view.S names]

open Tamalean.Core.Refutation.Checker in
/-- The graph sources over every trace, which `certify_all_traces` reads. -/
instance : DefaultGraphSources baseRegistry := ⟨graphSources⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources' certificate**: each is an invariant of the model's rules. -/
instance : CertifiedGraphSources baseRegistry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨fun hv hn => ?_, fun hv hn => ?_⟩
    · exact KeyedOrigin.graphSource_extendsOn SignatureCheck.checked (fun _ => True) hv hn
    · exact keyGraphSource_extendsOn baseRegistry view carrier rfl names table table_valid
        payload SignatureCheck.frFromFresh (fun _ => True) hv hn⟩

/-- `lemma types [sources]` of `dh.spthy`, proved by hand over the base model
(`Types.types_checker`), ready to be seeded. -/
def types : ReusableLemma baseRegistry := ReusableLemma.ofHolds Types.types_checker

/-! **The source of a signature**, Tamarin's refined source of `KU(sign(t.1, t.2))`: the table
`signatureTable` with the entry of `KU(sign(?0, ?1))`, computed with the model's criteria and
refined by `types` (`Test/Sources/RefinedEntry.lean`).  Its cases are the construction and the
receipt of Alice's or Bob's signed output, each with the sender's session solved back to
`Register_key`. -/

source_table signatureTable for baseRegistry goals [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]
  with [types]

/-! **The source of a fresh name**, Tamarin's refined source of `KU(~t.1)`: the table `freshTable`
with the entry of `KU(?0)` for a fresh name `?0`, refined by `types`, which applies where an
honest step of the using context takes the name (`honestFreshGuard`).  Its cases are
`Corrupt_Ltk`'s output received, and the attacker's generation of the name (`gen_fresh`).  The
branches in which a chain from Alice's `'g'^~x` takes `d_exp` and ends at `'g'^(~x * ?y)`, which
the goal sorts fresh, are closed at once: the variants of the exponentiation show that it is
`'g'` or an exponentiation, never a fresh name (`variantSortClash`). -/

source_table freshTable for baseRegistry goals [.metaVar ⟨0⟩] with [types]

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for the traces the model's criteria keep**, which the other tactics
read: the source of a signature (`signatureTable`) and of a fresh name (`freshTable`), Tamarin's
refined sources; the possibility analysis of the DH keys; and the model's raw table, which the
frontend computes (`DH.baseRegistry_sourceTable`), for the other goals.  A tactic reads the first
source that applies, so the refined entries and the possibility analysis come first. -/
@[expose] def graphSourcesUnderCriteria : List (GraphSource protocolSig) :=
  SourceEntry.graphSources signatureTable ++ SourceEntry.graphSources freshTable ++
  [keyGraphSource baseRegistry view.S names] ++
  SourceEntry.graphSources DH.baseRegistry_sourceTable

open Tamalean.Core.Refutation.Checker in
instance : DefaultGraphSourcesUnderCriteria baseRegistry := ⟨graphSourcesUnderCriteria⟩

open Tamalean.Core.Refutation.Checker in
/-- **Their certificate over the traces the criteria keep**: the tables' (`signatureTable.checked`,
`freshTable.checked`, which cite `types`' theorem, and `DH.baseRegistry_sourceTable.checked`), and
the possibility analysis's. -/
instance : CertifiedGraphSourcesOn baseRegistry
    (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant
    graphSourcesUnderCriteria :=
  ⟨by
    simp only [graphSourcesUnderCriteria, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro g (((hg | hg) | rfl) | hg)
    · exact SourceEntry.graphSourcesExtendOn baseRegistry _ signatureTable.checked g hg
    · exact SourceEntry.graphSourcesExtendOn baseRegistry _ freshTable.checked g hg
    · exact fun hv hn => keyGraphSource_extendsOn baseRegistry view carrier rfl names table
        table_valid payload SignatureCheck.frFromFresh _ hv hn
    · exact SourceEntry.graphSourcesExtendOn baseRegistry _ DH.baseRegistry_sourceTable.checked
        g hg⟩

end Tamalean.Examples.DH.PossibilityLaw
