import Tamalean.Examples.DH.SignatureCheck
import Tamalean.Theories.DHGroup.PossCover
import Tamalean.Core.Proof.Invariants.ExposureGraphSound
import Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound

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

Nothing here is a proof about the protocol.  The resulting `KU` refinement closes `KU` of an
honest DH key with no case, where Tamarin splits `KU('g'^(~x*~y))` into 35 precomputed source
cases per role and closes each.
-/

namespace Tamalean.Examples.DH.PossibilityLaw

open Tamalean.Core Tamalean.Core.InvariantCover Tamalean.Examples.DH Tamalean.Examples.DH.DH
open Tamalean.Theories.DHGroup.Possible Tamalean.Theories.DHGroup.PossCover

/-- The view: DH symbols, argument-wise heads, and the destructors' open positions. -/
def view : View protocolSig :=
  ⟨theorySymbols, baseRegistry.theory.argwise, destructorOpen axioms⟩

/-- The rules whose fresh names are honest: the ephemerals and the session identifiers. -/
def names : List String := ["Alice_init", "Alice_send", "Bob_init", "Bob_recvAndSend"]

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

/-- The carrier: Tamarin's DH theory with the model's destructor equations. -/
theorem carrier : DHCarrier baseRegistry.theory view.S :=
  DHCarrier.ofWithDestructors theorySymbols _ _ _

/-- **The DH-key refinement** for this model: no case for an honest key. -/
def keyRefinedFor (t : protocolSig.GTermPattern) : RefinedSources baseRegistry (.KU t) :=
  keyRefined baseRegistry view carrier rfl names table table_valid ExposureLaw.payload
    ExposureLaw.frFromFresh t

theorem keyRefinedFor_sound (t : protocolSig.GTermPattern) : (keyRefinedFor t).Sound :=
  keyRefined_sound baseRegistry view carrier rfl names table table_valid ExposureLaw.payload
    ExposureLaw.frFromFresh t

/-- **The `KU` source** for this model: the exposure analysis for an honest name, then the
possibility analysis for an honest DH key, then the raw sources. -/
def source : SourceRefinement baseRegistry :=
  Exposure.kuSources baseRegistry fun t => (ExposureLaw.refined t).orElse (keyRefinedFor t)

theorem source_sound : source.Sound :=
  Exposure.kuSources_sound baseRegistry fun t =>
    RefinedSources.orElse_sound (ExposureLaw.refined_sound t) (keyRefinedFor_sound t)

/-- The sources for `DH.baseRegistry` as source refinements: the derived signature source
(`SignatureCheck.sources`, the counterpart of `dh.spthy`'s `types`), then the generic `KU`
source, which matches every `KU` fact and so comes last.  No tactic reads this instance: the
tactics read the same sources as graph sources (below). -/
instance : DefaultSources baseRegistry := ⟨SignatureCheck.sources ++ [source]⟩

instance : CertifiedSources (SignatureCheck.sources ++ [source]) :=
  ⟨by simpa [or_imp, forall_and] using ⟨SignatureCheck.sources_sound, source_sound⟩⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for `DH.baseRegistry`**, the three sources above as graph sources of
`KU` actions: the signature source, the exposure analysis, whose collapsing symbols are those the
carrier does not normalize argument-wise (`exp`, `mult`, `inv`, the destructors), and the
possibility analysis. -/
def graphSources : List (GraphSource protocolSig) :=
  [KeyedOrigin.graphSource baseRegistry SignatureCheck.view,
   Exposure.graphSource baseRegistry (fun f => !baseRegistry.theory.argwise f) ExposureLaw.table,
   keyGraphSource baseRegistry view.S names]

open Tamalean.Core.Refutation.Checker in
/-- The graph sources over every trace, which `certify_all_traces` reads. -/
instance : DefaultGraphSources baseRegistry := ⟨graphSources, []⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources' certificate**: each is an invariant of the model's rules. -/
instance : CertifiedGraphSources baseRegistry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨fun hv hn => ?_, fun hv hn => ?_, fun hv hn => ?_⟩
    · exact KeyedOrigin.graphSource_extendsOn SignatureCheck.checked (fun _ => True) hv hn
    · exact Exposure.graphSource_extendsOn baseRegistry ExposureLaw.dhOpen ExposureLaw.law
        ExposureLaw.noUnion ExposureLaw.consts ExposureLaw.payload ExposureLaw.frFromFresh
        (Exposure.collapseLaw_of_argwise (collapse := fun f => !baseRegistry.theory.argwise f) _
          fun f hf => by simpa using hf)
        ExposureLaw.table_valid (fun _ => True) hv hn
    · exact keyGraphSource_extendsOn baseRegistry view carrier rfl names table table_valid
        ExposureLaw.payload ExposureLaw.frFromFresh (fun _ => True) hv hn⟩

open Tamalean.Core.Refutation.Checker in
/-- **The graph sources for the traces the model's criteria keep**, which the other tactics
read: the same, without the constructions at `exp`, `mult` and `inv` at the goal, which normal
construction rules out there, of a name and of a signature alike. -/
def graphSourcesUnderCriteria : List (GraphSource protocolSig) :=
  [KeyedOrigin.graphSource baseRegistry SignatureCheck.view false,
   Exposure.graphSource baseRegistry (fun _ => false) ExposureLaw.table,
   keyGraphSource baseRegistry view.S names]

open Tamalean.Core.Refutation.Checker in
instance : DefaultGraphSourcesUnderCriteria baseRegistry := ⟨graphSourcesUnderCriteria, []⟩

/-- **The model's criteria have normal construction**, for the theory's symbols. -/
theorem normalConstruction_of_nonRedundant (dt : GDetailedTrace protocolSig)
    (h : (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant dt) :
    normalConstructionCriterion baseRegistryDeductionOrder.deduction.normal.inT dt :=
  (Builtin.nonRedundant_iff_deductionOrderFresh.mp h).1

open Tamalean.Core.Refutation.Checker in
/-- **Their certificate over the traces the criteria keep**, from the certificates above: the
constructions left out are at the theory's symbols, which do not have `sign`
(`stepsAreTheoryConstructions`, decided). -/
instance : CertifiedGraphSourcesOn baseRegistry
    (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant
    graphSourcesUnderCriteria :=
  ⟨by
    simp only [graphSourcesUnderCriteria, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨fun hv hn => ?_, fun hv hn => ?_, fun hv hn => ?_⟩
    · exact KeyedOrigin.graphSource_optimized_extendsOn SignatureCheck.checked
        (by decide +kernel) (by decide +kernel) _ normalConstruction_of_nonRedundant hv hn
    · exact Exposure.graphSource_optimized_extendsOn baseRegistry ExposureLaw.dhOpen
        ExposureLaw.law ExposureLaw.noUnion ExposureLaw.consts ExposureLaw.payload
        ExposureLaw.frFromFresh
        (Exposure.collapseLaw_of_argwise (collapse := fun f => !baseRegistry.theory.argwise f) _
          fun f hf => by simpa using hf)
        ExposureLaw.table_valid (by decide +kernel) _ normalConstruction_of_nonRedundant hv hn
    · exact keyGraphSource_extendsOn baseRegistry view carrier rfl names table table_valid
        ExposureLaw.payload ExposureLaw.frFromFresh _ hv hn⟩

end Tamalean.Examples.DH.PossibilityLaw
