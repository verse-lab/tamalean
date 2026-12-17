module

public import Tamalean.Examples.HEncMonoid.Laws
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The registry of the model over the theory

What the frontend generates for a model over a builtin theory, written out by hand for the theory
of `Model.lean`: its carrier, the sources over every trace, and the bridge from the textbook
attacker.  The theory cancels (`hdec(henc(x, pk(y)), y) = x`), so, as over xor, the attacker's
knowledge comes from the model's normal-construction evidence (`registryNormalConstruction`), and
the carrier reads its destructor equations by the theory's swap law (`HEnc.rtheory_swapAtEach`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid.Patched

open Tamalean.Metatheory Tamalean.Engine HEncTally

theorem model_wellKinded : SplitAttacker.wellKinded model = true := by decide +kernel

/-! ## The registry and its carrier -/

/-- The theory's rewrite theory, without the model's equations. -/
abbrev base : RTheory protocolSig.toGTermSignature := HEnc.rtheory heSymbols

/-- The theory's rewrite theory, with the model's own equations on top. -/
def rtheory : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors base destructors (HEnc.rtheory_composable _)
    ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry protocolSig := SplitAttacker.registry model

instance : ModuloTheory registry := inferInstanceAs (ModuloTheory (SplitAttacker.registry model))

instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩

/-- The normalizer decides exactly the model's equations: the theory's (`HEnc.top_cert`), with the
model's own on top. -/
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations model model_wellKinded
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

theorem registry_split :
    KnowledgeInvariant.ProtocolSplit registry axioms [Setup_Tallier, Cast_Vote, Tally, Corrupt]
      [Fun.henc, Fun.hdec, Fun.pk, Fun.hadd, Fun.hunit, Fun.padd, Fun.pzero] [] :=
  SplitAttacker.protocolSplit model (by decide +kernel)

theorem registry_facts : RegistryFacts registry := .ofSplit registry_split

instance registryEvidence : RegistryEvidence registry :=
  RegistryEvidence.ofSplit registry_split registry.kdFromOutputsB rfl

/-! ## The sources over every trace

The exposure analysis, as the frontend computes it for a model over a theory with a layer-atom
law (`HEnc.rtheory_layerAtomsClosed`).  The tables are the analysis's, checked by the kernel. -/

def registry_exposureOpen : Exposure.OpenTable protocolSig := Exposure.theoryOpen base destructors

def registry_exposureArgwise : protocolSig.FunSym → Bool :=
  Exposure.groundArgwise base destructors registry.theory.argwise

/-- The rules that draw a fresh name, and the outputs through which it can reach the attacker: the
tallier's key through its setup, a ballot and `Corrupt`; a vote only through its ballot. -/
def registry_exposureTable : List (Exposure.ExposureEntry protocolSig) :=
  [⟨.name Setup_Tallier, [(Setup_Tallier, .mvar ⟨0⟩), (Cast_Vote, .mvar ⟨0⟩), (Corrupt, .mvar ⟨0⟩)]⟩,
   ⟨.name Cast_Vote, [(Cast_Vote, .mvar ⟨1⟩)]⟩]

def registry_exposureFollowed : List (List (protocolSig.FactSym × Nat)) :=
  [[], [(.SkT, 0), (.PkT, 0)]]

theorem registry_exposureTable_valid :
    Exposure.TableValid registry_exposureArgwise registry_exposureOpen [] registry.rules
      registry_exposureTable :=
  Exposure.TableValid.of_tableValidAt (Ps := registry_exposureFollowed) (by decide +kernel)

def registry_exposureGraphSource : Refutation.Checker.GraphSource protocolSig :=
  Exposure.theoryGraphSource registry base destructors registry_exposureTable

theorem registry_exposureGraphSource_extendsOn :
    registry_exposureGraphSource.ExtendsOn registry fun _ => True := by
  intro _ hv hn
  exact Exposure.graphSource_extendsOn_theoryNorm registry base destructors _ _ rfl rfl
    (HEnc.rtheory_layerAtomsClosed heSymbols) (by decide)
    (GRuleRegistry.frFromFresh_of_B (by decide)) registry_exposureTable_valid (fun _ => True) hv hn

instance (priority := mid) : Refutation.Checker.DefaultGraphSources registry :=
  ⟨[registry_exposureGraphSource]⟩

instance : Refutation.Checker.CertifiedGraphSources registry [registry_exposureGraphSource] :=
  ⟨List.forall_mem_singleton.mpr registry_exposureGraphSource_extendsOn⟩

/-! ## The bridge from the textbook attacker -/

/-- Where the attacker's knowledge comes from: the theory's layer-atom law
(`HEnc.rtheory_layerAtomsClosed`) through the layer of the model's equations. -/
def registryNormalConstruction : NormalConstruction.Requirements registry :=
  ⟨RTheory.theorySymbol base, ⟨_, _, _, registry_split⟩, by decide +kernel,
    RTheory.withDestructors_layerAtomsLaw base destructors _ _
      (HEnc.rtheory_layerAtomsClosed heSymbols),
    GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)⟩

def registryDestructorConstructions : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := DestructorConstructions.okB_of_default rfl rfl (by decide +kernel)
  normal := GTheory.destructorNormal_of_swapAtEach base destructors _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide)
    (HEnc.rtheory_swapAtEach heSymbols)
  origin := fun _ => DestructorConstructions.KUOrigin.of_normalConstruction
    registryNormalConstruction

instance registryTextbook : TextbookRequirements registry where
  ok := SplitAttacker.okB_registry model
  unions := Or.inl (by decide +kernel)
  requirements := registryDestructorConstructions

theorem model_takesUnionsApart : SplitAttacker.TakesUnionsApart model := rfl

theorem model_holds_iff {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    model.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  SplitAttacker.holds_iff_of_nil model model_takesUnionsApart rfl hφ

theorem model_sat_iff {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    model.Sat φ ↔ ModuloTheory.Sat registry.textbook φ :=
  SplitAttacker.sat_iff_of_nil model model_takesUnionsApart rfl hφ

record_registry registry

end Tamalean.Examples.HEncMonoid.Patched
