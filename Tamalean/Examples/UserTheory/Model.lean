module

public import Tamalean
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A theory of one's own, added to a model after it is read

The theory (`Comb.theory`): one binary symbol `comb`, associative and commutative, and nothing
else.  Tamarin's `equations:` cannot state it, since an associative and commutative symbol is no
subterm-convergent rewrite rule.

`comb_key.spthy` declares `comb` as a free function.  The reader reads it as written
(`CombKey`); the model here is that model with the theory among its builtins (`Patched.model`).
What follows it is what the frontend generates for a model over a builtin theory, written out by
hand, and at the end the file's lemmas, restated of this model (`Patched.Lemmas`).  The theory is
in this file since the lemmas' statements read it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.UserTheory

namespace Comb

/-- The symbol of the theory and its arity (`rfl` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- the associative and commutative symbol -/
  comb : TSig.FunSym
  /-- the arity of `comb` -/
  arities : [comb].map TSig.funArity = [2]

/-- **The theory**: one symbol, associative and commutative (`AC.equations`), with no attacker
rule. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.comb]
  equations S := Theories.AC.equations S.comb

end Comb

tamarin_theory_file "comb_key.spthy"

namespace Patched

open Tamalean.Metatheory Tamalean.Engine CombKey

/-- `comb` as the symbol of the theory. -/
def combSymbols : Comb.Symbols protocolSig.toGTermSignature := ⟨.comb, rfl⟩

/-- **The model**: the file's, with the theory of `comb` among its builtins. -/
def model : DYModel protocolSig where
  builtins := CombKey.model.builtins ++ [⟨combSymbols⟩]
  userEquations := CombKey.model.userEquations
  protocolRules := CombKey.model.protocolRules
  restrictions := CombKey.model.restrictions
  protocol := CombKey.model.protocol

theorem model_wellKinded : SplitAttacker.wellKinded model = true := by decide +kernel

/-! ## The registry, its normalizer and its bridges -/

/-- The theory's rewrite theory, with the model's own equations (none here) on top. -/
def rtheory : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors (RTheory.ofAC (AC.acSpec₁ Fun.comb)) destructors (AC.ofAC_composable _)
    ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry protocolSig := SplitAttacker.registry model

instance : ModuloTheory registry := inferInstanceAs (ModuloTheory (SplitAttacker.registry model))

instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩

/-- The normalizer decides exactly the model's equations: the engine's AC normalizer at `comb`,
whose faithfulness the proof library proves (`AC.acNorm_isNormalizingFor`), with the model's own
equations on top. -/
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations model model_wellKinded
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

/-- The theory's facts for leaves closed in Lean's context: `comb` is a union of the rewrite
theory, as multiset union is, so the union's lemmas apply to it. -/
instance : Refutation.Leaf.LeafTheory registry :=
  Theories.Multiset.leafTheory registry .comb
    (Theories.Multiset.msetCarrier (R := rtheory)
      (RTheory.withDestructors_unionAt _ destructors _ _ (RTheory.ofAC_unionAt _ rfl)))

theorem registry_split :
    KnowledgeInvariant.ProtocolSplit registry axioms [A_send, B_reply, A_finish, Reveal]
      [Fun.comb] [] :=
  SplitAttacker.protocolSplit model (by decide +kernel)

theorem registry_facts : RegistryFacts registry := .ofSplit registry_split

instance registryEvidence : RegistryEvidence registry :=
  RegistryEvidence.ofSplit registry_split registry.kdFromOutputsB rfl

/-! ## The sources over every trace

The exposure analysis, as the frontend computes it for a model over a theory with a layer-atom
law: the AC theory has one (`AC.ofAC_layerAtomsClosed`).  The tables are the analysis's, computed
by the compiled code and checked by the kernel. -/

/-- The theory's rewrite theory, without the model's equations. -/
abbrev base : RTheory protocolSig.toGTermSignature := RTheory.ofAC (AC.acSpec₁ Fun.comb)

def registry_exposureOpen : Exposure.OpenTable protocolSig := Exposure.theoryOpen base destructors

def registry_exposureArgwise : protocolSig.FunSym → Bool :=
  Exposure.groundArgwise base destructors registry.theory.argwise

/-- The rules that draw a fresh name, and the outputs through which it can reach the attacker:
each value only through `Reveal`. -/
def registry_exposureTable : List (Exposure.ExposureEntry protocolSig) :=
  [⟨.name A_send, [(Reveal, .mvar ⟨0⟩)]⟩,
   ⟨.name B_reply, [(Reveal, .mvar ⟨0⟩)]⟩]

def registry_exposureFollowed : List (List (protocolSig.FactSym × Nat)) :=
  [[(.ToA, 0)], [(.StA, 0), (.ToB, 0)]]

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
    (AC.ofAC_layerAtomsClosed _) (by decide) (GRuleRegistry.frFromFresh_of_B (by decide))
    registry_exposureTable_valid (fun _ => True) hv hn

instance (priority := mid) : Refutation.Checker.DefaultGraphSources registry :=
  ⟨[registry_exposureGraphSource]⟩

instance : Refutation.Checker.CertifiedGraphSources registry [registry_exposureGraphSource] :=
  ⟨List.forall_mem_singleton.mpr registry_exposureGraphSource_extendsOn⟩

/-! ## The bridge from the textbook attacker

As over multiset union: the AC theory does not cancel, so the attacker's knowledge comes from his
constructions (`KUOrigin.of_roots`), and the model has no union. -/

def registryDestructorConstructions : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := DestructorConstructions.okB_of_default rfl rfl (by decide +kernel)
  normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
    (RTheory.ofAC_unionAt_of_not_opaque _)
  origin := fun hok => DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
      (RTheory.ofAC_unionAt_of_not_opaque _))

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

/-! ## The lemmas

The file's lemmas, with the formulas the reader read, as statements of this model. -/

namespace Lemmas

/-- `same_key`, read by the reader (`CombKey.Lemmas.same_key`), of this model. -/
abbrev same_key : Prop :=
  model.Sat (⟨_, rfl⟩ : {φ // CombKey.Lemmas.same_key = CombKey.model.Sat φ}).1

/-- `key_secret`, read by the reader (`CombKey.Lemmas.key_secret`), of this model. -/
abbrev key_secret : Prop :=
  model.Holds (⟨_, rfl⟩ : {φ // CombKey.Lemmas.key_secret = CombKey.model.Holds φ}).1

end Lemmas

end Patched

end Tamalean.Examples.UserTheory
