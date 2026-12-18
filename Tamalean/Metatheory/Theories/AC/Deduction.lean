module

public import Tamalean.Metatheory.Theories.DHModule.Deduction
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theory.RTheorySound
import Tamalean.Metatheory.Theory.ACNormalizeSpec

/-!
# The built-in redundancy criteria over associative-commutative symbols, proved

A theory whose symbols are associative and commutative and nothing else never cancels: the
normal form of an application of one of its symbols to normal forms is the application, flattened
and sorted (`ACNormal`, Tamarin's N1 for constructions).  So every construction at such a symbol is
normal, and no deconstruction at one is ever needed: whatever it concludes, the attacker builds
from its arguments.  Normal deduction over such a theory (`deduction`) therefore says:

* **every application is normal** (`normalApp` is constantly true);
* **no deconstruction at a theory symbol is admitted** (`admits` is constantly false), which the
  forbidden patterns read off every rule (`patterns`, `never`): the search drops every
  `d_g_i` at an AC symbol, and with it the chains `KD(x)` → `KD(g(x, y))` → … they build;
* **no symbol is `single`**.

The two closures the criteria take from a theory are then proved outright (`closure`,
`orderClosure`): the closure of normal deduction is the construction from the arguments (the case
of a normal application of `DHModule.closureGap_of_core`, which is every case here), and the
closure of deconstruction before construction is never asked for, since no deconstruction is
admitted (`DHModule.OrderCore` is vacuous).  The criteria (`DeductionRequirements.criteria`) are
sound with no hypothesis (`DeductionRequirements.holds_iff`), given the carrier's construction
laws.

The carrier of a model over AC symbols, `RTheory.ofAC A` with the model's destructor equations,
is `ACNormal` (`acNormal_withDestructors`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.AC
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Theories.DHModule (coerceAll_extends)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests -/

/-- **Normal deduction over AC symbols**: every application is normal, and no deconstruction is
admitted. -/
def deduction (inT : Sig.FunSym → Bool) : TheoryDeduction Sig where
  inT := inT
  normalApp := constTrue₂
  admits := constFalse₄
  single := []

/-- **The carrier never cancels at the symbols `inT`**: the normal form of an application to
normal forms is its canonical arrangement (Tamarin's N1). -/
def ACNormal (T : GTheory Sig) (inT : Sig.FunSym → Bool) : Prop :=
  ∀ g, inT g = true → ∀ args : List Sig.GTerm, (∀ a ∈ args, T.normTerm a = a) →
    T.normTerm (.func g args) = T.acCanon (.func g args)

/-- An application of a symbol of `inT` to normal forms stays on the layer. -/
theorem ACNormal.onLayer {T : GTheory Sig} {inT : Sig.FunSym → Bool} (h : ACNormal T inT)
    {g : Sig.FunSym} (hg : inT g = true) {args : List Sig.GTerm}
    (hargs : ∀ a ∈ args, T.normTerm a = a) : onLayer inT (T.normTerm (.func g args)) = true := by
  obtain ⟨bs, hbs⟩ := T.acCanon_law.head g args
  rw [h g hg args hargs, hbs]
  exact hg

/-- **The tests on the patterns of a context**: no deconstruction rule at a theory symbol has an
admitted instance. -/
def patterns (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool) :
    NormalDeduction.PatternTests registry (deduction inT) where
  never := constTrue₂
  unadmitted := constFalse₄
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound _ _ _ := rfl
  unadmitted_sound _ h := absurd h Bool.false_ne_true
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-! ## The closures -/

section Closures

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The closure of normal deduction**: `coerce` the arguments where needed, then the
construction, which is normal. -/
def closure (hn : NormalConstruction.Requirements registry) :
    TheoryClosure registry (deduction hn.inT) where
  block acc g args :=
    if hg : Sig.isDestructor g = false then
      args.flatMap (coerceTo registry acc) ++ [kuStep registry g hg args]
    else []
  spec := by
    intro acc t g args hacc hnd _ hg hlen hargs _
    have hgd := hn.not_destructor hg
    obtain ⟨t₁, h₁, hKU⟩ := coerceAll_extends (D := deduction hn.inT) hn.coerce_mem hacc args
      (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
    obtain ⟨_, _, _, hs⟩ := hn.split
    obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := deduction hn.inT)
      (kuApply_mem_of_split hs hgd) h₁.criterion hlen (t := t₁)
      (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha) (fun _ => rfl)
    exact ⟨t₂, by rw [dite_eq_left hgd]; exact h₁.trans h₂, .inl hres⟩

/-- **The closure of deconstruction before construction**: never asked for, since no
deconstruction is admitted. -/
def orderClosure (inT : Sig.FunSym → Bool) (heads : List (TransparentHead registry)) :
    DeductionOrder.OrderClosure registry (deduction inT) heads where
  block _ _ _ := []
  singles := false
  spec _ _ _ _ _ hg hi hrule hadm := absurd (hadm _ _ hg hi hrule) Bool.false_ne_true

end Closures

/-! ## The requirements -/

/-- **What the criteria need of a registry over AC symbols**: normal construction's requirements
(`normal`), a carrier that never cancels at their symbols (`canonical`), and the checks the
kernel decides: every rule that reads `KD` is one the elimination covers (`readers`), the
commutative criterion's requirements (`commutative`), whose symbols are theory symbols
(`commutativeTheory`), and fresh names' check of the rules (`construction`). -/
structure DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    Type where
  normal : NormalConstruction.Requirements registry
  canonical : ACNormal registry.theory normal.inT
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all normal.inT = true
  construction : FreshNames.constructOkB registry = true

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  (C : DeductionRequirements registry) (heads : List (TransparentHead registry))

/-- The tests over the registry's carrier. -/
abbrev tests : TheoryDeduction Sig := deduction C.normal.inT

/-- **Normal deduction's requirements.**  A construction at a theory symbol is its own normal
form up to the arrangement of its arguments (`irreducibleACAt`). -/
def requirements : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := C.readers
  single := rfl
  onLayer _ _ hg _ hargs _ := C.canonical.onLayer hg hargs
  closure := closure C.normal
  commutative _ _ _ _ _ := rfl
  patterns := patterns registry C.normal.inT
  irreducibleACAt := Sig.funSymbols.filter C.normal.inT
  irreducibleACAt_sound g hg :=
    ⟨(List.mem_filter.mp hg).2, fun args _ hargs _ =>
      C.canonical g (List.mem_filter.mp hg).2 args hargs⟩

/-- **Deconstruction before construction's requirements.** -/
def order : DeductionOrder.Requirements registry heads where
  deduction := C.requirements
  commutative := C.commutative
  commutativeTheory := C.commutativeTheory
  closure := orderClosure C.normal.inT heads

/-- **Fresh names' requirements**, with the carrier's construction laws. -/
def fresh (laws : registry.theory.ConstructionLaws) :
    DeductionOrder.FreshRequirements registry C.tests where
  construction := .ofCheck C.construction laws
  canonical _ _ _ _ := rfl

/-- **The built-in criteria over AC symbols.** -/
def criteria (laws : registry.theory.ConstructionLaws) : RedundancyCriteria registry :=
  Builtin.criteria registry heads (C.order heads) (C.fresh laws)

/-- The checker's evidence for them. -/
@[instance_reducible]
def evidence (hm : MergeFacts registry) (laws : registry.theory.ConstructionLaws) :
    Refutation.Checker.ReductionEvidence (C.criteria heads laws) :=
  Builtin.evidence registry heads hm (C.order heads) (C.fresh laws)

theorem evidence_sound (hm : MergeFacts registry) (laws : registry.theory.ConstructionLaws) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (C.criteria heads laws) (C.evidence heads hm laws) :=
  Builtin.evidence_sound registry heads hm (C.order heads) (C.fresh laws)

/-- **The criteria are a sound optimization**: a bridgeable formula holds on every trace exactly
when it holds on the traces the criteria keep. -/
theorem holds_iff (laws : registry.theory.ConstructionLaws) {φ : TraceFormula Sig}
    (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry (C.criteria heads laws) :=
  RedundancyCriteria.holds_iff _ hb

end DeductionRequirements

/-! ## The carrier over AC symbols -/

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization in
/-- **The AC engine with a model's destructor equations never cancels** at its symbols: at a
declared symbol no destructor equation applies, and the engine sorts the flattened
application. -/
theorem acNormal_withDestructors (A : Tamalean.Engine.AC.ACSpec Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (RTheory.ofAC A).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC A)) :
    ACNormal (GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd))
      (RTheory.ofAC A).theorySymbol := by
  intro g hg args hargs
  have hop : (RTheory.ofAC A).isOpaque g = false := by simpa [RTheory.theorySymbol] using hg
  have hnone : D.ruleFor g = none := by
    cases h : D.ruleFor g with
    | none => rfl
    | some r =>
        obtain ⟨hr, rfl⟩ := D.ruleFor_some h
        rw [hd.head_opaque r hr] at hop
        cases hop
  have hac : ∀ a ∈ args, Tamalean.Engine.AC.acNorm A a = a := fun a ha => by
    have := (GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd)).acCanon_law.normal a
    rw [hargs a ha] at this
    exact this
  have hmap : args.map (norm (destrTop (RTheory.ofAC A) D)) = args :=
    (List.map_congr_left hargs).trans (List.map_id _)
  change norm (destrTop (RTheory.ofAC A) D) (.func g args) =
    Tamalean.Engine.AC.acNorm A (.func g args)
  rw [norm_func, hmap,
    destrTop_of_none _ D hnone, Tamalean.Metatheory.AC.acNorm_func,
    (List.map_congr_left hac).trans (List.map_id _)]
  rfl

end Tamalean.Metatheory.Theories.AC
