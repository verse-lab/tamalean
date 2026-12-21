module

public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
public import Tamalean.Metatheory.Proof.Checker.RedundancySlices

/-!
# The built-in redundancy criteria over a theory that cancels at most to an argument

A theory whose normal forms leave its layer only as one of the arguments
(`GTheory.OffLayerArgument`) never lets the attacker extract anything: the normal form of an
application of one of its symbols to normal forms is an application of a symbol of the theory, or
one of those arguments, which the attacker knew already.  Associative and commutative symbols,
with a unit or without, kept symbols, and merges of two summands into one on the layer are such.
So no deconstruction at such a symbol is ever needed: whatever it concludes, the attacker builds
from its arguments, or knew.  Normal deduction over such a theory (`deduction`) says:

* **a normal application** is one whose normal form is on the layer (`normalApp`), which is what
  normal construction asks of a construction (Tamarin's N1 at the root);
* **no deconstruction at a theory symbol is admitted** (`admits` is constantly false), which the
  forbidden patterns read off every rule (`patterns`, `never`): the search drops every
  `d_g_i` at a theory symbol, and with it the chains `KD(x)` → `KD(g(x, y))` → … they build;
* **every symbol follows every other**.

The two closures the criteria take from a theory are proved outright (`closure`, `orderClosure`):
the closure of normal deduction is the construction from the arguments when the application is
normal, and otherwise its normal form is a known argument; the closure of deconstruction before
construction is never asked for, since no deconstruction is admitted.  Both are local
(`localClosure`, `localOrderClosure`): they hold for any tests that agree with the theory's at its
symbols, so the theory's slice (`slice`) composes with another theory's (`Slice.union`).  The
criteria (`Requirements.criteria`) are sound with no hypothesis (`Requirements.holds_iff`), given
the carrier's construction laws.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A normal form leaves the theory's layer only as one of the arguments**: at a symbol of
`inT`, the normal form of an application to normal forms is on the layer, or one of them. -/
def GTheory.OffLayerArgument (T : GTheory Sig) (inT : Sig.FunSym → Bool) : Prop :=
  ∀ g, inT g = true → ∀ args : List Sig.GTerm, (∀ a ∈ args, T.normTerm a = a) →
    onLayer inT (T.normTerm (.func g args)) = false → T.normTerm (.func g args) ∈ args

end Tamalean.Engine

namespace Tamalean.Metatheory.Theories.NonCancelling
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests -/

/-- **Normal deduction over a theory that cancels at most to an argument**, with the carrier
`T`: an application is normal when its normal form is on the layer, and no deconstruction is
admitted. -/
def deduction (T : GTheory Sig) (inT : Sig.FunSym → Bool) : TheoryDeduction Sig where
  inT := inT
  normalApp := nonCancellingNormalApp T inT
  admits := constFalse₄
  notFollows := []

/-- **The tests on the patterns of a context**: no deconstruction rule at a theory symbol has an
admitted instance. -/
def patterns (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool) :
    NormalDeduction.PatternTests registry (deduction registry.theory inT) where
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

/-- **`coerce` a list of known terms where needed**: every later run is extended to one with `KU`
of each. -/
theorem coerceAll_extends {D : TheoryDeduction Sig}
    (hco : AttackerRules.coerce Sig ∈ registry.rules)
    {acc : GDetailedTrace Sig} {t : GState Sig} (hacc : GSteps registry initialState acc t) :
    ∀ (vs : List Sig.GTerm), (∀ v ∈ vs, Known t v) → ∀ {cur : GDetailedTrace Sig}
      {t₁ : GState Sig}, normalDeduction D cur → t.persistent ⊆ t₁.persistent →
      ∃ t', Extends registry D cur t₁ (vs.flatMap (coerceTo registry acc)) t' ∧
        ∀ v ∈ vs, GFact.KU v ∈ t'.persistent
  | [], _, _, t₁, hcur, _ => ⟨t₁, Extends.refl hcur t₁, fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, hk, _, _, hcur, hsub => by
      obtain ⟨t₂, h₁, hv⟩ := coerceTo_extends (D := D) hco hacc (hk v (by simp)) hcur hsub
      obtain ⟨t₃, h₂, hvs⟩ := coerceAll_extends hco hacc vs (fun w hw => hk w (by simp [hw]))
        h₁.criterion (fun _ h => h₁.le.2 (hsub h))
      refine ⟨t₃, by simpa only [List.flatMap_cons] using h₁.trans h₂, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h₂.le.2 hv
      · exact hvs w hw

/-- **The closure of normal deduction, locally**: for a normal application, `coerce` the
arguments where needed, then the construction; otherwise the normal form is one of the arguments,
known already.  It holds for any tests that agree with the theory's at its symbols, so it composes
with any other theory's (`LocalClosure.union`).  It reads `coerce` and the construction rules from
the registry's shape, and that the theory's symbols are constructors. -/
def localClosure (inT : Sig.FunSym → Bool) (hco : AttackerRules.coerce Sig ∈ registry.rules)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hnd : ∀ g, inT g = true → Sig.isDestructor g = false)
    (hoff : registry.theory.OffLayerArgument inT) :
    LocalClosure registry (deduction registry.theory inT) where
  exists_block := ⟨fun acc g args =>
      if hg : Sig.isDestructor g = false then
        args.flatMap (coerceTo registry acc) ++ [kuStep registry g hg args]
      else [], by
    intro D hD _ acc t g args hacc hnd' _ hg hlen hargs hnot
    dsimp only
    cases hon : onLayer inT (registry.theory.normTerm (.func g args)) with
    | false =>
        exact absurd (hargs _ (hoff g hg args (fun a ha => (hargs a ha).1) hon)).2 hnot
    | true =>
        have hgd := hnd g hg
        obtain ⟨t₁, h₁, hKU⟩ := coerceAll_extends (D := D)
          hco hacc args (fun v hv => (hargs v hv).2) hnd' (fun _ h => h)
        obtain ⟨_, _, _, hs⟩ := hsplit
        have hmap : args.map registry.theory.normTerm = args :=
          (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
        obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D)
          (kuApply_mem_of_split hs hgd) h₁.criterion hlen (t := t₁)
          (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
          (fun _ => by
            rw [hD.normalApp g hg]
            change onLayer _ _ = true
            rw [hmap]
            exact hon)
        exact ⟨t₂, by rw [dite_eq_left hgd]; exact h₁.trans h₂, .inl hres⟩⟩

/-- **The closure of normal deduction.** -/
def closure (hn : NormalConstruction.Requirements registry)
    (hoff : registry.theory.OffLayerArgument hn.inT) :
    TheoryClosure registry (deduction registry.theory hn.inT) :=
  (localClosure hn.inT hn.coerce_mem hn.split (fun _ h => hn.not_destructor h) hoff).toClosure
    fun g hgd hgT args => (hn.roots g hgd hgT args).1

/-- **The closure of deconstruction before construction, locally**: never asked for, since no
deconstruction at the theory's symbols is admitted. -/
def localOrderClosure (T : GTheory Sig) (inT : Sig.FunSym → Bool)
    (heads : List (TransparentHead registry)) :
    LocalOrderClosure registry (deduction T inT) heads where
  unfollowed := false
  unfollowed_of _ h := absurd h List.not_mem_nil
  exists_block := ⟨fun _ _ _ => [], by
    intro D hD _ _ _ _ _ _ _ g i _ _ _ _ _ hg hi hrule hadm
    have h := hadm g i (hD.inT g hg) hi hrule
    rw [hD.admits g hg] at h
    exact absurd h Bool.false_ne_true⟩

/-- **The closure of deconstruction before construction.** -/
def orderClosure (T : GTheory Sig) (inT : Sig.FunSym → Bool)
    (heads : List (TransparentHead registry)) :
    DeductionOrder.OrderClosure registry (deduction T inT) heads where
  unfollowed := false
  exists_block := ⟨fun _ _ _ => [], by
    intro _ _ _ _ g i _ _ _ _ _ hg hi hrule hadm
    exact absurd (hadm g i hg hi hrule) Bool.false_ne_true⟩

/-- **The theory's slice**, for a model over several theories: its symbols `inT` are
constructors, decided with normal construction's check of them (`okB`), and the carrier's law
holds for them. -/
def slice (inT : Sig.FunSym → Bool) (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hoff : registry.theory.OffLayerArgument inT) (heads : List (TransparentHead registry)) :
    Slice registry heads where
  tests := deduction registry.theory inT
  onLayer _ _ _ _ _ h := h
  notFollows p hp := absurd hp List.not_mem_nil
  commutative _ _ _ _ _ := rfl
  canonical g _ hg h := by
    change onLayer _ _ = true
    rw [h]
    exact hg
  closure := localClosure inT (NormalConstruction.okB_parts hok).1 hsplit
    (fun _ h => NormalConstruction.okB_not_destructor hok h) hoff
  patterns := patterns registry inT
  order := some (localOrderClosure registry.theory inT heads)

end Closures

/-! ## The requirements -/

/-- **What the criteria need of a registry over a theory that cancels at most to an argument**:
normal construction's requirements (`normal`), the carrier's law (`offLayer`), and the checks the
kernel decides: every rule that reads `KD` is one the elimination covers (`readers`), the
commutative criterion's requirements (`commutative`), whose symbols are theory symbols
(`commutativeTheory`), and fresh names' check of the rules (`construction`). -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Type where
  normal : NormalConstruction.Requirements registry
  offLayer : registry.theory.OffLayerArgument normal.inT
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all normal.inT = true
  construction : FreshNames.constructOkB registry = true

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  (C : Requirements registry) (heads : List (TransparentHead registry))

/-- The tests over the registry's carrier. -/
abbrev tests : TheoryDeduction Sig := deduction registry.theory C.normal.inT

/-- **Normal deduction's requirements.** -/
def requirements : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := C.readers
  notFollows := rfl
  onLayer _ _ _ _ _ h := h
  closure := closure C.normal C.offLayer
  commutative _ _ _ _ _ := rfl
  patterns := patterns registry C.normal.inT

/-- **Deconstruction before construction's requirements.** -/
def order : DeductionOrder.Requirements registry heads where
  deduction := C.requirements
  commutative := C.commutative
  commutativeTheory := C.commutativeTheory
  closure := orderClosure registry.theory C.normal.inT heads

/-- **Fresh names' requirements**, with the carrier's construction laws: an application that is
its own normal form is on the layer. -/
def fresh (laws : registry.theory.ConstructionLaws) :
    DeductionOrder.FreshRequirements registry C.tests where
  construction := .ofCheck C.construction laws
  canonical g _ hg h := by
    change onLayer _ _ = true
    rw [h]
    exact hg

/-- **The built-in criteria over the theory.** -/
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

end Requirements

end Tamalean.Metatheory.Theories.NonCancelling
