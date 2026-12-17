module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin

/-!
# The built-in redundancy criteria over the module, modulo two stated gaps

A model over `diffie-hellman-additive` gets the built-in criteria (`Builtin.criteria`) with the
module's normal deduction (`deduction`), once two facts are proved that this file states as
hypotheses (the **gaps**): the two closures of the known terms that the criteria's eliminations
take from a theory (`ClosureGap`, `OrderGap`), besides the carrier's construction laws
(`GTheory.ConstructionLaws`).  With them, a bridgeable formula holds on every trace exactly when
it holds on the traces the criteria keep (`DeductionRequirements.holds_iff`).  The traces kept
do not depend on how the gaps are closed (`DeductionRequirements.criteriaWith_nonRedundant`).

**The tests** (`deduction`), at the module's eight symbols, read normal forms through their
layer atoms (`layerAtoms`), the alien subterms the normalizer rearranges but never invents
(`top_layerAtomsClosed`):

* **a normal application** (`normalApp`) concludes a term on the layer whose layer atoms are its
  arguments', with their multiplicities: nothing cancels (`x + -x`, `x^DH_zero`), nothing is
  duplicated (`x * (y + z)`, `(x · y)^z`), and the result is no alien (`x * one`).  An exponent
  tower that merges (`(g^x)^y`) is one: it loses no atom;
* **an admitted deconstruction** (`admits`) reads `KD` of an application of a module symbol, and
  concludes an application that is not normal; none at the second argument of a commutative
  symbol (the commutative criterion's);
* **no deconstruction at the first argument of `add`, `mult`, `exp` or `gmult` reads what another
  at that symbol concluded** (`single`): two in a row are one, with the product (or sum) of their
  keys.

The forbidden patterns run one test (`patterns`): no deconstruction at a module symbol reads `KD`
of a term off the layer, such as a fresh name or `pk(~k)`.

**What is proved here**: the tests' laws that the criteria's requirements ask of a theory
(`onLayer_of_normalApp`, `normalApp_of_normal`, `admits_one_comm`, `patterns`), and the assembly
of `NormalDeduction.Requirements`, `DeductionOrder.Requirements` and
`DeductionOrder.FreshRequirements` from the gaps, with the checks of a model's rules that the
kernel decides (`DeductionRequirements`).

**The gaps** are about the module alone.  `ClosureGap` and `OrderGap` say that the attacker's
knowledge is closed under the module's symbols by steps that meet the criteria: the analogue,
over a commutative ring and a module over it, of xor's closure (`Xor.DeductionClosure`, the
sum of a term's leaves) and of the DH group's (`DHGroup.DeductionClosure`).  The carrier's
construction laws, which the criteria take too, are proved (`constructionLaws_withDestructors`,
`Construction.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests -/

section Tests

variable (T : GTheory Sig) (inT : Sig.FunSym → Bool)

/-- **A normal application**: the normal form of `g(args)` is on the layer, and its layer atoms
are those of the arguments, with their multiplicities. -/
def normalApp (g : Sig.FunSym) (args : List Sig.GTerm) : Bool :=
  onLayer inT (T.normTerm (.func g args)) &&
    (layerAtoms inT (T.normTerm (.func g args))).isPerm (args.flatMap (layerAtoms inT))

/-- The arguments of a deconstruction at position `i`: `t` there, the keys around it. -/
def argsAt (i : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm) : List Sig.GTerm :=
  keys.take i ++ t :: keys.drop i

/-- **An admitted deconstruction**: it reads `KD` of an application of a theory symbol, not at
the second argument of a commutative symbol, and the application it concludes is not normal. -/
def admits (g : Sig.FunSym) (i : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm) : Bool :=
  onLayer inT t && !(i == 1 && decide (g ∈ T.commutative)) && !normalApp T inT g (argsAt i t keys)

/-- The symbols whose deconstruction at the first argument does not follow itself. -/
def single (S : Symbols Sig.toGTermSignature) : List Sig.FunSym := [S.add, S.mult, S.exp, S.gmult]

/-- **The module's normal deduction.** -/
def deduction (S : Symbols Sig.toGTermSignature) : TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp T inT
  admits := admits T inT
  single := single S

end Tests

section Laws

variable {T : GTheory Sig} {inT : Sig.FunSym → Bool}

/-- A normal application concludes a term on the layer. -/
theorem onLayer_of_normalApp {g : Sig.FunSym} {args : List Sig.GTerm}
    (h : normalApp T inT g args = true) : onLayer inT (T.normTerm (.func g args)) = true := by
  simp only [normalApp, Bool.and_eq_true] at h
  exact h.1

/-- An application of a theory symbol that is its own normal form is normal. -/
theorem normalApp_of_normal {g : Sig.FunSym} {args : List Sig.GTerm} (hg : inT g = true)
    (h : T.normTerm (.func g args) = .func g args) : normalApp T inT g args = true := by
  simp only [normalApp, h, Bool.and_eq_true]
  refine ⟨by simp [onLayer, hg], ?_⟩
  rw [layerAtoms_func_in hg]
  exact List.isPerm_iff.mpr (List.Perm.refl _)

/-- No deconstruction is admitted at the second argument of a commutative symbol. -/
theorem admits_one_comm {g : Sig.FunSym} (hg : g ∈ T.commutative) (t : Sig.GTerm)
    (keys : List Sig.GTerm) : admits T inT g 1 t keys = false := by
  simp [admits, hg]

/-- No deconstruction is admitted of a term off the layer. -/
theorem admits_of_offLayer {g : Sig.FunSym} {i : Nat} {t : Sig.GTerm}
    (h : onLayer inT t = false) (keys : List Sig.GTerm) : admits T inT g i t keys = false := by
  simp [admits, h]

end Laws

/-- **The tests on the patterns of a context**: no deconstruction at a theory symbol reads `KD`
of a term off the layer (`offLayerPattern`, normal construction's test: a term the context sorts,
an application of a constructor outside the theory, such as `pk(~k)`). -/
def patterns (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry) (S : Symbols Sig.toGTermSignature) :
    NormalDeduction.PatternTests registry (deduction registry.theory hn.inT S) where
  never := constFalse₂
  unadmitted _ _ sorted p := offLayerPattern hn.inT registry.theory sorted p
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound h := absurd h Bool.false_ne_true
  unadmitted_sound hs h keys := admits_of_offLayer (offLayerPattern_sound hn hs h) keys
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-! ## The gaps -/

section Gaps

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)

/-- **Gap 1, the closure of normal deduction**: from a run that meets the criterion and derives
nothing twice, in which the normal arguments of an application of a theory symbol are known,
a block of steps that keep the criterion makes the application's normal form known
(`TheoryClosure`). -/
def ClosureGap : Prop := Nonempty (TheoryClosure registry D)

/-- **Gap 2, the closure of deconstruction before construction**: for an admitted deconstruction
at a theory symbol whose keys the run has as `KU` and whose `KD` premise it knows, but not its
conclusion, a block of steps that keep the criteria makes the conclusion known as `KU`
(`DeductionOrder.OrderClosure`, with blocks that may deconstruct at a symbol of `single` and no
forbidden step). -/
def OrderGap (heads : List (TransparentHead registry)) : Prop :=
  ∃ block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig,
    ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {st : GStep Sig}
      {g : Sig.FunSym} {i : Nat}, (fresh = true → DeductionOrder.FreshFacts registry D) →
      GSteps registry initialState acc t → DeductionOrder.Kept registry D heads fresh acc →
      DerivedOnce acc →
      st.theory = registry.theory → D.inT g = true → i < Sig.funArity g →
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
      (∀ k < Sig.funArity g, k ≠ i →
        GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
      Known t (registry.theory.normTerm (st.valuation ⟨i⟩)) →
      ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
      ∃ t', DeductionOrder.GrowsBy registry D heads true fresh acc t (block fresh acc st) t' ∧
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent

variable {registry D}

/-- The closure of Gap 1. -/
noncomputable def theoryClosure (h : ClosureGap registry D) : TheoryClosure registry D :=
  Classical.choice h

/-- The closure of Gap 2. -/
noncomputable def orderClosure {heads : List (TransparentHead registry)}
    (h : OrderGap registry D heads) : DeductionOrder.OrderClosure registry D heads where
  block := Classical.choose h
  singles := true
  spec := by
    intro fresh acc t st g i hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk
    refine Classical.choose_spec h hF hacc hk honce hth hg hi hrule hadm hkeys ?_ hnk
    rcases hprem with ⟨h₁, -⟩ | ⟨-, h₂⟩ | ⟨-, h₃, -⟩
    · exact .inl h₁
    · exact h₂
    · cases h₃

end Gaps

/-! ## The requirements -/

/-- **What the criteria need of a registry over the module, but the gaps**: normal
construction's requirements (`normal`, which the frontend emits for every model over the
module), and the checks the kernel decides: every rule that reads `KD` is one the elimination
covers (`readers`), the symbols of `single` are theory symbols with an argument (`single`), the
commutative criterion's requirements (`commutative`), whose symbols are theory symbols
(`commutativeTheory`), and fresh names' check of the rules (`construction`). -/
structure DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type where
  normal : NormalConstruction.Requirements registry
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true
  single : (single S).all (fun g => normal.inT g && decide (0 < Sig.funArity g)) = true
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all normal.inT = true
  construction : FreshNames.constructOkB registry = true

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (heads : List (TransparentHead registry))

/-- The module's tests over the registry's carrier. -/
abbrev tests : TheoryDeduction Sig := deduction registry.theory C.normal.inT S

/-- **Normal deduction's requirements**, with the closure `tc`. -/
def requirements (tc : TheoryClosure registry C.tests) : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := C.readers
  single := C.single
  onLayer _ _ _ _ _ h := onLayer_of_normalApp h
  closure := tc
  commutative _ hg _ t keys := admits_one_comm hg t keys
  patterns := patterns registry C.normal S

/-- **Deconstruction before construction's requirements**, with the closures `tc` and `oc`. -/
def order (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) :
    DeductionOrder.Requirements registry heads where
  deduction := C.requirements tc
  commutative := C.commutative
  commutativeTheory := C.commutativeTheory
  closure := oc

/-- **Fresh names' requirements**, with the carrier's construction laws. -/
def fresh (laws : registry.theory.ConstructionLaws) :
    DeductionOrder.FreshRequirements registry C.tests where
  construction := .ofCheck C.construction laws
  canonical _ _ hg h := normalApp_of_normal hg h

/-- **The built-in criteria over the module**, with the closures `tc`, `oc` and the laws. -/
def criteriaWith (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads)
    (laws : registry.theory.ConstructionLaws) : RedundancyCriteria registry :=
  Builtin.criteria registry heads (C.order heads tc oc) (C.fresh laws)

/-- The checker's evidence for them. -/
@[instance_reducible]
def evidenceWith (hm : MergeFacts registry) (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads)
    (laws : registry.theory.ConstructionLaws) :
    Refutation.Checker.ReductionEvidence (C.criteriaWith heads tc oc laws) :=
  Builtin.evidence registry heads hm (C.order heads tc oc) (C.fresh laws)

theorem evidenceWith_sound (hm : MergeFacts registry) (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads)
    (laws : registry.theory.ConstructionLaws) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (C.criteriaWith heads tc oc laws) (C.evidenceWith heads hm tc oc laws) :=
  Builtin.evidence_sound registry heads hm (C.order heads tc oc) (C.fresh laws)

/-- **The traces the criteria keep**: normal construction, the module's normal deduction,
pairing, the merges, the commutative criterion, deconstruction before construction with fresh
names, and the product split and forbidden deconstructions, which keep every trace here. -/
def NonRedundant (dt : GDetailedTrace Sig) : Prop :=
  normalConstructionCriterion C.normal.inT dt ∧ normalDeduction C.tests dt ∧
    pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
    CommutativeDeconstruction.criterion registry dt ∧
    DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
    freshNamesCriterion dt

/-- **The criteria keep the same traces however the gaps are closed.** -/
theorem criteriaWith_nonRedundant (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) (hoc : oc.forbidden = constFalse)
    (laws : registry.theory.ConstructionLaws) (dt : GDetailedTrace Sig) :
    (C.criteriaWith heads tc oc laws).NonRedundant dt ↔ C.NonRedundant heads dt := by
  refine Builtin.nonRedundant_iff.trans ?_
  unfold NonRedundant
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, -⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, GroupSplit.criterion_nil dt, fun st _ => ?_⟩
    show oc.forbidden st = false
    rw [hoc]
    rfl

/-! ## Soundness, modulo the gaps -/

variable {heads}

/-- **The criteria over the module**, from the gaps. -/
noncomputable def criteria (h₁ : ClosureGap registry C.tests)
    (h₂ : OrderGap registry C.tests heads) (h₃ : registry.theory.ConstructionLaws) :
    RedundancyCriteria registry :=
  C.criteriaWith heads (theoryClosure h₁) (orderClosure h₂) h₃

/-- **The criteria are a sound optimization, modulo the gaps**: a bridgeable formula holds on
every trace exactly when it holds on the traces the criteria keep. -/
theorem holds_iff (h₁ : ClosureGap registry C.tests) (h₂ : OrderGap registry C.tests heads)
    (h₃ : registry.theory.ConstructionLaws) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry (C.criteria h₁ h₂ h₃) :=
  RedundancyCriteria.holds_iff _ hb

/-- **A proof over the traces the criteria keep, with any closures, proves the formula over
every trace, modulo the gaps.** -/
theorem holds_of_holdsNonRedundant (h₁ : ClosureGap registry C.tests)
    (h₂ : OrderGap registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) (tc : TheoryClosure registry C.tests)
    (oc : DeductionOrder.OrderClosure registry C.tests heads) (hoc : oc.forbidden = constFalse)
    (laws : registry.theory.ConstructionLaws)
    (h : φ.HoldsNonRedundant registry (C.criteriaWith heads tc oc laws)) :
    φ.Holds registry := by
  refine (C.holds_iff h₁ h₂ h₃ hb).mpr fun dt hv hn => h dt hv ?_
  rw [C.criteriaWith_nonRedundant heads tc oc hoc laws]
  exact (C.criteriaWith_nonRedundant heads (theoryClosure h₁) (orderClosure h₂) rfl h₃ dt).mp hn

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
