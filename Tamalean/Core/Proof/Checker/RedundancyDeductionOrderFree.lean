module

public import Tamalean.Core.Proof.Checker.RedundancyDeductionOrder

/-!
# The criteria with normal deduction on a model without theory symbols

`Builtin.deductionOrderFreshCriteria` bundles normal construction, normal deduction, pairing, the
merges, deconstruction at the first argument of a commutative symbol, and deconstruction before
construction with fresh names (`RedundancyDeductionOrder.lean`).  It is proved once, generic in
what a theory supplies (`TheoryDeduction`, `TheoryClosure`, `DeductionOrder.OrderClosure`), and a
model over Diffie–Hellman or xor declares it.  The conditions about a theory restrict only steps
at its symbols, so on a model without theory symbols they hold of every trace.  This file gives
the bundle to such a model:

* **the theory without symbols** (`TheoryDeduction.empty`), with empty blocks
  (`TheoryClosure.empty`, `DeductionOrder.OrderClosure.empty`), whose specifications read a
  theory symbol and so hold vacuously;
* **its requirements, the checks its proofs read**, which the kernel decides once per model
  (`DeductionOrder.Requirements.ofEmpty`, `DeductionOrder.FreshRequirements.ofConstruction`): the
  registry's shape (`ProtocolSplit`), normal construction's check of it (`coerce`, fresh names
  from `fr` alone), the rules that read `KD` (`NormalDeduction.readerOkB`), no commutative symbol,
  and what building a term from public names needs (`FreshNames.Construction`); and the carrier's
  law that keeps the other constructors' roots off the theory's layer, which without theory
  symbols is the law that keeps argument-wise roots (`GTheory.offLayerRoots_empty_iff`), as a
  free carrier and a ground layer over one have.  They ask less than the requirements of the
  built-in criteria with options (`FreshNames.Requirements`, `DeconstructionFirst.Requirements`);
* **the traces it keeps** (`Builtin.nonRedundant_iff_deductionOrderFresh_empty`): on such a model
  the conditions about a theory hold of every trace, so the bundle keeps exactly the traces that
  meet the criteria that apply without theory symbols: pairing, the two merges, deconstruction
  before construction and fresh names.
-/

public section

namespace Tamalean.Core

open Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## The theory without symbols -/

/-- **The theory without symbols**: no symbol is the theory's, and no deconstruction is declared
not to follow itself.  Its tests are never read. -/
@[expose] def TheoryDeduction.empty : TheoryDeduction Sig where
  inT _ := false
  normalApp _ _ := true
  admits _ _ _ _ := true
  single := []

@[simp] theorem TheoryDeduction.empty_inT (g : Sig.FunSym) :
    (TheoryDeduction.empty : TheoryDeduction Sig).inT g = false := rfl

@[simp] theorem TheoryDeduction.empty_single :
    (TheoryDeduction.empty : TheoryDeduction Sig).single = [] := rfl

/-- **Normal construction holds of every trace** where no symbol is the theory's. -/
theorem normalConstructionCriterion_of_inT {inT : Sig.FunSym → Bool} (h : ∀ g, inT g = false)
    (dt : GDetailedTrace Sig) : normalConstructionCriterion inT dt :=
  fun _ _ g hg => absurd hg (by rw [h g]; decide)

/-- **Normal deduction holds of every trace** where no symbol is the theory's and none is declared
not to follow itself. -/
theorem normalDeduction_of_inT {D : TheoryDeduction Sig} (h : ∀ g, D.inT g = false)
    (hs : D.single = []) (dt : GDetailedTrace Sig) : normalDeduction D dt :=
  ⟨fun _ _ => ⟨fun g hg => absurd hg (by rw [h g]; decide),
      fun g _ hg => absurd hg (by rw [h g]; decide)⟩,
    List.pairwise_of_forall fun _ _ g hg => by rw [hs] at hg; cases hg⟩

/-- **The commutative criterion holds of every trace** where the carrier records no commutative
symbol. -/
theorem CommutativeDeconstruction.criterion_of_nil {registry : GRuleRegistry Sig}
    (h : registry.theory.commutative = []) (dt : GDetailedTrace Sig) :
    CommutativeDeconstruction.criterion registry dt :=
  fun _ _ f hf => by rw [h] at hf; cases hf

/-! ## Its requirements -/

/-- **The theory without symbols has an empty closure**: its specification reads a theory
symbol. -/
@[expose] def TheoryClosure.empty (registry : GRuleRegistry Sig) :
    TheoryClosure registry TheoryDeduction.empty where
  block _ _ _ := []
  spec _ _ _ hg := absurd hg (by simp)

/-- **The theory without symbols has an empty block in deconstruction before construction's first
pass**: its specification reads a theory symbol. -/
@[expose] def DeductionOrder.OrderClosure.empty (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) :
    DeductionOrder.OrderClosure registry TheoryDeduction.empty heads where
  block _ _ _ := []
  singles := false
  spec _ _ _ _ _ hg := absurd hg (by simp)

/-- **Without theory symbols, keeping the other constructors' roots off the theory's layer is
keeping argument-wise roots**: no term is on the empty layer. -/
theorem GTheory.offLayerRoots_empty_iff (T : GTheory Sig) :
    T.OffLayerRoots (fun _ => false) ↔ T.KeepsArgwiseRoots := by
  constructor
  · intro h g hg f hf vs bs heq
    exact (h g hg rfl vs).2 f hf bs heq
  · intro h g hg _ vs
    refine ⟨?_, fun f hf bs heq => h g hg f hf vs bs heq⟩
    generalize T.normTerm (.func g vs) = t
    cases t <;> rfl

/-- **Normal deduction's requirements for the theory without symbols**, from the registry's
shape (`split`), normal construction's check of the registry (`ok`: `coerce` among its rules and
fresh names from `fr` alone, as no symbol is the theory's), the carrier's law that keeps
argument-wise roots (`roots`), and the check of the rules that read `KD` (`readers`).  Its
pattern tests are none. -/
@[expose] def NormalDeduction.Requirements.ofEmpty {registry : GRuleRegistry Sig}
    (split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (ok : NormalConstruction.okB registry (fun _ => false) = true)
    (roots : registry.theory.KeepsArgwiseRoots)
    (readers : registry.rules.all (NormalDeduction.readerOkB registry fun _ => false) = true) :
    NormalDeduction.Requirements registry where
  deduction := TheoryDeduction.empty
  split := split
  ok := ok
  layer _ hg := absurd hg (by simp)
  roots := (registry.theory.offLayerRoots_empty_iff).mpr roots
  readers := readers
  single := rfl
  onLayer _ _ hg := absurd hg (by simp)
  closure := TheoryClosure.empty registry
  commutative _ _ hg := absurd hg (by simp)
  patterns := PatternTests.none registry _

/-- **Deconstruction before construction's requirements for the theory without symbols**:
normal deduction's (`NormalDeduction.Requirements.ofEmpty`), a carrier without a commutative
symbol (`hcomm`), and the empty block. -/
@[expose] def DeductionOrder.Requirements.ofEmpty {registry : GRuleRegistry Sig}
    (heads : List (TransparentHead registry))
    (split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (ok : NormalConstruction.okB registry (fun _ => false) = true)
    (roots : registry.theory.KeepsArgwiseRoots)
    (readers : registry.rules.all (NormalDeduction.readerOkB registry fun _ => false) = true)
    (hcomm : registry.theory.commutative = []) :
    DeductionOrder.Requirements registry heads where
  deduction := NormalDeduction.Requirements.ofEmpty split ok roots readers
  commutative := ⟨by simp [CommutativeDeconstruction.okB, hcomm]⟩
  commutativeTheory := by rw [hcomm]; rfl
  closure := DeductionOrder.OrderClosure.empty registry heads

/-- **Fresh names' requirements for the theory without symbols**: what building a term from
public names needs (`FreshNames.Construction`); every application of a theory symbol is
vacuously a normal application. -/
@[expose] def DeductionOrder.FreshRequirements.ofConstruction {registry : GRuleRegistry Sig}
    (construction : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry TheoryDeduction.empty where
  construction := construction
  canonical _ _ hg := absurd hg (by simp)

/-! ## The traces it keeps -/

/-- **Without theory symbols the carrier records no commutative symbol**: each would be a theory
symbol (`DeductionOrder.Requirements.commutativeTheory`). -/
theorem DeductionOrder.Requirements.commutative_nil {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} (R : DeductionOrder.Requirements registry heads)
    (hT : ∀ g, R.deduction.deduction.inT g = false) : registry.theory.commutative = [] := by
  have h := List.all_eq_true.mp R.commutativeTheory
  exact List.eq_nil_iff_forall_not_mem.mpr fun f hf => by simpa [hT f] using h f hf

/-- **On a model without theory symbols, the criteria with normal deduction keep exactly the
traces that meet pairing, the two merges, deconstruction before construction and fresh names**:
normal construction, normal deduction and the commutative criterion hold of every trace there
(the carrier then records no commutative symbol either, since each would be a theory
symbol). -/
theorem Builtin.nonRedundant_iff_deductionOrderFresh_empty {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (hT : ∀ g, R.deduction.deduction.inT g = false) (hs : R.deduction.deduction.single = [])
    {dt : GDetailedTrace Sig} :
    (Builtin.deductionOrderFreshCriteria registry heads R F).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry heads) dt ∧ freshNamesCriterion dt := by
  have hcomm := R.commutative_nil hT
  rw [Builtin.nonRedundant_iff_deductionOrderFresh]
  constructor
  · rintro ⟨-, -, hp, hku, hkd, -, hdf, hf⟩
    exact ⟨hp, hku, hkd, hdf, hf⟩
  · rintro ⟨hp, hku, hkd, hdf, hf⟩
    exact ⟨normalConstructionCriterion_of_inT hT dt, normalDeduction_of_inT hT hs dt, hp, hku, hkd,
      CommutativeDeconstruction.criterion_of_nil hcomm dt, hdf, hf⟩

end Tamalean.Core
