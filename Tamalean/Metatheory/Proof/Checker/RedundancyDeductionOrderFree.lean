module

public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden

/-!
# The criteria with normal deduction on a model without theory symbols

`Builtin.criteria` puts together normal construction, normal deduction, pairing, the
merges, deconstruction at the first argument of a commutative symbol, and deconstruction before
construction with fresh names (`RedundancyDeductionOrder.lean`).  It is proved once, generic in
what a theory supplies (`TheoryDeduction`, `TheoryClosure`, `DeductionOrder.OrderClosure`), and a
model over Diffie–Hellman or xor declares it.  The conditions about a theory restrict only steps
at its symbols, so on a model without theory symbols they hold of every trace.  This file gives
the built-in criteria to such a model:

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
  free carrier and one with ground equations have.  They ask less than the requirements of fresh
  names and of deconstruction before construction on their own (`FreshNames.Requirements`,
  `DeconstructionFirst.Requirements`);
* **the traces it keeps** (`Builtin.nonRedundant_iff_empty`): on such a model
  the conditions about a theory hold of every trace (the product split reads no group there,
  `DeductionOrder.SplitClosure.groups_nil`, and no deconstruction is forbidden), so the built-in
  criteria keep exactly the traces that
  meet the criteria that apply without theory symbols: pairing, the two merges, deconstruction
  before construction and fresh names.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The theory without symbols -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The theory without symbols**: no symbol is the theory's, and every symbol follows every
other.  Its tests are never read. -/
@[expose] def TheoryDeduction.empty : TheoryDeduction Sig where
  inT := constFalse
  normalApp := constTrue₂
  admits := constTrue₄
  notFollows := []

@[simp] theorem TheoryDeduction.empty_inT (g : Sig.FunSym) :
    (TheoryDeduction.empty : TheoryDeduction Sig).inT g = false := rfl

@[simp] theorem TheoryDeduction.empty_notFollows :
    (TheoryDeduction.empty : TheoryDeduction Sig).notFollows = [] := rfl

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Normal construction holds of every trace** where no symbol is the theory's. -/
theorem normalConstructionCriterion_of_inT {inT : Sig.FunSym → Bool} (h : ∀ g, inT g = false)
    (dt : GDetailedTrace Sig) : normalConstructionCriterion inT dt :=
  fun _ _ g hg => absurd hg (by rw [h g]; decide)

/-- **Normal deduction holds of every trace** where no symbol is the theory's and every symbol
follows every other. -/
theorem normalDeduction_of_inT {D : TheoryDeduction Sig} (h : ∀ g, D.inT g = false)
    (hs : D.notFollows = []) (dt : GDetailedTrace Sig) : normalDeduction D dt :=
  ⟨fun _ _ => ⟨fun g hg => absurd hg (by rw [h g]; decide),
      fun g _ hg => absurd hg (by rw [h g]; decide)⟩,
    List.pairwise_of_forall fun _ _ g hg => by rw [hs] at hg; cases hg⟩

/-- **The commutative criterion holds of every trace** where the carrier records no commutative
symbol. -/
theorem CommutativeDeconstruction.criterion_of_nil {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (h : registry.theory.commutative = []) (dt : GDetailedTrace Sig) :
    CommutativeDeconstruction.criterion registry dt :=
  fun _ _ f hf => by rw [h] at hf; cases hf

/-! ## Its requirements -/

/-- **The theory without symbols has an empty closure**: its specification reads a theory
symbol. -/
@[expose] def TheoryClosure.empty (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    TheoryClosure registry TheoryDeduction.empty where
  exists_block := ⟨fun _ _ _ => [], fun _ _ _ hg => absurd hg (by simp)⟩

/-- **The theory without symbols has an empty block in deconstruction before construction's first
pass**: its specification reads a theory symbol. -/
@[expose] def DeductionOrder.OrderClosure.empty (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) :
    DeductionOrder.OrderClosure registry TheoryDeduction.empty heads where
  exists_block := ⟨fun _ _ _ => [], fun _ _ _ _ _ hg => absurd hg (by simp)⟩

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Normal deduction's requirements for the theory without symbols**, from the registry's
shape (`split`), normal construction's check of the registry (`ok`: `coerce` among its rules and
fresh names from `fr` alone, as no symbol is the theory's), the carrier's law that keeps
argument-wise roots (`roots`), and the check of the rules that read `KD` (`readers`).  Its
pattern tests are none. -/
@[expose] def NormalDeduction.Requirements.ofEmpty {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (split : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (ok : NormalConstruction.okB registry (fun _ => false) = true)
    (roots : registry.theory.KeepsArgwiseRoots)
    (readers : registry.rules.all (NormalDeduction.readerOkB registry fun _ => false) = true) :
    NormalDeduction.Requirements registry where
  deduction := TheoryDeduction.empty
  split := split
  ok := ok
  layer _ hg := absurd hg (by simp)
  roots := (registry.theory.offLayerRoots_empty_iff).mpr roots
  readers := NormalDeduction.readerOrUnionB_nil readers
  notFollows := rfl
  onLayer _ _ hg := absurd hg (by simp)
  closure := TheoryClosure.empty registry
  commutative _ _ hg := absurd hg (by simp)
  patterns := PatternTests.none registry _

/-- **Deconstruction before construction's requirements for the theory without symbols**:
normal deduction's (`NormalDeduction.Requirements.ofEmpty`), a carrier without a commutative
symbol (`hcomm`), and the empty block. -/
@[expose] def DeductionOrder.Requirements.ofEmpty {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (heads : List (TransparentHead registry))
    (split : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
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
    [RegistryCarrier registry]
    (construction : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry TheoryDeduction.empty where
  construction := construction
  canonical _ _ hg := absurd hg (by simp)

/-! ## From the checks the earlier completeness scope asked

What the requirements above take follows from the checks of fresh names and of deconstruction
before construction that the earlier completeness scope asked (`FreshNames.Construction`,
`DeconstructionFirst.okB` with the carrier's roots law), on a carrier that is
argument-wise wherever it is known to be (as a structural carrier is at every constructor), on a
registry that is the default attacker followed by protocol rules, and on a carrier without
commutative symbols.  The completeness statements read this (`CriteriaScope.of_checks`). -/

/-- **Normal construction's check of the registry, without theory symbols**: `coerce` and fresh
names from `fr` alone; no symbol is a theory symbol. -/
theorem NormalConstruction.okB_empty {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hc : AttackerRules.coerce Sig ∈ registry.rules) (hp : registry.freshPayloadCheck = true) :
    NormalConstruction.okB registry (fun _ => false) = true := by
  simp only [NormalConstruction.okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hc, hp⟩, fun g _ => ?_⟩
  unfold NormalConstruction.symbolOkB
  split <;> simp

/-- Without theory symbols no rule is a theory's deconstruction rule. -/
theorem theoryDeconstruction?_empty (r : GProtocolRule Sig) :
    theoryDeconstruction? (fun _ : Sig.FunSym => false) r = none := by
  unfold theoryDeconstruction?
  split <;> simp

/-- **The walk of the readers' check, from the ordering's**: where the carrier is argument-wise at
every symbol of its gate (`hgate`), a destruction's walk that is closed under the registry's rules
(`DeconstructionFirst.walkClosed`) through symbols of the gate (`DeconstructionFirst.walkArgwise`)
is closed for normal deduction without theory symbols (`NormalDeduction.walkOk`). -/
theorem NormalDeduction.walkOk_empty_of_walkClosed {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hgate : ∀ f, registry.theory.argwiseAt f = true → registry.theory.argwise f = true)
    {ρ : Sig.GTermPattern} :
    ∀ (n : Nat) (p : Sig.GTermPattern) (keys : List Sig.GTermPattern), p ≠ ρ →
      DeconstructionFirst.walkClosed registry.rules ρ n p keys = true →
      DeconstructionFirst.walkArgwise registry.theory.argwiseAt ρ n p = true →
      NormalDeduction.walkOk registry (fun _ => false) ρ n p keys = true := by
  intro n
  induction n with
  | zero => intro p keys _ h; simp [DeconstructionFirst.walkClosed] at h
  | succ n ih =>
    intro p keys hne hc hw
    have hpρ : decide (p = ρ) = false := decide_eq_false hne
    cases p with
    | func f cs =>
        rw [DeconstructionFirst.walkClosed, hpρ, Bool.false_or] at hc
        rw [DeconstructionFirst.walkArgwise, hpρ, Bool.false_or, Bool.and_eq_true] at hw
        obtain ⟨hf, hw⟩ := hw
        rw [NormalDeduction.walkOk, hgate f hf, Bool.true_and]
        cases hfi : cs.findIdx? (ρ.occursIn ·) with
        | none => simp only [hfi] at hc; cases hc
        | some i =>
          simp only [hfi] at hc hw ⊢
          cases hq : cs[i]? with
          | none => simp only [hq] at hc; cases hc
          | some q =>
            simp only [hq] at hc hw ⊢
            by_cases hqρ : q = ρ
            · simp [hqρ]
            simp only [Bool.or_eq_true, decide_eq_true_eq, hqρ, false_or, Bool.and_eq_true]
              at hc ⊢
            rcases hc with hk | ⟨hcov, hcl⟩
            · exact .inl hk
            · obtain ⟨lr, hlr⟩ := Option.isSome_iff_exists.mp hcov
              rw [hlr]
              simp only [theoryDeconstruction?_empty, Option.isNone_none, Bool.true_and]
              exact .inr (ih q _ hqρ hcl hw)
    | metaVar _ | fresh _ | const _ => simp [DeconstructionFirst.walkClosed, hpρ] at hc

/-- **The readers' check, from the ordering's**: where the carrier is argument-wise at every
symbol of its gate, a rule that passes deconstruction before construction's check of one rule
(`DeconstructionFirst.ruleOkB`) and its gate check (`DeconstructionFirst.walkArgwiseB`) passes
normal deduction's check of a rule that reads `KD`, for the theory without symbols. -/
theorem NormalDeduction.readerOkB_empty_of_ruleOkB {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hgate : ∀ f, registry.theory.argwiseAt f = true → registry.theory.argwise f = true)
    {lr : GLawfulProtocolRule Sig} (hok : DeconstructionFirst.ruleOkB registry.rules lr = true)
    (hwalk : DeconstructionFirst.walkArgwiseB registry.theory.argwiseAt lr = true) :
    NormalDeduction.readerOkB registry (fun _ => false) lr = true := by
  simp only [DeconstructionFirst.ruleOkB, Bool.and_eq_true] at hok
  obtain ⟨-, hrd⟩ := hok
  unfold NormalDeduction.readerOkB
  unfold DeconstructionFirst.walkArgwiseB at hwalk
  cases hd : DeconstructionFirst.destruction? lr.rule with
  | none =>
      simp only [hd, Bool.or_false] at hrd ⊢
      exact hrd
  | some cρ =>
      obtain ⟨c, keys, ρ⟩ := cρ
      simp only [hd] at hrd hwalk ⊢
      by_cases hcρ : c = ρ
      · simp [hcρ]
      · simp only [Bool.or_eq_true] at hrd ⊢
        rcases hrd with h | h
        · exact .inl h
        · exact .inr (.inr (NormalDeduction.walkOk_empty_of_walkClosed hgate DeconstructionFirst.walkFuel c keys hcρ h
            hwalk))

/-- **The requirements without theory symbols, from the checks the earlier completeness scope
asked**: deconstruction before construction's check (`DeconstructionFirst.okB`) and the carrier's roots
law, on a registry that is the default attacker followed by protocol rules, on a carrier
argument-wise at every symbol of its gate and without commutative symbols. -/
@[expose] def DeductionOrder.Requirements.ofChecks {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (heads : List (TransparentHead registry))
    (split : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (ho : DeconstructionFirst.okB registry = true) (hroots : registry.theory.KeepsArgwiseRoots)
    (hgate : ∀ f, registry.theory.argwiseAt f = true → registry.theory.argwise f = true)
    (hcomm : registry.theory.commutative = []) :
    DeductionOrder.Requirements registry heads :=
  let o : DeconstructionFirst.Requirements registry := ⟨ho, hroots⟩
  .ofEmpty heads split (NormalConstruction.okB_empty o.coerce_mem o.freshPayload) hroots
    (List.all_eq_true.mpr fun _ h => NormalDeduction.readerOkB_empty_of_ruleOkB hgate
      (o.ruleOk h) (by
        have hw := ho
        simp only [DeconstructionFirst.okB, Bool.and_eq_true, List.all_eq_true] at hw
        exact hw.2 _ h))
    hcomm

/-! ## The traces it keeps -/

/-- **Without theory symbols the carrier records no commutative symbol**: each would be a theory
symbol (`DeductionOrder.Requirements.commutativeTheory`). -/
theorem DeductionOrder.Requirements.commutative_nil {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} (R : DeductionOrder.Requirements registry heads)
    (hT : ∀ g, R.deduction.deduction.inT g = false) : registry.theory.commutative = [] := by
  have h := List.all_eq_true.mp R.commutativeTheory
  exact List.eq_nil_iff_forall_not_mem.mpr fun f hf => by simpa [hT f] using h f hf

/-- **On a model without theory symbols, the criteria with normal deduction keep exactly the
traces that meet pairing, the two merges, deconstruction before construction and fresh names**:
normal construction, normal deduction and the commutative criterion hold of every trace there
(the carrier then records no commutative symbol either, since each would be a theory
symbol). -/
theorem Builtin.nonRedundant_iff_empty {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (hT : ∀ g, R.deduction.deduction.inT g = false) (hs : R.deduction.deduction.notFollows = [])
    {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads R F).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
          freshNamesCriterion dt := by
  have hcomm := R.commutative_nil hT
  have hgroups := R.split.groups_nil hT
  have hforb := R.closure.forbidden_of_notFollows_nil hs
  rw [Builtin.nonRedundant_iff, hgroups]
  constructor
  · rintro ⟨-, -, hp, hku, hkd, -, hdf, hf, -, -⟩
    exact ⟨hp, hku, hkd, hdf, hf⟩
  · rintro ⟨hp, hku, hkd, hdf, hf⟩
    exact ⟨normalConstructionCriterion_of_inT hT dt, normalDeduction_of_inT hT hs dt, hp, hku, hkd,
      CommutativeDeconstruction.criterion_of_nil hcomm dt, hdf, hf, GroupSplit.criterion_nil dt,
      ForbiddenDeconstruction.criterion_of_false hforb dt⟩

end Tamalean.Metatheory
