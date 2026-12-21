module

public import Tamalean.Metatheory.Proof.Checker.RedundancySlices
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder

/-!
# A theory's closure on any run, for a slice above it

A slice above others in a table, such as the rule `hdec` over the groups of homomorphic
encryption, has to make known an application at a symbol below it, in the middle of its own
block: `padd(m₁, m₂)` of the plaintexts it extracted.  The run there is the run so far followed by
the block's earlier steps, so it may derive a fact twice, and the closures of `LocalClosure` and
`LocalOrderClosure` do not apply.  `RunClosure` is what the slice below supplies instead: a block
that makes the normal form of an application at its symbols to known terms known as `KU` after any
run that meets normal deduction, and its version that keeps what the first pass keeps.  Two unite
by the owner of the symbol (`RunClosure.union`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeductionOrder (Kept GrowsBy)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What `RunClosure.spec` states of the block `block`. -/
abbrev RunClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) : Prop :=
  ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction D acc → D₀.inT g = true →
    args.length = Sig.funArity g → (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ∃ t', Extends registry D acc t (block acc g args) t' ∧
      GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent

/-- What `RunClosure.kuSpec` states of the block `kuBlock`. -/
abbrev RunClosure.KUSpec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (heads : List (TransparentHead registry))
    (kuBlock : Bool → GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) :
    Prop :=
  ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    (∀ g ∈ D.single, D.inT g = true ∧ 0 < Sig.funArity g) →
    (∀ g, D.inT g = true → registry.theory.argwise g = false) →
    ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym}
      {args : List Sig.GTerm}, (fresh = true → DeductionOrder.FreshFacts registry D) →
    GSteps registry initialState acc t → Kept registry D heads fresh acc → D₀.inT g = true →
    args.length = Sig.funArity g → (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ∃ t', GrowsBy registry D heads false fresh acc t (kuBlock fresh acc g args) t' ∧
      GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent

/-- **A theory's closure on any run**, for tests that agree with `D₀` at its symbols and land off
its layer elsewhere: `block` makes `KU` of the normal form of an application at a symbol of `D₀`
to known terms, after a run that meets normal deduction; `kuBlock` does so after a run that keeps
what the first pass keeps, keeping it too. -/
structure RunClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (heads : List (TransparentHead registry)) : Type where
  /-- A block exists, with `Spec`. -/
  exists_block : ∃ block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig,
    RunClosure.Spec registry D₀ block
  /-- A block exists, with `KUSpec`. -/
  exists_kuBlock :
    ∃ kuBlock : Bool → GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig,
    RunClosure.KUSpec registry D₀ heads kuBlock

/-- The block, chosen (`exists_kuBlock`). -/
noncomputable def RunClosure.kuBlock {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : RunClosure registry D₀ heads) :
    Bool → GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose c.exists_kuBlock

/-- What `RunClosure.kuBlock` does. -/
theorem RunClosure.kuSpec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : RunClosure registry D₀ heads) :
    RunClosure.KUSpec registry D₀ heads c.kuBlock :=
  Classical.choose_spec c.exists_kuBlock

/-- The block, chosen (`exists_block`). -/
noncomputable def RunClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : RunClosure registry D₀ heads) :
    GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose c.exists_block

/-- What `RunClosure.block` does. -/
theorem RunClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : RunClosure registry D₀ heads) :
    RunClosure.Spec registry D₀ c.block :=
  Classical.choose_spec c.exists_block

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {heads : List (TransparentHead registry)}

/-- **The union of two theories' closures on any run**: an application is handed to the closure
of the theory whose symbol it is at. -/
def RunClosure.union {D₁ D₂ : TheoryDeduction Sig} (c₁ : RunClosure registry D₁ heads)
    (c₂ : RunClosure registry D₂ heads) (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) (hs₂ : ∀ g ∈ D₂.single, D₂.inT g = true)
    (on₁ : D₁.NormalOnLayer registry.theory) (on₂ : D₂.NormalOnLayer registry.theory) :
    RunClosure registry (D₁.union D₂) heads where
  exists_block := ⟨fun acc g args =>
      if D₁.inT g then c₁.block acc g args else c₂.block acc g args, by
    intro D hD hl acc t g args hacc hnd hg hlen hargs
    dsimp only
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left h1]
      exact c₁.spec (hD.trans (.union_left hdisj hs₂)) (hl.union_left hD hdisj on₂) hacc hnd
        h1 hlen hargs
    · rw [ite_eq_right h1]
      have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.dispatch, h1] using hg
      exact c₂.spec (hD.trans (.union_right hdisj hs₁)) (hl.union_right hD hdisj on₁) hacc hnd
        h2 hlen hargs⟩
  exists_kuBlock := ⟨fun fresh acc g args =>
      if D₁.inT g then c₁.kuBlock fresh acc g args else c₂.kuBlock fresh acc g args, by
    intro D hD hl hsg hna fresh acc t g args hF hacc hk hg hlen hargs
    dsimp only
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left h1]
      exact c₁.kuSpec (hD.trans (.union_left hdisj hs₂)) (hl.union_left hD hdisj on₂) hsg hna hF
        hacc hk h1 hlen hargs
    · rw [ite_eq_right h1]
      have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.dispatch, h1] using hg
      exact c₂.kuSpec (hD.trans (.union_right hdisj hs₁)) (hl.union_right hD hdisj on₁) hsg hna hF
        hacc hk h2 hlen hargs⟩

/-- **The closure on any run of two slices' union**, from theirs. -/
def Slice.unionRun (S₁ S₂ : Slice registry heads)
    (hdisj : ∀ g, S₁.tests.inT g = true → S₂.tests.inT g = false)
    (c₁ : RunClosure registry S₁.tests heads) (c₂ : RunClosure registry S₂.tests heads) :
    RunClosure registry (S₁.union S₂ hdisj).tests heads :=
  c₁.union c₂ hdisj (fun g h => (S₁.single g h).1) (fun g h => (S₂.single g h).1) S₁.onLayer
    S₂.onLayer

end Tamalean.Metatheory
