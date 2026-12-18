module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder

/-!
# Slices: a theory's closures stated locally, and the union of two theories

Normal deduction is one criterion, generic in one theory's tests (`TheoryDeduction`) and in the
two closures the theory proves (`TheoryClosure`, `DeductionOrder.OrderClosure`).  For a model over
two theories with disjoint symbols the tests compose by dispatch on the symbol's owner
(`TheoryDeduction.union`).  The closures compose when each is proved **locally**: for every
theory's tests that agree with its own at its own symbols (`TheoryDeduction.AgreesOn`), since then
its blocks keep the other theory's restrictions too, which read only steps at the other theory's
symbols.  This file has

* the union of two theories' tests, and agreement at a theory's symbols, which the union has with
  each of the two (`AgreesOn.union_left`, `AgreesOn.union_right`);
* a theory's closures stated locally (`LocalClosure`, `LocalOrderClosure`), each of which is its
  closure for its own tests (`toClosure`, `toOrderClosure`);
* **the union of two local closures**: the closure of the union's tests (`LocalClosure.union`,
  `LocalOrderClosure.union`), with nothing proved per pair of theories.

The order closures here are those of theories whose blocks never deconstruct at a symbol of
`single` and that forbid nothing (`singles = false`, `forbidden` constantly false).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- **The union of two theories' tests**: each symbol's tests are its owner's. -/
def TheoryDeduction.union (D₁ D₂ : TheoryDeduction Sig) : TheoryDeduction Sig where
  inT g := D₁.inT g || D₂.inT g
  normalApp g := if D₁.inT g then D₁.normalApp g else D₂.normalApp g
  admits g := if D₁.inT g then D₁.admits g else D₂.admits g
  single := D₁.single ++ D₂.single

/-- **`D` agrees with `D₀` at `D₀`'s symbols**: they are `D`'s, with `D₀`'s tests. -/
structure TheoryDeduction.AgreesOn (D D₀ : TheoryDeduction Sig) : Prop where
  inT : ∀ g, D₀.inT g = true → D.inT g = true
  normalApp : ∀ g, D₀.inT g = true → D.normalApp g = D₀.normalApp g
  admits : ∀ g, D₀.inT g = true → D.admits g = D₀.admits g
  single : ∀ g, D₀.inT g = true → (g ∈ D.single ↔ g ∈ D₀.single)

namespace TheoryDeduction.AgreesOn

theorem refl (D : TheoryDeduction Sig) : D.AgreesOn D :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

variable {D₁ D₂ : TheoryDeduction Sig}

/-- The union agrees with the first theory, whose symbols the second does not have. -/
theorem union_left (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₂ : ∀ g ∈ D₂.single, D₂.inT g = true) : (D₁.union D₂).AgreesOn D₁ where
  inT g h := by simp [union, h]
  normalApp g h := by simp [union, h]
  admits g h := by simp [union, h]
  single g h := by
    simp only [union, List.mem_append, or_iff_left_iff_imp]
    intro h2
    have := hs₂ g h2
    rw [hdisj g h] at this
    cases this

/-- The union agrees with the second theory, whose symbols the first does not have. -/
theorem union_right (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) : (D₁.union D₂).AgreesOn D₂ where
  inT g h := by simp [union, h]
  normalApp g h := by
    have h1 : D₁.inT g = false := by
      cases h1 : D₁.inT g with
      | false => rfl
      | true => rw [hdisj g h1] at h; cases h
    simp [union, h1]
  admits g h := by
    have h1 : D₁.inT g = false := by
      cases h1 : D₁.inT g with
      | false => rfl
      | true => rw [hdisj g h1] at h; cases h
    simp [union, h1]
  single g h := by
    simp only [union, List.mem_append, or_iff_right_iff_imp]
    intro h1
    have := hdisj g (hs₁ g h1)
    rw [h] at this
    cases this

end TheoryDeduction.AgreesOn

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-! ## Normal deduction's closure, locally -/

/-- **A theory's closure, stated locally**: for every theory's tests that agree with `D₀` at
`D₀`'s symbols, at each of them, a block that extends a run meeting those tests to one that knows
the application's normal form (`TheoryClosure`'s specification at `D₀`'s symbols). -/
structure LocalClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) where
  block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig
  spec : ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ →
    ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction D acc → DerivedOnce acc →
    D₀.inT g = true → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ¬ Known t (registry.theory.normTerm (.func g args)) →
    ∃ t', Extends registry D acc t (block acc g args) t' ∧
      Known t' (registry.theory.normTerm (.func g args))

/-- A local closure is the theory's closure. -/
def LocalClosure.toClosure {D₀ : TheoryDeduction Sig} (c : LocalClosure registry D₀) :
    TheoryClosure registry D₀ where
  block := c.block
  spec := c.spec (TheoryDeduction.AgreesOn.refl D₀)

/-- **The union of two local closures is the closure of the union of the two theories.** -/
def LocalClosure.union {D₁ D₂ : TheoryDeduction Sig} (c₁ : LocalClosure registry D₁)
    (c₂ : LocalClosure registry D₂) (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) (hs₂ : ∀ g ∈ D₂.single, D₂.inT g = true) :
    TheoryClosure registry (D₁.union D₂) where
  block acc g args := if D₁.inT g then c₁.block acc g args else c₂.block acc g args
  spec := by
    intro acc t g args hacc hnd hdo hg hlen hargs hnot
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left h1]
      exact c₁.spec (.union_left hdisj hs₂) hacc hnd hdo h1 hlen hargs hnot
    · rw [ite_eq_right h1]
      have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, h1] using hg
      exact c₂.spec (.union_right hdisj hs₁) hacc hnd hdo h2 hlen hargs hnot

/-! ## Deconstruction before construction's closure, locally -/

/-- **A theory's closure for deconstruction before construction, stated locally**, for a theory
whose blocks never deconstruct at a symbol of `single` and that forbids nothing: for every
theory's tests that agree with `D₀` at `D₀`'s symbols, an admitted deconstruction at one of them
whose `KD` premise the run has only as `KU` is replaced by a block that makes what it concludes
known as `KU` (`DeductionOrder.OrderClosure`'s specification). -/
structure LocalOrderClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (heads : List (TransparentHead registry)) where
  block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig
  spec : ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ →
    ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {st : GStep Sig}
    {g : Sig.FunSym} {i : Nat}, (fresh = true → DeductionOrder.FreshFacts registry D) →
    GSteps registry initialState acc t → DeductionOrder.Kept registry D heads fresh acc →
    DerivedOnce acc → st.theory = registry.theory → D₀.inT g = true → i < Sig.funArity g →
    st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
    (∀ k < Sig.funArity g, k ≠ i →
      GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
    GFact.KU (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent →
    GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∉ t.persistent →
    ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
    ∃ t', DeductionOrder.GrowsBy registry D heads false fresh acc t (block fresh acc st) t' ∧
      GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
        t'.persistent

/-- A local order closure is the theory's order closure. -/
def LocalOrderClosure.toOrderClosure {D₀ : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} (c : LocalOrderClosure registry D₀ heads) :
    DeductionOrder.OrderClosure registry D₀ heads where
  block := c.block
  singles := false
  spec hF hacc hk hdo hth hg hi hrule hadm hkeys hcase hnot := by
    rcases hcase with ⟨hku, hkd⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact c.spec (TheoryDeduction.AgreesOn.refl D₀) hF hacc hk hdo hth hg hi hrule hadm hkeys
        hku hkd hnot
    · cases h
    · cases h

/-- **The union of two local order closures is the order closure of the union of the two
theories**: a step is handed to the block of the theory whose deconstruction it is. -/
def LocalOrderClosure.union {D₁ D₂ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c₁ : LocalOrderClosure registry D₁ heads) (c₂ : LocalOrderClosure registry D₂ heads)
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) (hs₂ : ∀ g ∈ D₂.single, D₂.inT g = true) :
    DeductionOrder.OrderClosure registry (D₁.union D₂) heads where
  block fresh acc st :=
    if (theoryDeconstruction? D₁.inT st.lawfulRule.rule).isSome then c₁.block fresh acc st
    else c₂.block fresh acc st
  singles := false
  spec := by
    intro fresh acc t st g i hF hacc hk hdo hth hg hi hrule hadm hkeys hcase hnot
    rcases hcase with ⟨hku, hkd⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · by_cases h1 : D₁.inT g = true
      · rw [ite_eq_left (theoryDeconstruction?_isSome h1 hi hrule)]
        exact c₁.spec (.union_left hdisj hs₂) hF hacc hk hdo hth h1 hi hrule hadm hkeys hku hkd
          hnot
      · have hn : (theoryDeconstruction? D₁.inT st.lawfulRule.rule).isSome = false := by
          cases hd : theoryDeconstruction? D₁.inT st.lawfulRule.rule with
          | none => rfl
          | some p =>
              obtain ⟨g', i'⟩ := p
              obtain ⟨hg', -, hr'⟩ := theoryDeconstruction?_eq_some hd
              obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hrule.symm.trans hr')
              exact absurd hg' h1
        rw [ite_eq_right (by rw [hn]; exact Bool.false_ne_true)]
        have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, h1] using hg
        exact c₂.spec (.union_right hdisj hs₁) hF hacc hk hdo hth h2 hi hrule hadm hkeys hku hkd
          hnot
    · cases h
    · cases h

end Tamalean.Metatheory
