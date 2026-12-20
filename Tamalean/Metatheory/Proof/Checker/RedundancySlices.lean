module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder

/-!
# Slices: a theory's closures stated locally, and the union of theories

Normal deduction is one criterion, generic in one theory's tests (`TheoryDeduction`) and in the
two closures the theory proves (`TheoryClosure`, `DeductionOrder.OrderClosure`).  For a model over
several theories with disjoint symbols the tests compose by dispatch on the symbol's owner
(`TheoryDeduction.union`).  The closures compose when each is proved **locally**: for every
theory's tests that agree with its own at its own symbols (`TheoryDeduction.AgreesOn`) and whose
other steps land off its layer (`TheoryDeduction.LandsOff`), since then its blocks keep the other
theories' restrictions too, which read only steps at the other theories' symbols.  This file has

* agreement at a theory's symbols, which the union has with each of the two
  (`AgreesOn.union_left`, `AgreesOn.union_right`); in the union, the other theory's normal
  applications land on its own layer, so off this one (`LandsOff.union_left`);
* a theory's closures stated locally (`LocalClosure`, `LocalOrderClosure`), each of which is its
  closure for its own tests where the other constructors keep their roots off its layer
  (`toClosure`, `toOrderClosure`);
* **the union of two local closures**, again local (`LocalClosure.union`,
  `LocalOrderClosure.union`), and of two theories' pattern tests (`PatternTests.union`), with
  nothing proved per pair of theories.

The order closures here are those of theories whose blocks never deconstruct at a symbol of
`single` and that forbid nothing (`singles = false`, `forbidden` constantly false).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}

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
  inT g h := by simp [TheoryDeduction.union, TheoryDeduction.unionInT, TheoryDeduction.unionInT, h]
  normalApp g h := by simp [TheoryDeduction.union, TheoryDeduction.dispatch,
      TheoryDeduction.dispatch, h]
  admits g h := by simp [TheoryDeduction.union, TheoryDeduction.dispatch, TheoryDeduction.dispatch,
      h]
  single g h := by
    simp only [TheoryDeduction.union, List.mem_append, or_iff_left_iff_imp]
    intro h2
    have := hs₂ g h2
    rw [hdisj g h] at this
    cases this

/-- The union agrees with the second theory, whose symbols the first does not have. -/
theorem union_right (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) : (D₁.union D₂).AgreesOn D₂ where
  inT g h := by simp [TheoryDeduction.union, TheoryDeduction.unionInT, TheoryDeduction.unionInT, h]
  normalApp g h := by
    have h1 : D₁.inT g = false := by
      cases h1 : D₁.inT g with
      | false => rfl
      | true => rw [hdisj g h1] at h; cases h
    simp [TheoryDeduction.union, TheoryDeduction.dispatch, TheoryDeduction.dispatch, h1]
  admits g h := by
    have h1 : D₁.inT g = false := by
      cases h1 : D₁.inT g with
      | false => rfl
      | true => rw [hdisj g h1] at h; cases h
    simp [TheoryDeduction.union, TheoryDeduction.dispatch, TheoryDeduction.dispatch, h1]
  single g h := by
    simp only [TheoryDeduction.union, List.mem_append, or_iff_right_iff_imp]
    intro h1
    have := hdisj g (hs₁ g h1)
    rw [h] at this
    cases this

/-- Agreement composes. -/
theorem trans {D D₁ D₀ : TheoryDeduction Sig} (h : D.AgreesOn D₁) (h₁ : D₁.AgreesOn D₀) :
    D.AgreesOn D₀ where
  inT g hg := h.inT g (h₁.inT g hg)
  normalApp g hg := (h.normalApp g (h₁.inT g hg)).trans (h₁.normalApp g hg)
  admits g hg := (h.admits g (h₁.inT g hg)).trans (h₁.admits g hg)
  single g hg := (h.single g (h₁.inT g hg)).trans (h₁.single g hg)

end TheoryDeduction.AgreesOn

/-- The layer of the union of two theories is the union of their layers. -/
theorem TheoryDeduction.onLayer_unionInT (in₁ in₂ : Sig.FunSym → Bool) (t : Sig.GTerm) :
    onLayer (TheoryDeduction.unionInT in₁ in₂) t = (onLayer in₁ t || onLayer in₂ t) := by
  cases t <;> rfl

/-- A term on one of two disjoint layers is off the other. -/
theorem TheoryDeduction.onLayer_of_disjoint {in₁ in₂ : Sig.FunSym → Bool}
    (hdisj : ∀ g, in₂ g = true → in₁ g = false) {t : Sig.GTerm} (h : onLayer in₂ t = true) :
    onLayer in₁ t = false := by
  cases t with
  | func g _ => exact hdisj g h
  | _ => rfl

theorem TheoryDeduction.union_disjoint {D₁ D₂ : TheoryDeduction Sig}
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false) :
    ∀ g, D₂.inT g = true → D₁.inT g = false := fun g h => by
  cases h₁ : D₁.inT g with
  | false => rfl
  | true => rw [hdisj g h₁] at h; cases h

variable [Destructors Sig.toGTermSignature]

/-- **Outside `D₀`'s symbols, `D`'s steps land off `D₀`'s layer**: the normal form of an
application of a constructor outside `D₀` to normal arguments is off `D₀`'s layer, where the
application is a normal one of `D` or at no symbol of `D`.  What a theory's local closures read
of the others. -/
def TheoryDeduction.LandsOff (T : GTheory Sig) (D D₀ : TheoryDeduction Sig) : Prop :=
  ∀ g, Sig.isDestructor g = false → D₀.inT g = false → ∀ args : List Sig.GTerm,
    args.length = Sig.funArity g → (∀ a ∈ args, T.normTerm a = a) →
    (D.inT g = true → D.normalApp g args = true) →
    onLayer D₀.inT (T.normTerm (.func g args)) = false

/-- **A normal application at a symbol of the theory lands on its layer.** -/
def TheoryDeduction.NormalOnLayer (T : GTheory Sig) (D : TheoryDeduction Sig) : Prop :=
  ∀ g (args : List Sig.GTerm), D.inT g = true → args.length = Sig.funArity g →
    (∀ a ∈ args, T.normTerm a = a) → D.normalApp g args = true →
    onLayer D.inT (T.normTerm (.func g args)) = true

namespace TheoryDeduction

variable {T : GTheory Sig} {D D₁ D₂ : TheoryDeduction Sig}

/-- Where the other constructors keep their roots off the layer, a theory lands off its own
layer outside its symbols. -/
theorem LandsOff.self (hroots : ∀ g, Sig.isDestructor g = false → D.inT g = false →
    ∀ args : List Sig.GTerm, onLayer D.inT (T.normTerm (.func g args)) = false) :
    D.LandsOff T D :=
  fun g hgd hgT args _ _ _ => hroots g hgd hgT args

/-- In a union, the second theory's normal applications land on its layer, so off the first's. -/
theorem LandsOff.union_left (hD : D.AgreesOn (D₁.union D₂)) (hl : D.LandsOff T (D₁.union D₂))
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false) (on₂ : D₂.NormalOnLayer T) :
    D.LandsOff T D₁ := by
  intro g hgd hg₁ args hlen hargs hn
  cases hg₂ : D₂.inT g with
  | true =>
      have hu : (D₁.union D₂).inT g = true := by simp [TheoryDeduction.union,
          TheoryDeduction.unionInT, TheoryDeduction.unionInT, hg₂]
      have hnorm := hn (hD.inT g hu)
      rw [hD.normalApp g hu] at hnorm
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, TheoryDeduction.dispatch, hg₁,
          Bool.false_eq_true, ↓reduceIte] at hnorm
      exact onLayer_of_disjoint (union_disjoint hdisj) (on₂ g args hg₂ hlen hargs hnorm)
  | false =>
      have h := hl g hgd (by simp [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.unionInT, hg₁, hg₂]) args hlen hargs hn
      change onLayer (TheoryDeduction.unionInT D₁.inT D₂.inT) _ = false at h
      rw [onLayer_unionInT] at h
      exact (Bool.or_eq_false_iff.mp h).1

theorem LandsOff.union_right (hD : D.AgreesOn (D₁.union D₂)) (hl : D.LandsOff T (D₁.union D₂))
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false) (on₁ : D₁.NormalOnLayer T) :
    D.LandsOff T D₂ := by
  intro g hgd hg₂ args hlen hargs hn
  cases hg₁ : D₁.inT g with
  | true =>
      have hu : (D₁.union D₂).inT g = true := by simp [TheoryDeduction.union,
          TheoryDeduction.unionInT, TheoryDeduction.unionInT, hg₁]
      have hnorm := hn (hD.inT g hu)
      rw [hD.normalApp g hu] at hnorm
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, TheoryDeduction.dispatch, hg₁,
          ↓reduceIte] at hnorm
      exact onLayer_of_disjoint hdisj (on₁ g args hg₁ hlen hargs hnorm)
  | false =>
      have h := hl g hgd (by simp [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.unionInT, hg₁, hg₂]) args hlen hargs hn
      change onLayer (TheoryDeduction.unionInT D₁.inT D₂.inT) _ = false at h
      rw [onLayer_unionInT] at h
      exact (Bool.or_eq_false_iff.mp h).2

/-- The union's normal applications land on its layer. -/
theorem NormalOnLayer.union (on₁ : D₁.NormalOnLayer T) (on₂ : D₂.NormalOnLayer T) :
    (D₁.union D₂).NormalOnLayer T := by
  intro g args hg hlen hargs hn
  change onLayer (TheoryDeduction.unionInT D₁.inT D₂.inT) _ = true
  rw [onLayer_unionInT]
  by_cases h₁ : D₁.inT g = true
  · simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h₁, ↓reduceIte] at hn
    simp [on₁ g args h₁ hlen hargs hn]
  · have h₂ : D₂.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
      TheoryDeduction.dispatch, h₁] using hg
    simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h₁, Bool.false_eq_true,
        ↓reduceIte] at hn
    simp [on₂ g args h₂ hlen hargs hn]

end TheoryDeduction

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-! ## Normal deduction's closure, locally -/

/-- **A theory's closure, stated locally**: for every theory's tests that agree with `D₀` at
`D₀`'s symbols and land off `D₀`'s layer elsewhere, at each of `D₀`'s symbols, a block that
extends a run meeting those tests to one that knows the application's normal form
(`TheoryClosure`'s specification at `D₀`'s symbols). -/
structure LocalClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) where
  block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig
  spec : ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction D acc → DerivedOnce acc →
    D₀.inT g = true → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ¬ Known t (registry.theory.normTerm (.func g args)) →
    ∃ t', Extends registry D acc t (block acc g args) t' ∧
      Known t' (registry.theory.normTerm (.func g args))

/-- A local closure is the theory's closure, where the other constructors keep their roots off
its layer. -/
def LocalClosure.toClosure {D₀ : TheoryDeduction Sig} (c : LocalClosure registry D₀)
    (hroots : ∀ g, Sig.isDestructor g = false → D₀.inT g = false →
      ∀ args : List Sig.GTerm, onLayer D₀.inT (registry.theory.normTerm (.func g args)) = false) :
    TheoryClosure registry D₀ where
  block := c.block
  spec := c.spec (TheoryDeduction.AgreesOn.refl D₀) (.self hroots)

/-- **The union of two local closures is the local closure of the union of the two
theories.** -/
def LocalClosure.union {D₁ D₂ : TheoryDeduction Sig} (c₁ : LocalClosure registry D₁)
    (c₂ : LocalClosure registry D₂) (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) (hs₂ : ∀ g ∈ D₂.single, D₂.inT g = true)
    (on₁ : D₁.NormalOnLayer registry.theory) (on₂ : D₂.NormalOnLayer registry.theory) :
    LocalClosure registry (D₁.union D₂) where
  block acc g args := if D₁.inT g then c₁.block acc g args else c₂.block acc g args
  spec := by
    intro D hD hl acc t g args hacc hnd hdo hg hlen hargs hnot
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left h1]
      exact c₁.spec (hD.trans (.union_left hdisj hs₂)) (hl.union_left hD hdisj on₂) hacc hnd hdo
        h1 hlen hargs hnot
    · rw [ite_eq_right h1]
      have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.dispatch, h1] using hg
      exact c₂.spec (hD.trans (.union_right hdisj hs₁)) (hl.union_right hD hdisj on₁) hacc hnd
        hdo h2 hlen hargs hnot

/-! ## Deconstruction before construction's closure, locally -/

/-- **A theory's closure for deconstruction before construction, stated locally**, for a theory
whose blocks never deconstruct at a symbol of `single` and that forbids nothing: for every
theory's tests that agree with `D₀` at `D₀`'s symbols and land off `D₀`'s layer elsewhere, an
admitted deconstruction at one of `D₀`'s symbols whose `KD` premise the run has only as `KU` is
replaced by a block that makes what it concludes known as `KU`
(`DeductionOrder.OrderClosure`'s specification). -/
structure LocalOrderClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (heads : List (TransparentHead registry)) where
  block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig
  spec : ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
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

/-- A local order closure is the theory's order closure, where the other constructors keep their
roots off its layer. -/
def LocalOrderClosure.toOrderClosure {D₀ : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} (c : LocalOrderClosure registry D₀ heads)
    (hroots : ∀ g, Sig.isDestructor g = false → D₀.inT g = false →
      ∀ args : List Sig.GTerm, onLayer D₀.inT (registry.theory.normTerm (.func g args)) = false) :
    DeductionOrder.OrderClosure registry D₀ heads where
  block := c.block
  singles := false
  spec hF hacc hk hdo hth hg hi hrule hadm hkeys hcase hnot := by
    rcases hcase with ⟨hku, hkd⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact c.spec (TheoryDeduction.AgreesOn.refl D₀) (.self hroots) hF hacc hk hdo hth hg hi
        hrule hadm hkeys hku hkd hnot
    · cases h
    · cases h

/-- **The union of two local order closures is the local order closure of the union of the two
theories**: a step is handed to the block of the theory whose deconstruction it is. -/
def LocalOrderClosure.union {D₁ D₂ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c₁ : LocalOrderClosure registry D₁ heads) (c₂ : LocalOrderClosure registry D₂ heads)
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : ∀ g ∈ D₁.single, D₁.inT g = true) (hs₂ : ∀ g ∈ D₂.single, D₂.inT g = true)
    (on₁ : D₁.NormalOnLayer registry.theory) (on₂ : D₂.NormalOnLayer registry.theory) :
    LocalOrderClosure registry (D₁.union D₂) heads where
  block fresh acc st :=
    if (theoryDeconstruction? D₁.inT st.lawfulRule.rule).isSome then c₁.block fresh acc st
    else c₂.block fresh acc st
  spec := by
    intro D hD hl fresh acc t st g i hF hacc hk hdo hth hg hi hrule hadm hkeys hku hkd hnot
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left (theoryDeconstruction?_isSome h1 hi hrule)]
      exact c₁.spec (hD.trans (.union_left hdisj hs₂)) (hl.union_left hD hdisj on₂) hF hacc hk
        hdo hth h1 hi hrule hadm hkeys hku hkd hnot
    · have hn : (theoryDeconstruction? D₁.inT st.lawfulRule.rule).isSome = false := by
        cases hd : theoryDeconstruction? D₁.inT st.lawfulRule.rule with
        | none => rfl
        | some p =>
            obtain ⟨g', i'⟩ := p
            obtain ⟨hg', -, hr'⟩ := theoryDeconstruction?_eq_some hd
            obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hrule.symm.trans hr')
            exact absurd hg' h1
      rw [ite_eq_right (by rw [hn]; exact Bool.false_ne_true)]
      have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.dispatch, h1] using hg
      exact c₂.spec (hD.trans (.union_right hdisj hs₁)) (hl.union_right hD hdisj on₁) hF hacc hk
        hdo hth h2 hi hrule hadm hkeys hku hkd hnot

/-! ## Pattern tests -/

/-- **The union of two theories' pattern tests**: each symbol's are its owner's. -/
def NormalDeduction.PatternTests.union {D₁ D₂ : TheoryDeduction Sig}
    (P₁ : NormalDeduction.PatternTests registry D₁) (P₂ : NormalDeduction.PatternTests registry D₂)
        :
    NormalDeduction.PatternTests registry (D₁.union D₂) where
  never := TheoryDeduction.dispatch D₁.inT P₁.never P₂.never
  unadmitted := TheoryDeduction.dispatch D₁.inT P₁.unadmitted P₂.unadmitted
  cancels := TheoryDeduction.dispatch D₁.inT P₁.cancels P₂.cancels
  cancelsTo := TheoryDeduction.dispatch D₁.inT P₁.cancelsTo P₂.cancelsTo
  never_sound {g i} h t keys := by
    by_cases h1 : D₁.inT g = true
    · simp only [TheoryDeduction.dispatch, h1, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte]
      exact P₁.never_sound h t keys
    · simp only [TheoryDeduction.dispatch, h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
          ↓reduceIte]
      exact P₂.never_sound h t keys
  unadmitted_sound {g i sorted p tv} hs h keys := by
    by_cases h1 : D₁.inT g = true
    · simp only [TheoryDeduction.dispatch, h1, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte]
      exact P₁.unadmitted_sound hs h keys
    · simp only [TheoryDeduction.dispatch, h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
          ↓reduceIte]
      exact P₂.unadmitted_sound hs h keys
  cancels_sound {g sorted ps tv} hs h := by
    by_cases h1 : D₁.inT g = true
    · simp only [TheoryDeduction.dispatch, h1, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte]
      exact P₁.cancels_sound hs h
    · simp only [TheoryDeduction.dispatch, h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
          ↓reduceIte]
      exact P₂.cancels_sound hs h
  cancelsTo_sound {g sorted p tv} hs h args hlen hargs hn := by
    by_cases h1 : D₁.inT g = true
    · simp only [TheoryDeduction.dispatch, h1, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte] at hn
      exact P₁.cancelsTo_sound hs h args hlen hargs hn
    · simp only [TheoryDeduction.dispatch, h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
          ↓reduceIte] at hn
      exact P₂.cancelsTo_sound hs h args hlen hargs hn

end Tamalean.Metatheory
