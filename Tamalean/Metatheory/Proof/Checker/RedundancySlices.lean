module

public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden
public import Tamalean.Metatheory.Theory.JoinLaws

/-!
# Slices: a theory's evidence stated locally, and the union of theories

Normal deduction is one criterion, generic in one theory's tests (`TheoryDeduction`) and in the
two closures the theory proves (`TheoryClosure`, `DeductionOrder.OrderClosure`).  For a model over
several theories with disjoint symbols the tests compose by dispatch on the symbol's owner
(`TheoryDeduction.union`).  The closures compose when each is proved **locally**: for every
theory's tests that agree with its own at its own symbols (`TheoryDeduction.AgreesOn`) and whose
other steps land off its layer (`TheoryDeduction.LandsOff`), since then its blocks keep the other
theories' restrictions too, which read only steps at the other theories' symbols.  This file has

* the union of two theories' tests, and agreement at a theory's symbols, which the union has with
  each of the two (`AgreesOn.union_left`, `AgreesOn.union_right`); in the union, the other
  theory's normal applications land on its own layer, so off this one (`LandsOff.union_left`);
* a theory's closures stated locally (`LocalClosure`, `LocalOrderClosure`), each of which is its
  closure for its own tests where the other constructors keep their roots off its layer
  (`toClosure`, `toOrderClosure`);
* **the union of two local closures**, again local (`LocalClosure.union`,
  `LocalOrderClosure.union`), and of two theories' pattern tests (`PatternTests.union`), with
  nothing proved per pair of theories;
* **a slice** (`Slice`): one theory's tests, their laws, its local closures and pattern tests; a
  theory without an order closure has `none`.  Two slices with disjoint symbols unite into one
  (`Slice.union`), and the layer-atom law of the union of their layers follows from each layer's
  (`GTheory.LayerAtomsLaw.union`);
* **the criteria of a slice**: with an order closure, the built-in criteria (`Slice.criteria`);
  without, those up to deconstruction at a commutative symbol (`Slice.deductionCriteria`).

The order closures here are those of theories that forbid nothing (`forbidden` constantly
false); a theory in which some symbol does not follow another has blocks that may have steps some
step may not follow (`unfollowed`).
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
  notFollows : ∀ p : Sig.FunSym × Sig.FunSym, D₀.inT p.1 = true ∨ D₀.inT p.2 = true →
    (p ∈ D.notFollows ↔ p ∈ D₀.notFollows)

/-- The pairs of a theory's `notFollows` are of its symbols. -/
def TheoryDeduction.NotFollowsIn (D : TheoryDeduction Sig) : Prop :=
  ∀ p ∈ D.notFollows, D.inT p.1 = true ∧ D.inT p.2 = true

namespace TheoryDeduction.AgreesOn

theorem refl (D : TheoryDeduction Sig) : D.AgreesOn D :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

variable {D₁ D₂ : TheoryDeduction Sig}

/-- The union agrees with the first theory, whose symbols the second does not have. -/
theorem union_left (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₂ : NotFollowsIn D₂) : (D₁.union D₂).AgreesOn D₁ where
  inT g h := by simp [TheoryDeduction.union, TheoryDeduction.unionInT, TheoryDeduction.unionInT, h]
  normalApp g h := by simp [TheoryDeduction.union, TheoryDeduction.dispatch,
      TheoryDeduction.dispatch, h]
  admits g h := by simp [TheoryDeduction.union, TheoryDeduction.dispatch, TheoryDeduction.dispatch,
      h]
  notFollows p h := by
    simp only [TheoryDeduction.union, List.mem_append, or_iff_left_iff_imp]
    intro h2
    have := hs₂ p h2
    rcases h with h | h
    · rw [hdisj _ h] at this; cases this.1
    · rw [hdisj _ h] at this; cases this.2

/-- The union agrees with the second theory, whose symbols the first does not have. -/
theorem union_right (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : NotFollowsIn D₁) : (D₁.union D₂).AgreesOn D₂ where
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
  notFollows p h := by
    simp only [TheoryDeduction.union, List.mem_append, or_iff_right_iff_imp]
    intro h1
    have := hs₁ p h1
    rcases h with h | h
    · rw [hdisj _ this.1] at h; cases h
    · rw [hdisj _ this.2] at h; cases h

/-- Agreement composes. -/
theorem trans {D D₁ D₀ : TheoryDeduction Sig} (h : D.AgreesOn D₁) (h₁ : D₁.AgreesOn D₀) :
    D.AgreesOn D₀ where
  inT g hg := h.inT g (h₁.inT g hg)
  normalApp g hg := (h.normalApp g (h₁.inT g hg)).trans (h₁.normalApp g hg)
  admits g hg := (h.admits g (h₁.inT g hg)).trans (h₁.admits g hg)
  notFollows p hp :=
    (h.notFollows p (hp.imp (h₁.inT _) (h₁.inT _))).trans (h₁.notFollows p hp)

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

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

open Tamalean.Metatheory in
/-- **The layer-atom law of the union of two layers**, from each layer's: a layer atom of the
union is reached through a layer atom of the first layer, at whose symbols the first law
applies. -/
theorem GTheory.LayerAtomsLaw.union {T : GTheory Sig} {in₁ in₂ : Sig.FunSym → Bool}
    (h₁ : T.LayerAtomsLaw in₁) (h₂ : T.LayerAtomsLaw in₂) :
    T.LayerAtomsLaw (TheoryDeduction.unionInT in₁ in₂) := by
  have key : ∀ {inT : Sig.FunSym → Bool}, T.LayerAtomsLaw inT →
      (∀ g, inT g = true → TheoryDeduction.unionInT in₁ in₂ g = true) → ∀ g, inT g = true →
      ∀ (vs : List Sig.GTerm) (w : Sig.GTerm),
        w ∈ layerAtoms (TheoryDeduction.unionInT in₁ in₂) (T.normTerm (.func g vs)) →
        ∃ v ∈ vs, w ∈ layerAtoms (TheoryDeduction.unionInT in₁ in₂) (T.normTerm v) := by
    intro inT h hle g hg vs w hw
    rw [mem_layerAtoms_split hle] at hw
    obtain ⟨u, hu, hwu⟩ := hw
    obtain ⟨v, hv, huv⟩ := h g hg vs u hu
    exact ⟨v, hv, (mem_layerAtoms_split hle _).mpr ⟨u, huv, hwu⟩⟩
  intro g hg
  cases hg₁ : in₁ g with
  | true => exact key h₁ (fun f hf => by simp [TheoryDeduction.unionInT, hf]) g hg₁
  | false =>
      have hg₂ : in₂ g = true := by simpa [TheoryDeduction.unionInT, hg₁] using hg
      exact key h₂ (fun f hf => by simp [TheoryDeduction.unionInT, hf]) g hg₂

open Tamalean.Metatheory in
/-- **The layer-atom law of a part of a theory's layer survives the model's destructors**, from
the theory's law for that part. -/
theorem RTheory.withDestructors_layerAtomsLaw_of (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    {inT : Sig.FunSym → Bool} (hle : ∀ f, inT f = true → R.isOpaque f = false)
    (hR : LayerAtomsClosed inT R.top) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).LayerAtomsLaw inT := by
  have h : LayerAtomsClosed inT (destrTop R D) := by
    intro f hf args u hu
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (hle f hf))] at hu
    exact hR f hf args u hu
  exact fun _ hg vs _ hw => h.norm_func hg vs hw

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-! ## What normal construction's check gives -/

namespace NormalConstruction

variable {inT : Sig.FunSym → Bool} (h : okB registry inT = true)
include h

theorem okB_parts : AttackerRules.coerce Sig ∈ registry.rules ∧
    registry.freshPayloadCheck = true ∧ ∀ g, symbolOkB registry inT g = true := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun g => h.2 g (Sig.funSymbols_complete g)⟩

/-- A symbol of the check is a constructor. -/
theorem okB_not_destructor {g : Sig.FunSym} (hg : inT g = true) : Sig.isDestructor g = false := by
  have h' := (okB_parts h).2.2 g
  unfold symbolOkB at h'
  split at h'
  · simp [hg] at h'
  · assumption

/-- A symbol of the check is not argument-wise. -/
theorem okB_not_argwise {g : Sig.FunSym} (hg : inT g = true) :
    registry.theory.argwise g = false := by
  have h' := (okB_parts h).2.2 g
  unfold symbolOkB at h'
  split at h'
  · simp [hg] at h'
  · simp only [hg, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h'
    exact h'.1

/-- The registry has the deconstruction rule of a symbol of the check at each position. -/
theorem okB_kdTheory_mem {g : Sig.FunSym} (hg : inT g = true) (hgd : Sig.isDestructor g = false)
    {i : Nat} (hi : i < Sig.funArity g) : AttackerRules.kdTheory Sig g i hgd ∈ registry.rules := by
  have h' := (okB_parts h).2.2 g
  unfold symbolOkB at h'
  split at h'
  · simp [hg] at h'
  · simp only [hg, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h'
    exact h'.2 i hi

end NormalConstruction

/-! ## Constructions at the other symbols -/

/-- **A construction at a symbol that is not the theory's concludes a term off its layer**, on a
run that meets tests landing off it there. -/
theorem offLayer_of_landsOff {D D₀ : TheoryDeduction Sig}
    (hl : D.LandsOff registry.theory D₀) {dt : GDetailedTrace Sig}
    {t : GState Sig} (hdt : GSteps registry initialState dt t) (hnd : normalDeduction D dt)
    {st : GStep Sig} (hst : st ∈ dt) {g : Sig.FunSym} (hgd : Sig.isDestructor g = false)
    (hgX : D₀.inT g = false) (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    onLayer D₀.inT
      (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = false := by
  have hth : st.theory = registry.theory := hdt.step_theory st hst
  have h := hl g hgd hgX ((constructionArgs st.valuation g).map registry.theory.normTerm)
    (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b)
    (fun hDg => by
      have := (hnd.1 st hst).1 g hDg hr
      rwa [hth] at this)
  rwa [registry.theory.normFunc_congr g _ (constructionArgs st.valuation g)
    (by simp [registry.theory.normTerm_idempotent])] at h

/-! ## Normal deduction's closure, locally -/

/-- What `LocalClosure.spec` states of the block `block` for the tests `D`. -/
abbrev LocalClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D D₀ : TheoryDeduction Sig)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction D acc → DerivedOnce acc →
    D₀.inT g = true → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ¬ Known t (registry.theory.normTerm (.func g args)) →
    ∃ t', Extends registry D acc t (block acc g args) t' ∧
      Known t' (registry.theory.normTerm (.func g args))

/-- **A theory's closure, stated locally**: for every theory's tests that agree with `D₀` at
`D₀`'s symbols and land off `D₀`'s layer elsewhere, a block for those tests that, at each of
`D₀`'s symbols, extends a run meeting them to one that knows the application's normal form
(`TheoryClosure`'s specification at `D₀`'s symbols). -/
structure LocalClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) : Type where
  /-- For such tests, a block exists, with `Spec`. -/
  exists_block : ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    ∃ block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig,
      LocalClosure.Spec registry D D₀ block

/-- The block for the tests `D`, chosen (`exists_block`). -/
noncomputable def LocalClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig}
    (c : LocalClosure registry D₀) {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀) :
    GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose (c.exists_block hD hl)

/-- What `LocalClosure.block` does. -/
theorem LocalClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig}
    (c : LocalClosure registry D₀) {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀) :
    LocalClosure.Spec registry D D₀ (c.block hD hl) :=
  Classical.choose_spec (c.exists_block hD hl)

/-- A local closure is the theory's closure, where the other constructors keep their roots off
its layer. -/
def LocalClosure.toClosure {D₀ : TheoryDeduction Sig} (c : LocalClosure registry D₀)
    (hroots : ∀ g, Sig.isDestructor g = false → D₀.inT g = false →
      ∀ args : List Sig.GTerm, onLayer D₀.inT (registry.theory.normTerm (.func g args)) = false) :
    TheoryClosure registry D₀ where
  exists_block := c.exists_block (TheoryDeduction.AgreesOn.refl D₀) (.self hroots)

/-- **The union of two local closures is the local closure of the union of the two
theories.** -/
def LocalClosure.union {D₁ D₂ : TheoryDeduction Sig} (c₁ : LocalClosure registry D₁)
    (c₂ : LocalClosure registry D₂) (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : D₁.NotFollowsIn) (hs₂ : D₂.NotFollowsIn)
    (on₁ : D₁.NormalOnLayer registry.theory) (on₂ : D₂.NormalOnLayer registry.theory) :
    LocalClosure registry (D₁.union D₂) where
  exists_block hD hl := by
    have hD₁ := hD.trans (.union_left hdisj hs₂)
    have hl₁ := hl.union_left hD hdisj on₂
    have hD₂ := hD.trans (.union_right hdisj hs₁)
    have hl₂ := hl.union_right hD hdisj on₁
    refine ⟨fun acc g args =>
      if D₁.inT g then c₁.block hD₁ hl₁ acc g args else c₂.block hD₂ hl₂ acc g args, ?_⟩
    intro acc t g args hacc hnd hdo hg hlen hargs hnot
    dsimp only
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left h1]
      exact c₁.spec hD₁ hl₁ hacc hnd hdo h1 hlen hargs hnot
    · rw [ite_eq_right h1]
      have h2 : D₂.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
          TheoryDeduction.dispatch, h1] using hg
      exact c₂.spec hD₂ hl₂ hacc hnd hdo h2 hlen hargs hnot

/-! ## Deconstruction before construction's closure, locally -/

/-- A block that may have steps some step may not follow may have them with a weaker flag too. -/
theorem DeductionOrder.GrowsBy.mono {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} {s s' fresh : Bool} {cur blk : GDetailedTrace Sig}
    {t t' : GState Sig} (h : DeductionOrder.GrowsBy registry D heads s fresh cur t blk t')
    (hs : s = true → s' = true) : DeductionOrder.GrowsBy registry D heads s' fresh cur t blk t' :=
  { h with noUnfollowed := fun hs' => h.noUnfollowed (by cases s <;> simp_all) }

/-- What `LocalOrderClosure.spec` states of the block `block` for the tests `D`. -/
abbrev LocalOrderClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D D₀ : TheoryDeduction Sig) (heads : List (TransparentHead registry)) (unfollowed : Bool)
    (block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig) : Prop :=
  ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {st : GStep Sig}
    {g : Sig.FunSym} {i : Nat}, (fresh = true → DeductionOrder.FreshFacts registry D) →
    GSteps registry initialState acc t → DeductionOrder.Kept registry D heads fresh acc →
    DerivedOnce acc → st.theory = registry.theory → D₀.inT g = true → i < Sig.funArity g →
    st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
    (∀ k < Sig.funArity g, k ≠ i →
      GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
    (GFact.KU (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent ∧
        GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∉ t.persistent) ∨
      (unfollowed = true ∧ (∃ p ∈ D₀.notFollows, p.2 = g) ∧
        Known t (registry.theory.normTerm (st.valuation ⟨i⟩))) →
    ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
    ∃ t', DeductionOrder.GrowsBy registry D heads unfollowed fresh acc t (block fresh acc st) t' ∧
      GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
        t'.persistent

/-- **A theory's closure for deconstruction before construction, stated locally**, for a theory
that forbids nothing: for every theory's tests that agree with `D₀` at `D₀`'s symbols and land off
`D₀`'s layer elsewhere, whose pairs that do not follow are of symbols with an argument and whose
symbols are not argument-wise, an admitted deconstruction at one of `D₀`'s symbols whose `KD`
premise the run has only as `KU`, or, where the blocks may have steps some step may not follow
(`unfollowed`), from an earlier step that it may not follow, is replaced by a block for those
tests that makes what it concludes known as `KU` (`DeductionOrder.OrderClosure`'s
specification).  A theory in which some symbol does not follow another has `unfollowed`. -/
structure LocalOrderClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (heads : List (TransparentHead registry)) where
  unfollowed : Bool
  unfollowed_of : ∀ p ∈ D₀.notFollows, unfollowed = true
  /-- For such tests, a block exists, with `Spec`. -/
  exists_block : ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    NotFollowsOk D → (∀ g, D.inT g = true → registry.theory.argwise g = false) →
    ∃ block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig,
      LocalOrderClosure.Spec registry D D₀ heads unfollowed block

/-- The block for the tests `D`, chosen (`exists_block`). -/
noncomputable def LocalOrderClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : LocalOrderClosure registry D₀ heads) {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀) (hnf : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) :
    Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig :=
  Classical.choose (c.exists_block hD hl hnf harg)

/-- What `LocalOrderClosure.block` does. -/
theorem LocalOrderClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : LocalOrderClosure registry D₀ heads) {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀) (hnf : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) :
    LocalOrderClosure.Spec registry D D₀ heads c.unfollowed (c.block hD hl hnf harg) :=
  Classical.choose_spec (c.exists_block hD hl hnf harg)

/-- A local order closure is the theory's order closure, where the other constructors keep their
roots off its layer, its pairs that do not follow are of symbols with an argument and its symbols
are not argument-wise. -/
def LocalOrderClosure.toOrderClosure {D₀ : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} (c : LocalOrderClosure registry D₀ heads)
    (hroots : ∀ g, Sig.isDestructor g = false → D₀.inT g = false →
      ∀ args : List Sig.GTerm, onLayer D₀.inT (registry.theory.normTerm (.func g args)) = false)
    (hnf : NotFollowsOk D₀)
    (hargwise : ∀ g, D₀.inT g = true → registry.theory.argwise g = false) :
    DeductionOrder.OrderClosure registry D₀ heads where
  unfollowed := c.unfollowed
  exists_block := ⟨c.block (TheoryDeduction.AgreesOn.refl D₀) (.self hroots) hnf hargwise,
    fun hF hacc hk hdo hth hg hi hrule hadm hkeys hcase hnot => by
    rcases hcase with hku | hs | ⟨-, h, -⟩
    · exact c.spec (TheoryDeduction.AgreesOn.refl D₀) (.self hroots) hnf hargwise hF hacc hk
        hdo hth hg hi hrule hadm hkeys (.inl hku) hnot
    · exact c.spec (TheoryDeduction.AgreesOn.refl D₀) (.self hroots) hnf hargwise hF hacc hk
        hdo hth hg hi hrule hadm hkeys (.inr hs) hnot
    · cases h⟩

/-- **The union of two local order closures is the local order closure of the union of the two
theories**: a step is handed to the block of the theory whose deconstruction it is. -/
def LocalOrderClosure.union {D₁ D₂ : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c₁ : LocalOrderClosure registry D₁ heads) (c₂ : LocalOrderClosure registry D₂ heads)
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : D₁.NotFollowsIn) (hs₂ : D₂.NotFollowsIn)
    (on₁ : D₁.NormalOnLayer registry.theory) (on₂ : D₂.NormalOnLayer registry.theory) :
    LocalOrderClosure registry (D₁.union D₂) heads where
  unfollowed := c₁.unfollowed || c₂.unfollowed
  unfollowed_of g hg := by
    rcases List.mem_append.mp hg with h | h
    · simp [c₁.unfollowed_of g h]
    · simp [c₂.unfollowed_of g h]
  exists_block hD hl hsing harg := by
    have hA₁ := TheoryDeduction.AgreesOn.union_left hdisj hs₂
    have hA₂ := TheoryDeduction.AgreesOn.union_right hdisj hs₁
    have hl₁ := hl.union_left hD hdisj on₂
    have hl₂ := hl.union_right hD hdisj on₁
    refine ⟨fun fresh acc st =>
      if (theoryDeconstruction? D₁.inT st.lawfulRule.rule).isSome then
        c₁.block (hD.trans hA₁) hl₁ hsing harg fresh acc st
      else c₂.block (hD.trans hA₂) hl₂ hsing harg fresh acc st, ?_⟩
    intro fresh acc t st g i hF hacc hk hdo hth hg hi hrule hadm hkeys hcase hnot
    dsimp only
    by_cases h1 : D₁.inT g = true
    · rw [ite_eq_left (theoryDeconstruction?_isSome h1 hi hrule)]
      have hcase₁ := hcase.imp_right fun ⟨_, ⟨p, hp, hpg⟩, hk'⟩ =>
        have hp₁ : p ∈ D₁.notFollows := (hA₁.notFollows p (.inr (hpg ▸ h1))).mp hp
        (⟨c₁.unfollowed_of p hp₁, ⟨p, hp₁, hpg⟩, hk'⟩ :
          c₁.unfollowed = true ∧ (∃ p ∈ D₁.notFollows, p.2 = g) ∧ _)
      obtain ⟨t', gr, hKU⟩ := c₁.spec (hD.trans hA₁) hl₁ hsing harg hF hacc hk hdo hth h1 hi
        hrule hadm hkeys hcase₁ hnot
      exact ⟨t', gr.mono fun h => by simp [h], hKU⟩
    · have hn : (theoryDeconstruction? D₁.inT st.lawfulRule.rule).isSome = false := by
        cases hd : theoryDeconstruction? D₁.inT st.lawfulRule.rule with
        | none => rfl
        | some p =>
            obtain ⟨g', i'⟩ := p
            obtain ⟨hg', -, hr'⟩ := theoryDeconstruction?_eq_some hd
            obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hrule.symm.trans hr')
            exact absurd hg' h1
      rw [ite_eq_right (by rw [hn]; exact Bool.false_ne_true)]
      have h2 : D₂.inT g = true := by
        simpa [TheoryDeduction.union, TheoryDeduction.unionInT, h1] using hg
      have hcase₂ := hcase.imp_right fun ⟨_, ⟨p, hp, hpg⟩, hk'⟩ =>
        have hp₂ : p ∈ D₂.notFollows := (hA₂.notFollows p (.inr (hpg ▸ h2))).mp hp
        (⟨c₂.unfollowed_of p hp₂, ⟨p, hp₂, hpg⟩, hk'⟩ :
          c₂.unfollowed = true ∧ (∃ p ∈ D₂.notFollows, p.2 = g) ∧ _)
      obtain ⟨t', gr, hKU⟩ := c₂.spec (hD.trans hA₂) hl₂ hsing harg hF hacc hk hdo hth h2 hi
        hrule hadm hkeys hcase₂ hnot
      exact ⟨t', gr.mono fun h => by simp [h], hKU⟩

/-! ## Pattern tests -/

/-- A step normal at `D`'s symbols is normal at those of a theory `D` agrees with. -/
theorem _root_.Tamalean.Engine.TheoryDeduction.AgreesOn.normalSteps {D D₀ : TheoryDeduction Sig}
    (h : D.AgreesOn D₀) {dt : GDetailedTrace Sig}
    (hn : StepLocal (fun st => NormalApplication D st ∧ AdmittedDeconstruction D st) dt) :
    StepLocal (fun st => NormalApplication D₀ st ∧ AdmittedDeconstruction D₀ st) dt := by
  intro st hst
  refine ⟨fun g hg hr => ?_, fun g i hg hi hr => ?_⟩
  · rw [← h.normalApp g hg]
    exact (hn st hst).1 g (h.inT g hg) hr
  · rw [← h.admits g hg]
    exact (hn st hst).2 g i (h.inT g hg) hi hr

/-- **The union of two theories' pattern tests**, with disjoint symbols: each symbol's are its
owner's, and each theory's own patterns stay forbidden. -/
def NormalDeduction.PatternTests.union {D₁ D₂ : TheoryDeduction Sig}
    (P₁ : NormalDeduction.PatternTests registry D₁) (P₂ : NormalDeduction.PatternTests registry D₂)
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false)
    (hs₁ : D₁.NotFollowsIn) (hs₂ : D₂.NotFollowsIn) :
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
  more := P₁.more.map (·.weaken fun _ =>
      (TheoryDeduction.AgreesOn.union_left hdisj hs₂).normalSteps) ++
    P₂.more.map (·.weaken fun _ =>
      (TheoryDeduction.AgreesOn.union_right hdisj hs₁).normalSteps)

/-! ## Slices -/

/-- **A theory's slice**: its tests, whose normal applications land on its layer (`onLayer`),
its pairs that do not follow of symbols with an argument, no deconstruction admitted at the second argument of
a commutative symbol (`commutative`), an application that is its own normal form is normal
(`canonical`), its local closure, its pattern tests, its local order closure, `none` for a
theory without one, the symbols at which no admitted deconstruction is a normal application
(`rewrites`), those at which a normal application is its own normal form (`irreducibleAt`),
or is so up to the arrangement of AC factors (`irreducibleACAt`), and the groups at which no
deconstruction of a single atom is admitted (`onePart`), none by default. -/
structure Slice (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) : Type where
  tests : TheoryDeduction Sig
  onLayer : tests.NormalOnLayer registry.theory
  notFollows : NotFollowsOk tests
  commutative : ∀ g ∈ registry.theory.commutative, tests.inT g = true →
    ∀ t keys, tests.admits g 1 t keys = false
  canonical : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), tests.inT g = true →
    registry.theory.normTerm (.func g args) = .func g args → tests.normalApp g args = true
  closure : LocalClosure registry tests
  patterns : NormalDeduction.PatternTests registry tests
  order : Option (LocalOrderClosure registry tests heads)
  rewrites : Sig.FunSym → Bool := constFalse
  rewrites_sound : ∀ g, rewrites g = true → tests.inT g = true →
    ∀ (i : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm),
      (∀ a ∈ keys.take i ++ t :: keys.drop i, registry.theory.normTerm a = a) →
      tests.admits g i t keys = true → tests.normalApp g (keys.take i ++ t :: keys.drop i) = false := by
    intro _ h
    cases h
  irreducibleAt : List Sig.FunSym := []
  irreducibleAt_sound : ∀ g ∈ irreducibleAt, tests.inT g = true ∧
      ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
        (∀ a ∈ args, registry.theory.normTerm a = a) → tests.normalApp g args = true →
          registry.theory.normTerm (.func g args) = .func g args := by
    intro g hg
    cases hg
  irreducibleACAt : List Sig.FunSym := []
  irreducibleACAt_sound : ∀ g ∈ irreducibleACAt, tests.inT g = true ∧
      ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
        (∀ a ∈ args, registry.theory.normTerm a = a) → tests.normalApp g args = true →
          registry.theory.normTerm (.func g args) = registry.theory.acCanon (.func g args) := by
    intro g hg
    cases hg
  onePart : SymbolGroup Sig.toGTermSignature → Bool := constFalse
  onePart_sound : ∀ G, onePart G = true →
      NormalDeduction.OnePartAt registry.theory tests G := by
    intro _ h
    cases h

namespace Slice
open Tamalean.Engine.KnowledgeInvariant

variable {heads : List (TransparentHead registry)}

/-- A symbol at which a normal application of one of two slices' tests with arguments that meet
`R` has a property `P` has it for their union's. -/
theorem irreducible_union {D₁ D₂ : TheoryDeduction Sig}
    (hdisj : ∀ g, D₁.inT g = true → D₂.inT g = false) (R : Sig.GTerm → Prop)
    (P : Sig.FunSym → List Sig.GTerm → Prop) {L₁ L₂ : List Sig.FunSym}
    (h₁ : ∀ g ∈ L₁, D₁.inT g = true ∧ ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
      (∀ a ∈ args, R a) → D₁.normalApp g args = true → P g args)
    (h₂ : ∀ g ∈ L₂, D₂.inT g = true ∧ ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
      (∀ a ∈ args, R a) → D₂.normalApp g args = true → P g args) :
    ∀ g ∈ L₁ ++ L₂, (D₁.union D₂).inT g = true ∧ ∀ args : List Sig.GTerm,
      args.length = Sig.funArity g → (∀ a ∈ args, R a) → (D₁.union D₂).normalApp g args = true →
        P g args := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨hT, hP⟩ := h₁ g hg
    refine ⟨by simp [TheoryDeduction.union, TheoryDeduction.unionInT, hT], fun args hl hR hn => ?_⟩
    simp only [TheoryDeduction.union, TheoryDeduction.dispatch, hT, ↓reduceIte] at hn
    exact hP args hl hR hn
  · obtain ⟨hT, hP⟩ := h₂ g hg
    have h1 : D₁.inT g = false := by
      cases h : D₁.inT g
      · rfl
      · simp [hdisj g h] at hT
    refine ⟨by simp [TheoryDeduction.union, TheoryDeduction.unionInT, hT], fun args hl hR hn => ?_⟩
    simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
      ↓reduceIte] at hn
    exact hP args hl hR hn

/-- **The union of two slices with disjoint symbols**: the order closure is the union's when
both have one. -/
def union (S₁ S₂ : Slice registry heads)
    (hdisj : ∀ g, S₁.tests.inT g = true → S₂.tests.inT g = false) : Slice registry heads where
  tests := S₁.tests.union S₂.tests
  onLayer := S₁.onLayer.union S₂.onLayer
  notFollows p hp := by
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := S₁.notFollows p h
      exact ⟨⟨by simp [TheoryDeduction.union, TheoryDeduction.unionInT, h₁], h₂⟩,
        by simp [TheoryDeduction.union, TheoryDeduction.unionInT, h₃], h₄⟩
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := S₂.notFollows p h
      exact ⟨⟨by simp [TheoryDeduction.union, TheoryDeduction.unionInT, h₁], h₂⟩,
        by simp [TheoryDeduction.union, TheoryDeduction.unionInT, h₃], h₄⟩
  commutative g hg hT t keys := by
    by_cases h1 : S₁.tests.inT g = true
    · simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte]
      exact S₁.commutative g hg h1 t keys
    · have h2 : S₂.tests.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
        TheoryDeduction.dispatch, h1] using hT
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
          ↓reduceIte]
      exact S₂.commutative g hg h2 t keys
  canonical g args hT h := by
    by_cases h1 : S₁.tests.inT g = true
    · simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte]
      exact S₁.canonical g args h1 h
    · have h2 : S₂.tests.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
        TheoryDeduction.dispatch, h1] using hT
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
          ↓reduceIte]
      exact S₂.canonical g args h2 h
  closure := S₁.closure.union S₂.closure hdisj (fun p h => ⟨(S₁.notFollows p h).1.1,
    (S₁.notFollows p h).2.1⟩) (fun p h => ⟨(S₂.notFollows p h).1.1, (S₂.notFollows p h).2.1⟩)
    S₁.onLayer S₂.onLayer
  patterns := S₁.patterns.union S₂.patterns hdisj (fun p h => ⟨(S₁.notFollows p h).1.1,
    (S₁.notFollows p h).2.1⟩) (fun p h => ⟨(S₂.notFollows p h).1.1, (S₂.notFollows p h).2.1⟩)
  order := match S₁.order, S₂.order with
    | some c₁, some c₂ => some (c₁.union c₂ hdisj (fun p h => ⟨(S₁.notFollows p h).1.1,
        (S₁.notFollows p h).2.1⟩) (fun p h => ⟨(S₂.notFollows p h).1.1, (S₂.notFollows p h).2.1⟩)
        S₁.onLayer S₂.onLayer)
    | _, _ => none
  rewrites := TheoryDeduction.dispatch S₁.tests.inT S₁.rewrites S₂.rewrites
  rewrites_sound g h hT i t keys hn ha := by
    by_cases h1 : S₁.tests.inT g = true
    · simp only [TheoryDeduction.dispatch, h1, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, ↓reduceIte] at ha ⊢
      exact S₁.rewrites_sound g h h1 i t keys hn ha
    · have h2 : S₂.tests.inT g = true := by simpa [TheoryDeduction.union, TheoryDeduction.unionInT,
        h1] using hT
      simp only [TheoryDeduction.dispatch, h1, Bool.false_eq_true, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, h1, Bool.false_eq_true,
        ↓reduceIte] at ha ⊢
      exact S₂.rewrites_sound g h h2 i t keys hn ha
  irreducibleAt := S₁.irreducibleAt ++ S₂.irreducibleAt
  irreducibleAt_sound := irreducible_union hdisj (fun a => registry.theory.normTerm a = a)
    (fun g args => registry.theory.normTerm (.func g args) = .func g args)
    S₁.irreducibleAt_sound S₂.irreducibleAt_sound
  irreducibleACAt := S₁.irreducibleACAt ++ S₂.irreducibleACAt
  irreducibleACAt_sound := irreducible_union hdisj (fun a => registry.theory.normTerm a = a)
    (fun g args => registry.theory.normTerm (.func g args) = registry.theory.acCanon (.func g args))
    S₁.irreducibleACAt_sound S₂.irreducibleACAt_sound
  onePart := Refutation.Checker.dispatchGroup S₁.tests.inT S₁.onePart S₂.onePart
  onePart_sound G h := by
    simp only [Refutation.Checker.dispatchGroup] at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, Option.all_eq_true] at h1
      refine (S₁.onePart_sound G h).of_admits fun g hg t keys => ?_
      have hg1 : S₁.tests.inT g = true := by
        rcases hg with rfl | hg
        · exact h1.1
        · exact h1.2 g hg
      simp [TheoryDeduction.union, TheoryDeduction.dispatch, hg1]
    · split at h
      · rename_i _ h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.all_eq_true] at h2
        refine (S₂.onePart_sound G h).of_admits fun g hg t keys => ?_
        have hg1 : S₁.tests.inT g = false := by
          rcases hg with rfl | hg
          · exact h2.1
          · simpa using h2.2 g hg
        simp [TheoryDeduction.union, TheoryDeduction.dispatch, hg1]
      · cases h

/-- **What the criteria need of the registry beyond the slice**, for the slice's symbols `inT`:
the registry's shape, normal construction's check (`okB`), the carrier's layer-atom law and the
other constructors' roots off the layer, the rules that read `KD` (`readers`), and the commutative
criterion's requirements. -/
structure Facts (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (inT : Sig.FunSym → Bool) : Prop where
  split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys
  ok : NormalConstruction.okB registry inT = true
  layer : registry.theory.LayerAtomsLaw inT
  roots : registry.theory.OffLayerRoots inT
  readers : registry.rules.all (NormalDeduction.readerOkB registry inT) = true
  commutative : CommutativeDeconstruction.Requirements registry

variable (S : Slice registry heads) (F : Facts registry S.tests.inT)

/-- **Normal deduction's requirements**, from the slice. -/
def requirements (S : Slice registry heads) (F : Facts registry S.tests.inT) :
    NormalDeduction.Requirements registry where
  deduction := S.tests
  split := F.split
  ok := F.ok
  layer := F.layer
  roots := F.roots
  readers := F.readers
  notFollows := List.all_eq_true.mpr fun p hp => by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := S.notFollows p hp
    simp [h₁, h₂, h₃, h₄]
  onLayer := S.onLayer
  closure := S.closure.toClosure fun g hgd hgT args => (F.roots g hgd hgT args).1
  commutative := S.commutative
  patterns := S.patterns
  irreducibleAt := S.irreducibleAt
  irreducibleAt_sound := S.irreducibleAt_sound
  irreducibleACAt := S.irreducibleACAt
  irreducibleACAt_sound := S.irreducibleACAt_sound
  rewrites := S.rewrites
  rewrites_sound g h hT i t keys hn ha heq := by
    have hna := S.rewrites_sound g h hT i t keys hn ha
    rw [S.canonical g _ hT heq] at hna
    cases hna
  onePart := S.onePart
  onePart_sound := S.onePart_sound

/-- **The criteria up to deconstruction at a commutative symbol**: normal construction, normal
deduction, pairing, the merges, and deconstruction at the first argument of a commutative
symbol.  What a slice without an order closure gets. -/
def deductionCriteria (S : Slice registry heads) (F : Facts registry S.tests.inT) :
    RedundancyCriteria registry :=
  Builtin.deductionCriteria registry heads (S.requirements F) F.commutative

/-- The checker's evidence for them. -/
@[instance_reducible]
def deductionEvidence (S : Slice registry heads) (F : Facts registry S.tests.inT)
    (hm : MergeFacts registry) : Refutation.Checker.ReductionEvidence (S.deductionCriteria F) :=
  Builtin.deductionEvidence registry heads hm (S.requirements F) F.commutative

theorem deductionEvidence_sound (hm : MergeFacts registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (S.deductionCriteria F) (S.deductionEvidence F hm) :=
  Builtin.deductionEvidence_sound registry heads hm (S.requirements F) F.commutative

/-- **Deconstruction before construction's requirements**, from the slice and its order closure
`c`, where every commutative symbol is the slice's (`hcT`). -/
def orderRequirements (S : Slice registry heads) (F : Facts registry S.tests.inT)
    (c : LocalOrderClosure registry S.tests heads)
    (hcT : registry.theory.commutative.all S.tests.inT = true) :
    DeductionOrder.Requirements registry heads where
  deduction := S.requirements F
  commutative := F.commutative
  commutativeTheory := hcT
  closure := c.toOrderClosure (fun g hgd hgT args => (F.roots g hgd hgT args).1) S.notFollows
    fun _ hg => (S.requirements F).normal.not_argwise hg

/-- **Fresh names' requirements**, from the slice and fresh names' construction check. -/
def fresh (S : Slice registry heads) (construction : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry S.tests :=
  ⟨construction, S.canonical⟩

/-- **The built-in criteria**, from a slice with an order closure. -/
def criteria (S : Slice registry heads) (F : Facts registry S.tests.inT)
    (c : LocalOrderClosure registry S.tests heads)
    (hcT : registry.theory.commutative.all S.tests.inT = true)
    (construction : FreshNames.Construction registry) : RedundancyCriteria registry :=
  Builtin.criteria registry heads (S.orderRequirements F c hcT) (S.fresh construction)

/-- The checker's evidence for them. -/
@[instance_reducible]
def evidence (S : Slice registry heads) (F : Facts registry S.tests.inT)
    (c : LocalOrderClosure registry S.tests heads)
    (hcT : registry.theory.commutative.all S.tests.inT = true)
    (construction : FreshNames.Construction registry) (hm : MergeFacts registry) :
    Refutation.Checker.ReductionEvidence (S.criteria F c hcT construction) :=
  Builtin.evidence registry heads hm (S.orderRequirements F c hcT) (S.fresh construction)

theorem evidence_sound (c : LocalOrderClosure registry S.tests heads)
    (hcT : registry.theory.commutative.all S.tests.inT = true)
    (construction : FreshNames.Construction registry) (hm : MergeFacts registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (S.criteria F c hcT construction) (S.evidence F c hcT construction hm) :=
  Builtin.evidence_sound registry heads hm (S.orderRequirements F c hcT) (S.fresh construction)

end Slice

end Tamalean.Metatheory
