module

public import Tamalean.Test.Probe.RenameSyntax

/-!
# Probe: renaming a model's symbols — the semantics

A map of signatures with an inverse keeps what a model means: equality modulo the equations, the
classes of facts and actions, states, steps, transitions, traces, the freshness discipline, the
value of a formula, and so the model's traces and both kinds of lemma (`holds_iff`, `sat_iff`).
Each transfer is proved in one direction for any map whose target has the renamed equations and
rules; the other direction is the same lemma at the inverse.
-/

@[expose] public section

namespace Tamalean.Test.Probe.Rename

open Tamalean.Spec

variable {Sig₁ Sig₂ : GProtocolSignature} (m : SigMap Sig₁ Sig₂)

/-! ## Equality modulo the equations -/

section Equations
variable {E₁ : Equations Sig₁.toGTermSignature} {E₂ : Equations Sig₂.toGTermSignature}

/-- **Renaming keeps equality modulo the equations**, when the target has every renamed equation. -/
theorem equationalEq_rn (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂) {s t : GTerm Sig₁.toGTermSignature}
    (h : EquationalEq E₁ s t) : EquationalEq E₂ (rn m.fn s) (rn m.fn t) := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => EquationalEqList E₂ (as.map (rn m.fn)) (bs.map (rn m.fn))) with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih => rw [rn_func, rn_func]; exact .congr ih
  | equation hmem tv =>
    rw [rn_eval, rn_eval]
    exact .equation (hE _ hmem) _
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

theorem equationalEqList_rn (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂) {as bs : List (GTerm Sig₁.toGTermSignature)}
    (h : EquationalEqList E₁ as bs) :
    EquationalEqList E₂ (as.map (rn m.fn)) (bs.map (rn m.fn)) := by
  induction as generalizing bs with
  | nil => cases h; exact .nil
  | cons a as ih =>
    cases h with
    | cons hab hrest => exact .cons (equationalEq_rn m hE hab) (ih hrest)

theorem factEqModE_rn (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂) {F G : GFact Sig₁}
    (h : GFact.EqModE E₁ F G) : GFact.EqModE E₂ (rnFact m F) (rnFact m G) := by
  cases h with
  | In h => exact .In (equationalEq_rn m hE h)
  | Out h => exact .Out (equationalEq_rn m hE h)
  | Fr h => exact .Fr (equationalEq_rn m hE h)
  | KD h => exact .KD (equationalEq_rn m hE h)
  | KU h => exact .KU (equationalEq_rn m hE h)
  | K h => exact .K (equationalEq_rn m hE h)
  | ProtoFact f h => exact .ProtoFact _ (equationalEqList_rn m hE h)

theorem actEqModE_rn (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂) {A B : GAction Sig₁}
    (h : GAction.EqModE E₁ A B) : GAction.EqModE E₂ (rnAct m A) (rnAct m B) := by
  cases h with
  | Fresh h => exact .Fresh (equationalEq_rn m hE h)
  | K h => exact .K (equationalEq_rn m hE h)
  | KU h => exact .KU (equationalEq_rn m hE h)
  | ProtoAction a h => exact .ProtoAction _ (equationalEqList_rn m hE h)

/-- The class of a renamed fact. -/
def qFact (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂) : QFact E₁ → QFact E₂ :=
  Quot.map (rnFact m) fun _ _ h => factEqModE_rn m hE h

/-- The class of a renamed action. -/
def qAct (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂) : QAction E₁ → QAction E₂ :=
  Quot.map (rnAct m) fun _ _ h => actEqModE_rn m hE h

end Equations

/-! ## Both directions: a map and its inverse -/

/-- **A renaming of models' equations, both ways**: `m` sends `E₁` into `E₂`, `m'` sends `E₂`
into `E₁`, and they undo each other. -/
structure EqIso (m : SigMap Sig₁ Sig₂) (m' : SigMap Sig₂ Sig₁)
    (E₁ : Equations Sig₁.toGTermSignature) (E₂ : Equations Sig₂.toGTermSignature) : Prop where
  left : m'.LeftInv m
  right : m.LeftInv m'
  fwd : ∀ e ∈ E₁, rnEq m e ∈ E₂
  bwd : ∀ e ∈ E₂, rnEq m' e ∈ E₁

section Iso
variable {m} {m' : SigMap Sig₂ Sig₁} {E₁ : Equations Sig₁.toGTermSignature}
  {E₂ : Equations Sig₂.toGTermSignature} (I : EqIso m m' E₁ E₂)
include I

theorem EqIso.equationalEq_iff {s t : GTerm Sig₁.toGTermSignature} :
    EquationalEq E₂ (rn m.fn s) (rn m.fn t) ↔ EquationalEq E₁ s t := by
  refine ⟨fun h => ?_, equationalEq_rn m I.fwd⟩
  have := equationalEq_rn m' I.bwd h
  rwa [rn_leftInv I.left.fn, rn_leftInv I.left.fn] at this

theorem EqIso.qFact_leftInv (q : QFact E₁) : qFact m' I.bwd (qFact m I.fwd q) = q := by
  induction q using Quot.ind with
  | mk F => exact congrArg (Quot.mk _) (rnFact_leftInv m I.left F)

theorem EqIso.qFact_rightInv (q : QFact E₂) : qFact m I.fwd (qFact m' I.bwd q) = q := by
  induction q using Quot.ind with
  | mk F => exact congrArg (Quot.mk _) (rnFact_leftInv m' I.right F)

theorem EqIso.qAct_injective : Function.Injective (qAct m I.fwd) := by
  intro a b hab
  have h := congrArg (qAct m' I.bwd) hab
  induction a using Quot.ind with
  | mk A =>
    induction b using Quot.ind with
    | mk B =>
      change Quot.mk _ (rnAct m' (rnAct m A)) = Quot.mk _ (rnAct m' (rnAct m B)) at h
      rwa [rnAct_leftInv m I.left, rnAct_leftInv m I.left] at h

theorem EqIso.qFact_injective : Function.Injective (qFact m I.fwd) := fun a b hab => by
  rw [← I.qFact_leftInv a, ← I.qFact_leftInv b, hab]

end Iso

/-! ## States, steps and transitions (one direction) -/

section Traces
variable {E₁ : Equations Sig₁.toGTermSignature} {E₂ : Equations Sig₂.toGTermSignature}
  (hE : ∀ e ∈ E₁, rnEq m e ∈ E₂)

theorem rn_set (tv : Sig₁.TermValuation) (x : TermMetaId) (y : GTerm Sig₁.toGTermSignature) :
    (fun z => rn m.fn (tv.set x y z)) = TermValuation.set (Sig := Sig₂) (fun z => rn m.fn (tv z)) x
      (rn m.fn y) := by
  funext z; simp only [TermValuation.set]; split <;> rfl

theorem varSort_ok_rn (s : VarSort) (y : GTerm Sig₁.toGTermSignature) :
    s.ok (Sig := Sig₂) (rn m.fn y) ↔ s.ok (Sig := Sig₁) y := by
  cases s
  · exact Iff.rfl
  · exact isFresh_rn _ y
  · exact isConst_rn _ y

theorem isPersistent_qFact (q : QFact E₁) : (qFact m hE q).isPersistent = q.isPersistent := by
  induction q using Quot.ind with
  | mk F => exact isPersistent_rnFact m F

/-- A state with its fact classes renamed. -/
def rnState (s : QState E₁) : QState E₂ :=
  ⟨s.linear.map (qFact m hE), qFact m hE '' s.persistent⟩

/-- A step with its rule and valuation renamed. -/
def rnStep (st : QStep Sig₁) : QStep Sig₂ :=
  ⟨rnLawful m st.lawfulRule, fun x => rn m.fn (st.valuation x)⟩

theorem premise_rnStep (st : QStep Sig₁) :
    (rnStep m st).premise E₂ = (st.premise E₁).map (qFact m hE) := by
  simp only [QStep.premise, rnStep, rnLawful, rnRule, Multiset.map_coe, List.map_map,
    Function.comp_def, ← rnFact_eval]
  rfl

theorem conclusion_rnStep (st : QStep Sig₁) :
    (rnStep m st).conclusion E₂ = (st.conclusion E₁).map (qFact m hE) := by
  simp only [QStep.conclusion, rnStep, rnLawful, rnRule, Multiset.map_coe, List.map_map,
    Function.comp_def, ← rnFact_eval]
  rfl

theorem label_rnStep (st : QStep Sig₁) :
    (rnStep m st).label E₂ = (st.label E₁).map (qAct m hE) := by
  simp only [QStep.label, rnStep, rnLawful, rnRule, Multiset.map_coe, List.map_map,
    Function.comp_def, ← rnAct_eval]
  rfl

theorem qFilterLinear_map (s : Multiset (QFact E₁)) :
    qFilterLinear (s.map (qFact m hE)) = (qFilterLinear s).map (qFact m hE) := by
  simp only [qFilterLinear, Multiset.filter_map, Function.comp_def, isPersistent_qFact]

theorem qFilterPersistent_map (s : Multiset (QFact E₁)) :
    qFilterPersistent (s.map (qFact m hE)) = qFact m hE '' qFilterPersistent s := by
  ext q
  simp only [qFilterPersistent, Set.mem_ofPred_eq, Multiset.mem_map, Set.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hpers⟩
    exact ⟨p, ⟨hp, by rwa [isPersistent_qFact] at hpers⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpers⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, by rwa [isPersistent_qFact]⟩

include hE in
theorem sideConditionsHold_rnStep (st : QStep Sig₁) (h : st.sideConditionsHold E₁) :
    (rnStep m st).sideConditionsHold E₂ := by
  intro c hc
  simp only [QStep.sideConditionsHold] at h
  show GTermCondition.evalE E₂ c (fun x => rn m.fn (st.valuation x))
  simp only [rnStep, rnLawful, rnRule, List.mem_map] at hc
  obtain ⟨c₁, hc₁, rfl⟩ := hc
  have := h c₁ hc₁
  cases c₁ with
  | isFresh p =>
    obtain ⟨t, ht, hfr⟩ := this
    exact ⟨rn m.fn t, by have := equationalEq_rn m hE ht; rwa [rn_eval] at this, (isFresh_rn _ t).2 hfr⟩
  | isConst p =>
    obtain ⟨t, ht, hc⟩ := this
    exact ⟨rn m.fn t, by have := equationalEq_rn m hE ht; rwa [rn_eval] at this, (isConst_rn _ t).2 hc⟩

variable {rules₁ : List (GLawfulProtocolRule Sig₁)} {rules₂ : List (GLawfulProtocolRule Sig₂)}
  (hR : ∀ r ∈ rules₁, rnLawful m r ∈ rules₂)
include hE hR

/-- **A transition, renamed, is a transition.** -/
theorem qTransition_rn {s s' : QState E₁} {st : QStep Sig₁}
    (h : QTransition rules₁ E₁ s st s') :
    QTransition rules₂ E₂ (rnState m hE s) (rnStep m st) (rnState m hE s') := by
  cases h with
  | mk st frame hmem hside hpers =>
    have key := QTransition.mk (rules := rules₂) (E := E₂) (rnStep m st) (rnState m hE frame)
      (hR _ hmem) (sideConditionsHold_rnStep m hE st hside)
      (by rw [premise_rnStep m hE, qFilterPersistent_map]; exact Set.image_mono hpers)
    rw [premise_rnStep m hE, conclusion_rnStep m hE, qFilterLinear_map, qFilterLinear_map,
      qFilterPersistent_map] at key
    simpa only [rnState, Multiset.map_add, Set.image_union] using key

theorem qSteps_rn {s s' : QState E₁} {t : QTrace Sig₁} (h : QSteps rules₁ E₁ s t s') :
    QSteps rules₂ E₂ (rnState m hE s) (t.map (rnStep m)) (rnState m hE s') := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih =>
    rw [List.map_append]
    exact .ext ih (qTransition_rn m hE hR hlast)

/-- **A trace, renamed, is a trace.** -/
theorem qTraces_rn {t : QTrace Sig₁} (h : QTraces rules₁ E₁ t) :
    QTraces rules₂ E₂ (t.map (rnStep m)) := by
  obtain ⟨s', hs⟩ := h
  refine ⟨rnState m hE s', ?_⟩
  have := qSteps_rn m hE hR hs
  simpa [rnState, qInitialState] using this

end Traces

/-! ## Traces, freshness and formulas, both ways -/

section IsoTraces
variable {m} {m' : SigMap Sig₂ Sig₁} {E₁ : Equations Sig₁.toGTermSignature}
  {E₂ : Equations Sig₂.toGTermSignature} (I : EqIso m m' E₁ E₂)
include I

theorem EqIso.rnStep_leftInv (st : QStep Sig₁) : rnStep m' (rnStep m st) = st := by
  rcases st with ⟨r, tv⟩
  simp only [rnStep, rnLawful_leftInv m I.left, rn_leftInv I.left.fn]

theorem EqIso.rnStep_rightInv (st : QStep Sig₂) : rnStep m (rnStep m' st) = st := by
  rcases st with ⟨r, tv⟩
  simp only [rnStep, rnLawful_leftInv m' I.right, rn_leftInv I.right.fn]

theorem EqIso.actionAtIdx_iff (t : QTrace Sig₁) (a : QAction E₁) (i : Nat) :
    QTrace.actionAtIdx E₂ (t.map (rnStep m)) (qAct m I.fwd a) i ↔ t.actionAtIdx E₁ a i := by
  simp only [QTrace.actionAtIdx, List.length_map, List.getElem_map, label_rnStep m I.fwd]
  constructor
  · rintro ⟨hi, hmem⟩
    obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 hmem
    exact ⟨hi, I.qAct_injective hba ▸ hb⟩
  · rintro ⟨hi, hmem⟩
    exact ⟨hi, Multiset.mem_map_of_mem _ hmem⟩

theorem EqIso.freshUniqueE_iff (t : QTrace Sig₁) :
    QTrace.FreshUniqueE E₂ (t.map (rnStep m)) ↔ t.FreshUniqueE E₁ := by
  constructor
  · intro h x i j hi hj
    exact h (rn m.fn x) i j ((I.actionAtIdx_iff t _ i).2 hi) ((I.actionAtIdx_iff t _ j).2 hj)
  · intro h x i j hi hj
    have hx : x = rn m.fn (rn m'.fn x) := (rn_leftInv I.right.fn x).symm
    rw [hx] at hi hj
    exact h (rn m'.fn x) i j ((I.actionAtIdx_iff t (Quot.mk _ (.Fresh _)) i).1 hi)
      ((I.actionAtIdx_iff t (Quot.mk _ (.Fresh _)) j).1 hj)

/-- **Renaming keeps the value of a formula.** -/
theorem EqIso.evalE_iff (t : QTrace Sig₁) (φ : TraceFormula Sig₁) :
    ∀ (tv : Sig₁.TermValuation) (iv : TimeValuation),
      (rnFormula m φ).evalE E₂ (t.map (rnStep m)) (fun x => rn m.fn (tv x)) iv ↔
        φ.evalE E₁ t tv iv := by
  induction φ with
  | tt => intros; exact Iff.rfl
  | ff => intros; exact Iff.rfl
  | action F i =>
    intro tv iv
    simp only [rnFormula, TraceFormula.evalE, ← rnAct_eval]
    exact I.actionAtIdx_iff t (Quot.mk _ (F.eval tv)) (iv i)
  | tLt i j => intros; exact Iff.rfl
  | tEq i j => intros; exact Iff.rfl
  | mEq a b =>
    intro tv iv
    simp only [rnFormula, TraceFormula.evalE, ← rn_eval]
    exact I.equationalEq_iff
  | neg ψ ih => intro tv iv; simp only [rnFormula, TraceFormula.evalE, ih]
  | and a b iha ihb => intro tv iv; simp only [rnFormula, TraceFormula.evalE, iha, ihb]
  | or a b iha ihb => intro tv iv; simp only [rnFormula, TraceFormula.evalE, iha, ihb]
  | imp a b iha ihb => intro tv iv; simp only [rnFormula, TraceFormula.evalE, iha, ihb]
  | allM s x ψ ih =>
    intro tv iv
    simp only [rnFormula, TraceFormula.evalE]
    constructor
    · intro h y hy
      have := h (rn m.fn y) ((varSort_ok_rn m s y).2 hy)
      rwa [← rn_set, ih] at this
    · intro h y hy
      have hy' : y = rn m.fn (rn m'.fn y) := (rn_leftInv I.right.fn y).symm
      rw [hy'] at hy ⊢
      rw [← rn_set, ih]
      exact h _ ((varSort_ok_rn m s _).1 hy)
  | exM s x ψ ih =>
    intro tv iv
    simp only [rnFormula, TraceFormula.evalE]
    constructor
    · rintro ⟨y, hy, h⟩
      have hy' : y = rn m.fn (rn m'.fn y) := (rn_leftInv I.right.fn y).symm
      rw [hy'] at hy h
      rw [← rn_set, ih] at h
      exact ⟨_, (varSort_ok_rn m s _).1 hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨rn m.fn y, (varSort_ok_rn m s y).2 hy, by rw [← rn_set, ih]; exact h⟩
  | allT i ψ ih => intro tv iv; simp only [rnFormula, TraceFormula.evalE, ih]
  | exT i ψ ih => intro tv iv; simp only [rnFormula, TraceFormula.evalE, ih]

/-- Every valuation of the target is a renamed one. -/
theorem EqIso.valuation_eq (tv : Sig₂.TermValuation) :
    tv = fun x => rn m.fn ((fun y => rn m'.fn (tv y)) x) := by
  funext x; exact (rn_leftInv I.right.fn _).symm

end IsoTraces

/-! ## Models: both kinds of lemma -/

/-- **Two models related by a renaming, both ways**: the equations, the rules and the
restrictions of one are those of the other, renamed (as members). -/
structure ModelIso (m : SigMap Sig₁ Sig₂) (m' : SigMap Sig₂ Sig₁) (M₁ : Model Sig₁)
    (M₂ : Model Sig₂) : Prop where
  eqs : EqIso m m' M₁.equations M₂.equations
  rules : ∀ r, r ∈ M₂.rules ↔ ∃ r₁ ∈ M₁.rules, r = rnLawful m r₁
  restrictions : ∀ φ, φ ∈ M₂.restrictions ↔ ∃ φ₁ ∈ M₁.restrictions, φ = rnFormula m φ₁

section Models
variable {m} {m' : SigMap Sig₂ Sig₁} {M₁ : Model Sig₁} {M₂ : Model Sig₂}
  (I : ModelIso m m' M₁ M₂)
include I

theorem ModelIso.rules_fwd : ∀ r ∈ M₁.rules, rnLawful m r ∈ M₂.rules :=
  fun r hr => (I.rules _).2 ⟨r, hr, rfl⟩

theorem ModelIso.rules_bwd : ∀ r ∈ M₂.rules, rnLawful m' r ∈ M₁.rules := by
  intro r hr
  obtain ⟨r₁, hr₁, rfl⟩ := (I.rules r).1 hr
  rwa [rnLawful_leftInv m I.eqs.left]

/-- **A model's traces are the other's, renamed.** -/
theorem ModelIso.traces_iff (t : QTrace Sig₁) : M₂.Traces (t.map (rnStep m)) ↔ M₁.Traces t := by
  have hback : ∀ t₂ : QTrace Sig₂, QTraces M₂.rules M₂.equations t₂ →
      QTraces M₁.rules M₁.equations (t₂.map (rnStep m')) :=
    fun t₂ h => qTraces_rn m' I.eqs.bwd I.rules_bwd h
  have hmap : (t.map (rnStep m)).map (rnStep m') = t := by
    simp only [List.map_map, Function.comp_def, I.eqs.rnStep_leftInv, List.map_id']
  constructor
  · rintro ⟨htr, hfr, hres⟩
    refine ⟨hmap ▸ hback _ htr, (I.eqs.freshUniqueE_iff t).1 hfr, ?_⟩
    intro r hr tv iv
    have := hres (rnFormula m r) ((I.restrictions _).2 ⟨r, hr, rfl⟩) (fun x => rn m.fn (tv x)) iv
    exact (I.eqs.evalE_iff t r tv iv).1 this
  · rintro ⟨htr, hfr, hres⟩
    refine ⟨qTraces_rn m I.eqs.fwd I.rules_fwd htr, (I.eqs.freshUniqueE_iff t).2 hfr, ?_⟩
    intro r hr tv iv
    obtain ⟨r₁, hr₁, rfl⟩ := (I.restrictions r).1 hr
    rw [I.eqs.valuation_eq tv, I.eqs.evalE_iff]
    exact hres r₁ hr₁ _ iv

/-- Every trace of the target is a renamed one. -/
theorem ModelIso.trace_eq (t₂ : QTrace Sig₂) : t₂ = (t₂.map (rnStep m')).map (rnStep m) := by
  simp only [List.map_map, Function.comp_def, I.eqs.rnStep_rightInv, List.map_id']

/-- **An all-traces lemma holds of one model iff its renaming holds of the other.** -/
theorem ModelIso.holds_iff (φ : TraceFormula Sig₁) : M₂.Holds (rnFormula m φ) ↔ M₁.Holds φ := by
  constructor
  · intro h t ht tv iv
    exact (I.eqs.evalE_iff t φ tv iv).1 (h _ ((I.traces_iff t).2 ht) _ iv)
  · intro h t₂ ht₂ tv iv
    rw [I.trace_eq t₂] at ht₂ ⊢
    rw [I.eqs.valuation_eq tv, I.eqs.evalE_iff]
    exact h _ ((I.traces_iff _).1 ht₂) _ iv

/-- **An exists-trace lemma holds of one model iff its renaming holds of the other.** -/
theorem ModelIso.sat_iff (ψ : TraceFormula Sig₁) : M₂.Sat (rnFormula m ψ) ↔ M₁.Sat ψ := by
  constructor
  · rintro ⟨t₂, ht₂, tv, iv, h⟩
    rw [I.trace_eq t₂] at ht₂ h
    rw [I.eqs.valuation_eq tv, I.eqs.evalE_iff] at h
    exact ⟨_, (I.traces_iff _).1 ht₂, _, iv, h⟩
  · rintro ⟨t, ht, tv, iv, h⟩
    exact ⟨t.map (rnStep m), (I.traces_iff t).2 ht, _, iv, (I.eqs.evalE_iff t ψ tv iv).2 h⟩

end Models

end Tamalean.Test.Probe.Rename
