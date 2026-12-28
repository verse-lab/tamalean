module

public import Tamalean.Metatheory.SymbolRenaming.Syntax

/-!
# Renaming a signature's symbols: the semantics

A map of signatures with an inverse keeps what a model means: equality modulo the equations, the
classes of facts and actions, states, steps, transitions, traces, the freshness discipline and the
value of a formula.  So rules modulo equations under restrictions related by renaming (`Iso`),
a model's among them (`holds_model`), have the same lemmas, both all-traces (`Iso.holds_iff`)
and exists-trace (`Iso.sat_iff`).  Each transfer is proved
in one direction for any map whose target has the renamed equations and rules; the other direction
is the same lemma at the inverse.
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec

variable {Sig₁ Sig₂ : GProtocolSignature} (m : SigMap Sig₁ Sig₂)

/-! ## Equality modulo the equations -/

section Equations
variable {E₁ : Equations Sig₁.toGTermSignature} {E₂ : Equations Sig₂.toGTermSignature}

/-- **Renaming keeps equality modulo the equations**, when the target has every renamed equation. -/
theorem equationalEq_term (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂) {s t : GTerm Sig₁.toGTermSignature}
    (h : EquationalEq E₁ s t) : EquationalEq E₂ (GTerm.rename m.fn s) (GTerm.rename m.fn t) := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => EquationalEqList E₂ (as.map (GTerm.rename m.fn)) (bs.map (GTerm.rename m.fn))) with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih => rw [GTerm.rename_func, GTerm.rename_func]; exact .congr ih
  | equation hmem tv =>
    rw [term_eval, term_eval]
    exact .equation (hE _ (List.mem_map_of_mem hmem)) _
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

theorem equationalEqList_terms (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂)
    {as bs : List (GTerm Sig₁.toGTermSignature)}
    (h : EquationalEqList E₁ as bs) :
    EquationalEqList E₂ (as.map (GTerm.rename m.fn)) (bs.map (GTerm.rename m.fn)) := by
  induction as generalizing bs with
  | nil => cases h; exact .nil
  | cons a as ih =>
    cases h with
    | cons hab hrest => exact .cons (equationalEq_term m hE hab) (ih hrest)

theorem eqModE_fact (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂) {F G : GFact Sig₁}
    (h : GFact.EqModE E₁ F G) : GFact.EqModE E₂ (GFact.rename m F) (GFact.rename m G) := by
  cases h with
  | In h => exact .In (equationalEq_term m hE h)
  | Out h => exact .Out (equationalEq_term m hE h)
  | Fr h => exact .Fr (equationalEq_term m hE h)
  | KD h => exact .KD (equationalEq_term m hE h)
  | KU h => exact .KU (equationalEq_term m hE h)
  | K h => exact .K (equationalEq_term m hE h)
  | ProtoFact f h => exact .ProtoFact _ (equationalEqList_terms m hE h)

theorem eqModE_action (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂) {A B : GAction Sig₁}
    (h : GAction.EqModE E₁ A B) : GAction.EqModE E₂ (GAction.rename m A) (GAction.rename m B) := by
  cases h with
  | Fresh h => exact .Fresh (equationalEq_term m hE h)
  | K h => exact .K (equationalEq_term m hE h)
  | KU h => exact .KU (equationalEq_term m hE h)
  | ProtoAction a h => exact .ProtoAction _ (equationalEqList_terms m hE h)

/-- The class of a renamed fact. -/
def qFact (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂) : QFact E₁ → QFact E₂ :=
  Quot.map (GFact.rename m) fun _ _ h => eqModE_fact m hE h

/-- The class of a renamed action. -/
def qAction (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂) : QAction E₁ → QAction E₂ :=
  Quot.map (GAction.rename m) fun _ _ h => eqModE_action m hE h

end Equations

/-! ## Both directions: a map and its inverse -/

/-- **A renaming of models' equations, both ways**: `m` sends `E₁` into `E₂`, `m'` sends `E₂`
into `E₁`, and they undo each other. -/
structure EqIso (m : SigMap Sig₁ Sig₂) (m' : SigMap Sig₂ Sig₁)
    (E₁ : Equations Sig₁.toGTermSignature) (E₂ : Equations Sig₂.toGTermSignature) : Prop where
  left : m'.LeftInv m
  right : m.LeftInv m'
  fwd : ∀ e ∈ E₁.rename m.fn, e ∈ E₂
  bwd : ∀ e ∈ E₂.rename m'.fn, e ∈ E₁

section Iso
variable {m} {m' : SigMap Sig₂ Sig₁} {E₁ : Equations Sig₁.toGTermSignature}
  {E₂ : Equations Sig₂.toGTermSignature} (I : EqIso m m' E₁ E₂)
include I

theorem EqIso.equationalEq_iff {s t : GTerm Sig₁.toGTermSignature} :
    EquationalEq E₂ (GTerm.rename m.fn s) (GTerm.rename m.fn t) ↔ EquationalEq E₁ s t := by
  refine ⟨fun h => ?_, equationalEq_term m I.fwd⟩
  have := equationalEq_term m' I.bwd h
  rwa [term_leftInv I.left.fn, term_leftInv I.left.fn] at this

theorem EqIso.qFact_leftInv (q : QFact E₁) : qFact m' I.bwd (qFact m I.fwd q) = q := by
  induction q using Quot.ind with
  | mk F => exact congrArg (Quot.mk _) (fact_leftInv m I.left F)

theorem EqIso.qFact_rightInv (q : QFact E₂) : qFact m I.fwd (qFact m' I.bwd q) = q := by
  induction q using Quot.ind with
  | mk F => exact congrArg (Quot.mk _) (fact_leftInv m' I.right F)

theorem EqIso.qAction_injective : Function.Injective (qAction m I.fwd) := by
  intro a b hab
  have h := congrArg (qAction m' I.bwd) hab
  induction a using Quot.ind with
  | mk A =>
    induction b using Quot.ind with
    | mk B =>
      change Quot.mk _ (GAction.rename m' (GAction.rename m A)) = Quot.mk _ (GAction.rename m' (GAction.rename m B)) at h
      rwa [action_leftInv m I.left, action_leftInv m I.left] at h

theorem EqIso.qFact_injective : Function.Injective (qFact m I.fwd) := fun a b hab => by
  rw [← I.qFact_leftInv a, ← I.qFact_leftInv b, hab]

end Iso

/-! ## States, steps and transitions (one direction) -/

section Traces
variable {E₁ : Equations Sig₁.toGTermSignature} {E₂ : Equations Sig₂.toGTermSignature}
  (hE : ∀ e ∈ E₁.rename m.fn, e ∈ E₂)

theorem term_set (tv : Sig₁.TermValuation) (x : TermMetaId) (y : GTerm Sig₁.toGTermSignature) :
    (fun z => GTerm.rename m.fn (tv.set x y z)) =
      TermValuation.set (Sig := Sig₂) (fun z => GTerm.rename m.fn (tv z)) x (GTerm.rename m.fn y) := by
  funext z; simp only [TermValuation.set]; split <;> rfl

theorem varSort_ok_term (s : VarSort) (y : GTerm Sig₁.toGTermSignature) :
    s.ok (Sig := Sig₂) (GTerm.rename m.fn y) ↔ s.ok (Sig := Sig₁) y := by
  cases s
  · exact Iff.rfl
  · exact isFresh_term _ y
  · exact isConst_term _ y

theorem isPersistent_qFact (q : QFact E₁) : (qFact m hE q).isPersistent = q.isPersistent := by
  induction q using Quot.ind with
  | mk F => exact isPersistent_fact m F

/-- A state with its fact classes renamed. -/
def state (s : QState E₁) : QState E₂ :=
  ⟨s.linear.map (qFact m hE), qFact m hE '' s.persistent⟩

/-- A step with its rule and valuation renamed. -/
def step (st : QStep Sig₁) : QStep Sig₂ :=
  ⟨GLawfulProtocolRule.rename m st.lawfulRule, fun x => GTerm.rename m.fn (st.valuation x)⟩

theorem premise_step (st : QStep Sig₁) :
    (step m st).premise E₂ = (st.premise E₁).map (qFact m hE) := by
  simp only [QStep.premise, step, GLawfulProtocolRule.rename, GProtocolRule.rename, Multiset.map_coe, List.map_map,
    Function.comp_def, ← fact_eval]
  rfl

theorem conclusion_step (st : QStep Sig₁) :
    (step m st).conclusion E₂ = (st.conclusion E₁).map (qFact m hE) := by
  simp only [QStep.conclusion, step, GLawfulProtocolRule.rename, GProtocolRule.rename, Multiset.map_coe, List.map_map,
    Function.comp_def, ← fact_eval]
  rfl

theorem label_step (st : QStep Sig₁) :
    (step m st).label E₂ = (st.label E₁).map (qAction m hE) := by
  simp only [QStep.label, step, GLawfulProtocolRule.rename, GProtocolRule.rename, Multiset.map_coe, List.map_map,
    Function.comp_def, ← action_eval]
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
theorem sideConditionsHold_step (st : QStep Sig₁) (h : st.sideConditionsHold E₁) :
    (step m st).sideConditionsHold E₂ := by
  intro c hc
  simp only [QStep.sideConditionsHold] at h
  show GTermCondition.evalE E₂ c (fun x => GTerm.rename m.fn (st.valuation x))
  simp only [step, GLawfulProtocolRule.rename, GProtocolRule.rename, List.mem_map] at hc
  obtain ⟨c₁, hc₁, rfl⟩ := hc
  have := h c₁ hc₁
  cases c₁ with
  | isFresh p =>
    obtain ⟨t, ht, hfr⟩ := this
    refine ⟨GTerm.rename m.fn t, ?_, (isFresh_term _ t).2 hfr⟩
    have := equationalEq_term m hE ht; rwa [term_eval] at this
  | isConst p =>
    obtain ⟨t, ht, hc⟩ := this
    refine ⟨GTerm.rename m.fn t, ?_, (isConst_term _ t).2 hc⟩
    have := equationalEq_term m hE ht; rwa [term_eval] at this

variable {rules₁ : List (GLawfulProtocolRule Sig₁)} {rules₂ : List (GLawfulProtocolRule Sig₂)}
  (hR : ∀ r ∈ rules₁, GLawfulProtocolRule.rename m r ∈ rules₂)
include hE hR

/-- **A transition, renamed, is a transition.** -/
theorem qTransition_rename {s s' : QState E₁} {st : QStep Sig₁}
    (h : QTransition rules₁ E₁ s st s') :
    QTransition rules₂ E₂ (state m hE s) (step m st) (state m hE s') := by
  cases h with
  | mk st frame hmem hside hpers =>
    have key := QTransition.mk (rules := rules₂) (E := E₂) (step m st) (state m hE frame)
      (hR _ hmem) (sideConditionsHold_step m hE st hside)
      (by rw [premise_step m hE, qFilterPersistent_map]; exact Set.image_mono hpers)
    rw [premise_step m hE, conclusion_step m hE, qFilterLinear_map, qFilterLinear_map,
      qFilterPersistent_map] at key
    simpa only [state, Multiset.map_add, Set.image_union] using key

theorem qSteps_rename {s s' : QState E₁} {t : QTrace Sig₁} (h : QSteps rules₁ E₁ s t s') :
    QSteps rules₂ E₂ (state m hE s) (t.map (step m)) (state m hE s') := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih =>
    rw [List.map_append]
    exact .ext ih (qTransition_rename m hE hR hlast)

/-- **A trace, renamed, is a trace.** -/
theorem qTraces_rename {t : QTrace Sig₁} (h : QTraces rules₁ E₁ t) :
    QTraces rules₂ E₂ (t.map (step m)) := by
  obtain ⟨s', hs⟩ := h
  refine ⟨state m hE s', ?_⟩
  have := qSteps_rename m hE hR hs
  simpa [state, qInitialState] using this

end Traces

/-! ## Traces, freshness and formulas, both ways -/

section IsoTraces
variable {m} {m' : SigMap Sig₂ Sig₁} {E₁ : Equations Sig₁.toGTermSignature}
  {E₂ : Equations Sig₂.toGTermSignature} (I : EqIso m m' E₁ E₂)
include I

theorem EqIso.step_leftInv (st : QStep Sig₁) : step m' (step m st) = st := by
  rcases st with ⟨r, tv⟩
  simp only [step, lawfulRule_leftInv m I.left, term_leftInv I.left.fn]

theorem EqIso.step_rightInv (st : QStep Sig₂) : step m (step m' st) = st := by
  rcases st with ⟨r, tv⟩
  simp only [step, lawfulRule_leftInv m' I.right, term_leftInv I.right.fn]

theorem EqIso.actionAtIdx_iff (t : QTrace Sig₁) (a : QAction E₁) (i : Nat) :
    QTrace.actionAtIdx E₂ (t.map (step m)) (qAction m I.fwd a) i ↔ t.actionAtIdx E₁ a i := by
  simp only [QTrace.actionAtIdx, List.length_map, List.getElem_map, label_step m I.fwd]
  constructor
  · rintro ⟨hi, hmem⟩
    obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 hmem
    exact ⟨hi, I.qAction_injective hba ▸ hb⟩
  · rintro ⟨hi, hmem⟩
    exact ⟨hi, Multiset.mem_map_of_mem _ hmem⟩

theorem EqIso.freshUniqueE_iff (t : QTrace Sig₁) :
    QTrace.FreshUniqueE E₂ (t.map (step m)) ↔ t.FreshUniqueE E₁ := by
  constructor
  · intro h x i j hi hj
    exact h (GTerm.rename m.fn x) i j ((I.actionAtIdx_iff t _ i).2 hi) ((I.actionAtIdx_iff t _ j).2 hj)
  · intro h x i j hi hj
    have hx : x = GTerm.rename m.fn (GTerm.rename m'.fn x) := (term_leftInv I.right.fn x).symm
    rw [hx] at hi hj
    exact h (GTerm.rename m'.fn x) i j ((I.actionAtIdx_iff t (Quot.mk _ (.Fresh _)) i).1 hi)
      ((I.actionAtIdx_iff t (Quot.mk _ (.Fresh _)) j).1 hj)

/-- **Renaming keeps the value of a formula.** -/
theorem EqIso.evalE_iff (t : QTrace Sig₁) (φ : TraceFormula Sig₁) :
    ∀ (tv : Sig₁.TermValuation) (iv : TimeValuation),
      (formula m φ).evalE E₂ (t.map (step m)) (fun x => GTerm.rename m.fn (tv x)) iv ↔
        φ.evalE E₁ t tv iv := by
  induction φ with
  | tt => intros; exact Iff.rfl
  | ff => intros; exact Iff.rfl
  | action F i =>
    intro tv iv
    simp only [formula, TraceFormula.evalE, ← action_eval]
    exact I.actionAtIdx_iff t (Quot.mk _ (F.eval tv)) (iv i)
  | tLt i j => intros; exact Iff.rfl
  | tEq i j => intros; exact Iff.rfl
  | mEq a b =>
    intro tv iv
    simp only [formula, TraceFormula.evalE, ← term_eval]
    exact I.equationalEq_iff
  | neg ψ ih => intro tv iv; simp only [formula, TraceFormula.evalE, ih]
  | and a b iha ihb => intro tv iv; simp only [formula, TraceFormula.evalE, iha, ihb]
  | or a b iha ihb => intro tv iv; simp only [formula, TraceFormula.evalE, iha, ihb]
  | imp a b iha ihb => intro tv iv; simp only [formula, TraceFormula.evalE, iha, ihb]
  | allM s x ψ ih =>
    intro tv iv
    simp only [formula, TraceFormula.evalE]
    constructor
    · intro h y hy
      have := h (GTerm.rename m.fn y) ((varSort_ok_term m s y).2 hy)
      rwa [← term_set, ih] at this
    · intro h y hy
      have hy' : y = GTerm.rename m.fn (GTerm.rename m'.fn y) := (term_leftInv I.right.fn y).symm
      rw [hy'] at hy ⊢
      rw [← term_set, ih]
      exact h _ ((varSort_ok_term m s _).1 hy)
  | exM s x ψ ih =>
    intro tv iv
    simp only [formula, TraceFormula.evalE]
    constructor
    · rintro ⟨y, hy, h⟩
      have hy' : y = GTerm.rename m.fn (GTerm.rename m'.fn y) := (term_leftInv I.right.fn y).symm
      rw [hy'] at hy h
      rw [← term_set, ih] at h
      exact ⟨_, (varSort_ok_term m s _).1 hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨GTerm.rename m.fn y, (varSort_ok_term m s y).2 hy, by rw [← term_set, ih]; exact h⟩
  | allT i ψ ih => intro tv iv; simp only [formula, TraceFormula.evalE, ih]
  | exT i ψ ih => intro tv iv; simp only [formula, TraceFormula.evalE, ih]

/-- Every valuation of the target is a renamed one. -/
theorem EqIso.valuation_eq (tv : Sig₂.TermValuation) :
    tv = fun x => GTerm.rename m.fn ((fun y => GTerm.rename m'.fn (tv y)) x) := by
  funext x; exact (term_leftInv I.right.fn _).symm

end IsoTraces

/-! ## Rules modulo equations: both kinds of lemma -/

section Systems
variable {Sig : GProtocolSignature}

/-- **The traces of rules modulo equations under restrictions**, as a model's
(`Model.Traces`). -/
def Traces (R : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (Φ : List (TraceFormula Sig)) (t : QTrace Sig) : Prop :=
  QTraces R E t ∧ t.FreshUniqueE E ∧ ∀ r ∈ Φ, ∀ tv iv, r.evalE E t tv iv

/-- An all-traces lemma of rules modulo equations under restrictions (`Model.Holds`). -/
def Holds (R : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (Φ : List (TraceFormula Sig)) (φ : TraceFormula Sig) : Prop :=
  ∀ t, Traces R E Φ t → ∀ tv iv, φ.evalE E t tv iv

/-- An exists-trace lemma of rules modulo equations under restrictions (`Model.Sat`). -/
def Sat (R : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (Φ : List (TraceFormula Sig)) (ψ : TraceFormula Sig) : Prop :=
  ∃ t, Traces R E Φ t ∧ ∃ tv iv, ψ.evalE E t tv iv

/-- A model's lemma is the lemma of its rules modulo its equations under its restrictions. -/
theorem holds_model {FA : FASig} (M : Model FA) (φ : TraceFormula (Model.sig M.theories FA)) :
    M.Holds φ ↔ Holds M.rules M.equations M.restrictions φ := Iff.rfl

theorem sat_model {FA : FASig} (M : Model FA) (ψ : TraceFormula (Model.sig M.theories FA)) :
    M.Sat ψ ↔ Sat M.rules M.equations M.restrictions ψ := Iff.rfl

end Systems

/-- **Rules modulo equations under restrictions, related by a renaming both ways**: the
equations, the rules and the restrictions of one are those of the other, renamed (as members). -/
structure Iso (m : SigMap Sig₁ Sig₂) (m' : SigMap Sig₂ Sig₁)
    (R₁ : List (GLawfulProtocolRule Sig₁)) (E₁ : Equations Sig₁.toGTermSignature)
    (Φ₁ : List (TraceFormula Sig₁)) (R₂ : List (GLawfulProtocolRule Sig₂))
    (E₂ : Equations Sig₂.toGTermSignature) (Φ₂ : List (TraceFormula Sig₂)) : Prop where
  eqs : EqIso m m' E₁ E₂
  rules : ∀ r, r ∈ R₂ ↔ ∃ r₁ ∈ R₁, r = r₁.rename m
  restrictions : ∀ φ, φ ∈ Φ₂ ↔ ∃ φ₁ ∈ Φ₁, φ = formula m φ₁

section Isos
variable {m} {m' : SigMap Sig₂ Sig₁} {R₁ : List (GLawfulProtocolRule Sig₁)}
  {E₁ : Equations Sig₁.toGTermSignature} {Φ₁ : List (TraceFormula Sig₁)}
  {R₂ : List (GLawfulProtocolRule Sig₂)} {E₂ : Equations Sig₂.toGTermSignature}
  {Φ₂ : List (TraceFormula Sig₂)} (I : Iso m m' R₁ E₁ Φ₁ R₂ E₂ Φ₂)
include I

theorem Iso.rules_fwd : ∀ r ∈ R₁, r.rename m ∈ R₂ :=
  fun r hr => (I.rules _).2 ⟨r, hr, rfl⟩

theorem Iso.rules_bwd : ∀ r ∈ R₂, r.rename m' ∈ R₁ := by
  intro r hr
  obtain ⟨r₁, hr₁, rfl⟩ := (I.rules r).1 hr
  rwa [lawfulRule_leftInv m I.eqs.left]

/-- **The traces of one are the other's, renamed.** -/
theorem Iso.traces_iff (t : QTrace Sig₁) :
    Traces R₂ E₂ Φ₂ (t.map (step m)) ↔ Traces R₁ E₁ Φ₁ t := by
  have hback : ∀ t₂ : QTrace Sig₂, QTraces R₂ E₂ t₂ → QTraces R₁ E₁ (t₂.map (step m')) :=
    fun t₂ h => qTraces_rename m' I.eqs.bwd I.rules_bwd h
  have hmap : (t.map (step m)).map (step m') = t := by
    simp only [List.map_map, Function.comp_def, I.eqs.step_leftInv, List.map_id']
  constructor
  · rintro ⟨htr, hfr, hres⟩
    refine ⟨hmap ▸ hback _ htr, (I.eqs.freshUniqueE_iff t).1 hfr, ?_⟩
    intro r hr tv iv
    have := hres (formula m r) ((I.restrictions _).2 ⟨r, hr, rfl⟩)
      (fun x => GTerm.rename m.fn (tv x)) iv
    exact (I.eqs.evalE_iff t r tv iv).1 this
  · rintro ⟨htr, hfr, hres⟩
    refine ⟨qTraces_rename m I.eqs.fwd I.rules_fwd htr, (I.eqs.freshUniqueE_iff t).2 hfr, ?_⟩
    intro r hr tv iv
    obtain ⟨r₁, hr₁, rfl⟩ := (I.restrictions r).1 hr
    rw [I.eqs.valuation_eq tv, I.eqs.evalE_iff]
    exact hres r₁ hr₁ _ iv

/-- Every trace of the target is a renamed one. -/
theorem Iso.trace_eq (t₂ : QTrace Sig₂) : t₂ = (t₂.map (step m')).map (step m) := by
  simp only [List.map_map, Function.comp_def, I.eqs.step_rightInv, List.map_id']

/-- **An all-traces lemma holds of one iff its renaming holds of the other.** -/
theorem Iso.holds_iff (φ : TraceFormula Sig₁) : Holds R₂ E₂ Φ₂ (formula m φ) ↔ Holds R₁ E₁ Φ₁ φ := by
  constructor
  · intro h t ht tv iv
    exact (I.eqs.evalE_iff t φ tv iv).1 (h _ ((I.traces_iff t).2 ht) _ iv)
  · intro h t₂ ht₂ tv iv
    rw [I.trace_eq t₂] at ht₂ ⊢
    rw [I.eqs.valuation_eq tv, I.eqs.evalE_iff]
    exact h _ ((I.traces_iff _).1 ht₂) _ iv

/-- **An exists-trace lemma holds of one iff its renaming holds of the other.** -/
theorem Iso.sat_iff (ψ : TraceFormula Sig₁) : Sat R₂ E₂ Φ₂ (formula m ψ) ↔ Sat R₁ E₁ Φ₁ ψ := by
  constructor
  · rintro ⟨t₂, ht₂, tv, iv, h⟩
    rw [I.trace_eq t₂] at ht₂ h
    rw [I.eqs.valuation_eq tv, I.eqs.evalE_iff] at h
    exact ⟨_, (I.traces_iff _).1 ht₂, _, iv, h⟩
  · rintro ⟨t, ht, tv, iv, h⟩
    exact ⟨t.map (step m), (I.traces_iff t).2 ht, _, iv, (I.eqs.evalE_iff t ψ tv iv).2 h⟩

end Isos

end Tamalean.Metatheory.SymbolRenaming
