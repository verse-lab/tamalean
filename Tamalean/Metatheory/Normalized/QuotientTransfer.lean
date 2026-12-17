module

public import Tamalean.Metatheory.ModuloE.QuotientSemantics
public import Tamalean.Metatheory.Normalized.TraceFormula

/-!
# The quotient semantics is the normalized semantics — for a faithful normalizer

`QuotientSemantics.lean` defines what a protocol means modulo an equational theory `E`,
with no normalizer anywhere.  `Semantics.lean` / `TraceFormula.lean` define the semantics
the checker computes with, through a theory carrier `T : GTheory Sig`.  This module proves
that the two agree, whenever `T`'s term normalizer is **faithful** to `E`:

    hT : IsNormalizingFor E T.normTerm        -- s =E t  ↔  T.normTerm s = T.normTerm t

and `T` fixes atoms (`T.normTerm (.fresh n) = .fresh n`, `T.normTerm (.const c) = .const c`,
both `rfl` for every `norm`-based theory).  Then

    TraceFormula.Holds {rules} φ ↔ TraceFormula.HoldsE rules E φ    -- with the carrier ⟨T⟩
    TraceFormula.Sat   {rules} φ ↔ TraceFormula.SatE   rules E φ

(`TraceFormula.holds_iff_holdsE`, `TraceFormula.sat_iff_satE`).  Read right to left, this
is the point: the checker proves `Holds`/`Sat`, and the transfer turns that into a statement
about the protocol *modulo the equations* — but only when handed `hT`.  An unfaithful
normalizer yields no `HoldsE`.

## The proof device

* the **class map** `Φ f := Quot.mk _ f` sends normalized facts, actions and states to classes;
* the **retraction** `ψ := Quot.lift T.normFact` is well defined exactly because `T` is
  faithful, and `ψ (Φ f) = T.normFact f`.  On normalized facts `ψ` is therefore a left
  inverse of `Φ`, which gives injectivity of `Φ` and reflection of multiset `≤` by mapping
  `ψ` over both sides;
* a normalized step `(rule, ρ, T)` corresponds to the quotient step `(rule, ρ)` with the
  same raw valuation, and back; the side conditions line up because `T.normTerm t` is
  `E`-equal to `t`, and because `T` fixes atoms;
* reachable normalized states are normalized (`GSteps.state_normalized`), which is where
  the retraction is applied;
* for formulas, the only non-structural case is a message quantifier, where the
  normalized semantics ranges over normal forms and the quotient semantics over raw
  terms; the two are reconciled by `TraceFormula.evalE_congr` (representatives do not
  matter) and the sort lemma `VarSort.ok_normTerm`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-! ## A faithful normalizer decides the setoids -/

section Faithful

variable {TSig : GTermSignature} [Destructors TSig]
  {E : Equations TSig} {N : GTerm TSig → GTerm TSig}

/-- Pointwise `E`-equality is equality of normal forms, for a faithful normalizer. -/
theorem EquationalEqList.iff_map_eq_of_isNormalizingFor
    (hN : IsNormalizingFor E N) :
    ∀ {as bs : List (GTerm TSig)}, EquationalEqList E as bs ↔ as.map N = bs.map N
  | [], [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | a :: as, b :: bs => by
      constructor
      · intro h
        cases h with
        | cons hab hrest =>
            rw [List.map_cons, List.map_cons, (hN a b).mp hab,
              (iff_map_eq_of_isNormalizingFor hN).mp hrest]
      · intro h
        rw [List.map_cons, List.map_cons, List.cons.injEq] at h
        exact .cons ((hN a b).mpr h.1) ((iff_map_eq_of_isNormalizingFor hN).mpr h.2)

end Faithful

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

section FaithfulFacts

variable {N : Sig.GTerm → Sig.GTerm}

/-- Facts are equal modulo `E` exactly when their argumentwise normal forms coincide. -/
theorem GFact.eqModE_iff_mapTerms (hN : IsNormalizingFor E N) (f g : GFact Sig) :
    GFact.EqModE E f g ↔ f.mapTerms N = g.mapTerms N := by
  constructor
  · intro h
    cases h with
    | In h => simp only [GFact.mapTerms, (hN _ _).mp h]
    | Out h => simp only [GFact.mapTerms, (hN _ _).mp h]
    | Fr h => simp only [GFact.mapTerms, (hN _ _).mp h]
    | KD h => simp only [GFact.mapTerms, (hN _ _).mp h]
    | KU h => simp only [GFact.mapTerms, (hN _ _).mp h]
    | K h => simp only [GFact.mapTerms, (hN _ _).mp h]
    | ProtoFact f h =>
        simp only [GFact.mapTerms,
          (EquationalEqList.iff_map_eq_of_isNormalizingFor hN).mp h]
  · intro h
    cases f <;> cases g <;>
      simp only [GFact.mapTerms, GFact.In.injEq, GFact.Out.injEq, GFact.Fr.injEq,
        GFact.KD.injEq, GFact.KU.injEq, GFact.K.injEq, GFact.ProtoFact.injEq, reduceCtorEq] at h
    · exact .In ((hN _ _).mpr h)
    · exact .Out ((hN _ _).mpr h)
    · exact .Fr ((hN _ _).mpr h)
    · exact .KD ((hN _ _).mpr h)
    · exact .KU ((hN _ _).mpr h)
    · exact .K ((hN _ _).mpr h)
    · obtain ⟨rfl, h⟩ := h
      exact .ProtoFact _ ((EquationalEqList.iff_map_eq_of_isNormalizingFor hN).mpr h)

/-- Actions are equal modulo `E` exactly when their argumentwise normal forms coincide. -/
theorem GAction.eqModE_iff_mapTerms (hN : IsNormalizingFor E N) (a b : GAction Sig) :
    GAction.EqModE E a b ↔ a.mapTerms N = b.mapTerms N := by
  constructor
  · intro h
    cases h with
    | Fresh h => simp only [GAction.mapTerms, (hN _ _).mp h]
    | K h => simp only [GAction.mapTerms, (hN _ _).mp h]
    | KU h => simp only [GAction.mapTerms, (hN _ _).mp h]
    | ProtoAction a h =>
        simp only [GAction.mapTerms,
          (EquationalEqList.iff_map_eq_of_isNormalizingFor hN).mp h]
  · intro h
    cases a <;> cases b <;>
      simp only [GAction.mapTerms, GAction.Fresh.injEq, GAction.K.injEq, GAction.KU.injEq,
        GAction.ProtoAction.injEq, reduceCtorEq] at h
    · exact .Fresh ((hN _ _).mpr h)
    · exact .K ((hN _ _).mpr h)
    · exact .KU ((hN _ _).mpr h)
    · obtain ⟨rfl, h⟩ := h
      exact .ProtoAction _ ((EquationalEqList.iff_map_eq_of_isNormalizingFor hN).mpr h)

end FaithfulFacts

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

/-! ## The class map and its retraction -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

namespace GTheory

variable {T : GTheory Sig}

/-- Every term is `E`-equal to its normal form, for a faithful normalizer. -/
theorem equationalEq_normTerm (hT : IsNormalizingFor E T.normTerm) (t : Sig.GTerm) :
    EquationalEq E t (T.normTerm t) :=
  (hT _ _).mpr (T.normTerm_idempotent t).symm

theorem factEqModE_iff (hT : IsNormalizingFor E T.normTerm) (f g : GFact Sig) :
    GFact.EqModE E f g ↔ T.normFact f = T.normFact g := by
  rw [T.normFact_eq, T.normFact_eq]
  exact GFact.eqModE_iff_mapTerms hT f g

theorem actionEqModE_iff (hT : IsNormalizingFor E T.normTerm) (a b : GAction Sig) :
    GAction.EqModE E a b ↔ T.normAction a = T.normAction b := by
  rw [T.normAction_eq, T.normAction_eq]
  exact GAction.eqModE_iff_mapTerms hT a b

/-- Normalizing a fact does not change its class. -/
theorem mk_normFact (hT : IsNormalizingFor E T.normTerm) (f : GFact Sig) :
    Quot.mk (GFact.EqModE E) (T.normFact f) = Quot.mk (GFact.EqModE E) f :=
  Quot.sound ((T.factEqModE_iff hT _ _).mpr (T.normFact_idempotent f))

/-- Normalizing an action does not change its class. -/
theorem mk_normAction (hT : IsNormalizingFor E T.normTerm) (a : GAction Sig) :
    Quot.mk (GAction.EqModE E) (T.normAction a) = Quot.mk (GAction.EqModE E) a :=
  Quot.sound ((T.actionEqModE_iff hT _ _).mpr (T.normAction_idempotent a))

/-- **The retraction** of the class map: a fact class goes to the normal form of any of
its members.  Well defined because `T` is faithful to `E`. -/
def retractFact (T : GTheory Sig) (hT : IsNormalizingFor E T.normTerm) :
    QFact E → GFact Sig :=
  Quot.lift T.normFact fun f g h => (T.factEqModE_iff hT f g).mp h

/-- The action-level retraction. -/
def retractAction (T : GTheory Sig) (hT : IsNormalizingFor E T.normTerm) :
    QAction E → GAction Sig :=
  Quot.lift T.normAction fun a b h => (T.actionEqModE_iff hT a b).mp h

@[simp] theorem retractFact_mk (hT : IsNormalizingFor E T.normTerm) (f : GFact Sig) :
    T.retractFact hT (Quot.mk (GFact.EqModE E) f) = T.normFact f := rfl

@[simp] theorem retractAction_mk (hT : IsNormalizingFor E T.normTerm) (a : GAction Sig) :
    T.retractAction hT (Quot.mk (GAction.EqModE E) a) = T.normAction a := rfl

/-- On normalized facts the class map is injective: apply the retraction. -/
theorem mk_inj_of_factNormalized (hT : IsNormalizingFor E T.normTerm) {f g : GFact Sig}
    (hf : T.FactNormalized f) (hg : T.FactNormalized g)
    (h : Quot.mk (GFact.EqModE E) f = Quot.mk (GFact.EqModE E) g) : f = g := by
  have := congrArg (T.retractFact hT) h
  rw [retractFact_mk, retractFact_mk] at this
  exact hf.symm.trans (this.trans hg)

/-- On normalized multisets the class map reflects `≤`: map the retraction over both
sides. -/
theorem map_mk_le_iff (hT : IsNormalizingFor E T.normTerm) {A B : Multiset (GFact Sig)}
    (hA : ∀ f ∈ A, T.FactNormalized f) (hB : ∀ f ∈ B, T.FactNormalized f) :
    A.map (Quot.mk (GFact.EqModE E)) ≤ B.map (Quot.mk (GFact.EqModE E)) ↔ A ≤ B := by
  refine ⟨fun h => ?_, Multiset.map_le_map⟩
  have h' := Multiset.map_le_map (f := T.retractFact hT) h
  rw [Multiset.map_map, Multiset.map_map] at h'
  have eA : A.map (T.retractFact hT ∘ Quot.mk (GFact.EqModE E)) = A :=
    (Multiset.map_congr rfl fun f hf => hA f hf).trans (Multiset.map_id' A)
  have eB : B.map (T.retractFact hT ∘ Quot.mk (GFact.EqModE E)) = B :=
    (Multiset.map_congr rfl fun f hf => hB f hf).trans (Multiset.map_id' B)
  rwa [eA, eB] at h'

end GTheory

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

/-! ## Sorts and atoms -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

/-- A theory fixing atoms maps a term of a sort to a term of the same sort. -/
theorem VarSort.ok_normTerm {T : GTheory Sig}
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) :
    ∀ (s : VarSort) (t : Sig.GTerm), s.ok t → s.ok (T.normTerm t) := by
  intro s t h
  cases s with
  | msg => trivial
  | fresh =>
      cases t with
      | metaVar e => exact e.elim
      | fresh n => show (T.normTerm (.fresh n)).IsFresh; rw [hfresh n]; trivial
      | const _ => exact nomatch h
      | func _ _ => exact nomatch h
  | pub =>
      cases t with
      | metaVar e => exact e.elim
      | const c => show (T.normTerm (.const c)).IsConst; rw [hconst c]; trivial
      | fresh _ => exact nomatch h
      | func _ _ => exact nomatch h

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

/-! ## Steps -/

/-- Forget the theory of a normalized step, keeping rule and raw valuation. -/
def GStep.toQ (st : GStep Sig) : QStep Sig := ⟨st.lawfulRule, st.valuation⟩

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

/-- Evaluate a quotient step with a theory. -/
def QStep.toG (T : GTheory Sig) (qs : QStep Sig) : GStep Sig := ⟨qs.lawfulRule, qs.valuation, T⟩

@[simp] theorem QStep.toG_toQ (T : GTheory Sig) (qs : QStep Sig) : (qs.toG T).toQ = qs := rfl

@[simp] theorem QStep.toG_theory (T : GTheory Sig) (qs : QStep Sig) : (qs.toG T).theory = T :=
  rfl

theorem QTrace.map_toG_toQ (T : GTheory Sig) (dt : QTrace Sig) :
    (dt.map (QStep.toG T)).map GStep.toQ = dt := by
  rw [List.map_map]
  exact List.map_id'' (fun _ => rfl) dt

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}

section StepTransfer

variable {T : GTheory Sig}

/-- The premises of the quotient step are the classes of the normalized premises. -/
theorem GStep.premise_toQ (hT : IsNormalizingFor E T.normTerm) {st : GStep Sig}
    (hst : st.theory = T) :
    st.toQ.premise E = st.premise.map (Quot.mk (GFact.EqModE E)) := by
  simp only [QStep.premise, GStep.premise, GStep.toQ, Multiset.map_coe, List.map_map, hst]
  congr 1
  refine List.map_congr_left fun F _ => ?_
  exact (T.mk_normFact hT (F.eval st.valuation)).symm

/-- The label of the quotient step is the classes of the normalized label. -/
theorem GStep.label_toQ (hT : IsNormalizingFor E T.normTerm) {st : GStep Sig}
    (hst : st.theory = T) :
    st.toQ.label E = st.label.map (Quot.mk (GAction.EqModE E)) := by
  simp only [QStep.label, GStep.label, GStep.toQ, Multiset.map_coe, List.map_map, hst]
  congr 1
  refine List.map_congr_left fun A _ => ?_
  exact (T.mk_normAction hT (A.eval st.valuation)).symm

/-- The conclusions of the quotient step are the classes of the normalized conclusions. -/
theorem GStep.conclusion_toQ (hT : IsNormalizingFor E T.normTerm) {st : GStep Sig}
    (hst : st.theory = T) :
    st.toQ.conclusion E = st.conclusion.map (Quot.mk (GFact.EqModE E)) := by
  simp only [QStep.conclusion, GStep.conclusion, GStep.toQ, Multiset.map_coe, List.map_map,
    hst]
  congr 1
  refine List.map_congr_left fun F _ => ?_
  exact (T.mk_normFact hT (F.eval st.valuation)).symm

/-- Side conditions checked on normal forms hold modulo `E`. -/
theorem GStep.sideConditions_toQ (hT : IsNormalizingFor E T.normTerm) {st : GStep Sig}
    (hst : st.theory = T) (h : st.sideConditionsHold) : st.toQ.sideConditionsHold E := by
  intro c hc
  have hc' := h c hc
  rw [hst] at hc'
  cases c with
  | isFresh p => exact ⟨_, (T.equationalEq_normTerm hT _).symm, hc'⟩
  | isConst p => exact ⟨_, (T.equationalEq_normTerm hT _).symm, hc'⟩

end StepTransfer
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
section StepTransfer
variable {T : GTheory Sig}

/-- Side conditions modulo `E` hold on normal forms — this is where the atoms must be
fixed: the fresh name (constant) in the class is its own normal form. -/
theorem QStep.sideConditions_toG (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) {qs : QStep Sig}
    (h : qs.sideConditionsHold E) : (qs.toG T).sideConditionsHold := by
  intro c hc
  have hc' := h c hc
  cases c with
  | isFresh p =>
      obtain ⟨t, htE, htF⟩ := hc'
      show (T.normTerm (p.eval qs.valuation)).IsFresh
      rw [← (hT _ _).mp htE]
      cases t with
      | metaVar e => exact e.elim
      | fresh n => rw [hfresh n]; trivial
      | const _ => exact nomatch htF
      | func _ _ => exact nomatch htF
  | isConst p =>
      obtain ⟨t, htE, htC⟩ := hc'
      show (T.normTerm (p.eval qs.valuation)).IsConst
      rw [← (hT _ _).mp htE]
      cases t with
      | metaVar e => exact e.elim
      | const c => rw [hconst c]; trivial
      | fresh _ => exact nomatch htC
      | func _ _ => exact nomatch htC

end StepTransfer
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
section StepTransfer

variable {T : GTheory Sig}

/-- An action class occurs in the quotient label exactly when the action's normal form
occurs in the normalized label. -/
theorem GStep.mem_label_toQ_iff (hT : IsNormalizingFor E T.normTerm) {st : GStep Sig}
    (hst : st.theory = T) (a : GAction Sig) :
    Quot.mk (GAction.EqModE E) a ∈ st.toQ.label E ↔ T.normAction a ∈ st.label := by
  rw [GStep.label_toQ hT hst, Multiset.mem_map]
  constructor
  · rintro ⟨b, hb, hba⟩
    have hbn : T.normAction b = b := by rw [← hst]; exact st.label_normalized b hb
    have hab : T.normAction b = T.normAction a :=
      (T.actionEqModE_iff hT b a).mp (Quotient.exact (s := actionSetoid E) hba)
    rw [← hab, hbn]
    exact hb
  · intro h
    exact ⟨T.normAction a, h, T.mk_normAction hT a⟩

end StepTransfer

/-! ## States and transitions -/

/-- The class map on states. -/
def GState.toQ (E : Equations Sig.toGTermSignature) (s : GState Sig) : QState E :=
  ⟨s.linear.map (Quot.mk (GFact.EqModE E)),
   Set.image (Quot.mk (GFact.EqModE E)) (s.persistent : Set (GFact Sig))⟩

/-- The empty state goes to the empty state. -/
theorem initialState_toQ : (initialState : GState Sig).toQ E = qInitialState E := by
  simp [GState.toQ, qInitialState]

/-- Persistence is read off the head, so filtering commutes with the class map. -/
theorem map_filterLinear (P : Multiset (GFact Sig)) :
    (filterLinear P).map (Quot.mk (GFact.EqModE E)) =
      qFilterLinear (P.map (Quot.mk (GFact.EqModE E))) := by
  rw [qFilterLinear, Multiset.filter_map]
  rfl

/-- The persistent part of a multiset, then classes, is the persistent part of the
classes. -/
theorem image_filterPersistent (C : Multiset (GFact Sig)) :
    Set.image (Quot.mk (GFact.EqModE E)) (filterPersistent C : Set (GFact Sig)) =
      qFilterPersistent (C.map (Quot.mk (GFact.EqModE E))) := by
  ext q
  simp only [Set.mem_image, Finset.mem_coe, filterPersistent, Multiset.mem_toFinset,
    Multiset.mem_filter, qFilterPersistent, Set.mem_ofPred_eq, Multiset.mem_map]
  constructor
  · rintro ⟨f, ⟨hf, hp⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, hp⟩
  · rintro ⟨⟨f, hf, rfl⟩, hp⟩
    exact ⟨f, ⟨hf, hp⟩, rfl⟩

variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- A normalized transition is a transition modulo `E` between the classes. -/
theorem GTransition.toQ (hT : IsNormalizingFor E R.theory.normTerm) {s s' : GState Sig}
    {st : GStep Sig} (h : GTransition R s st s') :
    QTransition R.rules E (s.toQ E) st.toQ (s'.toQ E) := by
  cases h with
  | mk st frame hmem htheory hside hpers =>
    refine QTransition.mk' st.toQ (frame.toQ E) hmem
      (GStep.sideConditions_toQ hT htheory hside) ?_ ?_ ?_
    · show qFilterPersistent (st.toQ.premise E) ⊆
        Set.image (Quot.mk (GFact.EqModE E)) (frame.persistent : Set (GFact Sig))
      rw [GStep.premise_toQ hT htheory, ← image_filterPersistent]
      exact Set.image_mono (Finset.coe_subset.mpr hpers)
    · simp only [GState.toQ, Multiset.map_add, GStep.premise_toQ hT htheory, map_filterLinear]
    · simp only [GState.toQ, Multiset.map_add, GStep.conclusion_toQ hT htheory,
        map_filterLinear, Finset.coe_union, Set.image_union, image_filterPersistent]

/-- A normalized run is a run modulo `E`. -/
theorem GSteps.toQ (hT : IsNormalizingFor E R.theory.normTerm) {s₀ s : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps R s₀ dt s) :
    QSteps R.rules E (s₀.toQ E) (dt.map GStep.toQ) (s.toQ E) := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih =>
      rw [List.map_append]
      exact .ext ih (hlast.toQ hT)

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- A transition modulo `E` out of (the class of) a normalized state is matched by a
normalized transition.  This is the direction that needs the retraction: the consumed
linear premises and the checked persistent premises must be found in the normalized
state, and they are, because the class map reflects `≤` and membership on normal forms. -/
theorem QTransition.toG (hT : IsNormalizingFor E R.theory.normTerm)
    (hfresh : ∀ n, R.theory.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, R.theory.normTerm (.const c) = .const c)
    {gs : GState Sig} (hgs : gs.Normalized R.theory) {q q' : QState E} {qs : QStep Sig}
    (h : QTransition R.rules E q qs q') (hq : gs.toQ E = q) :
    ∃ gs', GTransition R gs (qs.toG R.theory) gs' ∧ gs'.toQ E = q' := by
  cases h with
  | mk qs frame hmem hside hpers =>
    have hth : (qs.toG R.theory).theory = R.theory := rfl
    have hP : qs.premise E =
        (qs.toG R.theory).premise.map (Quot.mk (GFact.EqModE E)) :=
      GStep.premise_toQ hT hth
    have hC : qs.conclusion E =
        (qs.toG R.theory).conclusion.map (Quot.mk (GFact.EqModE E)) :=
      GStep.conclusion_toQ hT hth
    have hPn : ∀ f ∈ (qs.toG R.theory).premise, R.theory.FactNormalized f :=
      (qs.toG R.theory).premise_normalized
    have hsideG : (qs.toG R.theory).sideConditionsHold :=
      QStep.sideConditions_toG hT hfresh hconst hside
    have hlin0 : gs.linear.map (Quot.mk (GFact.EqModE E)) =
        frame.linear + qFilterLinear (qs.premise E) :=
      congrArg QState.linear hq
    have hper : Set.image (Quot.mk (GFact.EqModE E)) (gs.persistent : Set (GFact Sig)) =
        frame.persistent :=
      congrArg QState.persistent hq
    have hmemG : (qs.toG R.theory).lawfulRule ∈ R.rules := hmem
    rw [hP, ← map_filterLinear] at hlin0
    rw [hC]
    rw [hP] at hpers
    generalize qs.toG R.theory = st at hth hPn hsideG hlin0 hpers hmemG ⊢
    -- The consumed linear premises are in the state.
    have hle : filterLinear st.premise ≤ gs.linear := by
      refine (R.theory.map_mk_le_iff hT
        (fun f hf => hPn f (Multiset.mem_of_mem_filter hf)) hgs.1).mp ?_
      rw [hlin0]
      exact Multiset.le_add_left _ _
    refine ⟨⟨gs.linear - filterLinear st.premise + filterLinear st.conclusion,
      gs.persistent ∪ filterPersistent st.conclusion⟩, ?_, ?_⟩
    · refine GTransition.mk' st ⟨gs.linear - filterLinear st.premise, gs.persistent⟩
        hmemG hth hsideG ?_ ?_ rfl
      · -- The checked persistent premises are in the state.
        intro f hf
        rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        have hmemQ : Quot.mk (GFact.EqModE E) f ∈
            qFilterPersistent (st.premise.map (Quot.mk (GFact.EqModE E))) :=
          ⟨Multiset.mem_map_of_mem _ hf.1, hf.2⟩
        have hfp := hpers hmemQ
        rw [← hper] at hfp
        obtain ⟨g, hg, hgf⟩ := hfp
        have hgf' := R.theory.mk_inj_of_factNormalized hT (hgs.2 g hg) (hPn f hf.1) hgf
        rw [← hgf']
        exact hg
      · show gs = ⟨gs.linear - filterLinear st.premise + filterLinear st.premise, gs.persistent⟩
        rw [Multiset.sub_add_cancel hle]
    · have hfr : (gs.linear - filterLinear st.premise).map (Quot.mk (GFact.EqModE E)) =
          frame.linear := by
        have h1 : gs.linear.map (Quot.mk (GFact.EqModE E)) =
            (gs.linear - filterLinear st.premise).map (Quot.mk (GFact.EqModE E)) +
              (filterLinear st.premise).map (Quot.mk (GFact.EqModE E)) := by
          rw [← Multiset.map_add, Multiset.sub_add_cancel hle]
        rw [h1] at hlin0
        exact Multiset.add_left_inj.mp hlin0
      simp only [GState.toQ, Multiset.map_add, hfr, map_filterLinear, Finset.coe_union,
        Set.image_union, hper, image_filterPersistent]

/-- A run modulo `E` from (the class of) a normalized state is matched by a normalized
run, step for step: the quotient trace `dt` is evaluated with the registry's theory. -/
theorem QSteps.toG (hT : IsNormalizingFor E R.theory.normTerm)
    (hfresh : ∀ n, R.theory.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, R.theory.normTerm (.const c) = .const c)
    {q₀ q : QState E} {dt : QTrace Sig} (h : QSteps R.rules E q₀ dt q) :
    ∀ gs₀ : GState Sig, gs₀.toQ E = q₀ → gs₀.Normalized R.theory →
      ∃ gs, GSteps R gs₀ (dt.map (QStep.toG R.theory)) gs ∧ gs.toQ E = q := by
  induction h with
  | refl => intro gs₀ h₀ _; exact ⟨gs₀, .refl _, h₀⟩
  | ext _ hlast ih =>
      intro gs₀ h₀ hn₀
      obtain ⟨gs, hgs, hq⟩ := ih gs₀ h₀ hn₀
      obtain ⟨gs', hstep, hq'⟩ :=
        hlast.toG hT hfresh hconst (hgs.state_normalized hn₀) hq
      refine ⟨gs', ?_, hq'⟩
      rw [List.map_append]
      exact .ext hgs hstep

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-! ## Traces -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- Every normalized trace is a trace modulo `E`. -/
theorem GRuleRegistry.detailedTraces_toQ (hT : IsNormalizingFor E R.theory.normTerm)
    {dt : GDetailedTrace Sig} (h : R.DetailedTraces dt) :
    QTraces R.rules E (dt.map GStep.toQ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.toQ E, ?_⟩
  rw [← initialState_toQ]
  exact hs.toQ hT

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- Every trace modulo `E`, evaluated with the registry's theory, is a normalized trace. -/
theorem QTraces.toG (hT : IsNormalizingFor E R.theory.normTerm)
    (hfresh : ∀ n, R.theory.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, R.theory.normTerm (.const c) = .const c)
    {dt : QTrace Sig} (h : QTraces R.rules E dt) :
    R.DetailedTraces (dt.map (QStep.toG R.theory)) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨gs, hgs, -⟩ := hq.toG hT hfresh hconst initialState initialState_toQ
    (initialState_normalized _)
  exact ⟨gs, hgs⟩

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

section TraceTransfer

variable {T : GTheory Sig}

/-- Action occurrence: a class occurs in the quotient trace exactly when the normal form
occurs in the normalized trace. -/
theorem GDetailedTrace.actionAtIdx_map_toQ_iff (hT : IsNormalizingFor E T.normTerm)
    {dt : GDetailedTrace Sig} (hth : ∀ st ∈ dt, st.theory = T) (a : GAction Sig) (i : Nat) :
    QTrace.actionAtIdx E (dt.map GStep.toQ) (Quot.mk (GAction.EqModE E) a) i ↔
      dt.actionAtIdx (T.normAction a) i := by
  unfold QTrace.actionAtIdx GDetailedTrace.actionAtIdx
  constructor
  · rintro ⟨hi, hmem⟩
    have hi' : i < dt.length := by simpa using hi
    refine ⟨hi', ?_⟩
    rw [List.getElem_map] at hmem
    exact (GStep.mem_label_toQ_iff hT (hth _ (List.getElem_mem hi')) a).mp hmem
  · rintro ⟨hi, hmem⟩
    refine ⟨by simpa using hi, ?_⟩
    rw [List.getElem_map]
    exact (GStep.mem_label_toQ_iff hT (hth _ (List.getElem_mem hi)) a).mpr hmem

/-- The normalized freshness discipline gives the one modulo `E`. -/
theorem GDetailedTrace.freshUniqueE_map_toQ (hT : IsNormalizingFor E T.normTerm)
    {dt : GDetailedTrace Sig} (hth : ∀ st ∈ dt, st.theory = T) (h : dt.FreshUnique) :
    QTrace.FreshUniqueE E (dt.map GStep.toQ) := by
  intro t i j hi hj
  rw [GDetailedTrace.actionAtIdx_map_toQ_iff hT hth, T.normAction_eq] at hi hj
  exact h (T.normTerm t) i j hi hj

end TraceTransfer
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]
section TraceTransfer
variable {T : GTheory Sig}

/-- The freshness discipline modulo `E` gives the normalized one. -/
theorem QTrace.freshUnique_map_toG (hT : IsNormalizingFor E T.normTerm)
    {dt : QTrace Sig} (h : dt.FreshUniqueE E) :
    GDetailedTrace.FreshUnique (dt.map (QStep.toG T)) := by
  have hth : ∀ st ∈ dt.map (QStep.toG T), st.theory = T := by
    intro st hst
    obtain ⟨qs, -, rfl⟩ := List.mem_map.mp hst
    rfl
  intro t i j hi hj
  have lift : ∀ k, (∃ hk : k < (dt.map (QStep.toG T)).length,
      GAction.Fresh t ∈ (dt.map (QStep.toG T))[k].label) →
      dt.actionAtIdx E (Quot.mk (GAction.EqModE E) (.Fresh t)) k := by
    rintro k ⟨hk, hmem⟩
    have hnorm : T.normAction (GAction.Fresh t) = .Fresh t := by
      have := (dt.map (QStep.toG T))[k].label_normalized _ hmem
      rwa [hth _ (List.getElem_mem hk)] at this
    have hQ := (GDetailedTrace.actionAtIdx_map_toQ_iff (E := E) hT hth (.Fresh t) k).mpr
      ⟨hk, by rw [hnorm]; exact hmem⟩
    rwa [QTrace.map_toG_toQ] at hQ
  exact h t i j (lift i hi) (lift j hj)

end TraceTransfer
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-! ## Formulas -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- **Formula transfer.**  On a normalized trace, the checker's evaluation `evalT` and
evaluation modulo `E` of the corresponding quotient trace agree, at every valuation. -/
theorem TraceFormula.evalT_iff_evalE {T : GTheory Sig} (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c)
    {dt : GDetailedTrace Sig} (hth : ∀ st ∈ dt, st.theory = T) (φ : TraceFormula Sig) :
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation),
      φ.evalT T dt tv iv ↔ φ.evalE E (dt.map GStep.toQ) tv iv := by
  induction φ with
  | tt | ff | tLt _ _ | tEq _ _ => intro _ _; exact Iff.rfl
  | action F i =>
      intro tv iv
      exact (GDetailedTrace.actionAtIdx_map_toQ_iff hT hth (F.eval tv) (iv i)).symm
  | mEq a b =>
      intro tv iv
      exact (hT _ _).symm
  | neg φ ih =>
      intro tv iv
      exact not_congr (ih tv iv)
  | and a b iha ihb =>
      intro tv iv
      exact and_congr (iha tv iv) (ihb tv iv)
  | or a b iha ihb =>
      intro tv iv
      exact or_congr (iha tv iv) (ihb tv iv)
  | imp a b iha ihb =>
      intro tv iv
      exact imp_congr (iha tv iv) (ihb tv iv)
  | allM s x ψ ih =>
      intro tv iv
      constructor
      · intro h t hs
        have h₁ := (ih _ iv).mp (h t (VarSort.ok_normTerm hfresh hconst s t hs))
        exact (TraceFormula.evalE_congr _ ψ iv (TermValuation.set_equationalEq
          (fun _ => .refl _) x (T.equationalEq_normTerm hT t).symm)).mp h₁
      · intro h t hs
        exact (ih _ iv).mpr (h (T.normTerm t) hs)
  | exM s x ψ ih =>
      intro tv iv
      constructor
      · rintro ⟨t, hs, h⟩
        exact ⟨T.normTerm t, hs, (ih _ iv).mp h⟩
      · rintro ⟨t, hs, h⟩
        refine ⟨t, VarSort.ok_normTerm hfresh hconst s t hs, (ih _ iv).mpr ?_⟩
        exact (TraceFormula.evalE_congr _ ψ iv (TermValuation.set_equationalEq
          (fun _ => .refl _) x (T.equationalEq_normTerm hT t))).mp h
  | allT i ψ ih =>
      intro tv iv
      exact forall_congr' fun k => ih tv (iv.set i k)
  | exT i ψ ih =>
      intro tv iv
      exact exists_congr fun k => ih tv (iv.set i k)

/-! ## The transfer theorems -/

section Main

/-- **All-traces transfer**, registry form: the checker's `Holds` is `HoldsE` modulo `E`,
for a registry whose theory is faithful to `E` and fixes atoms. -/
theorem TraceFormula.holds_iff_holdsE_of_registry (R : GRuleRegistry Sig) [RegistryCarrier R]
    (hT : IsNormalizingFor E R.theory.normTerm)
    (hfresh : ∀ n, R.theory.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, R.theory.normTerm (.const c) = .const c) (φ : TraceFormula Sig) :
    φ.Holds R ↔ φ.HoldsE R.rules E := by
  constructor
  · intro hG qdt hq hfu
    have hth : ∀ st ∈ qdt.map (QStep.toG R.theory), st.theory = R.theory := by
      intro st hst
      obtain ⟨qs, -, rfl⟩ := List.mem_map.mp hst
      rfl
    have hG' := hG _ (hq.toG hT hfresh hconst)
      (QTrace.freshUnique_map_toG hT hfu)
    rw [TraceFormula.evalT_iff_evalE hT hfresh hconst hth,
      QTrace.map_toG_toQ] at hG'
    exact hG'
  · intro hQ gdt hg hfu
    have hth : ∀ st ∈ gdt, st.theory = R.theory := by
      obtain ⟨_, hs⟩ := hg
      exact hs.step_theory
    rw [TraceFormula.evalT_iff_evalE hT hfresh hconst hth]
    exact hQ _ (GRuleRegistry.detailedTraces_toQ hT hg)
      (GDetailedTrace.freshUniqueE_map_toQ hT hth hfu)

/-- **Exists-trace transfer**, registry form. -/
theorem TraceFormula.sat_iff_satE_of_registry (R : GRuleRegistry Sig) [RegistryCarrier R]
    (hT : IsNormalizingFor E R.theory.normTerm)
    (hfresh : ∀ n, R.theory.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, R.theory.normTerm (.const c) = .const c) (φ : TraceFormula Sig) :
    φ.Sat R ↔ φ.SatE R.rules E := by
  constructor
  · rintro ⟨gdt, hg, hfu, hφ⟩
    have hth : ∀ st ∈ gdt, st.theory = R.theory := by
      obtain ⟨_, hs⟩ := hg
      exact hs.step_theory
    exact ⟨gdt.map GStep.toQ, GRuleRegistry.detailedTraces_toQ hT hg,
      GDetailedTrace.freshUniqueE_map_toQ hT hth hfu,
      (TraceFormula.evalT_iff_evalE hT hfresh hconst hth φ _ _).mp hφ⟩
  · rintro ⟨qdt, hq, hfu, hφ⟩
    have hth : ∀ st ∈ qdt.map (QStep.toG R.theory), st.theory = R.theory := by
      intro st hst
      obtain ⟨qs, -, rfl⟩ := List.mem_map.mp hst
      rfl
    refine ⟨qdt.map (QStep.toG R.theory), hq.toG hT hfresh hconst,
      QTrace.freshUnique_map_toG hT hfu, ?_⟩
    rw [TraceFormula.evalT_iff_evalE hT hfresh hconst hth, QTrace.map_toG_toQ]
    exact hφ

/-- **The transfer theorem, all traces.**  For a theory carrier whose normalizer is
faithful to `E` (`IsNormalizingFor E T.normTerm`) and fixes atoms, the property the checker
establishes, `Holds`, is exactly the property modulo the equations, `HoldsE`. -/
theorem TraceFormula.holds_iff_holdsE (rules : List (GLawfulProtocolRule Sig))
    (T : GTheory Sig) (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) (φ : TraceFormula Sig) :
    @TraceFormula.Holds Sig _ { rules := rules } ⟨T⟩ φ ↔ TraceFormula.HoldsE rules E φ :=
  @TraceFormula.holds_iff_holdsE_of_registry Sig _ E _ ⟨T⟩ hT hfresh hconst φ

/-- **The transfer theorem, exists-trace.** -/
theorem TraceFormula.sat_iff_satE (rules : List (GLawfulProtocolRule Sig))
    (T : GTheory Sig) (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) (φ : TraceFormula Sig) :
    @TraceFormula.Sat Sig _ { rules := rules } ⟨T⟩ φ ↔ TraceFormula.SatE rules E φ :=
  @TraceFormula.sat_iff_satE_of_registry Sig _ E _ ⟨T⟩ hT hfresh hconst φ

end Main

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-! ## Sanity: the free theory is the empty equational theory

The tripwire: with no equations and the identity carrier, the transfer instantiates, so
the checker's free-algebra semantics *is* the semantics modulo `[]`. -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- The free carrier's normalizer (the identity) is faithful to the empty theory. -/
theorem GTheory.free_isNormalizingFor :
    IsNormalizingFor ([] : Equations Sig.toGTermSignature) (GTheory.free Sig).normTerm := by
  intro s t
  have h := isNormalizingFor (cert_free (TSig := Sig.toGTermSignature)) s t
  simpa [norm_freeNorm] using h

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

theorem TraceFormula.holds_free_iff_holdsE_nil (rules : List (GLawfulProtocolRule Sig))
    (φ : TraceFormula Sig) :
    @TraceFormula.Holds Sig _ { rules := rules } ⟨GTheory.free Sig⟩ φ ↔
      TraceFormula.HoldsE rules [] φ :=
  TraceFormula.holds_iff_holdsE rules (GTheory.free Sig) GTheory.free_isNormalizingFor
    (fun _ => rfl) (fun _ => rfl) φ

theorem TraceFormula.sat_free_iff_satE_nil (rules : List (GLawfulProtocolRule Sig))
    (φ : TraceFormula Sig) :
    @TraceFormula.Sat Sig _ { rules := rules } ⟨GTheory.free Sig⟩ φ ↔
      TraceFormula.SatE rules [] φ :=
  TraceFormula.sat_iff_satE rules (GTheory.free Sig) GTheory.free_isNormalizingFor
    (fun _ => rfl) (fun _ => rfl) φ

/-- The tripwire in its plainest form: over the free carrier the checker's interpreter is
plain `TraceFormula.eval` (`TraceFormula.evalT_free`), and that all-traces semantics is
exactly the semantics modulo the empty theory. -/
theorem TraceFormula.free_eval_iff_holdsE_nil (rules : List (GLawfulProtocolRule Sig))
    (φ : TraceFormula Sig) :
    (∀ dt, @GRuleRegistry.DetailedTraces Sig _ { rules := rules } ⟨GTheory.free Sig⟩ dt →
      dt.FreshUnique → φ.eval dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) ↔
      TraceFormula.HoldsE rules [] φ := by
  rw [← TraceFormula.holds_free_iff_holdsE_nil]
  exact forall_congr' fun dt => imp_congr_right fun _ => imp_congr_right fun _ =>
    (TraceFormula.evalT_free φ dt _ _).symm

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-! ## Normalized valuations

Checker-side facts are often phrased with a raw witness (`registry.actionAtIdx dt a i`),
while `evalT` stores normal forms in the valuation.  The two agree for every theory — only
idempotence and `normFunc_congr` are used, not faithfulness. -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- Normalized evaluation does not care whether the valuation was normalized first. -/
theorem GTheory.normTerm_eval_normTerm (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern,
      T.normTerm (p.eval fun x => T.normTerm (tv x)) = T.normTerm (p.eval tv) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => exact T.normTerm_idempotent (tv id)
  | fresh _ | const _ => rfl
  | func f args ih =>
      rw [GTermPattern.eval_func, GTermPattern.eval_func]
      apply T.normFunc_congr
      rw [List.map_map, List.map_map]
      exact List.map_congr_left ih

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {E : Equations Sig.toGTermSignature}
variable {R : GRuleRegistry Sig} [RegistryCarrier R]

theorem GActionPattern.evalT_normTerm_valuation (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) :
    A.evalT T (fun x => T.normTerm (tv x)) = A.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GAction.eval, GAction.mapTerms, T.normTerm_eval_normTerm tv p]
  | ProtoAction a args =>
      simp only [GAction.eval, GAction.mapTerms, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => T.normTerm_eval_normTerm tv p

theorem GFactPattern.evalT_normTerm_valuation (T : GTheory Sig) (F : GFactPattern Sig)
    (tv : Sig.TermValuation) :
    F.evalT T (fun x => T.normTerm (tv x)) = F.evalT T tv := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p | K p =>
      simp only [GFact.eval, GFact.mapTerms, T.normTerm_eval_normTerm tv p]
  | ProtoFact f args =>
      simp only [GFact.eval, GFact.mapTerms, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => T.normTerm_eval_normTerm tv p

end Tamalean.Spec
