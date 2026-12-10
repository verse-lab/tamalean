module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Basic
public import Tamalean.Engine.Syntax.Rule
public import Tamalean.Engine.Syntax.Formula
import Tamalean.Core.ModuloE.EquationsSound
public import Tamalean.Engine.ModuloE.Equations

/-!
# The protocol semantics modulo an equational theory, with no normalizer in it

`Semantics.lean` gives a protocol its meaning *through a normalizer*: every fact a step
produces is `T.normFact` of the rule instance, and message equality is equality of normal
forms.  That is the semantics the checker computes with, and it is the right one to compute
with.  As a *definition of what a theorem means* it has a gap: it mentions no equational
theory at all.  Until the normalizer is shown faithful to some `E`, a theorem proved
against it is a theorem about that normalizer, not about the protocol modulo `E`.

This module states the meaning directly in terms of the equations `E`, and nothing else:

* terms, facts and actions are taken up to `E`-equality.  `QTerm E`, `QFact E` and
  `QAction E` are quotients by the congruence closure `EquationalEq E`; two facts (actions)
  are identified when they have the same head and pairwise `E`-equal arguments;
* a state (`QState E`) holds a multiset of linear fact classes and a *set* of persistent
  ones.  It is a `Set`, not a `Finset`: a `Finset` needs decidable `E`-equality, and that is
  exactly a normalizer;
* a step (`QStep`) is a registered rule and a *raw* valuation.  Its premises, label and
  conclusions are the classes of the rule's patterns under the valuation, and its side
  conditions are read modulo `E`: `isFresh p` holds when the class of `p` contains a fresh
  name (`isConst p` likewise with a public constant);
* transitions (`QTransition`), runs (`QSteps`), traces (`QDetailedTraces`), the freshness
  discipline (`QDetailedTrace.FreshUniqueE`) and the trace-formula interpreter
  (`TraceFormula.evalE`, `HoldsE`, `SatE`) mirror `Semantics.lean` and `TraceFormula.lean`
  one for one.  In formulas an action atom is class membership in a label, `mEq` is
  `EquationalEq E`, and message quantifiers range over raw terms of the right sort.

`QuotientTransfer.lean` proves that this semantics coincides with the normalized one
whenever the normalizer is faithful, `IsNormalizingFor E T.normTerm`.  So the statement
`TraceFormula.HoldsE rules E φ` ("φ holds of the protocol modulo `E`") is reached from the
checker's `TraceFormula.Holds` only through a faithfulness proof, never from a normalizer
alone.

This module is a specification, not a procedure: nothing in it is meant to be run, and
`E`-equality is not assumed decidable.  (The recursions are structural all the same.)

**One inherited difference from Tamarin.**  Time quantifiers (`allT`, `exT`) range over all
of `Nat`, exactly as in `TraceFormula.eval`/`evalT`, not over the trace's positions.  An
*unguarded* formula such as `Ex #i. True` therefore holds on the empty trace here but not
in Tamarin.  Tamarin rejects unguarded formulas, and in a guarded one every quantified
timepoint is pinned by an action atom (which forces `#i < length`), so the two readings
agree on the formulas Tamarin accepts.  Bounding the quantifiers would have to change
`TraceFormula.lean` as well, so it is left for a separate change.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

/-! ## `E`-equality on argument lists -/

namespace Normalization

variable {TSig : GTermSignature} {E : Equations TSig}

/-- Pointwise `E`-equality is reflexive. -/
theorem EquationalEqList.reflList : ∀ (as : List (GTerm TSig)), EquationalEqList E as as
  | [] => .nil
  | a :: as => .cons (.refl a) (reflList as)

/-- Pointwise `E`-equality is symmetric. -/
theorem EquationalEqList.symmList {as bs : List (GTerm TSig)}
    (h : EquationalEqList E as bs) : EquationalEqList E bs as := by
  induction as generalizing bs with
  | nil => cases h; exact .nil
  | cons a as ih =>
      cases h with
      | cons hab hrest => exact .cons hab.symm (ih hrest)

/-- Pointwise `E`-equality is transitive. -/
theorem EquationalEqList.transList {as bs cs : List (GTerm TSig)}
    (h₁ : EquationalEqList E as bs) (h₂ : EquationalEqList E bs cs) :
    EquationalEqList E as cs := by
  induction as generalizing bs cs with
  | nil => cases h₁; cases h₂; exact .nil
  | cons a as ih =>
      cases h₁ with
      | cons hab hrest =>
          cases h₂ with
          | cons hbc hrest' => exact .cons (hab.trans hbc) (ih hrest hrest')

/-- Two maps over one list are pointwise `E`-equal when they agree modulo `E` on each
element. -/
theorem EquationalEqList.ofMap {α : Type _} (f g : α → GTerm TSig) :
    ∀ (l : List α), (∀ x ∈ l, EquationalEq E (f x) (g x)) →
      EquationalEqList E (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h =>
      .cons (h x (List.mem_cons_self ..))
        (ofMap f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

end Normalization

/-! ## Terms modulo `E` -/

section Terms

variable {TSig : GTermSignature}

/-- `E`-equality of terms, as a setoid. -/
@[no_expose] def termSetoid (E : Equations TSig) : Setoid (GTerm TSig) where
  r := EquationalEq E
  iseqv := ⟨EquationalEq.refl, EquationalEq.symm, EquationalEq.trans⟩

/-- Terms modulo `E`: the `E`-equivalence classes. -/
abbrev QTerm (E : Equations TSig) : Type := Quotient (termSetoid E)

variable {E : Equations TSig}

theorem QTerm.mk_eq_mk_iff {s t : GTerm TSig} :
    (Quotient.mk (termSetoid E) s) = Quotient.mk (termSetoid E) t ↔ EquationalEq E s t :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Pattern evaluation is a congruence: valuations that agree modulo `E` evaluate every
pattern to `E`-equal terms. -/
theorem GTermPattern.eval_equationalEq {tv₁ tv₂ : TermValuation TSig}
    (h : ∀ x, EquationalEq E (tv₁ x) (tv₂ x)) :
    ∀ p : GTermPattern TSig, EquationalEq E (p.eval tv₁) (p.eval tv₂) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => exact h id
  | fresh n => exact .refl _
  | const c => exact .refl _
  | func f args ih =>
      rw [GTermPattern.eval_func, GTermPattern.eval_func]
      exact .congr (EquationalEqList.ofMap _ _ args ih)

/-- Updating two `E`-equal valuations at one variable with `E`-equal terms keeps them
`E`-equal. -/
theorem TermValuation.set_equationalEq {Sig : GProtocolSignature}
    {E : Equations Sig.toGTermSignature} {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ y, EquationalEq E (tv₁ y) (tv₂ y)) (x : TermMetaId)
    {t₁ t₂ : Sig.GTerm} (ht : EquationalEq E t₁ t₂) :
    ∀ y, EquationalEq E (tv₁.set x t₁ y) (tv₂.set x t₂ y) := by
  intro y
  unfold TermValuation.set
  split
  · exact ht
  · exact h y

end Terms

variable {Sig : GProtocolSignature}

/-! ## Facts and actions modulo `E`: same head, pairwise `E`-equal arguments -/

/-- Two facts are equal modulo `E`: they have the same head (built-in constructor, or the
same protocol fact symbol) and pairwise `E`-equal arguments. -/
inductive GFact.EqModE (E : Equations Sig.toGTermSignature) : GFact Sig → GFact Sig → Prop
  | In {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.In s) (.In t)
  | Out {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.Out s) (.Out t)
  | Fr {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.Fr s) (.Fr t)
  | KD {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.KD s) (.KD t)
  | KU {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.KU s) (.KU t)
  | K {s t : Sig.GTerm} : EquationalEq E s t → GFact.EqModE E (.K s) (.K t)
  | ProtoFact (f : Sig.FactSym) {as bs : List Sig.GTerm} :
      EquationalEqList E as bs → GFact.EqModE E (.ProtoFact f as) (.ProtoFact f bs)

/-- Two actions are equal modulo `E`: same head, pairwise `E`-equal arguments. -/
inductive GAction.EqModE (E : Equations Sig.toGTermSignature) :
    GAction Sig → GAction Sig → Prop
  | Fresh {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.Fresh s) (.Fresh t)
  | K {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.K s) (.K t)
  | KU {s t : Sig.GTerm} : EquationalEq E s t → GAction.EqModE E (.KU s) (.KU t)
  | ProtoAction (a : Sig.ActionSym) {as bs : List Sig.GTerm} :
      EquationalEqList E as bs → GAction.EqModE E (.ProtoAction a as) (.ProtoAction a bs)

section Setoids

variable {E : Equations Sig.toGTermSignature}

protected theorem GFact.EqModE.refl : ∀ f : GFact Sig, GFact.EqModE E f f
  | .In t => .In (.refl t)
  | .Out t => .Out (.refl t)
  | .Fr t => .Fr (.refl t)
  | .KD t => .KD (.refl t)
  | .KU t => .KU (.refl t)
  | .K t => .K (.refl t)
  | .ProtoFact f as => .ProtoFact f (EquationalEqList.reflList as)

protected theorem GFact.EqModE.symm {f g : GFact Sig} :
    GFact.EqModE E f g → GFact.EqModE E g f
  | .In h => .In h.symm
  | .Out h => .Out h.symm
  | .Fr h => .Fr h.symm
  | .KD h => .KD h.symm
  | .KU h => .KU h.symm
  | .K h => .K h.symm
  | .ProtoFact f h => .ProtoFact f h.symmList

protected theorem GFact.EqModE.trans {f g h : GFact Sig} :
    GFact.EqModE E f g → GFact.EqModE E g h → GFact.EqModE E f h
  | .In h₁, .In h₂ => .In (h₁.trans h₂)
  | .Out h₁, .Out h₂ => .Out (h₁.trans h₂)
  | .Fr h₁, .Fr h₂ => .Fr (h₁.trans h₂)
  | .KD h₁, .KD h₂ => .KD (h₁.trans h₂)
  | .KU h₁, .KU h₂ => .KU (h₁.trans h₂)
  | .K h₁, .K h₂ => .K (h₁.trans h₂)
  | .ProtoFact f h₁, .ProtoFact _ h₂ => .ProtoFact f (h₁.transList h₂)

/-- Persistence is decided by the head, so `E`-equal facts agree on it. -/
theorem GFact.EqModE.isPersistent_eq {f g : GFact Sig} :
    GFact.EqModE E f g → f.isPersistent = g.isPersistent
  | .In _ | .Out _ | .Fr _ | .KD _ | .KU _ | .K _ => rfl
  | .ProtoFact _ _ => rfl

protected theorem GAction.EqModE.refl : ∀ a : GAction Sig, GAction.EqModE E a a
  | .Fresh t => .Fresh (.refl t)
  | .K t => .K (.refl t)
  | .KU t => .KU (.refl t)
  | .ProtoAction a as => .ProtoAction a (EquationalEqList.reflList as)

protected theorem GAction.EqModE.symm {a b : GAction Sig} :
    GAction.EqModE E a b → GAction.EqModE E b a
  | .Fresh h => .Fresh h.symm
  | .K h => .K h.symm
  | .KU h => .KU h.symm
  | .ProtoAction a h => .ProtoAction a h.symmList

protected theorem GAction.EqModE.trans {a b c : GAction Sig} :
    GAction.EqModE E a b → GAction.EqModE E b c → GAction.EqModE E a c
  | .Fresh h₁, .Fresh h₂ => .Fresh (h₁.trans h₂)
  | .K h₁, .K h₂ => .K (h₁.trans h₂)
  | .KU h₁, .KU h₂ => .KU (h₁.trans h₂)
  | .ProtoAction a h₁, .ProtoAction _ h₂ => .ProtoAction a (h₁.transList h₂)

end Setoids

/-- Facts up to `E`, as a setoid. -/
def factSetoid (E : Equations Sig.toGTermSignature) : Setoid (GFact Sig) where
  r := GFact.EqModE E
  iseqv := ⟨GFact.EqModE.refl, GFact.EqModE.symm, GFact.EqModE.trans⟩

/-- Actions up to `E`, as a setoid. -/
def actionSetoid (E : Equations Sig.toGTermSignature) : Setoid (GAction Sig) where
  r := GAction.EqModE E
  iseqv := ⟨GAction.EqModE.refl, GAction.EqModE.symm, GAction.EqModE.trans⟩

/-- Facts modulo `E`. -/
abbrev QFact (E : Equations Sig.toGTermSignature) : Type := Quotient (factSetoid (Sig := Sig) E)

/-- Actions modulo `E`. -/
abbrev QAction (E : Equations Sig.toGTermSignature) : Type :=
  Quotient (actionSetoid (Sig := Sig) E)

section Classes

variable {E : Equations Sig.toGTermSignature}

theorem QFact.mk_eq_mk_iff {f g : GFact Sig} :
    (Quotient.mk (factSetoid E) f) = Quotient.mk (factSetoid E) g ↔ GFact.EqModE E f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem QAction.mk_eq_mk_iff {a b : GAction Sig} :
    (Quotient.mk (actionSetoid E) a) = Quotient.mk (actionSetoid E) b ↔
      GAction.EqModE E a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Persistence of a fact class: read off any representative. -/
def QFact.isPersistent : QFact E → Bool :=
  Quotient.lift GFact.isPersistent fun _ _ h => GFact.EqModE.isPersistent_eq h

@[simp] theorem QFact.isPersistent_mk (f : GFact Sig) :
    QFact.isPersistent (Quotient.mk (factSetoid E) f) = f.isPersistent := rfl

/-- Fact-pattern evaluation respects `E`: valuations that agree modulo `E` give
`E`-equal facts. -/
theorem GFactPattern.eval_eqModE {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ x, EquationalEq E (tv₁ x) (tv₂ x)) (F : GFactPattern Sig) :
    GFact.EqModE E (F.eval tv₁) (F.eval tv₂) := by
  cases F with
  | In p => exact .In (GTermPattern.eval_equationalEq h p)
  | Out p => exact .Out (GTermPattern.eval_equationalEq h p)
  | Fr p => exact .Fr (GTermPattern.eval_equationalEq h p)
  | KD p => exact .KD (GTermPattern.eval_equationalEq h p)
  | KU p => exact .KU (GTermPattern.eval_equationalEq h p)
  | K p => exact .K (GTermPattern.eval_equationalEq h p)
  | ProtoFact f args =>
      exact .ProtoFact f
        (EquationalEqList.ofMap _ _ args fun p _ => GTermPattern.eval_equationalEq h p)

/-- Action-pattern evaluation respects `E`. -/
theorem GActionPattern.eval_eqModE {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ x, EquationalEq E (tv₁ x) (tv₂ x)) (A : GActionPattern Sig) :
    GAction.EqModE E (A.eval tv₁) (A.eval tv₂) := by
  cases A with
  | Fresh p => exact .Fresh (GTermPattern.eval_equationalEq h p)
  | K p => exact .K (GTermPattern.eval_equationalEq h p)
  | KU p => exact .KU (GTermPattern.eval_equationalEq h p)
  | ProtoAction a args =>
      exact .ProtoAction a
        (EquationalEqList.ofMap _ _ args fun p _ => GTermPattern.eval_equationalEq h p)

end Classes

/-! ## Side conditions modulo `E` -/

/-- A side condition, read modulo `E`: `isFresh p` holds when the `E`-class of `p`'s
instance contains a fresh name, `isConst p` when it contains a public constant.  No
normal form is consulted. -/
def GTermCondition.evalE {TSig : GTermSignature} (E : Equations TSig)
    (c : GTermCondition TSig) (tv : TermValuation TSig) : Prop :=
  match c with
  | .isFresh p => ∃ t : GTerm TSig, EquationalEq E t (p.eval tv) ∧ t.IsFresh
  | .isConst p => ∃ t : GTerm TSig, EquationalEq E t (p.eval tv) ∧ t.IsConst

/-! ## States -/

/-- The persistent facts of a multiset of fact classes, as a set. -/
def qFilterPersistent {E : Equations Sig.toGTermSignature} (s : Multiset (QFact E)) :
    Set (QFact E) :=
  {f | f ∈ s ∧ f.isPersistent = true}

/-- The linear fact classes of a multiset. -/
def qFilterLinear {E : Equations Sig.toGTermSignature} (s : Multiset (QFact E)) :
    Multiset (QFact E) :=
  s.filter fun f => f.isPersistent = false

/-- A protocol state modulo `E`: a multiset of linear fact classes and a set of persistent
ones.  A `Set` and not a `Finset`, because a `Finset` would need decidable `E`-equality. -/
structure QState (E : Equations Sig.toGTermSignature) where
  linear : Multiset (QFact E)
  persistent : Set (QFact E)

/-- The empty state. -/
def qInitialState (E : Equations Sig.toGTermSignature) : QState E := ⟨0, ∅⟩

/-! ## Steps -/

/-- A step modulo `E`: the rule that fired and the raw valuation it fired with.  There is
no theory field — the premises, label and conclusions below are `E`-classes. -/
structure QStep (Sig : GProtocolSignature) where
  lawfulRule : GLawfulProtocolRule Sig
  valuation : Sig.TermValuation

namespace QStep

variable (E : Equations Sig.toGTermSignature)

/-- The premises: the class of each premise pattern under the valuation. -/
def premise (st : QStep Sig) : Multiset (QFact E) :=
  ↑(st.lawfulRule.rule.premises.map fun F => Quotient.mk (factSetoid E) (F.eval st.valuation))

/-- The action label: the class of each action pattern under the valuation. -/
def label (st : QStep Sig) : Multiset (QAction E) :=
  ↑(st.lawfulRule.rule.actions.map fun A =>
    Quotient.mk (actionSetoid E) (A.eval st.valuation))

/-- The conclusions: the class of each conclusion pattern under the valuation. -/
def conclusion (st : QStep Sig) : Multiset (QFact E) :=
  ↑(st.lawfulRule.rule.conclusions.map fun F =>
    Quotient.mk (factSetoid E) (F.eval st.valuation))

/-- The rule's side conditions, modulo `E`. -/
def sideConditionsHold (st : QStep Sig) : Prop :=
  ∀ c ∈ st.lawfulRule.rule.sideConditions, c.evalE E st.valuation

end QStep

/-! ## Transitions, runs, traces -/

/-- One step modulo `E`, with Tamarin's persistent-fact discipline — `GTransition` with
fact classes in place of normalized facts:

* persistent premises are checked by set membership (not consumed);
* linear premises are consumed from the state;
* persistent conclusions are added by set union;
* linear conclusions are added to the multiset. -/
inductive QTransition (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) : QState E → QStep Sig → QState E → Prop where
  | mk (ra : QStep Sig) (frame : QState E)
      (hmem : ra.lawfulRule ∈ rules)
      (hside : ra.sideConditionsHold E)
      (hpers : qFilterPersistent (ra.premise E) ⊆ frame.persistent) :
      QTransition rules E
        ⟨frame.linear + qFilterLinear (ra.premise E), frame.persistent⟩ ra
        ⟨frame.linear + qFilterLinear (ra.conclusion E),
         frame.persistent ∪ qFilterPersistent (ra.conclusion E)⟩

/-- `QTransition.mk` with the two states given, and their shapes as equations. -/
theorem QTransition.mk' {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} (ra : QStep Sig) (frame : QState E)
    (hmem : ra.lawfulRule ∈ rules) (hside : ra.sideConditionsHold E)
    (hpers : qFilterPersistent (ra.premise E) ⊆ frame.persistent) {s s' : QState E}
    (hpre : s = ⟨frame.linear + qFilterLinear (ra.premise E), frame.persistent⟩)
    (hpost : s' = ⟨frame.linear + qFilterLinear (ra.conclusion E),
        frame.persistent ∪ qFilterPersistent (ra.conclusion E)⟩) :
    QTransition rules E s ra s' := by
  subst hpre hpost
  exact .mk ra frame hmem hside hpers

/-- A detailed trace modulo `E`: the sequence of steps. -/
abbrev QDetailedTrace (Sig : GProtocolSignature) := List (QStep Sig)

/-- Runs: finite sequences of transitions (appended at the end, as `GSteps`). -/
inductive QSteps (rules : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature) :
    QState E → QDetailedTrace Sig → QState E → Prop where
  | refl (s : QState E) : QSteps rules E s [] s
  | ext {s s' s'' : QState E} {dt : QDetailedTrace Sig} {ra : QStep Sig} :
      QSteps rules E s dt s' → QTransition rules E s' ra s'' →
      QSteps rules E s (dt ++ [ra]) s''

/-- The detailed traces of the protocol `rules` modulo `E`: runs from the empty state. -/
def QDetailedTraces (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (dt : QDetailedTrace Sig) : Prop :=
  ∃ s', QSteps rules E (qInitialState E) dt s'

/-- The action class `a` occurs in the label at index `i`. -/
def QDetailedTrace.actionAtIdx (E : Equations Sig.toGTermSignature) (dt : QDetailedTrace Sig)
    (a : QAction E) (i : Nat) : Prop :=
  ∃ h : i < dt.length, a ∈ (dt[i]).label E

/-- Freshness discipline modulo `E`: a fresh name is generated at most once, that is, two
steps whose labels contain (the class of) the same built-in `Fresh t` are the same step.  It
mirrors `GDetailedTrace.FreshUnique`.  The membership is of classes, so this identifies every
two `Fresh` actions whose arguments are `E`-equal (`freshUniqueE_iff`). -/
def QDetailedTrace.FreshUniqueE (E : Equations Sig.toGTermSignature)
    (dt : QDetailedTrace Sig) : Prop :=
  ∀ (t : Sig.GTerm) (i j : Nat),
    dt.actionAtIdx E (Quotient.mk (actionSetoid E) (.Fresh t)) i →
    dt.actionAtIdx E (Quotient.mk (actionSetoid E) (.Fresh t)) j → i = j

/-- The freshness discipline, read with two representatives: `Fresh` actions whose
arguments are `E`-equal occur at one index. -/
theorem QDetailedTrace.freshUniqueE_iff {E : Equations Sig.toGTermSignature}
    {dt : QDetailedTrace Sig} :
    dt.FreshUniqueE E ↔
      ∀ (t t' : Sig.GTerm) (i j : Nat), EquationalEq E t t' →
        dt.actionAtIdx E (Quotient.mk (actionSetoid E) (.Fresh t)) i →
        dt.actionAtIdx E (Quotient.mk (actionSetoid E) (.Fresh t')) j → i = j := by
  constructor
  · intro h t t' i j htt' hi hj
    have hcls : Quotient.mk (actionSetoid E) (GAction.Fresh t') =
        Quotient.mk (actionSetoid E) (.Fresh t) :=
      Quotient.sound (GAction.EqModE.Fresh htt'.symm)
    rw [hcls] at hj
    exact h t i j hi hj
  · intro h t i j hi hj
    exact h t t i j (.refl t) hi hj

/-- Properties over all traces modulo `E`, relative to validity. -/
@[no_expose] def forallTracesE (rules : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (P : QDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, QDetailedTraces rules E dt → dt.FreshUniqueE E → P dt

/-- Existential trace properties modulo `E` need a valid witness. -/
def existsTraceE (rules : List (GLawfulProtocolRule Sig)) (E : Equations Sig.toGTermSignature)
    (P : QDetailedTrace Sig → Prop) : Prop :=
  ∃ dt, QDetailedTraces rules E dt ∧ dt.FreshUniqueE E ∧ P dt

/-! ## Trace formulas modulo `E` -/

/-- Interpret a formula on a trace modulo `E`.  Mirrors `TraceFormula.eval`: an action
atom is membership of the atom's class in the label, `mEq` is `EquationalEq E`, and
message quantifiers range over raw terms of the requested sort. -/
def TraceFormula.evalE (E : Equations Sig.toGTermSignature) (dt : QDetailedTrace Sig) :
    TraceFormula Sig → Sig.TermValuation → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .action F i, tv, iv => dt.actionAtIdx E (Quotient.mk (actionSetoid E) (F.eval tv)) (iv i)
  | .tLt i j, _, iv => iv i < iv j
  | .tEq i j, _, iv => iv i = iv j
  | .mEq a b, tv, _ => EquationalEq E (a.eval tv) (b.eval tv)
  | .neg ψ, tv, iv => ¬ ψ.evalE E dt tv iv
  | .and a b, tv, iv => a.evalE E dt tv iv ∧ b.evalE E dt tv iv
  | .or a b, tv, iv => a.evalE E dt tv iv ∨ b.evalE E dt tv iv
  | .imp a b, tv, iv => a.evalE E dt tv iv → b.evalE E dt tv iv
  | .allM s x ψ, tv, iv => ∀ t, s.ok t → ψ.evalE E dt (tv.set x t) iv
  | .exM s x ψ, tv, iv => ∃ t, s.ok t ∧ ψ.evalE E dt (tv.set x t) iv
  | .allT i ψ, tv, iv => ∀ k, ψ.evalE E dt tv (iv.set i k)
  | .exT i ψ, tv, iv => ∃ k, ψ.evalE E dt tv (iv.set i k)

/-- `all-traces φ` modulo `E`. -/
def TraceFormula.HoldsE (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, QDetailedTraces rules E dt → dt.FreshUniqueE E →
    φ.evalE E dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace φ` modulo `E`. -/
def TraceFormula.SatE (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (φ : TraceFormula Sig) : Prop :=
  ∃ dt, QDetailedTraces rules E dt ∧ dt.FreshUniqueE E ∧
    φ.evalE E dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

theorem TraceFormula.holdsE_iff_forallTracesE {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig} :
    φ.HoldsE rules E ↔
      forallTracesE rules E (φ.evalE E · (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :=
  Iff.rfl

theorem TraceFormula.satE_iff_existsTraceE {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig} :
    φ.SatE rules E ↔
      existsTraceE rules E (φ.evalE E · (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :=
  Iff.rfl

/-- A satisfiable negation refutes an all-traces claim — the modulo-`E` twin of
`TraceFormula.not_Holds_of_Sat_neg`. -/
theorem TraceFormula.not_HoldsE_of_SatE_neg {rules : List (GLawfulProtocolRule Sig)}
    {E : Equations Sig.toGTermSignature} {φ : TraceFormula Sig}
    (h : (φ.neg).SatE rules E) : ¬ φ.HoldsE rules E := by
  obtain ⟨dt, htr, hvalid, hne⟩ := h
  intro hall
  exact hne (hall dt htr hvalid)

/-- **Representatives do not matter.**  Evaluation modulo `E` depends on the message
valuation only up to `E`. -/
theorem TraceFormula.evalE_congr {E : Equations Sig.toGTermSignature}
    (dt : QDetailedTrace Sig) (φ : TraceFormula Sig) :
    ∀ {tv₁ tv₂ : Sig.TermValuation} (iv : TimeValuation),
      (∀ x, EquationalEq E (tv₁ x) (tv₂ x)) →
      (φ.evalE E dt tv₁ iv ↔ φ.evalE E dt tv₂ iv) := by
  induction φ with
  | tt | ff | tLt _ _ | tEq _ _ => intro _ _ _ _; exact Iff.rfl
  | action F i =>
      intro tv₁ tv₂ iv h
      simp only [TraceFormula.evalE]
      rw [Quotient.sound (s := actionSetoid E) (GActionPattern.eval_eqModE h F)]
  | mEq a b =>
      intro tv₁ tv₂ iv h
      simp only [TraceFormula.evalE]
      have ha := GTermPattern.eval_equationalEq h a
      have hb := GTermPattern.eval_equationalEq h b
      exact ⟨fun hab => ha.symm.trans (hab.trans hb),
        fun hab => ha.trans (hab.trans hb.symm)⟩
  | neg φ ih =>
      intro tv₁ tv₂ iv h
      exact not_congr (ih iv h)
  | and a b iha ihb =>
      intro tv₁ tv₂ iv h
      exact and_congr (iha iv h) (ihb iv h)
  | or a b iha ihb =>
      intro tv₁ tv₂ iv h
      exact or_congr (iha iv h) (ihb iv h)
  | imp a b iha ihb =>
      intro tv₁ tv₂ iv h
      exact imp_congr (iha iv h) (ihb iv h)
  | allM s x ψ ih =>
      intro tv₁ tv₂ iv h
      exact forall_congr' fun t => imp_congr_right fun _ =>
        ih iv (TermValuation.set_equationalEq h x (.refl t))
  | exM s x ψ ih =>
      intro tv₁ tv₂ iv h
      exact exists_congr fun t => and_congr_right fun _ =>
        ih iv (TermValuation.set_equationalEq h x (.refl t))
  | allT i ψ ih =>
      intro tv₁ tv₂ iv h
      exact forall_congr' fun k => ih (iv.set i k) h
  | exT i ψ ih =>
      intro tv₁ tv₂ iv h
      exact exists_congr fun k => ih (iv.set i k) h

end Tamalean.Core
