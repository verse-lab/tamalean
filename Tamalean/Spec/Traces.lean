module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Basic
public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Formula
public import Tamalean.Spec.Syntax.Equations

/-!
# Traces modulo the equations

Facts and actions modulo a theory's equations (`QFact`, `QAction`), the states, steps and traces
of a list of rules over them (`QState`, `QStep`, `QTransition`, `QDetailedTraces`), the condition
that every fresh name is drawn once (`QDetailedTrace.FreshUniqueE`), and the value of a trace
formula on a trace (`TraceFormula.evalE`).  Moved from `Core/ModuloE/QuotientSemantics.lean`,
which keeps `HoldsE`, `SatE` and the lemmas.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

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

end Normalization

variable {Sig : GProtocolSignature}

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

/-- Persistence of a fact class: read off any representative. -/
def QFact.isPersistent : QFact E → Bool :=
  Quotient.lift GFact.isPersistent fun _ _ h => GFact.EqModE.isPersistent_eq h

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

end Tamalean.Core
