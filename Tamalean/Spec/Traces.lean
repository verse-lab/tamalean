module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Basic
public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Formula
public import Tamalean.Spec.Syntax.Equations
public import Tamalean.Spec.EqModE
public import Tamalean.Spec.Proofs.Traces

/-!
# Traces modulo the equations

Facts and actions modulo a theory's equations (`QFact`, `QAction`), the states, steps and traces
of a list of rules over them (`QState`, `QStep`, `QTransition`, `QDetailedTraces`), the condition
that every fresh name is drawn once (`QDetailedTrace.FreshUniqueE`), and the value of a trace
formula on a trace (`TraceFormula.evalE`).
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

/-- Facts up to `E`, as a setoid. -/
def factSetoid {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) :
    Setoid (GFact Sig) where
  r := GFact.EqModE E
  iseqv := ⟨GFact.EqModE.refl, GFact.EqModE.symm, GFact.EqModE.trans⟩

/-- Actions up to `E`, as a setoid. -/
def actionSetoid {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) :
    Setoid (GAction Sig) where
  r := GAction.EqModE E
  iseqv := ⟨GAction.EqModE.refl, GAction.EqModE.symm, GAction.EqModE.trans⟩

/-- Facts modulo `E`. -/
abbrev QFact {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) : Type :=
  Quotient (factSetoid (Sig := Sig) E)

/-- Actions modulo `E`. -/
abbrev QAction {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) : Type :=
  Quotient (actionSetoid (Sig := Sig) E)

/-- Persistence of a fact class: read off any representative. -/
def QFact.isPersistent {Sig : GProtocolSignature} {E : Equations Sig.toGTermSignature} :
    QFact E → Bool :=
  Quotient.lift GFact.isPersistent fun _ _ h => GFact.EqModE.isPersistent_eq h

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
def qFilterPersistent {Sig : GProtocolSignature} {E : Equations Sig.toGTermSignature}
    (s : Multiset (QFact E)) :
    Set (QFact E) :=
  {f | f ∈ s ∧ f.isPersistent = true}

/-- The linear fact classes of a multiset. -/
def qFilterLinear {Sig : GProtocolSignature} {E : Equations Sig.toGTermSignature}
    (s : Multiset (QFact E)) :
    Multiset (QFact E) :=
  s.filter fun f => f.isPersistent = false

/-- A protocol state modulo `E`: a multiset of linear fact classes and a set of persistent
ones.  A `Set` and not a `Finset`, because a `Finset` would need decidable `E`-equality. -/
structure QState {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) where
  linear : Multiset (QFact E)
  persistent : Set (QFact E)

/-- The empty state. -/
def qInitialState {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) : QState E :=
  ⟨0, ∅⟩

/-! ## Steps -/

/-- A step modulo `E`: the rule that fired and the raw valuation it fired with.  There is
no theory field — the premises, label and conclusions below are `E`-classes. -/
structure QStep (Sig : GProtocolSignature) where
  lawfulRule : GLawfulProtocolRule Sig
  valuation : Sig.TermValuation

namespace QStep

/-- The premises: the class of each premise pattern under the valuation. -/
def premise {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) (st : QStep Sig) :
    Multiset (QFact E) :=
  ↑(st.lawfulRule.rule.premises.map fun F => Quotient.mk (factSetoid E) (F.eval st.valuation))

/-- The action label: the class of each action pattern under the valuation. -/
def label {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) (st : QStep Sig) :
    Multiset (QAction E) :=
  ↑(st.lawfulRule.rule.actions.map fun A =>
    Quotient.mk (actionSetoid E) (A.eval st.valuation))

/-- The conclusions: the class of each conclusion pattern under the valuation. -/
def conclusion {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature) (st : QStep Sig) :
    Multiset (QFact E) :=
  ↑(st.lawfulRule.rule.conclusions.map fun F =>
    Quotient.mk (factSetoid E) (F.eval st.valuation))

/-- The rule's side conditions, modulo `E`. -/
def sideConditionsHold {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (st : QStep Sig) : Prop :=
  ∀ c ∈ st.lawfulRule.rule.sideConditions, c.evalE E st.valuation

end QStep

/-- One step modulo `E`, with Tamarin's persistent-fact discipline — `GTransition` with
fact classes in place of normalized facts:

* persistent premises are checked by set membership (not consumed);
* linear premises are consumed from the state;
* persistent conclusions are added by set union;
* linear conclusions are added to the multiset. -/
inductive QTransition {Sig : GProtocolSignature} (rules : List (GLawfulProtocolRule Sig))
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
inductive QSteps {Sig : GProtocolSignature} (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) :
    QState E → QDetailedTrace Sig → QState E → Prop where
  | refl (s : QState E) : QSteps rules E s [] s
  | ext {s s' s'' : QState E} {dt : QDetailedTrace Sig} {ra : QStep Sig} :
      QSteps rules E s dt s' → QTransition rules E s' ra s'' →
      QSteps rules E s (dt ++ [ra]) s''

/-- The detailed traces of the protocol `rules` modulo `E`: runs from the empty state. -/
def QDetailedTraces {Sig : GProtocolSignature} (rules : List (GLawfulProtocolRule Sig))
    (E : Equations Sig.toGTermSignature) (dt : QDetailedTrace Sig) : Prop :=
  ∃ s', QSteps rules E (qInitialState E) dt s'

/-- The action class `a` occurs in the label at index `i`. -/
def QDetailedTrace.actionAtIdx {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (dt : QDetailedTrace Sig)
    (a : QAction E) (i : Nat) : Prop :=
  ∃ h : i < dt.length, a ∈ (dt[i]).label E

/-- Freshness discipline modulo `E`: a fresh name is generated at most once, that is, two
steps whose labels contain (the class of) the same built-in `Fresh t` are the same step.  It
mirrors `GDetailedTrace.FreshUnique`.  The membership is of classes, so this identifies every
two `Fresh` actions whose arguments are `E`-equal (`freshUniqueE_iff`). -/
def QDetailedTrace.FreshUniqueE {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (dt : QDetailedTrace Sig) : Prop :=
  ∀ (t : Sig.GTerm) (i j : Nat),
    dt.actionAtIdx E (Quotient.mk (actionSetoid E) (.Fresh t)) i →
    dt.actionAtIdx E (Quotient.mk (actionSetoid E) (.Fresh t)) j → i = j

/-- Interpret a formula on a trace modulo `E`.  Mirrors `TraceFormula.eval`: an action
atom is membership of the atom's class in the label, `mEq` is `EquationalEq E`, and
message quantifiers range over raw terms of the requested sort. -/
def TraceFormula.evalE {Sig : GProtocolSignature} (E : Equations Sig.toGTermSignature)
    (dt : QDetailedTrace Sig) :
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
