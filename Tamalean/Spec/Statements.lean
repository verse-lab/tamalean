module

public import Tamalean.Spec.Model
public import Tamalean.Spec.Traces

/-!
# What a model's lemmas state

A model's traces are the traces of its attacker's and its protocol's rules, modulo its equations,
with fresh names unique, and on which every restriction holds.  An all-traces lemma states
`model.Holds φ`: `φ` holds on every trace.  An exists-trace lemma states `model.Sat ψ`: `ψ` holds
on some trace.

`TraceFormula.evalE` evaluates a formula with a valuation for each free term and time-point variable.
A free variable of a restriction or of an all-traces lemma is quantified universally, and one of an
exists-trace lemma existentially.  A closed formula has the same value at every valuation.
-/

@[expose] public section

namespace Tamalean.Spec.Model

variable {FA : FASig}

/-- **The model's traces**: traces of the attacker's and the protocol's rules, modulo the
equations, with fresh names unique, and on which every restriction holds. -/
def Traces (M : Model FA) (t : QTrace (Model.sig M.theories FA)) : Prop :=
  QTraces M.rules M.equations t ∧ t.FreshUniqueE M.equations ∧
    ∀ r ∈ M.restrictions, ∀ tv iv, r.evalE M.equations t tv iv

/-- **An all-traces lemma**: `φ` holds on every trace of the model. -/
def Holds (M : Model FA) (φ : TraceFormula (Model.sig M.theories FA)) : Prop :=
  ∀ t, M.Traces t → ∀ tv iv, φ.evalE M.equations t tv iv

/-- **An exists-trace lemma**: `ψ` holds on some trace of the model. -/
def Sat (M : Model FA) (ψ : TraceFormula (Model.sig M.theories FA)) : Prop :=
  ∃ t, M.Traces t ∧ ∃ tv iv, ψ.evalE M.equations t tv iv

end Tamalean.Spec.Model
