module

public import Tamalean.Spec.Syntax.Model
public import Tamalean.Spec.Traces

/-!
# What a model's lemmas state

A model's traces are the traces of its attacker's and its protocol's rules, modulo its equations,
with fresh names unique, and on which every restriction holds.  An all-traces lemma states
`Model.Holds model φ`: `φ` holds on every trace.  An exists-trace lemma states
`Model.Sat model ψ`: `ψ` holds on some trace.

`TraceFormula.evalE` evaluates a formula with a valuation for each free term and time-point variable.
A free variable of a restriction or of an all-traces lemma is quantified universally, and one of an
exists-trace lemma existentially.  A closed formula has the same value at every valuation.
-/

@[expose] public section

namespace Tamalean.Spec.Model

open Tamalean.Spec.Syntax

/-- **The model's traces**: traces of the attacker's and the protocol's rules, modulo the
equations, with fresh names unique, and on which every restriction holds. -/
def Traces {Sig : GProtocolSignature} (M : Model Sig) (dt : QTrace Sig) : Prop :=
  QTraces M.rules M.equations dt ∧ dt.FreshUniqueE M.equations ∧
    ∀ r ∈ M.restrictions, ∀ tv iv, r.evalE M.equations dt tv iv

/-- **An all-traces lemma**: `φ` holds on every trace of the model. -/
def Holds {Sig : GProtocolSignature} (M : Model Sig) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, Traces M dt → ∀ tv iv, φ.evalE M.equations dt tv iv

/-- **An exists-trace lemma**: `ψ` holds on some trace of the model. -/
def Sat {Sig : GProtocolSignature} (M : Model Sig) (ψ : TraceFormula Sig) : Prop :=
  ∃ dt, Traces M dt ∧ ∃ tv iv, ψ.evalE M.equations dt tv iv

end Tamalean.Spec.Model
