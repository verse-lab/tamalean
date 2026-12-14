module

public import Tamalean.Spec.Syntax.Model
public import Tamalean.Spec.Traces

/-!
# What a model's lemmas state

A model's traces are the traces of its attacker's and its protocol's rules, modulo its equations,
with fresh names unique, on which every restriction holds.  An all-traces lemma states
`model.Holds φ`: `φ` holds on every trace.  An exists-trace lemma states `model.Sat ψ`: `ψ` holds
on some trace.

With no restrictions, `model.Holds φ` is `TraceFormula.HoldsE` over the model's rules and
equations.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

namespace Model

/-- **The model's traces**: traces of the attacker's and the protocol's rules, modulo the
equations, with fresh names unique, on which every restriction holds. -/
def Traces {Sig : GProtocolSignature} (M : Model Sig) (dt : QDetailedTrace Sig) :
    Prop :=
  QDetailedTraces M.textbookRules M.allEquations dt ∧ dt.FreshUniqueE M.allEquations ∧
    ∀ r ∈ M.restrictions, r.evalE M.allEquations dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- **An all-traces lemma**: `φ` holds on every trace of the model. -/
def Holds {Sig : GProtocolSignature} (M : Model Sig) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, M.Traces dt → φ.evalE M.allEquations dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- **An exists-trace lemma**: `ψ` holds on some trace of the model. -/
def Sat {Sig : GProtocolSignature} (M : Model Sig) (ψ : TraceFormula Sig) : Prop :=
  ∃ dt, M.Traces dt ∧ ψ.evalE M.allEquations dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

end Model

end Tamalean.Core
