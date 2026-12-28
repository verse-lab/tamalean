module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Statements over a split attacker

Two layers below a model's lemmas, both over the split registry of an interpretation of its
theories and its protocol rules (`SplitAttacker.registry ι ps`):

* `SplitAttacker.Holds ι ps φ`, the middle layer: `φ` holds on every trace of the split attacker,
  redundant ones included (`TraceFormula.Holds`);
* `SplitAttacker.HoldsNonRedundant ι ps φ`, the bottom layer: `φ` holds on the traces the
  model's redundancy criteria keep (`ModuloTheory.HoldsNonRedundant`).

A lemma restated on a lower layer is stated over these.  The model's own statement is
`M.Holds φ` (`Model.Holds`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.SplitAttacker
open Tamalean.Engine

variable {theories : List Theory} {Sig : GProtocolSignature} (ι : Interpretation theories Sig)
  (ps : List (GLawfulProtocolRule Sig)) [Destructors Sig.toGTermSignature]

/-- **The middle layer**: `φ` holds on every trace of the split attacker, redundant ones
included. -/
def Holds [RegistryCarrier (registry ι ps)] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.Holds (registry ι ps) φ

/-- **The bottom layer**: `φ` holds on the traces the model's redundancy criteria keep. -/
def HoldsNonRedundant [RegistryCarrier (registry ι ps)] [LawfulCarrier (registry ι ps)]
    [HasRedundancyCriteria (registry ι ps)] (φ : TraceFormula Sig) : Prop :=
  ModuloTheory.HoldsNonRedundant (registry ι ps) φ

end Tamalean.Metatheory.SplitAttacker
