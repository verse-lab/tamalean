module

public import Tamalean.Core.SplitAttacker.Model
public import Tamalean.Core.NonRedundant.Redundancy

/-!
# Statements over a model's split attacker

Two layers below a model's lemmas, both over the split registry (`SplitAttackerModel.registry`):

* `S.Holds φ`, the middle layer: `φ` holds on every trace of the split attacker, redundant ones
  included (`TraceFormula.Holds`);
* `S.HoldsNonRedundant φ`, the bottom layer: `φ` holds on the traces the model's redundancy
  criteria keep (`ModuloTheory.HoldsNonRedundant`).

A lemma restated on a lower layer is stated over these.  `SplitAttackerModel` extends the model, so
`S.Holds` is the middle layer, not the model's `Model.Holds`; the model's statement of a split
model is `S.toModel.Holds`.
-/

@[expose] public section

namespace Tamalean.Core.SplitAttackerModel

variable {Sig : GProtocolSignature} (S : SplitAttackerModel Sig)

/-- **The middle layer**: `φ` holds on every trace of the split attacker, redundant ones
included. -/
def Holds [RegistryCarrier S.registry] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.Holds S.registry φ

/-- **The bottom layer**: `φ` holds on the traces the model's redundancy criteria keep. -/
def HoldsNonRedundant [RegistryCarrier S.registry] [LawfulCarrier S.registry]
    [HasRedundancyCriteria S.registry] (φ : TraceFormula Sig) : Prop :=
  ModuloTheory.HoldsNonRedundant S.registry φ

end Tamalean.Core.SplitAttackerModel
