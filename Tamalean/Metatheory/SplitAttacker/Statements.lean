module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Statements over a model's split attacker

Two layers below a model's lemmas, both over the model's split registry
(`SplitAttacker.registry M`):

* `SplitAttacker.Holds M φ`, the middle layer: `φ` holds on every trace of the split attacker,
  redundant ones included (`TraceFormula.Holds`);
* `SplitAttacker.HoldsNonRedundant M φ`, the bottom layer: `φ` holds on the traces the model's
  redundancy criteria keep (`ModuloTheory.HoldsNonRedundant`).

A lemma restated on a lower layer is stated over these.  The model's own statement is
`M.Holds φ` (`Model.Holds`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.SplitAttacker
open Tamalean.Engine

variable {FA : FASig} (M : DYModel FA) [Destructors (Model.sig M.theories FA).toGTermSignature]

/-- **The middle layer**: `φ` holds on every trace of the split attacker, redundant ones
included. -/
def Holds [RegistryCarrier (registry M)] (φ : TraceFormula (Model.sig M.theories FA)) : Prop :=
  TraceFormula.Holds (registry M) φ

/-- **The bottom layer**: `φ` holds on the traces the model's redundancy criteria keep. -/
def HoldsNonRedundant [RegistryCarrier (registry M)] [LawfulCarrier (registry M)]
    [HasRedundancyCriteria (registry M)] (φ : TraceFormula (Model.sig M.theories FA)) : Prop :=
  ModuloTheory.HoldsNonRedundant (registry M) φ

end Tamalean.Metatheory.SplitAttacker
