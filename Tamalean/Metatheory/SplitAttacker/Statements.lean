module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Statements over a split attacker

Two layers below a model's lemmas, both over the split registry of its theories' images and its
protocol rules (`SplitAttacker.registry ts ps`):

* `SplitAttacker.Holds ts ps φ`, the middle layer: `φ` holds on every trace of the split attacker,
  redundant ones included (`TraceFormula.Holds`);
* `SplitAttacker.HoldsNonRedundant ts ps φ`, the bottom layer: `φ` holds on the traces the
  model's redundancy criteria keep (`ModuloTheory.HoldsNonRedundant`).

A lemma restated on a lower layer is stated over these.  The model's own statement is
`M.Holds φ` (`Model.Holds`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.SplitAttacker
open Tamalean.Engine

variable {Sig : GProtocolSignature} (ts : List (TheoryImage Sig))
  (ps : List (GLawfulProtocolRule Sig)) [Destructors Sig.toGTermSignature]

/-- **The middle layer**: `φ` holds on every trace of the split attacker, redundant ones
included. -/
def Holds [RegistryCarrier (registry ts ps)] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.Holds (registry ts ps) φ

/-- **The bottom layer**: `φ` holds on the traces the model's redundancy criteria keep. -/
def HoldsNonRedundant [RegistryCarrier (registry ts ps)] [LawfulCarrier (registry ts ps)]
    [HasRedundancyCriteria (registry ts ps)] (φ : TraceFormula Sig) : Prop :=
  ModuloTheory.HoldsNonRedundant (registry ts ps) φ

end Tamalean.Metatheory.SplitAttacker
