module

public import Tamalean.Test.Probe.RenameNames
public import Tamalean.Test.Frontend.Builtins
public meta import Tamalean.Test.Probe.RenameNames

/-!
# Probe: the per-model check, on the frontend's `FbXor`

What the frontend would emit under the names design: the model over names, written out in full
(`modelN`), and the check that it is the engine's model renamed, by `rfl`.  The one decided fact
is that the model's symbol names are distinct (`nodup`).
-/

@[expose] public section

namespace Tamalean.Test.Probe.RenameCheckXor

open Tamalean.Spec Tamalean.Test.Probe.Rename Tamalean.Test.Frontend.Builtins

/-- The model's symbol names are distinct. -/
theorem nodup : (names FbXor.protocolSig).Nodup := by decide

#emit_reduced theoriesN : List (Theory (nameSig FbXor.protocolSig)) :=
  (rnDYModel (toNames nodup) FbXor.model).theories
#emit_reduced rulesN : List (GLawfulProtocolRule (nameSig FbXor.protocolSig)) :=
  (rnDYModel (toNames nodup) FbXor.model).protocolRules
#emit_reduced restrictionsN : List (TraceFormula (nameSig FbXor.protocolSig)) :=
  (rnDYModel (toNames nodup) FbXor.model).restrictions

/-- **The model over names**, as the frontend would print it. -/
noncomputable def modelN : DYModel (nameSig FbXor.protocolSig) where
  theories := theoriesN
  protocolRules := rulesN
  restrictions := restrictionsN

/-- **The per-model check**: the engine's model, renamed, is the model over names. -/
private theorem modelN_eq : rnDYModel (toNames nodup) FbXor.model = modelN := rfl

/-- **The bridge at this model**: an all-traces lemma over names holds iff the engine's holds. -/
private theorem holds_iff (φ : TraceFormula FbXor.protocolSig) :
    modelN.Holds (rnFormula (toNames nodup) φ) ↔ FbXor.model.Holds φ := by
  rw [← modelN_eq]; exact names_holds_iff nodup FbXor.model φ

end Tamalean.Test.Probe.RenameCheckXor
