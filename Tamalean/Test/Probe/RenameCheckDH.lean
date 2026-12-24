module

public import Tamalean.Test.Probe.RenameNames
public import Tamalean.Examples.DH.Model
public meta import Tamalean.Test.Probe.RenameNames

/-!
# Probe: the per-model check, on the Diffie–Hellman case study

As `RenameCheckXor`, at a model with 19 function symbols, 8 rules and the group theory: the model over
names written out (`modelN`) and checked by `rfl`, and two lemma statements over names
(`execN`, `forward_secrecyN`) checked against the engine's statements.
-/

@[expose] public section

namespace Tamalean.Test.Probe.RenameCheckDH

open Tamalean.Spec Tamalean.Test.Probe.Rename Tamalean.Examples.DH

/-- The model's symbol names are distinct. -/
theorem nodup : (names Dh.protocolSig).Nodup := by decide

#emit_reduced theoriesN : List (Theory (nameSig Dh.protocolSig)) :=
  (rnDYModel (toNames nodup) Dh.model).theories
#emit_reduced rulesN : List (GLawfulProtocolRule (nameSig Dh.protocolSig)) :=
  (rnDYModel (toNames nodup) Dh.model).protocolRules
#emit_reduced restrictionsN : List (TraceFormula (nameSig Dh.protocolSig)) :=
  (rnDYModel (toNames nodup) Dh.model).restrictions

/-- **The model over names**, as the frontend would print it. -/
noncomputable def modelN : DYModel (nameSig Dh.protocolSig) where
  theories := theoriesN
  protocolRules := rulesN
  restrictions := restrictionsN

/-- **The per-model check**: the engine's model, renamed, is the model over names. -/
private theorem modelN_eq : rnDYModel (toNames nodup) Dh.model = modelN := rfl

/-! ## Two lemma statements -/

#emit_formula execE := Dh.Lemmas.exec
#emit_reduced execN : TraceFormula (nameSig Dh.protocolSig) := rnFormula (toNames nodup) execE
#emit_formula forward_secrecyE := Dh.Lemmas.forward_secrecy
#emit_reduced forward_secrecyN : TraceFormula (nameSig Dh.protocolSig) :=
  rnFormula (toNames nodup) forward_secrecyE

/-- **The per-lemma check**: the engine's statement, renamed, is the statement over names. -/
private theorem execN_eq : rnFormula (toNames nodup) execE = execN := rfl
private theorem forward_secrecyN_eq :
    rnFormula (toNames nodup) forward_secrecyE = forward_secrecyN := rfl

/-- **`exec` over names iff the engine's `exec`.** -/
private theorem exec_iff : modelN.Sat execN ↔ Dh.Lemmas.exec := by
  rw [← modelN_eq, ← execN_eq]; exact names_sat_iff nodup Dh.model execE

/-- **`forward_secrecy` over names iff the engine's.** -/
private theorem forward_secrecy_iff : modelN.Holds forward_secrecyN ↔ Dh.Lemmas.forward_secrecy := by
  rw [← modelN_eq, ← forward_secrecyN_eq]; exact names_holds_iff nodup Dh.model forward_secrecyE

end Tamalean.Test.Probe.RenameCheckDH
