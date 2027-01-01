module

public import Tamalean.Examples.Native.CSF26WireGuard.Model
meta import Tamalean.Examples.Native.CSF26WireGuard.Model

/-! The lemmas of `wireguard_csf26.spthy` that `certify` proves, one at a time (scratch).  Neither
reuses a lemma: the two disagreement lemmas, which the file lists as `[reuse]` before them, are
not proved. -/

open Tamalean.Spec

set_option Elab.async false

namespace Tamalean.Examples.Native.CSF26WireGuard.Proved

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.CSF26WireGuard.WireGuard

theorem UKS_resistance : Lemmas.UKS_resistance := by
  certify 26

theorem session_uniqueness : Lemmas.session_uniqueness := by
  certify 40

/-- As Tamarin proves it, by induction. -/
theorem session_uniqueness_by_induction : Lemmas.session_uniqueness := by
  certify by_induction 40

end Tamalean.Examples.Native.CSF26WireGuard.Proved
