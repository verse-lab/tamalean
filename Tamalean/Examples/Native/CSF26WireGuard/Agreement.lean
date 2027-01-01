module

public import Tamalean.Examples.Native.CSF26WireGuard.Model
meta import Tamalean.Examples.Native.CSF26WireGuard.Model

/-! The two disagreement lemmas, `UKS_resistance` and `session_uniqueness` of
`wireguard_csf26.spthy`, by `certify`, each with the `[reuse]` lemmas before it (scratch). -/

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.CSF26WireGuard.WireGuard

theorem I_disagreement :
    Lemmas.I_disagreement_implies_Sr_or_SiEi_compromise_and_PSK_compromise := by
  certify 26

theorem R_disagreement :
    Lemmas.R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise := by
  certify 26 with Lemmas.R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise.reused

theorem UKS_resistance : Lemmas.UKS_resistance := by
  certify 26 with Lemmas.UKS_resistance.reused

theorem session_uniqueness : Lemmas.session_uniqueness := by
  certify 26 with Lemmas.session_uniqueness.reused

end Tamalean.Examples.Native.CSF26WireGuard.Proofs
