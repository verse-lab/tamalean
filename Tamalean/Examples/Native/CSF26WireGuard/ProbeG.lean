module

public import Tamalean.Examples.Native.CSF26WireGuard.ModelG
meta import Tamalean.Examples.Native.CSF26WireGuard.ModelG

/-! Every lemma of `wireguard_csf26.spthy` by `certify` at one fuel, reusing no lemma, on the model with received keys `'g'^e` (scratch). -/

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard.ProbeG

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.CSF26WireGuard.G.WireGuard

theorem exists_session : Lemmas.exists_session := by
  certify 40

theorem exists_two_sessions : Lemmas.exists_two_sessions := by
  certify 40

theorem key_secrecy : Lemmas.key_secrecy := by
  certify 40

theorem identity_hiding : Lemmas.identity_hiding := by
  certify 40

theorem I_disagreement :
    Lemmas.I_disagreement_implies_Sr_or_SiEi_compromise_and_PSK_compromise := by
  certify 40

theorem R_disagreement :
    Lemmas.R_disagreement_implies_Si_or_SrEr_compromise_and_PSK_compromise := by
  certify 40

theorem UKS_resistance : Lemmas.UKS_resistance := by
  certify 40

theorem session_uniqueness : Lemmas.session_uniqueness := by
  certify 40

theorem session_uniqueness' : Lemmas.session_uniqueness := by
  certify by_induction 40

end Tamalean.Examples.Native.CSF26WireGuard.ProbeG
