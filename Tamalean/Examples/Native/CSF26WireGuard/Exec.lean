module

public import Tamalean.Examples.Native.CSF26WireGuard.Model
meta import Tamalean.Examples.Native.CSF26WireGuard.Model

/-! The two exists-trace lemmas of `wireguard_csf26.spthy`, by `certify` (scratch). -/

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.CSF26WireGuard.WireGuard

theorem exists_session : Lemmas.exists_session := by
  certify 26

theorem exists_two_sessions : Lemmas.exists_two_sessions := by
  certify 26

end Tamalean.Examples.Native.CSF26WireGuard.Proofs
