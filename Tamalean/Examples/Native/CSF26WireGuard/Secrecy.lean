module

public import Tamalean.Examples.Native.CSF26WireGuard.Model
meta import Tamalean.Examples.Native.CSF26WireGuard.Model

/-! The two secrecy lemmas of `wireguard_csf26.spthy`, by `certify`, reusing no lemma, as in the
version the extension proved (scratch). -/

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.CSF26WireGuard.WireGuard

example : Lemmas.key_secrecy.reused = [] ∧ Lemmas.identity_hiding.reused = [] := ⟨rfl, rfl⟩

theorem key_secrecy : Lemmas.key_secrecy := by
  certify 26

theorem identity_hiding : Lemmas.identity_hiding := by
  certify 26

end Tamalean.Examples.Native.CSF26WireGuard.Proofs
