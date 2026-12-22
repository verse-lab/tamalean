module

public import Tamalean.Examples.Native.WireGuardAdditive.Oracle
meta import Tamalean.Examples.Native.WireGuardAdditive.Oracle

/-!
# The loop lemmas of WireGuard over additive Diffie–Hellman

The two `[use_induction, reuse]` lemmas of `wireguard_additive.spthy`, each by Tamarin's
induction (`certify by_induction`), at WireGuard's fuel 26, ranked by WireGuard's oracle, as in
`Examples/Native/WireGuard/Lemmas.lean`.  The kernel checks the plans (the default check mode).
The plans of each lemma's two step cases have 26 and 24 nodes, against 34 and 32 over
Diffie–Hellman.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.Native.WireGuardAdditive.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.WireGuardAdditive.WireGuard

/-- **`lemma loop_induction_resp [use_induction, reuse]`**: a responder's step of the transport
loop comes after the responder received the first transport message of its session. -/
theorem loop_induction_resp : Lemmas.loop_induction_resp := by
  certify by_induction 26 ranked_by oracle

/-- **`lemma loop_induction_init [use_induction, reuse]`**: an initiator's step of the transport
loop comes after the initiator sent the first transport message of its session. -/
theorem loop_induction_init : Lemmas.loop_induction_init := by
  certify by_induction 26 ranked_by oracle

end Tamalean.Examples.Native.WireGuardAdditive.Proofs
