module

public import Tamalean.Examples.Native.WireGuardAdditive.Oracle
meta import Tamalean.Examples.Native.WireGuardAdditive.Oracle

/-!
# The lemmas of WireGuard over additive Diffie–Hellman that `certify` proves

Each theorem below is a lemma of `wireguard_additive.spthy`, as the reader states it
(`WireGuard.Lemmas`): against the textbook attacker and modulo every equation of the file.
`certify` proves it as it proves the same lemma of WireGuard
(`Examples/Native/WireGuard/Lemmas.lean`): by Tamarin's induction, at WireGuard's fuel, ranked by
WireGuard's oracle (`Oracle.lean`), over the model's raw tables, which the frontend registers.
The kernel checks the plans.

These are the two loop lemmas.  The model's other lemmas are not proved here: the sources lemma
and the security lemmas run out of fuel at WireGuard's fuel, and `first_message_exec`'s search
for a trace does too.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.Native.WireGuardAdditive.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Native.WireGuardAdditive.WireGuard

/-- **`lemma loop_induction_resp [use_induction, reuse]`**: a responder's step of the transport
loop comes after the responder received the first transport message of its session.  By Tamarin's
induction, as the attribute asks (`certify by_induction`). -/
theorem loop_induction_resp : Lemmas.loop_induction_resp := by
  certify by_induction 26 ranked_by oracle

/-- **`lemma loop_induction_init [use_induction, reuse]`**: an initiator's step of the transport
loop comes after the initiator sent the first transport message of its session.  By Tamarin's
induction, as the attribute asks (`certify by_induction`). -/
theorem loop_induction_init : Lemmas.loop_induction_init := by
  certify by_induction 26 ranked_by oracle

end Tamalean.Examples.Native.WireGuardAdditive.Proofs
