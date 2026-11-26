module

public import Tamalean.Examples.WireGuard.Sources
meta import Tamalean.Examples.WireGuard.Sources

/-!
# The other lemmas of `wireguard.spthy`

Each theorem below is a lemma of the file, as the reader states it (`WireGuard.Lemmas`): against
the full attacker and modulo every equation of the file.  `certify` proves it over the model's
table refined by `sources` (`Sources.lean`), ranked by the model's oracle (`Oracle.lean`), as
Tamarin runs the model: the oracle ranks none of these lemmas' goals, so the order is Tamarin's
smart ranking.  In the search's own order `first_message_exec` gives no verdict within 30
minutes.

**Not yet proved, and left out.**  `certify` gives no proof of the three security lemmas yet,
over the refined table (2026-11-26, on a laptop, ranked by Tamarin's smart ranking in which a
loop breaker waited only for the messages its own step receives, the order this example used
before the oracle was ported):

* `auth_resp`: no verdict within 30 minutes at the fuel 26;
* `auth_init`: out of fuel at 26 (after 3 minutes, with 82 other open leaves) and at 36 (after
  25 minutes, with 701);
* `forward_secrecy`: out of fuel at 26, 36 and 52, within a minute each, and no verdict within
  20 minutes at 104; out of fuel at 26 also with the two loop lemmas seeded
  (`certify … with [...]`, Tamarin's `[reuse]`).  At 26 the path ends at the attacker's knowledge
  of a product of exponents, `KU(~a * ~b * inv(~c))`, which no source explains.

Tamarin proves them in 89, 108 and 670 steps.
-/

@[expose] public section

namespace Tamalean.Examples.WireGuard.Proofs

open Tamalean.Core Tamalean.Examples.WireGuard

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

/-- **`lemma first_message_exec`**: the transport phase can start, the responder receiving the
initiator's first message, with neither party corrupted.  `certify` builds the trace from a leaf
of its search, and the kernel checks it. -/
theorem first_message_exec : Lemmas.first_message_exec := by
  certify 26 ranked_by oracle

end Tamalean.Examples.WireGuard.Proofs
