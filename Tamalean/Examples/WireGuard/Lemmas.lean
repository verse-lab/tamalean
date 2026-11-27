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

**Not yet proved, and left out.**  `certify` gives no proof of the three security lemmas yet.
Measured on 2026-11-27 on a laptop, over the refined table, with the two loop lemmas seeded
(`certify F with [loopResp, loopInit] ranked_by R`, Tamarin's `[reuse]`; `with` comes before
`ranked_by`), ranked by Tamarin's smart ranking and by the loop-breaker rule this example used before
the oracle was ported, with and without the product split and forbidden exponentiation (not yet
merged): every run of `auth_resp`, `auth_init` and `forward_secrecy` runs out of fuel at 26, 36 and
52, except `auth_init` at 52 under the rule with the split, which gives no verdict within 30
minutes.  The paths took Tamarin's goals in Tamarin's order but spent more moves on them.  Since
then a refined table's cases solve the premises of the steps the sources lemma brings, a source
case's unification with its use comes first, and the table's `exp` entry applies at a named
product, as Tamarin's source of `KU(x^y)` does (`Constraint.foundAfterDefs`).  Ranked by the
oracle, every run still runs out of fuel at 26, and at 36 and 52 every run but `auth_init` at 36
gives no verdict within 30 minutes; `forward_secrecy`'s paths end at the `KU` of a product, which
the product split (not yet merged) splits into its factors'.  With the product split and forbidden
exponentiation added, `auth_resp` proves at 36.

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
