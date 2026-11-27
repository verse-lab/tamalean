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

The security lemma `auth_resp` takes the two loop lemmas seeded, as Tamarin reuses its
`[reuse]` lemmas: `certify 36 with [loopResp, loopInit] ranked_by oracle` (`with` comes before
`ranked_by`).  It proves only with three changes that came after the loop lemmas: the product
split, the table's `exp` entry at a named product (`Constraint.foundAfterDefs`) and the
forbidden exponentiation.  Before them (measured on 2026-11-27 on a laptop), every run of the
three security lemmas ran out of fuel at 26, 36 and 52 or gave no verdict within 30 minutes,
ranked by the oracle, by Tamarin's smart ranking or by the loop-breaker rule this example used
before the oracle was ported.

**Not yet proved, and left out.**  `certify` gives no proof of `auth_init` and
`forward_secrecy` yet.  Measured on 2026-11-28 on a laptop, with the settings of `auth_resp`:
`auth_init` runs out of fuel at 36 and at 52, and `forward_secrecy` runs out of fuel at 36 and
gives no verdict within 30 minutes at 52.  The paths take Tamarin's goals in Tamarin's order,
and three things make them longer.  Four of the twelve cases of the refined table's entry for
`KU(~x)` keep the formulas of the sources lemma, which the search instantiates and splits again,
where Tamarin's refined sources keep none: every failing path of `auth_init` leaves Tamarin's
proof there.  The `KU` of an exponentiation of a message variable that is not split yet is
ranked as an open goal, where Tamarin's rule modulo AC has a variable and no goal: most failing
paths of `forward_secrecy` leave Tamarin's proof there.  And on the paths of `forward_secrecy`
that stay on Tamarin's goals, the search makes about 2.4 moves for each of them, so that its
deepest branch, of 25 of Tamarin's goals, would need a fuel of some 56 to 60.

Tamarin proves the three security lemmas in 89, 108 and 670 steps.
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

/-- `loop_induction_resp`, ready to be seeded, as Tamarin reuses it in the lemmas after it
(`[reuse]`). -/
def loopResp : ReusableLemma registry := ReusableLemma.ofFullAttacker
  (show ModuloTheory.Holds registry.withDestructorConstructions _ from loop_induction_resp)

/-- `loop_induction_init`, ready to be seeded, as Tamarin reuses it in the lemmas after it
(`[reuse]`). -/
def loopInit : ReusableLemma registry := ReusableLemma.ofFullAttacker
  (show ModuloTheory.Holds registry.withDestructorConstructions _ from loop_induction_init)

/-- **`lemma auth_resp`**: a responder that receives the first transport message of a session,
and commits to its keys, agrees with an initiator that sent that message before, on both
parties and both keys, unless one of the two parties is corrupted.  `certify` proves it at the
fuel 36, with the two loop lemmas seeded (`loopResp`, `loopInit`), as Tamarin reuses them, and
ranked by the model's oracle. -/
theorem auth_resp : Lemmas.auth_resp := by
  certify 36 with [loopResp, loopInit] ranked_by oracle

end Tamalean.Examples.WireGuard.Proofs
