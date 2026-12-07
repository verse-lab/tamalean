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

The security lemmas `auth_resp` and `auth_init` take the two loop lemmas seeded, as Tamarin
reuses its `[reuse]` lemmas: `certify 36 with [loopResp, loopInit] ranked_by oracle` (`with`
comes before `ranked_by`).  Both prove only with changes that came after the loop lemmas.
`auth_resp` needs the product split, the table's `exp` entry at a named product
(`Constraint.foundAfterDefs`) and the forbidden exponentiation.  `auth_init` needs the
refined table's cases to keep the atoms of the sources lemma and none of its formulas
(`SourceEntry.unseed`), as Tamarin's refined sources do: before, four cases of the entry for
`KU(~x)` kept the sources lemma's formulas, which the search instantiated and split again, and
every failing path of `auth_init` left Tamarin's proof there.  Before these changes (measured on
2026-11-27 on a laptop), every run of the three security lemmas ran out of fuel at 26, 36 and 52
or gave no verdict within 30 minutes, ranked by the oracle, by Tamarin's smart ranking or by the
loop-breaker rule this example used before the oracle was ported.  The kernel checks each plan
in pieces (`tamalean.kernelPieceNodes`).

**Not yet proved, and left out.**  `certify` gives no proof of `forward_secrecy` yet: its search
makes moves that Tamarin's proof does not make, and the work under way removes them.

Tamarin proves the three security lemmas in 89, 108 and 670 steps; `certify`'s plans of
`auth_resp` and `auth_init` have 576 and 528 nodes.  A step of the search costs one unit of fuel,
the unification of its own equations included, so 25 and 26 would do for them; the fuel stays at
36, which gives the same plans.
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

/-- **`lemma auth_init`**: an initiator that receives the responder's handshake message, and
commits to its keys, agrees with a responder that sent that message before, on both parties and
both keys, unless one of the two parties is corrupted.  `certify` proves it at the fuel 36, with
the two loop lemmas seeded (`loopResp`, `loopInit`), as Tamarin reuses them, and ranked by the
model's oracle. -/
theorem auth_init : Lemmas.auth_init := by
  certify 36 with [loopResp, loopInit] ranked_by oracle

end Tamalean.Examples.WireGuard.Proofs
