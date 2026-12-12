module

public import Tamalean.Examples.Native.WireGuard.Sources
meta import Tamalean.Examples.Native.WireGuard.Sources

/-!
# The other lemmas of `wireguard.spthy`

Each theorem below is a lemma of the file, as the reader states it (`WireGuard.Lemmas`): against
the textbook attacker and modulo every equation of the file.  `certify` proves it over the model's
table refined by `sources` (`Sources.lean`), ranked by the model's oracle (`Oracle.lean`), as
Tamarin runs the model: the oracle ranks none of these lemmas' goals, so the order is Tamarin's
smart ranking, but that the premises Tamarin's precomputed sources would already have solved come
first, as in every ranking with an oracle (`TamarinRanking.premiseSourced`); the plans are the
smart ranking's.  In the search's own order `first_message_exec` gives no verdict within 30
minutes.

The security lemmas `auth_resp`, `auth_init` and `forward_secrecy` take the two loop lemmas
seeded, as Tamarin reuses its `[reuse]` lemmas: `certify 36 with Lemmas.auth_resp.reused
ranked_by oracle` (`with` comes before `ranked_by`), the list the reader emits of the `[reuse]`
lemmas before the lemma, `loop_induction_resp` and `loop_induction_init`, each taken with the
theorem that proves it; and the fuel 46 for `forward_secrecy`, the least at which its search finds
a plan.  `auth_resp` needs the product split, the table's `exp` entry at a
named product (`Constraint.foundAfterDefs`) and the forbidden exponentiation.  `auth_init` needs
the refined table's cases to keep the atoms of the sources lemma and none of its formulas
(`SourceEntry.unseed`), as Tamarin's refined sources do: a case that kept the sources lemma's
formulas would have the search instantiate and split them again.

**Compiled code checks the proofs** (`set_option tamalean.check "native"`, for the whole file, as
in `Sources.lean`).  The kernel's check of `forward_secrecy`'s plan alone takes about an hour and
8 GB on a laptop, too long for CI.  So compiled code checks every plan here, and the trace of
`first_message_exec`: the search is the one the kernel mode runs, its plan is not settled, and the
proof is the same soundness theorem, applied to the checker's result that compiled code computes.
Each theorem rests on Lean's compiler besides the kernel, through the axiom `native_decide` adds
for each check, which `#print axioms` lists.  That is why the example is under
`Tamalean/Examples/Native/`, the folder of every proof that rests on the compiler, whose
declarations alone the axiom gate lets depend on such axioms (`scripts/guards/AxiomGate.lean`).
`forward_secrecy`'s plan has about 25,000 nodes, which compiled code takes in as some 2,000
definitions of bounded depth (`cutDeep`).

Tamarin proves the three security lemmas in 89, 108 and 670 steps; `certify`'s plans of
`auth_resp` and `auth_init`, settled as the kernel mode settles them, have 576 and 528 nodes.  A
step of the search costs one unit of fuel, the unification of its own equations included, so 25
and 26 would do for them; the fuel stays at 36, which gives the same plans.
-/

open Tamalean.Spec

-- every proof of the file is checked by compiled code (module documentation)
set_option tamalean.check "native"

@[expose] public section

namespace Tamalean.Examples.Native.WireGuard.Proofs

open Tamalean.Core Tamalean.Examples.Native.WireGuard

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
of its search, and compiled code checks it. -/
theorem first_message_exec : Lemmas.first_message_exec := by
  certify 26 ranked_by oracle

/-- `loop_induction_resp`, ready to be seeded, as Tamarin reuses it in the lemmas after it
(`[reuse]`). -/
def loopResp : ReusableLemma registry := ReusableLemma.ofTextbook
  (show ModuloTheory.Holds registry.textbook _ from loop_induction_resp)

/-- `loop_induction_init`, ready to be seeded, as Tamarin reuses it in the lemmas after it
(`[reuse]`). -/
def loopInit : ReusableLemma registry := ReusableLemma.ofTextbook
  (show ModuloTheory.Holds registry.textbook _ from loop_induction_init)

/-- The lemmas the three security lemmas reuse, as the reader lists them: the two loop lemmas, in
the order of the file. -/
example : Lemmas.auth_resp.reused = [Lemmas.loop_induction_resp, Lemmas.loop_induction_init] ∧
    Lemmas.auth_init.reused = [Lemmas.loop_induction_resp, Lemmas.loop_induction_init] ∧
    Lemmas.forward_secrecy.reused = [Lemmas.loop_induction_resp, Lemmas.loop_induction_init] :=
  ⟨rfl, rfl, rfl⟩

/-- **`lemma auth_resp`**: a responder that receives the first transport message of a session,
and commits to its keys, agrees with an initiator that sent that message before, on both
parties and both keys, unless one of the two parties is corrupted.  `certify` proves it at the
fuel 36, with the two loop lemmas seeded (`Lemmas.auth_resp.reused`), as Tamarin reuses them, and
ranked by the model's oracle. -/
theorem auth_resp : Lemmas.auth_resp := by
  certify 36 with Lemmas.auth_resp.reused ranked_by oracle

/-- **`lemma auth_init`**: an initiator that receives the responder's handshake message, and
commits to its keys, agrees with a responder that sent that message before, on both parties and
both keys, unless one of the two parties is corrupted.  `certify` proves it at the fuel 36, with
the two loop lemmas seeded (`Lemmas.auth_init.reused`), as Tamarin reuses them, and ranked by the
model's oracle. -/
theorem auth_init : Lemmas.auth_init := by
  certify 36 with Lemmas.auth_init.reused ranked_by oracle

/-- **`lemma forward_secrecy`**: a message `m` that a party marks as secret between `a` and `b`
is never known to the attacker, unless `a` or `b` was corrupted before the mark.  `certify`
proves it at the fuel 46, the least that works, with the two loop lemmas seeded
(`Lemmas.forward_secrecy.reused`), as Tamarin reuses them, and ranked by the model's oracle. -/
theorem forward_secrecy : Lemmas.forward_secrecy := by
  certify 46 with Lemmas.forward_secrecy.reused ranked_by oracle

end Tamalean.Examples.Native.WireGuard.Proofs
