module

public import Tamalean.Examples.Native.WireGuardAdditive.Oracle
meta import Tamalean.Examples.Native.WireGuardAdditive.Oracle

/-!
# Four of the five step cases of `sources`, one theorem each

`sources` is proved as WireGuard's is (`Examples/Native/WireGuard/Sources.lean`): by Tamarin's
induction, with WireGuard's oracle, at the fuel 35.  Here each step case is a theorem of its own
(`step_case k of L`), entered by `refute_enter`: two of them are proved by hand, and a declaration
has one heartbeat budget, which they exceed together.

* Step cases 1 (`InFormat1`) and 3 (`InFormat4`): `certify_leaf 35`.
* Step cases 4 (`AlreadyKnownSIDR`) and 5 (`AlreadyKnownSIDI`): the session identifier traced back
  through the states of the session that received it (`origin`, `chase`), and the leaves closed
  by `certify_leaf 35`.  From the step case itself the search runs out of fuel: the oracle ranks
  the attacker's knowledge of the received `format4` message first, and the search follows
  deconstructions of a public key from there.

Step case 2 (`InFormat2`) waits, and with it `sources` itself (`step_cases`), for two moves the
search does not make yet: cancelling a common factor of a product of exponents
(`mult(~a, ~b) = mult(~b, ?x)` gives `?x = ~a`), and refusing a deconstruction of a sum that reads
a public key `'g'^~k` the attacker received.  Without them its search runs out of fuel.

The oracle ranks the goals of the lemma `sources` only, so the theorems of its step cases rank as
`sources` does (`Heuristic.forLemma`).  The kernel checks the plans.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.WireGuardAdditive.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation
  Tamalean.Examples.Native.WireGuardAdditive.WireGuard

/-- WireGuard's oracle, for the lemma `sources`. -/
local instance : DefaultHeuristic registry := ⟨oracle.forLemma "sources"⟩

/-- **Step case 1 of `lemma sources`**: a received `format1` message. -/
theorem sources_step_1 : step_case 1 of Lemmas.sources := by
  refute_enter
  certify_leaf 35

/-- **Step case 3 of `lemma sources`**: a received `format4` message. -/
theorem sources_step_3 : step_case 3 of Lemmas.sources := by
  refute_enter
  certify_leaf 35

/-- **Step case 4 of `lemma sources`**: a responder's session identifier the initiator takes as
known, which the initiator received in the responder's `format2` message. -/
theorem sources_step_4 : step_case 4 of Lemmas.sources := by
  refute_enter
  origin AlreadyKnownSIDR
  all_goals chase St_Init_3
  any_goals chase St_Init_2
  all_goals certify_leaf 35

/-- **Step case 5 of `lemma sources`**: an initiator's session identifier the responder takes as
known, which the responder received in the initiator's `format1` message. -/
theorem sources_step_5 : step_case 5 of Lemmas.sources := by
  refute_enter
  origin AlreadyKnownSIDI
  all_goals chase St_Resp_3
  any_goals chase St_Resp_2
  any_goals chase St_Resp_1
  all_goals certify_leaf 35

end Tamalean.Examples.Native.WireGuardAdditive.Proofs
