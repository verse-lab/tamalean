module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Reusing a lemma proved under restrictions

`spthy/reuse_restricted.spthy` has a key checker whose loop `Loop(id, k, kOrig)` starts on a key
the restriction `Equality` makes an authorised one, and renews it with `f(k)`.  Its helper
`loop_authorised` (every step of the loop is on an authorised key) holds only under `Equality`
and is proved by induction; its security lemma `done_authorised` needs the helper: without it the
search chases `Loop` back through `Step` until it runs out of fuel.  In Tamarin the helper is a
`[reuse]` lemma, which its proof of `done_authorised` uses over the same traces.

Before, a lemma proved under restrictions (`ModuloTheory.HoldsUnder`) had no `ReusableLemma`
constructor, so `done_authorised` was out of reach.  Here:

* `certify` reuses the `[reuse]` lemmas a theory with restrictions lists before a lemma
  (`Lemmas.done_authorised.reused`) where a theorem of the file proves them, as Tamarin does: the
  helper's formula is added to the lemma's restrictions, which the kernel checks contain the
  helper's (`ModuloTheory.HoldsUnder.reuse`).  Before the helper is proved, it is not reused,
  with a note, and the search runs out of fuel;
* `certify with [ReusableLemma.ofFullAttackerUnder h]` reuses it explicitly, next to a lemma
  proved without restrictions (`ReusableLemma.ofFullAttacker`), which stays reusable;
* an exists-trace lemma and the negation of a lemma, proved by a trace, take it too: the kernel
  checks that the trace satisfies the helper as well;
* a goal whose restrictions do not contain the helper's is refused with the restriction it lacks,
  and the step tactics, which act on a refutation already entered, refuse the helper.
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/reuse_restricted.spthy"

namespace ReuseRestricted

open Tamalean.Core Tamalean.Core.Refutation.Interactive

example : restrictions = [Restrictions.Equality, Restrictions.OnlyOnce] := rfl

/-- The `[reuse]` lemmas before each later lemma, as the reader lists them. -/
example : Lemmas.done_authorised.reused = [Lemmas.loop_authorised] := rfl
example : Lemmas.no_done.reused = [Lemmas.loop_authorised] := rfl

-- **The helper is needed**: before it is proved, `certify` does not reuse it, and runs out of
-- fuel chasing `Loop` back through `Step`.
/--
info: certify: the `[reuse]` lemma `Tamalean.Test.Spthy.ReuseRestricted.Lemmas.loop_authorised` is not reused: no theorem of this file proves it
---
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase Loop 1`
-/
#guard_msgs (substring := true) in
example : Lemmas.done_authorised := by certify

/-- The helper, by induction, under `Equality`. -/
theorem loop_authorised : Lemmas.loop_authorised := by certify by_induction

/-- It is false without the restriction: the checker starts on any key the attacker sends. -/
theorem loop_authorised_unrestricted :
    ¬ tamarinProperty All id k kOrig #i. Loop(id, k, kOrig) @ #i ==>
      Ex #j. Auth(kOrig) @ #j & #j < #i := by
  certify

/-- **Reused as Tamarin reuses it**: the helper is added to the lemma's restrictions. -/
theorem done_authorised : Lemmas.done_authorised := by certify

-- An empty `with` clause reuses nothing, and the search runs out of fuel again.
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
example : Lemmas.done_authorised := by certify with []

/-- A lemma proved without restrictions, against the full attacker. -/
theorem start_authorised :
    tamarinProperty All id k #i. Start(id, k) @ #i ==> Ex a #j. Auth(a) @ #j := by
  certify

/-- **Explicitly**: the helper by `ofFullAttackerUnder`, next to a lemma without restrictions by
`ofFullAttacker`, which is seeded as before. -/
theorem done_authorised_with : Lemmas.done_authorised := by
  certify with [ReusableLemma.ofFullAttackerUnder loop_authorised,
    ReusableLemma.ofFullAttacker (show ModuloTheory.Holds registry.withDestructorConstructions _
      from start_authorised)]

/-- Over every trace too. -/
theorem done_authorised_every_trace : Lemmas.done_authorised := by certify_all_traces

/-- **An exists-trace lemma**, by a trace that satisfies the helper too. -/
theorem done_reached : Lemmas.done_reached := by certify

/-- **The negation of a lemma**, by such a trace. -/
theorem no_done : ¬ Lemmas.no_done := by certify

-- **The helper's restrictions must be among the goal's**: under `OnlyOnce` alone, `Equality` is
-- missing.
/--
error: certify: the lemma
  loop_authorised
is proved under the restriction
  Restrictions.Equality
(1 of its 2), which is not among this goal's restrictions
  [Restrictions.OnlyOnce]
It holds only on the traces its restrictions admit, and this goal ranges over traces that restriction need not admit, so it is not reused here.
-/
#guard_msgs in
example : ModuloTheory.HoldsUnder registry.withDestructorConstructions [Restrictions.OnlyOnce]
    (tamarinFormula All id k kOrig #i. Done(id, k, kOrig) @ #i ==> Ex #j. Auth(kOrig) @ #j) := by
  certify with [ReusableLemma.ofFullAttackerUnder loop_authorised]

-- **A refutation already entered cannot take it**: it holds only on the traces its restrictions
-- admit.
/--
error: reuse: the lemma
  loop_authorised
is proved under restrictions, and holds only on the traces they admit: `certify … with` reuses it on a statement under restrictions that contain its own, by adding it to them, and a refutation already entered cannot take it.
-/
#guard_msgs in
example : Lemmas.done_authorised := by
  refute_enter
  reuse [ReusableLemma.ofFullAttackerUnder loop_authorised]

/--
info: 'Tamalean.Test.Spthy.ReuseRestricted.done_authorised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms done_authorised

end ReuseRestricted

end Tamalean.Test.Spthy
