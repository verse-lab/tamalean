module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Reusing a lemma proved under restrictions

`spthy/reuse_restricted.spthy` has a key checker whose loop `Loop(id, k, kOrig)` starts on a key
the restriction `Equality` makes an authorised one, and renews it with `f(k)`.  Its helper
`loop_authorised` (every step of the loop is on an authorised key) holds only under `Equality`
and is proved by induction; its security lemma `done_authorised` needs the helper: without it the
search chases `Loop` back through `Step` until it runs out of fuel.  In Tamarin the helper is a
`[reuse]` lemma, which its proof of `done_authorised` uses over the same traces.

Through the model's bridge the helper is its formula under the restrictions, over the registry's
normalized traces (`(ψ.restricted restrictions).Holds registry`).  Here:

* `certify with Lemmas.done_authorised.reused` reuses the `[reuse]` lemmas Tamarin reuses in the
  proof of `done_authorised`, each taken with the theorem that proves it: the helper's formula is
  added to the lemma's restrictions, which the kernel checks contain the helper's
  (`TraceFormula.Holds.reuse_restricted`).  Before the helper is proved, the clause is an error that
  names it.  Without a `with` clause nothing is reused, and the search runs out of fuel;
* `certify with [ReusableLemma.ofHoldsRestricted h]` reuses it explicitly, next to a lemma
  proved without restrictions (`ReusableLemma.ofHolds`), which stays reusable;
* an exists-trace lemma and the negation of a lemma, proved by a trace, take it too: the kernel
  checks that the trace satisfies the helper as well;
* a goal whose restrictions do not contain the helper's is refused with the restriction it lacks,
  and the step tactics, which act on a refutation already entered, refuse the helper.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/reuse_restricted.spthy"

namespace ReuseRestricted

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

example : restrictions = [Restrictions.Equality, Restrictions.OnlyOnce] := rfl

/-- The `[reuse]` lemmas before each lemma, as the reader lists them. -/
example : Lemmas.loop_authorised.reused = [] := rfl
example : Lemmas.done_authorised.reused = [Lemmas.loop_authorised] := rfl
example : Lemmas.done_reached.reused = [Lemmas.loop_authorised] := rfl
example : Lemmas.no_done.reused = [Lemmas.loop_authorised] := rfl

-- **Before the helper is proved**, the list is an error that names it.
/--
error: with: no theorem proves the statement
  Lemmas.loop_authorised
which the clause lists: prove it above this proof.
-/
#guard_msgs in
example : Lemmas.done_authorised := by certify with Lemmas.done_authorised.reused

/-- The helper, by induction, under `Equality`. -/
theorem loop_authorised : Lemmas.loop_authorised := by certify by_induction

/-- The helper under the restrictions over the registry's normalized traces, by the model's
bridge: the statement `ReusableLemma.ofHoldsRestricted` takes. -/
theorem loop_authorised_under :
    TraceFormula.Holds registry (TraceFormula.restricted restrictions
      (tamarinFormula All id k kOrig #i. Loop(id, k, kOrig) @ #i ==>
        Ex #j. Auth(kOrig) @ #j & #j < #i)) :=
  (model_holds_iff (by decide +kernel) (by decide +kernel)).mp loop_authorised

-- **The helper is needed, and only a `with` clause reuses it**: without one, `certify` runs out
-- of fuel chasing `Loop` back through `Step`.
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase Loop #27`
-/
#guard_msgs (substring := true) in
example : Lemmas.done_authorised := by certify

/-- It is false without the restriction: the checker starts on any key the attacker sends. -/
theorem loop_authorised_unrestricted :
    ¬ TraceFormula.Holds registry
      (tamarinFormula All id k kOrig #i. Loop(id, k, kOrig) @ #i ==>
        Ex #j. Auth(kOrig) @ #j & #j < #i) := by
  certify

/-- **Reused as Tamarin reuses it**: the helper is added to the lemma's restrictions. -/
theorem done_authorised : Lemmas.done_authorised := by
  certify with Lemmas.done_authorised.reused

-- An empty `with` clause reuses nothing, and the search runs out of fuel again.
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps
-/
#guard_msgs (substring := true) in
example : Lemmas.done_authorised := by certify with []

/-- A lemma proved without restrictions, over the registry's normalized traces. -/
theorem start_authorised :
    TraceFormula.Holds registry
      (tamarinFormula All id k #i. Start(id, k) @ #i ==> Ex a #j. Auth(a) @ #j) := by
  certify

/-- **Explicitly**: the helper by `ofHoldsRestricted`, next to a lemma without restrictions by
`ofHolds`, which is seeded as before. -/
theorem done_authorised_with : Lemmas.done_authorised := by
  certify with [ReusableLemma.ofHoldsRestricted loop_authorised_under,
    ReusableLemma.ofHolds start_authorised]

/-- Over every trace too. -/
theorem done_authorised_every_trace : Lemmas.done_authorised := by
  certify_all_traces with Lemmas.done_authorised.reused

/-- **An exists-trace lemma**, by a trace that satisfies the helper too. -/
theorem done_reached : Lemmas.done_reached := by certify with Lemmas.done_reached.reused

/-- **The negation of a lemma**, by such a trace. -/
theorem no_done : ¬ Lemmas.no_done := by certify with Lemmas.no_done.reused

-- **The helper's restrictions must be among the goal's**: under `OnlyOnce` alone, `Equality` is
-- missing.
/--
error: certify: the lemma
  loop_authorised_under
is proved under the restriction
  Restrictions.Equality
(1 of its 2), which is not among this goal's restrictions
  [Restrictions.OnlyOnce]
It holds only on the traces its restrictions admit, and this goal ranges over traces that restriction need not admit, so it is not reused here.
-/
#guard_msgs in
example : TraceFormula.Holds registry (TraceFormula.restricted [Restrictions.OnlyOnce]
    (tamarinFormula All id k kOrig #i. Done(id, k, kOrig) @ #i ==> Ex #j. Auth(kOrig) @ #j)) := by
  certify with [ReusableLemma.ofHoldsRestricted loop_authorised_under]

-- **A refutation already entered cannot take it**: it holds only on the traces its restrictions
-- admit.
/--
error: reuse: the lemma
  loop_authorised_under
is proved under restrictions, and holds only on the traces they admit: `certify … with` reuses it on a statement under restrictions that contain its own, by adding it to them, and a refutation already entered cannot take it.
-/
#guard_msgs in
example : Lemmas.done_authorised := by
  refute_enter
  reuse [ReusableLemma.ofHoldsRestricted loop_authorised_under]

/--
info: 'Tamalean.Test.Spthy.ReuseRestricted.done_authorised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms done_authorised

end ReuseRestricted

end Tamalean.Test.Spthy
