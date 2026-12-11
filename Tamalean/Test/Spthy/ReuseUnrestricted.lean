module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Reusing a `[reuse]` lemma in a theory without restrictions

`spthy/reuse_unrestricted.spthy` has a loop `Loop(k)` from `Start` to `Stop`, and no
restrictions.  Its security lemma `stop_started` needs the helper `loop_started` (every `Step`
comes after its `Start`), proved by induction: without it the search chases `Loop` back through `Step` until it runs out of fuel.
Tamarin reuses a `[reuse]` lemma in the proofs of the lemmas after it in every theory
(`gatherReusableLemmas`, `lib/theory/src/CloseRule.hs`), and so does `certify` here, without a
`with` clause, where a theorem of the file proves it: the helper is seeded, as
`with [ReusableLemma.ofTextbook …]` seeds it.  As in Tamarin:

* a lemma's `hide_lemma=l` leaves `l` out of the lemmas its proof reuses, `hide_lemma=ALL` every
  lemma;
* the proof of a `[sources]` lemma reuses only the `[reuse]` lemmas that are `[sources]` lemmas;
* an explicit `with` clause keeps its meaning: it lists the lemmas, and `with []` seeds none.
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/reuse_unrestricted.spthy"

namespace ReuseUnrestricted

open Tamalean.Core Tamalean.Core.Refutation.Interactive

/-- The `[reuse]` lemmas before each later lemma, as the reader lists them. -/
example : Lemmas.stop_started.reused = [Lemmas.loop_started] := rfl

-- `hide_lemma` leaves the helper out, `hide_lemma=ALL` every lemma, and a `[sources]` lemma
-- reuses no lemma that is not one too: none of them has a list.
/-- error: Unknown constant `Tamalean.Test.Spthy.ReuseUnrestricted.Lemmas.stop_started_hidden.reused` -/
#guard_msgs in #check Lemmas.stop_started_hidden.reused
/-- error: Unknown constant `Tamalean.Test.Spthy.ReuseUnrestricted.Lemmas.stop_started_all_hidden.reused` -/
#guard_msgs in #check Lemmas.stop_started_all_hidden.reused
/-- error: Unknown constant `Tamalean.Test.Spthy.ReuseUnrestricted.Lemmas.stop_sources.reused` -/
#guard_msgs in #check Lemmas.stop_sources.reused

-- **The helper is needed**: before it is proved, `certify` does not reuse it, and runs out of
-- fuel chasing `Loop` back through `Step`.
/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started := by certify

/-- The helper, by induction. -/
theorem loop_started : Lemmas.loop_started := by certify by_induction

/-- **Reused as Tamarin reuses it**: the helper is seeded without a `with` clause. -/
theorem stop_started : Lemmas.stop_started := by certify

/-- And by `certify_all_traces`. -/
theorem stop_started_all_traces : Lemmas.stop_started := by certify_all_traces

-- An explicit `with` clause keeps its meaning: `with []` seeds nothing.
/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started := by certify with []

-- A lemma that hides the helper does not get it.
/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started_hidden := by certify

/-- The explicit form, as before. -/
theorem stop_started_hidden : Lemmas.stop_started_hidden := by
  certify with [ReusableLemma.ofTextbook
    (show ModuloTheory.Holds registry.textbook _ from loop_started)]

/--
info: 'Tamalean.Test.Spthy.ReuseUnrestricted.stop_started' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stop_started

end ReuseUnrestricted

end Tamalean.Test.Spthy
