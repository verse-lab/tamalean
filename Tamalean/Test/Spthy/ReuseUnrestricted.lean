module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Reusing a `[reuse]` lemma through its `with` clause

`spthy/reuse_unrestricted.spthy` has a loop `Loop(k)` from `Start` to `Stop`, and no
restrictions.  Its security lemma `stop_started` needs the helper `loop_started` (every `Step`
comes after its `Start`), proved by induction: without it the search chases `Loop` back through
`Step` until it runs out of fuel.  Tamarin reuses a `[reuse]` lemma in the proofs of the lemmas
after it (`gatherReusableLemmas`, `lib/theory/src/CloseRule.hs`).  Here a proof reuses exactly
the lemmas of its `with` clause, and the reader lists Tamarin's choice for each lemma `l` as
`Lemmas.l.reused`, which the clause takes as it is:

* without a `with` clause nothing is reused, even once the helper is proved;
* `certify with Lemmas.l.reused` and `certify_all_traces with Lemmas.l.reused` seed the helper,
  taken with the theorem that proves it; before that theorem, the clause is an error that names
  the statement;
* as in Tamarin, a lemma's `hide_lemma=l` leaves `l` out of its list, `hide_lemma=ALL` every
  lemma, and the list of a `[sources]` lemma has only `[sources]` lemmas; a lemma with no
  `[reuse]` lemma before it has the empty list;
* a list of statements joins a list of reusable lemmas by `++`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/reuse_unrestricted.spthy"

namespace ReuseUnrestricted

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

/-! The lists, as the reader emits them: `hide_lemma=loop_started`, `hide_lemma=ALL` and
`[sources]` leave the helper out, and the `[sources]` helper is reused by the `[sources]` lemma
after it and by the last lemma. -/
example : Lemmas.loop_started.reused = [] := rfl
example : Lemmas.stop_started.reused = [Lemmas.loop_started] := rfl
example : Lemmas.stop_started_hidden.reused = [] := rfl
example : Lemmas.stop_started_all_hidden.reused = [] := rfl
example : Lemmas.stop_sources.reused = [] := rfl
example : Lemmas.loop_started_sources.reused = [] := rfl
example : Lemmas.stop_sources_after.reused = [Lemmas.loop_started_sources] := rfl
example : Lemmas.stop_last.reused = [Lemmas.loop_started, Lemmas.loop_started_sources] := rfl

-- **Before the helper is proved**, the list is an error that names it.
/--
error: with: no theorem proves the statement
  Lemmas.loop_started
which the clause lists: prove it above this proof.
-/
#guard_msgs in
example : Lemmas.stop_started := by certify with Lemmas.stop_started.reused

/-- The helper, by induction. -/
theorem loop_started : Lemmas.loop_started := by certify by_induction with Lemmas.loop_started.reused

-- **Without a `with` clause nothing is reused**: the search runs out of fuel chasing `Loop` back
-- through `Step`, the helper proved or not.
/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started := by certify

/-- **Reused as Tamarin reuses it**: the helper is seeded. -/
theorem stop_started : Lemmas.stop_started := by certify with Lemmas.stop_started.reused

/-- And by `certify_all_traces`. -/
theorem stop_started_all_traces : Lemmas.stop_started := by
  certify_all_traces with Lemmas.stop_started.reused

-- A lemma that hides the helper has the empty list, and the search runs out of fuel.
/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started_hidden := by certify with Lemmas.stop_started_hidden.reused

/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started_all_hidden := by certify with Lemmas.stop_started_all_hidden.reused

-- So does the `[sources]` lemma, whose list leaves out the helper, which is no `[sources]` lemma.
/--
error: certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_sources := by certify with Lemmas.stop_sources.reused

/-- The `[sources]` helper, by induction, and the `[sources]` lemma after it, which reuses it. -/
theorem loop_started_sources : Lemmas.loop_started_sources := by
  certify by_induction with Lemmas.loop_started_sources.reused

theorem stop_sources_after : Lemmas.stop_sources_after := by
  certify with Lemmas.stop_sources_after.reused

/-- The explicit form, a list of reusable lemmas, as before. -/
theorem stop_started_hidden : Lemmas.stop_started_hidden := by
  certify with [ReusableLemma.ofHolds
    ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp loop_started)]

/-- A list of statements and a list of reusable lemmas, joined by `++`. -/
theorem stop_started_all_hidden : Lemmas.stop_started_all_hidden := by
  certify with Lemmas.stop_started_all_hidden.reused ++
    [ReusableLemma.ofHolds
      ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp loop_started)]

-- A statement of another form than a lemma of a model, against the textbook attacker or under
-- restrictions is an error.
/--
error: with: the statement
  True
proved by `trivial`, is neither an all-traces lemma of a model (`model.Holds φ`), nor one against the textbook attacker (`ModuloTheory.Holds registry.textbook φ`), nor one under restrictions (`ModuloTheory.HoldsUnder registry.textbook Rs φ`), the forms a list of statements takes: list a reusable lemma of `trivial` instead (`ReusableLemma`).
-/
#guard_msgs in
example : Lemmas.stop_started := by certify with [True]

/--
info: 'Tamalean.Test.Spthy.ReuseUnrestricted.stop_started' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stop_started

end ReuseUnrestricted

end Tamalean.Test.Spthy
