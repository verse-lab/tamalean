module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Search.SolvedCheckHarness
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Search.SolvedCheckHarness

/-!
# A reused lemma that is the result of an instance

The solved check exempts the lemmas seeded into a refutation from its condition on formulas: they
hold on every valid trace, so it neither opens them nor instantiates them.  It still reads them as
formulas of the leaf, as the search does: an instance of a universal whose result is a seeded
lemma, or one of whose disjuncts a seeded lemma makes true, adds nothing, and the search's
saturation does not take it (`Search.saturationMove?`, whose `exempt` the check gives the seeded
lemmas).  The check used to ask the saturation on the leaf without its seeded lemmas, and found
such an instance new where the search found none: the search had no move at a leaf that the
check rejected.

`seeded_result.spthy` has one rule, which logs `P('a')`, and two lemmas: `distinct`, that `'a'` and
`'b'` are two names, which Tamarin 1.12.0 verifies, and `some_b`, which it falsifies.  The
negation of `some_b` has the universal `All x #j. P(x) @ #j ==> not(x = 'b')`, whose instance at
the step of `R` says `not('a' = 'b')`: `distinct`, seeded.

* `certify_leaf` with `distinct` reports the leaf solved, so that the lemma is probably false.  It
  used to report it stuck: "the leaf is not solved, and the search has no move for the condition
  it fails (formulas: a guarded universal has an instance the leaf lacks …)".
* `solved_table` with `distinct` finds the leaf solved, with a trace that realizes it.  It used to
  find it not solved, with a trace although the check rejected it.
* `certify` with `distinct` reports the attack, as it did before: it builds a trace from each
  leaf the search stops at for want of a move, whatever the check says of it, and stops at the
  first whose trace is accepted (`Search.certifyData`).

A reused lemma with quantifiers did not reach the case in the two variants tried, before or after:
`All y #k. Q(y) @ #k ==> not(y = 'b')` reused for a lemma whose negation's instance says it up to
the names of its variables, and the same with the lemma's antecedent holding it already.  The
reused lemma is seeded with its variables moved above every variable of the context
(`Seed.seedLemmas`), and the goal names its own variables, so the result of the instance is a
formula of its own, which the search adds and the check reads.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Reuse.SeededResult

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

tamarin_theory_file "../Spthy/spthy/seeded_result.spthy"

namespace LemmaResult

theorem distinct : Lemmas.distinct := by
  certify

/-- `distinct`, ready to be seeded. -/
def distinctL : ReusableLemma registry :=
  ReusableLemma.ofHolds
    ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp distinct)

/--
error: certify_leaf: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
path from the goal (3 steps):
  1. open the witness of (∃#0. P($a) @ #0) → P($a) @ #2
  2. `origin P #1` — the step that emitted P($a) → R at #1
  3. `origin P #2` — the step that emitted P($a) → R at #2
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #1  R
    actions:  P($a)
■ #2  R
    actions:  P($a)
constraints: $a ≠ $b; (∃#0. P($a) @ #0); (∀?0. (∀#0. (¬P(?0) @ #0 ∨ ?0 ≠ $b)))
(continue by hand from this leaf with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Lemmas.some_b := by
  refute_enter
  certify_leaf with [distinctL]

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.some_b := by
  solved_table with [distinctL]

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (1 steps; ~n is a fresh name, $c a public name):
  0. R: [] --[P($a)]-> []
-/
#guard_msgs in
example : Lemmas.some_b := by
  certify with [distinctL]

/--
info: 'Tamalean.Test.Reuse.SeededResult.LemmaResult.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms distinct

end LemmaResult

end Tamalean.Test.Reuse.SeededResult
