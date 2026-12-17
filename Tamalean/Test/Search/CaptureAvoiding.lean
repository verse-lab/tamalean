module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Search.SolvedCheckHarness
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Search.SolvedCheckHarness

/-!
# Instances whose binders capture a variable of the match

The statements from a seed (`certifyData_never_stuck`) admit any seed that passes the seed checks
and covers its slots.  The seed of a lemma numbers its free names below its binders, but a seed
that passes the checks need not: the three seeds below are the seeds of real lemmas with one free
name renamed to the number of an inner binder, so each means what the lemma's seed means.  At each,
the instance the saturation needs puts the match under that binder.  The checker used to reject
such an instance (`instantiateE` asked the substitution to be capture-free), the saturation then
skipped it, and the solved check accepted leaves whose built trace falsified the universal: a
false lemma whose attack the search missed, a true lemma whose proof it missed, and MinimalPSK,
whose model the completeness test proves in the scope, where 8 of the 12 leaves the solved check
accepted gave no attack.  The checker now renames the binders of such an instance apart before it
substitutes (`NNFFormula.substApart`), and the search finds the attack, the proof and the attacks.

* **A missed attack** (`CaptureLater`): `later_c` is false, a step of `PB` and then one of `PC`.
  Its seed is `B('c') @ #0` and `∀#1. ¬B('c') @ #1 ∨ (∃#2. C('c') @ #2 ∧ ¬(#2 < #1))`; with
  `#0` renamed `#2`, the match `#1 := #2` falls under `∃#2`.
* **A missed proof** (`CaptureInner`): `inner_msg` is true, since `Pairing` needs the state of
  `Start`.  Its seed is `A(?0) @ #0` and `∀?1 #1. ¬A(?1) @ #1 ∨ (∃?2 #2. P(?1, ?2) @ #2 ∧
  ¬(#1 < #2))`; with `?0` renamed `?2`, the match `?1 := ?2` falls under `∃?2`.
* **On a model of the scope** (`MinimalPSK`): `honestThenReveal` is false, a run that logs
  `Honest(A)` and then `Reveal(A)`.  With the slot `#0` of its seed renamed `#2`, the checker
  rejected 597 instances of the search, and 8 of its 12 solved leaves gave a trace that fails
  the witness check.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.CaptureAvoiding

tamarin_theory_file "../Spthy/spthy/capture_later.spthy"
tamarin_theory_file "../Spthy/spthy/capture_inner.spthy"

namespace CaptureLater

-- The lemma's own seed: one open leaf, solved, whose trace is the attack.
/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.later_c := by solved_table

-- The seed with `#0` renamed `#2`: the same attack.  While the checker rejected the instance at
-- `#1 := #2`, the one solved leaf had a step of `PB` alone, and its trace failed the witness
-- check.
/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.later_c := by solved_table renaming slot 0 2

end CaptureLater

namespace CaptureInner

-- The lemma's own seed: a plan.
/--
error: solved_table: the search finds a plan
-/
#guard_msgs in
example : Lemmas.inner_msg := by solved_table

-- The seed with `?0` renamed `?2`: a plan the checker accepts.  While the checker rejected the
-- instance at `?1 := ?2`, the search ended at a solved leaf whose trace was no attack.
/--
error: solved_table: the search finds a plan, which the checker accepts: yes
-/
#guard_msgs in
example : Lemmas.inner_msg := by solved_table renaming var 0 2

end CaptureInner

namespace MinimalPSK

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

/-- False: a run that logs `Honest(A)`, then `Reveal(A)`. -/
def honestThenReveal : Prop :=
  model.Holds (tamarinFormula
    All A #b. Honest(A) @ #b ==> Ex #j. Honest(A) @ #j & (All #k. Reveal(A) @ #k ==> #k < #j))

-- The seed with `#0` renamed `#2`: every solved leaf gives an attack, as from the lemma's own
-- seed.  While the checker rejected the instances whose binder `#2` captured the observation's
-- slot, 8 of the 12 solved leaves gave a trace that failed the witness check.
/--
error: 24 open leaves, 24 solved; solved leaves whose trace is built, checks, is non-redundant and realizes the leaf (compiled): 24; other leaves that do so: 0
-/
#guard_msgs in
example : honestThenReveal := by solved_summary renaming slot 0 2

end MinimalPSK

end Tamalean.Test.Search.CaptureAvoiding
