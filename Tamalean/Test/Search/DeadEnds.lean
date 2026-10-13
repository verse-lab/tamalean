import Tamalean.Test.Attacker.XorGap
import Tamalean.Theories.DHGroup
import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Engine.Tactics.RefutationVisualize

/-!
# Dead ends: what a failed search says

The search never backtracks, so a lemma it does not prove ends in a leaf it could not close,
and its failure names that leaf's dead end (`Tamalean.Engine.Search.SearchGoals`): whether the
leaf is solved (the solved check, `Tamalean/Engine/Search/SolvedCheck.lean`), and if not, the
first condition of the check it fails and what keeps the search from it; the path of moves from
the goal to the leaf; and the leaf, drawn as the visualizer draws a context — its term patterns
resolved through the leaf's definitions, `~?n` a fresh-sorted and `$?n` a public-sorted
metavariable.  The messages below are pinned.  The full report of `certify`, and of
`certify_all_traces` for the second and the third, for five dead ends:

* **stuck, modulo xor** — `secret_s` of the xor gap is false, and without the sources the model
  registers no source refinement is in use for the attacker's knowledge of `~s`: the search
  solves it by the rules and by chains, from the outputs of `R`.  Every such chain can take the
  theory's deconstructions (`d_xor`), whose `KD` premise `x ⊕ y` the checker equates with the
  output as a whole, and the case of the rule `R` that sends a sum equates the secret, a fresh
  name, with a sum.  Only the theory tells the two apart, and the search is stuck there; the
  report names that condition, and the other leaves, each stuck at an equation of a sum with a
  pair, or out of fuel after it solved a chain's end for a variable in the group of xor and
  went on (`solveFor`), at an equation of two sums or a case split of nonces.  With the
  model's sources `certify` finds the attack (`Tamalean/Test/Attacker/XorGap.lean`);
* **a solved leaf** — nonce secrecy without the compromise escape is false; the search reaches
  a leaf that passes the solved check: the attacker, after a reveal of the key, encrypts a value
  of its own for the responder, who then claims it secret.  The key is registered once for the
  responder and once for the reveal, and the search identifies the two `registerPsk` steps when
  the second appears (steps 12 and 13 of the path), and with them the `fr` steps that generate
  the key (step 14): the leaf has one of each.  The report is that of
  `certify_all_traces`, which builds no trace and says so, and whose search runs without
  redundancy criteria, which the report says too; `certify` builds the attack from its leaf and
  prints it (`AttackExtraction`).  The initiator's side of the same attack ends at the
  attacker's knowledge of a hash, a goal now, as in Tamarin, which the last-resort bound
  withholds;
* **stuck** — `KU(<'1', x>) ⇒ KU(x)` is false in Tamalean's traces (see `Pairing`); the search
  follows the pair back to an initiator's first message and has no move left.  The leaf is not
  solved: the negated lemma has a universal guarded by `KU`, which the check does not decide,
  since the steps the trace's construction adds log `KU` too.  The search has no move for that,
  and the report says that it is stuck, and that the leaf is outside the fragment the check is
  designed for.  The lemma mentions `KU`, so the bridge to non-redundant traces does not
  apply and `certify` refuses it: the report is that of `certify_all_traces`, which searches
  over every trace and builds no trace.  Over non-redundant traces, Tamarin's reading, `certify`
  proves the lemma (`Pairing`);
* **the fuel** — injective agreement with the fuel bound 3, with the move that would come next,
  and the condition the leaf fails: no step supplies the initiator's state;
* **a bound on a chain** — over Diffie–Hellman, the attacker's knowledge of an exponent is solved
  by chains from the output `<'g'^~x, ~x * ~y>` of `chain_exp.spthy`, which take the first
  projection and then the theory's deconstruction `d_exp_0`, each step from the conclusion of
  the one before: `('g'^~x)^?y`, `(('g'^~x)^?y)^?z`, ….  Among the report's other leaves are the
  chains that the chain-depth bound withholds after three steps of the theory's deconstruction
  rules.  The projection before them is a step of a destructor rule, which the bound does not
  count (`Search.chainDepthBound`).  The model's rule multiplies outside an exponent, so no
  criterion that rests on Tamarin's multiplication restriction closes such a chain.

Each report of `certify` has a line on attack extraction: `certify` builds a trace from every
open leaf in turn, and the line says why the reported leaf gives none (the first constraint the
construction cannot meet), and that no other leaf gives one.  A report of `certify_all_traces`
has none.  (`AttackExtraction` has the lemmas
whose leaves do give an attack.)

A report also lists the headline of every other leaf that fails: the nonce-secrecy report below
lists the chase bound among them.  The step tactics report on their leaf in the same terms:
`refute` gives the headline of each leaf it leaves open, `close_suffix` names the move the
search would take, and at a leaf where no move is accepted `chase` prints the full report and
`steps?` and `visualize` the headline (on a lemma about `KU` stated over non-redundant traces,
where a goal is entered by hand).  A step tactic records no path, so the check has no
certificate for the steps of its leaf; the leaf of the last test has no step, and is solved.
One dead end is reached by no test: the lemma-chaining bound (`reuseChainBound`), which needs
lemmas whose instances feed each other.  The leaves the search is stuck at for a gap it is known
to have, and the check on every open leaf of these searches, are in `SolvedCheck.lean`.
-/

namespace Tamalean.Test.Search.DeadEnds

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Test.Attacker

/-! ## Stuck, modulo xor

The xor gap's model registers sources of its own, with which `certify` finds the attack on
`secret_s`.  The reports here are those of the search on the raw sources, which a model has
when it registers none: the attacker's knowledge is solved by the rules and by chains. -/

local instance (priority := high) : DefaultSources XorPairGap.registry := ⟨[]⟩

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: xor(pair(~?5, ~?6), ~?7) is no fresh name, and the leaf sorts it fresh)
  outside the fragment the solved check is designed for: the model has an equational builtin; the criteria are not the four built-in ones
attack extraction: no trace could be built from this leaf: the step at #4 (fr): fr cannot fire: its parameter xor(~7, pair(~5, ~6)) is not a fresh name (and none of the other 7 open leaves gives one)
path from the goal (11 steps):
  1. open the witness of (∃#1. K(xor(pair(~?5, ~?6), ~?7)) @ #1) → K(xor(pair(~?5, ~?6), ~?7)) @ #2
  2. K(xor(pair(~?5, ~?6), ~?7)) consumes KU(xor(pair(~?5, ~?6), ~?7)) from the state → KU(xor(pair(~?5, ~?6), ~?7)) at #2
  3. Secret(xor(pair(~?5, ~?6), ~?7)) consumes Fr(xor(pair(~?5, ~?6), ~?7)) from the state
  4. `origin K` — the step that emitted K(xor(pair(~?5, ~?6), ~?7)) → isend at #2
  5. `origin Secret` — the step that emitted Secret(xor(pair(~?5, ~?6), ~?7)) → R at #0
  6. `chase KU 1` — case-split the sources of KU(xor(pair(~?5, ~?6), ~?7)) → case 1 of 6: coerce at #9
  7. KU(xor(pair(~?5, ~?6), ~?7)) logged at #3 and #9: one step, #3 = #9 → #3 = #9
  8. `chase KD` — case-split the sources of KD(xor(pair(~?5, ~?6), ~?7)) → irecv at #10
  9. `chase Out` — case-split the sources of Out(xor(pair(~?5, ~?6), ~?7)) → case 1 of 2: R at #11
  10. substitute xor(pair(~?5, ~?6), ~?7) for ?4, which the context defines so
  11. the chain (#10, 0) ~~> (#9, 0) ends there, or takes a deconstruction step → case 1 of 5
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(xor(pair(~?5, ~?6), ~?7))
    ⤷ before #0  [Fr(xor(pair(~?5, ~?6), ~?7)) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #6  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(xor(pair(~?5, ~?6), ~?7)) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #8  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #0  [Fr(xor(pair(~?5, ~?6), ~?7)) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #12  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #11  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #14  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #11  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #16  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #11  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #0  R
    consumes: Fr(xor(pair(~?5, ~?6), ~?7)), Fr(~?2), Fr(~?3)
    actions:  Secret(xor(pair(~?5, ~?6), ~?7))
■ #11  R
    consumes: Fr(~?5), Fr(~?6), Fr(~?7)
    actions:  Secret(~?5)
    ⤷ before #10  [Out(xor(pair(~?5, ~?6), ~?7))]
■ #10  irecv
    consumes: Out(xor(pair(~?5, ~?6), ~?7))
    ⤷ before #3  [KD(xor(pair(~?5, ~?6), ~?7))]
■ #3 = #9  coerce
    consumes: KD(xor(pair(~?5, ~?6), ~?7))
    actions:  KU(xor(pair(~?5, ~?6), ~?7))
    ⤷ before #2  [KU(xor(pair(~?5, ~?6), ~?7))]
■ #2  isend
    consumes: KU(xor(pair(~?5, ~?6), ~?7))
    actions:  K(xor(pair(~?5, ~?6), ~?7))
constraints: (#10, 0) ~~> (#9, 0); isFresh(xor(pair(~?5, ~?6), ~?7)); (∃#1. K(xor(pair(~?5, ~?6), ~?7)) @ #1)
7 other open leaves, in the search's order:
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?8, ?9) = xor(pair(~?5, ~?6), ~?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(pair(~?5, ~?6), ~?7))
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?8, ?9) = xor(pair(~?5, ~?6), ~?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(pair(~?5, ~?6), ~?7))
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?11
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?14, ?15) = xor(pair(~?11, ~?12), ~?13) does not hold once the leaf's definitions are substituted: pair(?14, ?15) ≠ xor(pair(~?11, ~?12), ~?13))
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?14, ?15) = xor(pair(~?11, ~?12), ~?13) does not hold once the leaf's definitions are substituted: pair(?14, ?15) ≠ xor(pair(~?11, ~?12), ~?13))
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?11
  - out of fuel: this path used up its fuel; the search's next move there: split xor(pair(~?17, ~?17), ~?17) = xor(xor(xor(xor(~?0, ~?3), ~?13), pair(~?0, ~?0)), pair(~?11, ~?12)) on the ways to identify its nonces
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  certify

/-! ## A solved leaf -/

/--
error: certify_all_traces: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU($1) at #19, KU(?2) at #20
  outside the fragment the solved check is designed for: the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (15 steps):
  1. open the witness of (∃#1. K(?2) @ #1) → K(?2) @ #2
  2. K(?2) consumes KU(?2) from the state → KU(?2) at #2
  3. `origin K` — the step that emitted K(?2) → isend at #2
  4. `origin Secret` — the step that emitted Secret($?0, $?1, ?2) → case 1 of 2: b2Send at #0
  5. `chase St_R_1` — case-split the sources of St_R_1($?0, ~?4, $?1, ~?6, ?2) → r1Receive at #4
  6. `chase Setup_R` — case-split the sources of Setup_R($?0, ~?4, $?1, ~?6) → initB at #9
  7. `chase Psk` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #11
  8. `chase KU 1` — case-split the sources of KU(senc(pair($1, ?2), ~?6)) → case 2 of 2: KU(pair($1, ?2)) at #13, KU(~?6) at #14
  9. `chase KU 2` — case-split the sources of KU(~?6) → Out(~?6) at #15
  10. `chase Out` — case-split the sources of Out(~?6) → revealPsk at #16
  11. `chase Psk 1` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #17
  12. `collide 6` — the two consumers of Fr(~?6) coincide → #11 = #17
  13. #17 and #11 are one step: Psk($?7, $?8, ~?6) = Psk($?1, $?0, ~?6)
  14. the edges #18.0 → #17.0 and #12.0 → #11.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #12 = #18
  15. `chase KU 1` — case-split the sources of KU(pair($1, ?2)) → case 1 of 2: KU($1) at #19, KU(?2) at #20
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #3  KU(?2)
    ⤷ before #2  [KU(?2)]
■ #8  KU(senc(pair($1, ?2), ~?6))
    ⤷ before #7  [KU(senc(pair($1, ?2), ~?6)) ?]
■ #10  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #9  [Fr(~?4)]
■ #12 = #18  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #11  [Fr(~?6)]
■ #19  ?
    in state: KU($1)
    ⤷ before #13  [KU(pair($1, ?2)) ?]
■ #20  ?
    in state: KU(?2)
    ⤷ before #13  [KU(pair($1, ?2)) ?]
■ #2  isend
    consumes: KU(?2)
    actions:  K(?2)
■ #11 = #17  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?1, $?0, ~?6)
    ⤷ before #16  [Psk($?1, $?0, ~?6)]
    ⤷ before #9  [Psk($?1, $?0, ~?6)]
■ #13  ?
    in state: KU(pair($1, ?2))
    ⤷ before #7  [KU(senc(pair($1, ?2), ~?6)) ?]
■ #9  initB
    consumes: Fr(~?4), Psk($?1, $?0, ~?6)
    ⤷ before #4  [Setup_R($?0, ~?4, $?1, ~?6)]
■ #16  revealPsk
    consumes: Psk($?1, $?0, ~?6)
    actions:  Reveal($?1), Reveal($?0)
    ⤷ before #15  [Out(~?6)]
■ #15  ?
    in state: Out(~?6)
    ⤷ before #14  [KU(~?6)]
■ #14  ?
    in state: KU(~?6)
    ⤷ before #7  [KU(senc(pair($1, ?2), ~?6)) ?]
■ #7  isend
    consumes: KU(senc(pair($1, ?2), ~?6))
    actions:  K(senc(pair($1, ?2), ~?6))
    ⤷ before #4  [In(senc(pair($1, ?2), ~?6))]
■ #4  r1Receive
    consumes: Setup_R($?0, ~?4, $?1, ~?6), In(senc(pair($1, ?2), ~?6))
    ⤷ before #0  [St_R_1($?0, ~?4, $?1, ~?6, ?2)]
■ #0  b2Send
    consumes: St_R_1($?0, ~?4, $?1, ~?6, ?2)
    actions:  Secret($?0, $?1, ?2), Running($I, $R, pair(pair($?1, $?0), ?2)), Commit($R, $I, pair(pair($?1, $?0), ?2)), Honest($?0), Honest($?1)
constraints: (∃#1. K(?2) @ #1)
8 other open leaves, in the search's order:
  - the chase bound withholds Psk(?10, ?11, ~?6) at #25: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk($?13, $?15, ?12) at #25: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?13, ?14, ~?6) at #35: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?10, ?11, ~?6) at #30: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?10, ?11, ~?6) at #30: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the last-resort bound withholds KU(h(~?2)) at #29: this path already chased 1 fact through a last-resort source (lastResortBound = 1)
  - the chase bound withholds Psk($?18, $?16, ~?6) at #36: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk($?18, $?16, ?15) at #36: facts of its shape were chased 2 times on this path already (chaseBound = 2)
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
open MinimalPSK in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify_all_traces

/-! ## Stuck: a universal guarded by `KU` -/

/--
error: certify_all_traces: stuck: the leaf is not solved, and the search has no move for the condition it fails (formulas: (∀#1. ¬KU(~?0) @ #1) is guarded by `KU` or the built-in `Fresh`: the steps the trace's construction adds log such actions, and the leaf does not record them)
  outside the fragment the solved check is designed for: the leaf has a universal guarded by `KU` (or the built-in `Fresh`); the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (11 steps):
  1. KU(pair($1, ~?0)) logged at #0 is known after it → KU(pair($1, ~?0)) at #2
  2. `chase KU` — case-split the sources of KU(pair($1, ~?0)) → case 2 of 2: Out(senc(pair($1, ~?0), ~?4)) at #4, KU(~?4) at #5
  3. `chase Out` — case-split the sources of Out(senc(pair($1, ~?0), ~?4)) → case 2 of 2: i1Send at #6
  4. `chase Setup_I` — case-split the sources of Setup_I($?5, ~?6, $?7, ~?4) → initA at #10
  5. `chase Psk` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #12
  6. `chase KU 1` — case-split the sources of KU(~?4) → Out(~?4) at #14
  7. `chase Out 1` — case-split the sources of Out(~?4) → revealPsk at #15
  8. `chase Psk 1` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #16
  9. `collide 4` — the two consumers of Fr(~?4) coincide → #12 = #16
  10. #16 and #12 are one step: Psk($?8, $?9, ~?4) = Psk($?5, $?7, ~?4)
  11. the edges #17.0 → #16.0 and #13.0 → #12.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #17
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(pair($1, ~?0))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #9  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #6  [Fr(~?0)]
■ #11  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #10  [Fr(~?6)]
■ #13 = #17  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #12  [Fr(~?4)]
■ #12 = #16  registerPsk
    consumes: Fr(~?4)
    actions:  Register($?5, $?7, ~?4)
    ⤷ before #15  [Psk($?5, $?7, ~?4)]
    ⤷ before #10  [Psk($?5, $?7, ~?4)]
■ #10  initA
    consumes: Fr(~?6), Psk($?5, $?7, ~?4)
    ⤷ before #6  [Setup_I($?5, ~?6, $?7, ~?4)]
■ #15  revealPsk
    consumes: Psk($?5, $?7, ~?4)
    actions:  Reveal($?5), Reveal($?7)
    ⤷ before #14  [Out(~?4)]
■ #6  i1Send
    consumes: Setup_I($?5, ~?6, $?7, ~?4), Fr(~?0)
    actions:  Running($R, $I, pair(pair($?5, $?7), ~?0)), Fresh(~?0)
    ⤷ before #4  [Out(senc(pair($1, ~?0), ~?4))]
■ #14  ?
    in state: Out(~?4)
    ⤷ before #5  [KU(~?4)]
■ #4  ?
    in state: Out(senc(pair($1, ~?0), ~?4))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #5  ?
    in state: KU(~?4)
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #2  ?
    in state: KU(pair($1, ~?0))
constraints: (∀#3. (#0 ≮ #3 ∨ #3 ≮ #2)); (∀#1. ¬KU(~?0) @ #1)
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
open MinimalPSK in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- As `tamarinProperty` states it, against the full attacker, the tactics refuse it before any
-- search (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ModuloTheory.Holds registry
    (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify_all_traces

/-! ## Out of fuel -/

/--
error: certify: out of fuel: this path used up the fuel bound of 3 proof steps; the search's next move there: `chase St_I_1` — case-split the sources of St_I_1(?0, ?5, ?1, ?7, ~?2)
  raise it (`certify 6`) or continue by hand
  the leaf is not solved: supplies: no step supplies St_I_1(?0, ?5, ?1, ?7, ~?2) at #0
attack extraction: no trace could be built from this leaf: St_I_1(~0, ~5, ~1, ~7, ~2), needed at #0, is not in the state: no step of the leaf supplies it
path from the goal (3 steps):
  1. decompose (((∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1) ∨ (∃#1. (Commit($I, $R, pair(pair(?0, ?1), ~?2)) @ #1 ∧ #0 ≠ #1))) ∧ (∀?3. (∀#1. (¬Reveal(?3) @ #1 ∨ ¬Honest(?3) @ #0))))
  2. decompose ((∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1) ∨ (∃#1. (Commit($I, $R, pair(pair(?0, ?1), ~?2)) @ #1 ∧ #0 ≠ #1))) → case 1 of 2: (∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1)
  3. `origin Commit` — the step that emitted Commit($I, $R, pair(pair(?0, ?1), ~?2)) → a2Receive at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #5  KU(senc(pair($2, h(~?2)), ?7))
    ⤷ before #4  [KU(senc(pair($2, h(~?2)), ?7))]
■ #4  isend
    consumes: KU(senc(pair($2, h(~?2)), ?7))
    actions:  K(senc(pair($2, h(~?2)), ?7))
    ⤷ before #0  [In(senc(pair($2, h(~?2)), ?7))]
■ #0  a2Receive
    consumes: St_I_1(?0, ?5, ?1, ?7, ~?2), In(senc(pair($2, h(~?2)), ?7))
    actions:  Finish(), Secret(?0, ?1, ~?2), Commit($I, $R, pair(pair(?0, ?1), ~?2)), Honest(?0), Honest(?1)
constraints: (∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1); (∀?3. (∀#1. (¬Reveal(?3) @ #1 ∨ ¬Honest(?3) @ #0)))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
open MinimalPSK in
example :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify 3

/-! ## A bound on a chain

`chain_exp.spthy` sends a Diffie–Hellman share in a pair, and a model over Diffie–Hellman has no
derived sources: the search solves the attacker's knowledge of the exponent by the rules and by
chains.  The chain from the output takes the first projection (`kd_fst` at `#13`), a step of a
destructor rule, and then `d_exp_0`, which reads any term and concludes an exponentiation of it,
so that the next step can be `d_exp_0` again.  The report's leaf is the end of the chain after
one such step (at `#14`), where the search is stuck: the leaf sorts an exponentiation fresh, and
no closer says that none is a fresh name.  Four of the other leaves are chains from a third step
of the theory's deconstruction rules (at `#22`, after `d_exp_0` at `#14` and again at `#18`),
which the chain-depth bound withholds: it counts those three steps, and not the projection
before them.

The pair's second component is a product of two exponents, outside an exponent, so `Share` fails
the multiplication restriction (`DHGroup.multRestrictedB`): a criterion that rests on the
restriction, and would close a deconstruction of an exponentiation that follows another, does
not apply to this model, and the bound is what stops its chains. -/

tamarin_theory_file "../Spthy/spthy/chain_exp.spthy"

#guard Tamalean.Theories.DHGroup.unrestrictedRules ChainExp.theorySymbols ChainExp.registry ==
  ["Share"]

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: exp(exp($g, ~?4), ?7) is no fresh name, and the leaf sorts it fresh)
  outside the fragment the solved check is designed for: the model has an equational builtin; the criteria are not the four built-in ones
attack extraction: no trace could be built from this leaf: the step at #4 (fr): fr cannot fire: its parameter exp($g, mult(~4, ~7)) is not a fresh name (and none of the other 7 open leaves gives one)
path from the goal (13 steps):
  1. open the witness of (∃#1. K(exp(exp($g, ~?4), ?7)) @ #1) → K(exp(exp($g, ~?4), ?7)) @ #2
  2. K(exp(exp($g, ~?4), ?7)) consumes KU(exp(exp($g, ~?4), ?7)) from the state → KU(exp(exp($g, ~?4), ?7)) at #2
  3. Secret(exp(exp($g, ~?4), ?7)) consumes Fr(exp(exp($g, ~?4), ?7)) from the state
  4. `origin K` — the step that emitted K(exp(exp($g, ~?4), ?7)) → isend at #2
  5. `origin Secret` — the step that emitted Secret(exp(exp($g, ~?4), ?7)) → Share at #0
  6. `chase KU 1` — case-split the sources of KU(exp(exp($g, ~?4), ?7)) → case 1 of 9: coerce at #7
  7. KU(exp(exp($g, ~?4), ?7)) logged at #3 and #7: one step, #3 = #7 → #3 = #7
  8. `chase KD` — case-split the sources of KD(exp(exp($g, ~?4), ?7)) → irecv at #8
  9. `chase Out` — case-split the sources of Out(pair(exp($g, ~?4), mult(~?4, ~?5))) → Share at #9
  10. substitute pair(exp($g, ~?4), mult(~?4, ~?5)) for ?3, which the context defines so
  11. the chain (#8, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 8: kd_fst at #13
  12. the chain (#13, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 4 of 8: d_exp_0 at #14
  13. the chain (#14, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 8
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(exp(exp($g, ~?4), ?7))
    ⤷ before #0  [Fr(exp(exp($g, ~?4), ?7)) ?, Fr(~?2) ?]
■ #6  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(exp(exp($g, ~?4), ?7)) ?, Fr(~?2) ?]
■ #10  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #9  [Fr(~?4) ?, Fr(~?5) ?]
■ #12  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #9  [Fr(~?4) ?, Fr(~?5) ?]
■ #17  KU(?7)
    ⤷ before #14  [KD(exp($g, ~?4)) ?, KU(?7)]
■ #0  Share
    consumes: Fr(exp(exp($g, ~?4), ?7)), Fr(~?2)
    actions:  Secret(exp(exp($g, ~?4), ?7))
■ #9  Share
    consumes: Fr(~?4), Fr(~?5)
    actions:  Secret(~?4)
    ⤷ before #8  [Out(pair(exp($g, ~?4), mult(~?4, ~?5)))]
■ #8  irecv
    consumes: Out(pair(exp($g, ~?4), mult(~?4, ~?5)))
    ⤷ before #13  [KD(pair(exp($g, ~?4), mult(~?4, ~?5)))]
    ⤷ before #3  [KD(exp(exp($g, ~?4), ?7)) ?]
■ #13  kd_fst
    consumes: KD(pair(exp($g, ~?4), mult(~?4, ~?5)))
    ⤷ before #14  [KD(exp($g, ~?4)) ?]
    ⤷ before #3  [KD(exp(exp($g, ~?4), ?7)) ?]
■ #14  d_exp_0
    consumes: KD(exp($g, ~?4)), KU(?7)
    ⤷ before #3  [KD(exp(exp($g, ~?4), ?7)) ?]
■ #3 = #7  coerce
    consumes: KD(exp(exp($g, ~?4), ?7))
    actions:  KU(exp(exp($g, ~?4), ?7))
    ⤷ before #2  [KU(exp(exp($g, ~?4), ?7))]
■ #2  isend
    consumes: KU(exp(exp($g, ~?4), ?7))
    actions:  K(exp(exp($g, ~?4), ?7))
constraints: (#14, 0) ~~> (#7, 0); (#13, 0) ~~> (#7, 0); (#8, 0) ~~> (#7, 0); isFresh(exp(exp($g, ~?4), ?7)); (∃#1. K(exp(exp($g, ~?4), ?7)) @ #1)
7 other open leaves, in the search's order:
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: exp(exp(exp($g, ~?4), ?7), ?9) is no fresh name, and the leaf sorts it fresh)
  - the chain-depth bound withholds the chain (#22, 0) ~~> (#7, 0): the chains toward its end took 3 steps of the theory's deconstruction rules (chainDepthBound = 3)
  - the chain-depth bound withholds the chain (#22, 0) ~~> (#7, 0): the chains toward its end took 3 steps of the theory's deconstruction rules (chainDepthBound = 3)
  - the chain-depth bound withholds the chain (#22, 0) ~~> (#7, 0): the chains toward its end took 3 steps of the theory's deconstruction rules (chainDepthBound = 3)
  - the chain-depth bound withholds the chain (#22, 0) ~~> (#7, 0): the chains toward its end took 3 steps of the theory's deconstruction rules (chainDepthBound = 3)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: exp(?8, exp(exp($g, ~?4), ?7)) is no fresh name, and the leaf sorts it fresh)
  - out of fuel: this path used up its fuel; the search's next move there: decompose exp(exp(exp($g, ~?15), ?18), inv(exp($g, mult(~?4, ?7)))) = exp(pair(?9, ?10), inv(exp($g, mult(~?4, ?7)))) as the irreducible exp(exp(exp($g, ~?15), ?18), inv(exp($g, mult(~?4, ?7)))) = exp(pair(?9, ?10), inv(exp($g, mult(~?4, ?7))))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : ChainExp.Lemmas.secret := by
  certify

/-! ## The step tactics -/

/--
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: open the witness of (∃#1. K(?0) @ #1)
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  close_suffix

/--
info: refute: 44 leaf goal(s) remain open — finish with `realize`/`rstep`, or add sources so the chase can close them:
  1. nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
  2. the chain (#17, 0) ~~> (#9, 0) waits at the message variable ?8: a chain from a variable is unfolded once the variable has a value, as in Tamarin
  3. the chain (#17, 0) ~~> (#9, 0) waits at the message variable ?9: a chain from a variable is unfolded once the variable has a value, as in Tamarin
  4. out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?11
  5. the chain (#29, 0) ~~> (#21, 0) waits at the message variable ?14: a chain from a variable is unfolded once the variable has a value, as in Tamarin
  6. the chain (#29, 0) ~~> (#21, 0) waits at the message variable ?15: a chain from a variable is unfolded once the variable has a value, as in Tamarin
  7. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?11
  8. out of fuel: this path used up its fuel; the search's next move there: split xor(pair(~?17, ~?17), ~?17) = xor(xor(xor(xor(~?0, ~?3), ~?13), pair(~?0, ~?0)), pair(~?11, ~?12)) on the ways to identify its nonces
  9. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?11
  10. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?6
  11. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?17
  12. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?17 = ~?19
  13. the chain (#41, 0) ~~> (#33, 0) waits at the message variable ?20: a chain from a variable is unfolded once the variable has a value, as in Tamarin
  14. the chain (#41, 0) ~~> (#33, 0) waits at the message variable ?21: a chain from a variable is unfolded once the variable has a value, as in Tamarin
  15. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#41, 0) ~~> (#33, 0) ends there, or takes a deconstruction step
  16. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#41, 0) ~~> (#33, 0) ends there, or takes a deconstruction step
  17. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#34, 0) ~~> (#33, 0) ends there, or takes a deconstruction step
  18. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) logged at #32 and #33: one step, #32 = #33
  19. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) logged at #32 and #33: one step, #32 = #33
  20. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?16, ?17) = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?17: ?17 = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12))
  21. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  22. nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
  23. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?16, ?17) = xor(xor(pair(~?11, ~?12), ~?13), ?15) for ?15: ?15 = xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))
  24. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?16, ?17) = xor(xor(pair(~?11, ~?12), ~?13), ?15) for ?15: ?15 = xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))
  25. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#33, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  26. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#33, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  27. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#29, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  28. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#22, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  29. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) logged at #20 and #21: one step, #20 = #21
  30. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) logged at #20 and #21: one step, #20 = #21
  31. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?10, ?11) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?11: ?11 = xor(xor(xor(~?0, ~?7), ?10), pair(~?5, ~?6))
  32. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split zero() = xor(xor(~?0, ~?7), pair(~?5, ~?6)) on the ways to identify its nonces
  33. nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
  34. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(pair(~?5, ~?6), ~?7), ?9) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  35. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(pair(~?5, ~?6), ~?7), ?9) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  36. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#21, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  37. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#21, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  38. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#17, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  39. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#10, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  40. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(~?0) logged at #3 and #9: one step, #3 = #9
  41. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `collide 0` — the two consumers of Fr(~?0) coincide
  42. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(?4, ?5)) logged at #3 and #9: one step, #3 = #9
  43. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(zero()) logged at #3 and #9: one step, #3 = #9
  44. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(pair(?4, ?5)) logged at #3 and #9: one step, #3 = #9
---
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: rewrite KU(?0) along ?0 = xor(pair(~?5, ~?6), ~?7)
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  refute
  close_suffix

/-! At the goal's root, `KU(x) ⇒ K(x)` has no move: the attacker's knowledge of `x` is a trivial
goal, and nothing else is to be done.  The leaf is solved, and the lemma false (the attacker
knows a name of his own without sending it). -/

/--
info: no applicable steps — the search is stuck here; inspect the context with `visualize`, or close the leaf in Lean's context (`grind_leaf`, or `realize` and by hand)
dead end: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
---
info: ── constraint graph (happens-before order) ──
■ #0  KU(?0)
constraints: (∀#1. ¬K(?0) @ #1)
no applicable steps — the search is stuck here
dead end: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
---
error: chase: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU(?0) at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
constraints: (∀#1. ¬K(?0) @ #1)
-/
#guard_msgs in
open MinimalPSK in
example : ModuloTheory.HoldsNonRedundant MinimalPSK.registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  refute_enter
  steps?
  visualize
  chase

end Tamalean.Test.Search.DeadEnds
