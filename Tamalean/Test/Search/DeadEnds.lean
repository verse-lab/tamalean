module

public import Tamalean.Test.Attacker.XorGap
public import Tamalean.Theories.DHGroup
public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.RefutationVisualize
meta import Tamalean.Test.Attacker.XorGap
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.RefutationVisualize
import Tamalean.Theories
meta import Tamalean.Theories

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

* **an equation between sums, modulo xor** — `secret_s` of the xor gap is false, and without the
  sources the model registers no source is in use for the attacker's knowledge of `~s`: the search solves it by the rules and by chains, from the outputs of `R`.  Every such
  chain can take the theory's deconstructions (`d_xor`), whose `KD` premise `x ⊕ y` the checker
  equates with the output as a whole.  A case that equates the secret, a fresh name, with a sum of
  two summands, or a pair with one, is closed by the degrees of the group of xor
  (`Checker.groupConflict`), and the search goes on solving the chains' ends for a variable in
  the group (`solveFor`), through the outputs of `R`.  The reported leaf follows the attacker's
  knowledge of a sum that grows by one output of `R` each round.  With a step's facts read in
  normal form, the attacker's own steps explain it: `ku_xor` from the `KU` of a variable `?28` and
  of the sum with it, which `gen_fresh` takes as a fresh name.  The search is stuck there: whether
  a sum of names with a variable among them is a fresh name is a group equation, the gap the
  completeness statement names for group equations.  Past `rawLeafBound` open leaves the search explores
  each later case by the steps that cost no fuel only, and some leaves end there.  Over the
  model's own source the search does not find the attack either
  (`Tamalean/Test/Attacker/XorGap.lean`);
* **a solved leaf** — nonce secrecy without the compromise escape is false; every leaf the
  search leaves open passes the solved check.  In the one reported, an initiator sends its nonce
  under the key, the responder takes it, and the attacker has the key revealed and decrypts the
  nonce.  The key is registered for the responder, for the initiator and for the reveal, and the
  search identifies each `registerPsk` step with the first when it appears, and in the same step
  the `fr` steps that generate the key (steps 25 and 26 of the path, and 31 and 32): the leaf
  has one of each.  The report is that of `certify_all_traces`, which builds no
  trace and says so, and whose search runs without redundancy criteria, which the report says
  too; `certify` builds the attack from its leaf and prints it (`AttackExtraction`).  The search
  reads the model's source table over every trace, of the depth-0 unfolding
  (`tamalean.sourceTableDepth 0`).  Each use of a table case brings its own reception of an
  output, and over every trace the search identifies no two receptions, so on some leaves the
  attacker receives the revealed key two or three times.  The trace read off such a leaf has a
  step for each reception's class (`SolvedForm.laidTrace`), so the check decides it with no
  search: the report names the first solved leaf and lists three more among the other leaves;
* **stuck** — `KU(<'1', x>) ⇒ KU(x)` is false in Tamalean's traces (see `Pairing`); the search
  follows the pair back to an initiator's first message and has no move left.  The leaf is not
  solved: the negated lemma has a universal guarded by `KU`, which the check does not decide,
  since the steps the trace's construction adds log `KU` too.  The search has no move for that,
  and the report says that it is stuck, and that the leaf is outside the scope the check is
  designed for.  The lemma mentions `KU`, so the bridge to non-redundant traces does not
  apply and `certify` refuses it: the report is that of `certify_all_traces`, which searches
  over every trace and builds no trace.  Over non-redundant traces, Tamarin's reading, `certify`
  proves the lemma (`Pairing`);
* **the fuel** — injective agreement with the fuel bound 3, with the move that would come next,
  and the condition the leaf fails: no step supplies the initiator's state;
* **a chain past its bound** — over Diffie–Hellman, the attacker's knowledge of an exponent is
  solved by chains from the output `<'g'^~x, ~x * ~y>` of `chain_exp.spthy`, which take the first
  projection and then the theory's deconstruction `d_exp_0`, each step from the conclusion of
  the one before: `('g'^~x)^?y`, `(('g'^~x)^?y)^?z`, ….  After three steps of the theory's
  deconstruction rules the search defers a chain's next step to its last tier
  (`Search.chainDepthBound`, which counts no projection), and takes it there: every leaf runs out
  of fuel, the ones past `rawLeafBound` open leaves with none.  The model's rule multiplies outside an exponent, so no criterion that rests on
  Tamarin's multiplication restriction closes such a chain.

Each report of `certify` has a line on attack extraction: `certify` builds a trace from every
open leaf in turn, and the line says why the reported leaf gives none (the first constraint the
construction cannot meet), and that no other leaf gives one.  A report of `certify_all_traces`
has none.  (`AttackExtraction` has the lemmas
whose leaves do give an attack.)

A report also lists the headline of every other leaf that fails.  No report names a bound of
the search: past each bound the search defers the move and does not withhold it
(`Search.deferredMoves`, `Search.backstopMoves`).  So a path that keeps taking such moves ends
when its fuel runs out.
The step tactics report on their leaf in the same terms:
`refute` gives the headline of each leaf it leaves open, `close_suffix` names the move the
search would take, and at a leaf where no move is accepted `chase` prints the full report and
`steps?` and `visualize` the headline (on a lemma about `KU` stated over non-redundant traces,
where a goal is entered by hand).  A step tactic records no path, so the check has no
certificate for the steps of its leaf; the leaf of the last test has no step, and is solved.
`refute` takes a fuel too (here 16).  Where the search closes a subtree by a plan that `refute`
does not prove, `refute` leaves the subtree open.  The leaves the search is stuck at for a gap it is known
to have, and the check on every open leaf of these searches, are in `SolvedCheck.lean`.
-/

@[expose] public section

namespace Tamalean.Test.Search.DeadEnds

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Test.Attacker

/-! ## An equation between sums, modulo xor

The xor gap's model states a source of its own (`certify using Sources.graphSources`).  The
reports here are those of the search without it, as without a `using` clause: the attacker's
knowledge is solved by the rules and by chains. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) is no fresh name, and the leaf sorts it fresh)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: step 26 (fr) cannot fire: its parameter xor(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), ~28), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24)) is not a fresh name (and none of the other 28 open leaves gives one)
path from the goal (40 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin K` — the step that emitted K(~?0) → isend at #2
  3. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  4. `origin KU` — the step that emitted KU(~?0) → case 1 of 6: coerce at #3
  5. `chase KD` — case-split the sources of KD(~?0) → irecv at #9
  6. `chase Out` — case-split the sources of Out(xor(pair(~?5, ~?6), ~?7)) → case 1 of 2: R at #10
  7. substitute xor(pair(~?5, ~?6), ~?7) for ?4, which the context defines so
  8. the chain (#9, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #16
  9. the chain (#16, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 1 of 5
  10. solve xor(xor(~?7, xor(xor(~?0, ~?7), pair(~?5, ~?6))), pair(~?5, ~?6)) = ~?0 for ?9: ?9 = xor(xor(~?0, ~?7), pair(~?5, ~?6))
  11. substitute xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?9, which the context defines so
  12. `origin KU 1` — the step that emitted KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → case 1 of 6: coerce at #19
  13. `chase KD 1` — case-split the sources of KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → irecv at #20
  14. `chase Out 1` — case-split the sources of Out(xor(pair(~?11, ~?12), ~?13)) → case 1 of 2: R at #21
  15. substitute xor(pair(~?11, ~?12), ~?13) for ?10, which the context defines so
  16. the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #27
  17. the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  18. solve xor(xor(~?13, xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))), pair(~?11, ~?12)) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?15: ?15 = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))
  19. substitute xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?15, which the context defines so
  20. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → case 1 of 6: coerce at #30
  21. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → irecv at #31
  22. `chase Out 1` — case-split the sources of Out(xor(pair(~?17, ~?18), ~?19)) → case 1 of 2: R at #32
  23. substitute xor(pair(~?17, ~?18), ~?19) for ?16, which the context defines so
  24. the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #38
  25. the chain (#38, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 1 of 5
  26. solve xor(xor(~?19, xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))), pair(~?17, ~?18)) = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?21: ?21 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))
  27. substitute xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?21, which the context defines so
  28. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → case 1 of 6: coerce at #41
  29. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → irecv at #42
  30. `chase Out 1` — case-split the sources of Out(xor(pair(~?23, ~?24), ~?25)) → case 1 of 2: R at #43
  31. substitute xor(pair(~?23, ~?24), ~?25) for ?22, which the context defines so
  32. the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #49
  33. the chain (#49, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 1 of 5
  34. solve xor(xor(~?25, xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), pair(~?23, ~?24)) = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?27: ?27 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))
  35. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?27, which the context defines so
  36. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → case 4 of 6: ku_xor at #52
  37. solve xor(?28, xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?29: ?29 = xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))
  38. substitute xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?29, which the context defines so
  39. rewrite xor(?28, xor(xor(xor(xor(xor(xor(xor(xor(xor(?0, ?7), ?13), ?19), ?25), ?28), pair(?5, ?6)), pair(?11, ?12)), pair(?17, ?18)), pair(?23, ?24))) as xor(xor(xor(xor(xor(xor(xor(xor(?0, ?7), ?13), ?19), ?25), pair(?5, ?6)), pair(?11, ?12)), pair(?17, ?18)), pair(?23, ?24)), which is equal to it modulo the theory
  40. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → case 3 of 6: gen_fresh at #55
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #6  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #8  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #11  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #10  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #13  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #10  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #15  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #10  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #22  fr
    actions:  FreshBuiltin(~?11)
    ⤷ before #21  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #24  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #21  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #26  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #21  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #33  fr
    actions:  FreshBuiltin(~?17)
    ⤷ before #32  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #35  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #32  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #37  fr
    actions:  FreshBuiltin(~?19)
    ⤷ before #32  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #44  fr
    actions:  FreshBuiltin(~?23)
    ⤷ before #43  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #46  fr
    actions:  FreshBuiltin(~?24)
    ⤷ before #43  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #48  fr
    actions:  FreshBuiltin(~?25)
    ⤷ before #43  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #53  KU(?28)
    ⤷ before #52  [KU(?28) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) ?]
■ #56  fr
    actions:  FreshBuiltin(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #55  [Fr(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
■ #10  R
    consumes: Fr(~?5), Fr(~?6), Fr(~?7)
    actions:  Secret(~?5)
    ⤷ before #9  [Out(xor(pair(~?5, ~?6), ~?7))]
■ #21  R
    consumes: Fr(~?11), Fr(~?12), Fr(~?13)
    actions:  Secret(~?11)
    ⤷ before #20  [Out(xor(pair(~?11, ~?12), ~?13))]
■ #32  R
    consumes: Fr(~?17), Fr(~?18), Fr(~?19)
    actions:  Secret(~?17)
    ⤷ before #31  [Out(xor(pair(~?17, ~?18), ~?19))]
■ #43  R
    consumes: Fr(~?23), Fr(~?24), Fr(~?25)
    actions:  Secret(~?23)
    ⤷ before #42  [Out(xor(pair(~?23, ~?24), ~?25))]
■ #55  gen_fresh
    consumes: Fr(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #52  [KU(?28) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) ?]
■ #9  irecv
    consumes: Out(xor(pair(~?5, ~?6), ~?7))
    ⤷ before #16  [KD(xor(~?7, pair(~?5, ~?6)))]
    ⤷ before #3  [KD(~?0) ?]
■ #20  irecv
    consumes: Out(xor(pair(~?11, ~?12), ~?13))
    ⤷ before #27  [KD(xor(~?13, pair(~?11, ~?12)))]
    ⤷ before #19  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #31  irecv
    consumes: Out(xor(pair(~?17, ~?18), ~?19))
    ⤷ before #38  [KD(xor(~?19, pair(~?17, ~?18)))]
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #42  irecv
    consumes: Out(xor(pair(~?23, ~?24), ~?25))
    ⤷ before #49  [KD(xor(~?25, pair(~?23, ~?24)))]
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #52  ku_xor
    consumes: KU(?28), KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #49  [KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))]
■ #49  d_xor_0
    consumes: KD(xor(~?25, pair(~?23, ~?24))), KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #41  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    actions:  KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    ⤷ before #38  [KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))]
■ #38  d_xor_0
    consumes: KD(xor(~?19, pair(~?17, ~?18))), KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #30  coerce
    consumes: KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    actions:  KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    ⤷ before #27  [KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))]
■ #27  d_xor_0
    consumes: KD(xor(~?13, pair(~?11, ~?12))), KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    ⤷ before #19  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #19  coerce
    consumes: KD(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    actions:  KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    ⤷ before #16  [KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))]
■ #16  d_xor_0
    consumes: KD(xor(~?7, pair(~?5, ~?6))), KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    ⤷ before #3  [KD(~?0) ?]
■ #3  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: isFresh(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))); (#49, 0) ~~> (#41, 0); (#42, 0) ~~> (#41, 0); (#38, 0) ~~> (#30, 0); (#31, 0) ~~> (#30, 0); (#27, 0) ~~> (#19, 0); (#20, 0) ~~> (#19, 0); (#16, 0) ~~> (#3, 0); (#9, 0) ~~> (#3, 0); (∃#1. K(~?0) @ #1)
other goals of this leaf that are not solved:
  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) at #52: no source
  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) at #49: no source
  KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) at #38: no source
  KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) at #27: no source
  KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) at #16: no source
  KU(~?0) at #2: no source
28 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?19
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?19
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?30)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?29), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?29), ?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), ?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 5` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(?30, ?31)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step
  … and 16 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  certify

/-! ## A solved leaf -/

/--
error: certify_all_traces: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (34 steps):
  1. open the witness of (∃#1. K(~?2) @ #1) → K(~?2) @ #2
  2. `origin K` — the step that emitted K(~?2) → isend at #2
  3. `origin Secret` — the step that emitted Secret($?0, $?1, ~?2) → case 1 of 2: b2Send at #0
  4. `chase St_R_1` — case-split the sources of St_R_1($?0, ~?4, $?1, ~?6, ~?2) → r1Receive at #4
  5. `chase Setup_R` — case-split the sources of Setup_R($?0, ~?4, $?1, ~?6) → initB at #9
  6. `chase Psk` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #11
  7. `origin KU 1` — the step that emitted KU(senc(pair($1, ~?2), ~?6)) → case 2 of 4: i1Send at #14
  8. substitute senc(pair($1, ~?2), ~?6) for ?7, which the context defines so
  9. substitute ~?6 for ?11, which the context defines so
  10. substitute ~?2 for ?12, which the context defines so → ~?2 = ~?2
  11. `origin KU 2` — the step that emitted KU(~?2) → case 2 of 3: kd_snd at #27
  12. substitute senc(pair($1, ~?2), ~?6) for ?13, which the context defines so
  13. substitute ~?2 for ?18, which the context defines so
  14. `collide 2` — the steps that take Fr(~?2) coincide, and so do those that generate it
  15. #14 and #19 are one step: its nodes have one rule, and equal parameters
  16. substitute ~?6 for ?17, which the context defines so
  17. substitute $?0 for ?16, which the context defines so
  18. substitute ~?9 for ?15, which the context defines so
  19. substitute $?1 for ?14, which the context defines so
  20. the edges #19.1 → #18.0 and #14.1 → #13.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #18
  21. `origin KU 1` — the step that emitted KU(~?6) → case 1 of 3: revealPsk at #29
  22. `chase Psk 1` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #30
  23. the chain (#28, 0) ~~> (#26, 0) ends there, or takes a deconstruction step
  24. substitute ~?6 for ?19, which the context defines so
  25. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  26. #11 and #30 are one step: its nodes have one rule, and equal parameters
  27. substitute $?0 for ?21, which the context defines so
  28. substitute $?1 for ?20, which the context defines so
  29. `chase Setup_I 1` — case-split the sources of Setup_I($?1, ~?9, $?0, ~?6) → initA at #32
  30. `chase Psk 1` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #34
  31. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  32. #30 and #34 are one step: its nodes have one rule, and equal parameters
  33. substitute $?0 for ?10, which the context defines so
  34. substitute $?1 for ?8, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #10  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #9  [Fr(~?4)]
■ #12 = #31 = #35  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #11  [Fr(~?6)]
■ #17 = #22  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #14  [Fr(~?2)]
■ #33  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #32  [Fr(~?9)]
■ #11 = #30 = #34  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?1, $?0, ~?6)
    ⤷ before #32  [Psk($?1, $?0, ~?6)]
    ⤷ before #29  [Psk($?1, $?0, ~?6)]
    ⤷ before #9  [Psk($?1, $?0, ~?6)]
■ #9  initB
    consumes: Fr(~?4), Psk($?1, $?0, ~?6)
    ⤷ before #4  [Setup_R($?0, ~?4, $?1, ~?6)]
■ #29  revealPsk
    consumes: Psk($?1, $?0, ~?6)
    actions:  Reveal($?1), Reveal($?0)
    ⤷ before #28  [Out(~?6)]
■ #32  initA
    consumes: Fr(~?9), Psk($?1, $?0, ~?6)
    ⤷ before #14  [Setup_I($?1, ~?9, $?0, ~?6)]
■ #14 = #19  i1Send
    consumes: Setup_I($?1, ~?9, $?0, ~?6), Fr(~?2)
    actions:  Running($R, $I, pair(pair($?1, $?0), ~?2)), Fresh(~?2)
    ⤷ before #13  [Out(senc(pair($1, ~?2), ~?6))]
■ #28  irecv
    consumes: Out(~?6)
    ⤷ before #26  [KD(~?6)]
■ #13 = #18  irecv
    consumes: Out(senc(pair($1, ~?2), ~?6))
    ⤷ before #23  [KD(senc(pair($1, ~?2), ~?6))]
    ⤷ before #3  [KD(~?2) ?]
    ⤷ before #8  [KD(senc(pair($1, ~?2), ~?6))]
■ #26  coerce
    consumes: KD(~?6)
    actions:  KU(~?6)
    ⤷ before #23  [KU(~?6)]
■ #8  coerce
    consumes: KD(senc(pair($1, ~?2), ~?6))
    actions:  KU(senc(pair($1, ~?2), ~?6))
    ⤷ before #7  [KU(senc(pair($1, ~?2), ~?6))]
■ #23  kd_sdec
    consumes: KD(senc(pair($1, ~?2), ~?6)), KU(~?6)
    ⤷ before #27  [KD(pair($1, ~?2))]
    ⤷ before #3  [KD(~?2) ?]
■ #7  isend
    consumes: KU(senc(pair($1, ~?2), ~?6))
    actions:  K(senc(pair($1, ~?2), ~?6))
    ⤷ before #4  [In(senc(pair($1, ~?2), ~?6))]
■ #27  kd_snd
    consumes: KD(pair($1, ~?2))
    ⤷ before #3  [KD(~?2) ?]
■ #3  coerce
    consumes: KD(~?2)
    actions:  KU(~?2)
    ⤷ before #2  [KU(~?2)]
■ #4  r1Receive
    consumes: Setup_R($?0, ~?4, $?1, ~?6), In(senc(pair($1, ~?2), ~?6))
    ⤷ before #0  [St_R_1($?0, ~?4, $?1, ~?6, ~?2)]
■ #0  b2Send
    consumes: St_R_1($?0, ~?4, $?1, ~?6, ~?2)
    actions:  Secret($?0, $?1, ~?2), Running($I, $R, pair(pair($?1, $?0), ~?2)), Commit($R, $I, pair(pair($?1, $?0), ~?2)), Honest($?0), Honest($?1)
■ #2  isend
    consumes: KU(~?2)
    actions:  K(~?2)
constraints: (#28, 0) ~~> (#26, 0); (#27, 0) ~~> (#3, 0); (#23, 0) ~~> (#3, 0); (#18, 0) ~~> (#3, 0); (#13, 0) ~~> (#8, 0); (∃#1. K(~?2) @ #1)
other goals of this leaf that are not solved:
  KU(~?6) at #23: no source
  KU(senc(pair($1, ~?2), ~?6)) at #7: no source
  KU(~?2) at #2: no source
17 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?34)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Psk 3` — case-split the sources of Psk(?26, ?27, ?25)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#47, 0) ~~> (#28, 0) ends there, or takes a deconstruction step
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(?2) logged at #3 and #22: one step, #3 = #22))
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#30, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Psk 4` — case-split the sources of Psk(?17, ?18, ?16)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Psk 2` — case-split the sources of Psk(?29, ?30, ?28)
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 5` — the step that emitted KU(~?26)
  … and 5 more
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
open MinimalPSK in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify_all_traces

/-! ## Stuck: a universal guarded by `KU` -/

/--
error: certify_all_traces: stuck: the leaf is not solved, and the search has no move for the condition it fails (formulas: (∀#1. ¬KU(~?0) @ #1) is guarded by `KU` or the built-in `Fresh`: the steps the trace's construction adds log such actions, and the leaf does not record them)
  outside the scope the solved check is designed for: the leaf has a universal guarded by `KU` (or the built-in `Fresh`), or without a guard; the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (13 steps):
  1. `origin KU` — the step that emitted KU(pair($1, ~?0)) → case 2 of 3: kd_sdec at #7
  2. substitute senc(pair($1, ~?0), ~?5) for ?1, which the context defines so
  3. substitute ~?0 for ?6, which the context defines so
  4. `chase Setup_I` — case-split the sources of Setup_I($?2, ~?3, $?4, ~?5) → initA at #11
  5. `chase Psk` — case-split the sources of Psk($?2, $?4, ~?5) → registerPsk at #13
  6. `origin KU 1` — the step that emitted KU(~?5) → case 1 of 3: revealPsk at #16
  7. `chase Psk 1` — case-split the sources of Psk($?2, $?4, ~?5) → registerPsk at #17
  8. the chain (#15, 0) ~~> (#10, 0) ends there, or takes a deconstruction step
  9. substitute ~?5 for ?7, which the context defines so
  10. `collide 5` — the steps that take Fr(~?5) coincide, and so do those that generate it
  11. #13 and #17 are one step: its nodes have one rule, and equal parameters
  12. substitute $?4 for ?9, which the context defines so
  13. substitute $?2 for ?8, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #3  [Fr(~?0)]
■ #12  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #11  [Fr(~?3)]
■ #14 = #18  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #13  [Fr(~?5)]
■ #13 = #17  registerPsk
    consumes: Fr(~?5)
    actions:  Register($?2, $?4, ~?5)
    ⤷ before #16  [Psk($?2, $?4, ~?5)]
    ⤷ before #11  [Psk($?2, $?4, ~?5)]
■ #11  initA
    consumes: Fr(~?3), Psk($?2, $?4, ~?5)
    ⤷ before #3  [Setup_I($?2, ~?3, $?4, ~?5)]
■ #16  revealPsk
    consumes: Psk($?2, $?4, ~?5)
    actions:  Reveal($?2), Reveal($?4)
    ⤷ before #15  [Out(~?5)]
■ #3  i1Send
    consumes: Setup_I($?2, ~?3, $?4, ~?5), Fr(~?0)
    actions:  Running($R, $I, pair(pair($?2, $?4), ~?0)), Fresh(~?0)
    ⤷ before #2  [Out(senc(pair($1, ~?0), ~?5))]
■ #15  irecv
    consumes: Out(~?5)
    ⤷ before #10  [KD(~?5)]
■ #2  irecv
    consumes: Out(senc(pair($1, ~?0), ~?5))
    ⤷ before #7  [KD(senc(pair($1, ~?0), ~?5))]
    ⤷ before #0  [KD(pair($1, ~?0)) ?]
■ #10  coerce
    consumes: KD(~?5)
    actions:  KU(~?5)
    ⤷ before #7  [KU(~?5)]
■ #7  kd_sdec
    consumes: KD(senc(pair($1, ~?0), ~?5)), KU(~?5)
    ⤷ before #0  [KD(pair($1, ~?0)) ?]
■ #0  coerce
    consumes: KD(pair($1, ~?0))
    actions:  KU(pair($1, ~?0))
constraints: (#15, 0) ~~> (#10, 0); (#7, 0) ~~> (#0, 0); (#2, 0) ~~> (#0, 0); (∀#1. ¬KU(~?0) @ #1)
other goals of this leaf that are not solved:
  KU(~?5) at #7: no source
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
  the leaf is not solved: supplies: no edge ends at the premise St_I_1(?0, ?5, ?1, ?7, ~?2) (position 0) of the step at #0
attack extraction: the trace built from this leaf is no attack: step 0 (ku_senc) cannot fire: its premise KU(pair($2, h(~2))) is not in the state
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

/-! ## A chain past its bound

`chain_exp.spthy` sends a Diffie–Hellman share in a pair, and a model over Diffie–Hellman has no
derived sources: the search solves the attacker's knowledge of the exponent by the rules and by
chains.  The chain from the output takes the first projection (`kd_fst` at `#12`), a step of a
destructor rule, and then `d_exp_0`, which reads any term and concludes an exponentiation of it,
so that the next step can be `d_exp_0` again.  Where the chain ends after one such step or two,
its end, an exponentiation, is to be a fresh name, and the variants of the exponentiation leave
no case (the splits of `DefVariants`).  After a third step of the theory's deconstruction rules
(at `#21`, after `d_exp_0` at `#13` and again at `#17`; the chain-depth bound counts those three
steps, and not the projection before them) the search defers a chain's next step to its last
tier, and takes the step there.  It takes no projection there: the theory tells a tower of
exponentiations over `'g'` apart from a pair (`GTermPattern.towerApart`).  In the report's leaf
the chain takes `d_exp_0` fifteen times more (from `#25` to `#81`), each step reading the
exponentiation before it in normal form (`Node.conclusionN?`), `'g'` to a product, and ends at
the secret, which it defines as `'g'` to the product of `~x` and the eighteen exponents the steps
read; the fuel runs out before the split of that exponentiation on its variants, which shows it
is no fresh name.  Every other leaf runs out of fuel too: past eight open leaves the search
explores a case by the steps that cost no fuel only.

The pair's second component is a product of two exponents, outside an exponent, so `Share` fails
the multiplication restriction (`DHGroup.multRestrictedB`): a criterion that rests on the
restriction, and would close a deconstruction of an exponentiation that follows another, does
not apply to this model, and the fuel is what ends its chains. -/

tamarin_theory_file "../Spthy/spthy/chain_exp.spthy"

#guard Tamalean.Theories.DHGroup.unrestrictedRules ChainExp.theorySymbols ChainExp.registry ==
  ["Share"]

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: split the definition ?0 = exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)) on the variants of exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: equations and sorts: exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)) is no fresh name, and the leaf sorts it fresh
attack extraction: the trace built from this leaf is no attack: step 18 (fr) cannot fire: its parameter exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~4, ~7), ~9), ~11), ~13), ~15), ~17), ~19), ~21), ~23), ~25), ~27), ~29), ~31), ~33), ~35), ~37), ~39), ~41)) is not a fresh name (and none of the other 69 open leaves gives one)
path from the goal (27 steps):
  1. open the witness of (∃#1. K(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) @ #1) → K(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) @ #2
  2. `origin K` — the step that emitted K(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) → isend at #2
  3. `origin Secret` — the step that emitted Secret(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) → Share at #0
  4. `origin KU` — the step that emitted KU(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) → case 1 of 9: coerce at #3
  5. `chase KD` — case-split the sources of KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) → irecv at #7
  6. `chase Out` — case-split the sources of Out(pair(exp($g, ~?4), mult(~?4, ~?5))) → Share at #8
  7. substitute pair(exp($g, ~?4), mult(~?4, ~?5)) for ?3, which the context defines so
  8. the chain (#7, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 8: kd_fst at #12
  9. the chain (#12, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #13
  10. the chain (#13, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #17
  11. the chain (#17, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #21
  12. the chain (#21, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #25
  13. the chain (#25, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #29
  14. the chain (#29, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #33
  15. the chain (#33, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #37
  16. the chain (#37, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #41
  17. the chain (#41, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #45
  18. the chain (#45, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #49
  19. the chain (#49, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #53
  20. the chain (#53, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #57
  21. the chain (#57, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #61
  22. the chain (#61, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #65
  23. the chain (#65, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #69
  24. the chain (#69, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #73
  25. the chain (#73, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #77
  26. the chain (#77, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #81
  27. the chain (#81, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 1 of 6
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))
    ⤷ before #0  [Fr(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?, Fr(~?2) ?]
■ #6  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?, Fr(~?2) ?]
■ #9  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #8  [Fr(~?4) ?, Fr(~?5) ?]
■ #11  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #8  [Fr(~?4) ?, Fr(~?5) ?]
■ #16  KU(?7)
    ⤷ before #13  [KD(exp($g, ~?4)) ?, KU(?7)]
■ #20  KU(?9)
    ⤷ before #17  [KD(exp($g, mult(~?4, ?7))) ?, KU(?9)]
■ #24  KU(?11)
    ⤷ before #21  [KD(exp($g, mult(mult(~?4, ?7), ?9))) ?, KU(?11)]
■ #28  KU(?13)
    ⤷ before #25  [KD(exp($g, mult(mult(mult(~?4, ?7), ?9), ?11))) ?, KU(?13)]
■ #32  KU(?15)
    ⤷ before #29  [KD(exp($g, mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13))) ?, KU(?15)]
■ #36  KU(?17)
    ⤷ before #33  [KD(exp($g, mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15))) ?, KU(?17)]
■ #40  KU(?19)
    ⤷ before #37  [KD(exp($g, mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17))) ?, KU(?19)]
■ #44  KU(?21)
    ⤷ before #41  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19))) ?, KU(?21)]
■ #48  KU(?23)
    ⤷ before #45  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21))) ?, KU(?23)]
■ #52  KU(?25)
    ⤷ before #49  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23))) ?, KU(?25)]
■ #56  KU(?27)
    ⤷ before #53  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25))) ?, KU(?27)]
■ #60  KU(?29)
    ⤷ before #57  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27))) ?, KU(?29)]
■ #64  KU(?31)
    ⤷ before #61  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29))) ?, KU(?31)]
■ #68  KU(?33)
    ⤷ before #65  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31))) ?, KU(?33)]
■ #72  KU(?35)
    ⤷ before #69  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33))) ?, KU(?35)]
■ #76  KU(?37)
    ⤷ before #73  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35))) ?, KU(?37)]
■ #80  KU(?39)
    ⤷ before #77  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37))) ?, KU(?39)]
■ #84  KU(?41)
    ⤷ before #81  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39))) ?, KU(?41)]
■ #0  Share
    consumes: Fr(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))), Fr(~?2)
    actions:  Secret(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))
■ #8  Share
    consumes: Fr(~?4), Fr(~?5)
    actions:  Secret(~?4)
    ⤷ before #7  [Out(pair(exp($g, ~?4), mult(~?4, ~?5)))]
■ #7  irecv
    consumes: Out(pair(exp($g, ~?4), mult(~?4, ~?5)))
    ⤷ before #12  [KD(pair(exp($g, ~?4), mult(~?4, ~?5)))]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #12  kd_fst
    consumes: KD(pair(exp($g, ~?4), mult(~?4, ~?5)))
    ⤷ before #13  [KD(exp($g, ~?4)) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #13  d_exp_0
    consumes: KD(exp($g, ~?4)), KU(?7)
    ⤷ before #17  [KD(exp($g, mult(~?4, ?7))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #17  d_exp_0
    consumes: KD(exp($g, mult(~?4, ?7))), KU(?9)
    ⤷ before #21  [KD(exp($g, mult(mult(~?4, ?7), ?9))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #21  d_exp_0
    consumes: KD(exp($g, mult(mult(~?4, ?7), ?9))), KU(?11)
    ⤷ before #25  [KD(exp($g, mult(mult(mult(~?4, ?7), ?9), ?11))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #25  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(~?4, ?7), ?9), ?11))), KU(?13)
    ⤷ before #29  [KD(exp($g, mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #29  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13))), KU(?15)
    ⤷ before #33  [KD(exp($g, mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #33  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15))), KU(?17)
    ⤷ before #37  [KD(exp($g, mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #37  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17))), KU(?19)
    ⤷ before #41  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #41  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19))), KU(?21)
    ⤷ before #45  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #45  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21))), KU(?23)
    ⤷ before #49  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #49  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23))), KU(?25)
    ⤷ before #53  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #53  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25))), KU(?27)
    ⤷ before #57  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #57  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27))), KU(?29)
    ⤷ before #61  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #61  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29))), KU(?31)
    ⤷ before #65  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #65  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31))), KU(?33)
    ⤷ before #69  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #69  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33))), KU(?35)
    ⤷ before #73  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #73  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35))), KU(?37)
    ⤷ before #77  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #77  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37))), KU(?39)
    ⤷ before #81  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39))) ?]
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #81  d_exp_0
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39))), KU(?41)
    ⤷ before #3  [KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) ?]
■ #3  coerce
    consumes: KD(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))
    actions:  KU(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))
    ⤷ before #2  [KU(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))]
■ #2  isend
    consumes: KU(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))
    actions:  K(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41)))
constraints: (#81, 0) ~~> (#3, 0); (#77, 0) ~~> (#3, 0); (#73, 0) ~~> (#3, 0); (#69, 0) ~~> (#3, 0); (#65, 0) ~~> (#3, 0); (#61, 0) ~~> (#3, 0); (#57, 0) ~~> (#3, 0); (#53, 0) ~~> (#3, 0); (#49, 0) ~~> (#3, 0); (#45, 0) ~~> (#3, 0); (#41, 0) ~~> (#3, 0); (#37, 0) ~~> (#3, 0); (#33, 0) ~~> (#3, 0); (#29, 0) ~~> (#3, 0); (#25, 0) ~~> (#3, 0); (#21, 0) ~~> (#3, 0); (#17, 0) ~~> (#3, 0); (#13, 0) ~~> (#3, 0); (#12, 0) ~~> (#3, 0); (#7, 0) ~~> (#3, 0); isFresh(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))); (∃#1. K(exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39), ?41))) @ #1)
69 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#85, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#85, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#85, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#85, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: split the definition ?0 = exp(?40, exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39))) on the variants of exp(?40, exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39)))
  - out of fuel: this path used up its fuel; the search's next move there: split exp(?40, exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39))) = pair(?41, ?42) on the variants of exp(?40, exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39)))
  - out of fuel: this path used up its fuel; the search's next move there: split exp(?40, exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39))) = pair(?41, ?42) on the variants of exp(?40, exp($g, mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(mult(~?4, ?7), ?9), ?11), ?13), ?15), ?17), ?19), ?21), ?23), ?25), ?27), ?29), ?31), ?33), ?35), ?37), ?39)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#83, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#83, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#83, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#83, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#81, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  … and 57 more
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

/-! `refute 16` leaves the branches it does not finish open.  Two of its plans have a leaf that
`grind` proves only from the few constraints the search's closing test needs, and not from the
leaf's whole part: before the leaf tactics tried those first, both stayed open, as plans whose
leaf is not proved. -/

/--
info: refute: 35 leaf goal(s) remain open — finish with `realize`/`rstep`, or add sources so the chase can close them:
  1. out of fuel: this path used up its fuel; the search's next move there: the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step
  2. out of fuel: this path used up its fuel; the search's next move there: the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step
  3. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?5
  4. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?5
  5. out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?18)
  6. out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), $?17), pair(~?5, ~?6)), pair(~?11, ~?12)))
  7. out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), $?17), ?19), pair(~?5, ~?6)), pair(~?11, ~?12)))
  8. no source for the attacker fact KU(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12))) at #30
  9. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?18, ?19) = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?19: ?19 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), ?18), pair(~?5, ~?6)), pair(~?11, ~?12))
  10. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve zero() = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?16: ?16 = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))
  11. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?18, ?19) = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?16: ?16 = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(?18, ?19))
  12. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  13. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split pair(?16, ?17) and pair(~?5, ~?6), atoms of pair(?16, ?17) = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)): equal or apart
  14. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?16, ?17) = xor(xor(~?13, ?15), pair(~?11, ~?12)) for ?15: ?15 = xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))
  15. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?16, ?17) = xor(xor(~?13, ?15), pair(~?11, ~?12)) for ?15: ?15 = xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))
  16. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#31, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  17. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#31, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  18. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  19. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  20. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  21. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  22. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?10, ?11) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?11: ?11 = xor(xor(xor(~?0, ~?7), ?10), pair(~?5, ~?6))
  23. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split zero() = xor(xor(~?0, ~?7), pair(~?5, ~?6)) on the ways to identify its nonces
  24. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split pair(?10, ?11) and pair(~?5, ~?6), atoms of pair(?10, ?11) = xor(xor(~?0, ~?7), pair(~?5, ~?6)): equal or apart
  25. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(~?7, ?9), pair(~?5, ~?6)) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  26. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(~?7, ?9), pair(~?5, ~?6)) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  27. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#20, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  28. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#20, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  29. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#16, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  30. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#9, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  31. no source for the attacker fact KU(~?0) at #2
  32. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `collide 0` — the steps that take Fr(~?0) coincide, and so do those that generate it
  33. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?4, ?5) = xor(?4, ?5) for ?5: ?5 = xor(xor(?4, ?5), ?4)
  34. no source for the attacker fact KU(zero()) at #2
  35. nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
---
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  refute 16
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
