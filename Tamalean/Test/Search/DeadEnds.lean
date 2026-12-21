module

public import Tamalean.Test.Attacker.XorGap
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.RefutationVisualize
meta import Tamalean.Test.Attacker.XorGap
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.RefutationVisualize
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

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
  knowledge of a sum that grows by one output of `R` each round, and runs out of fuel at the
  chain from the next output.  With a step's facts read in normal form, the attacker's own steps
  explain such a sum too: `ku_xor` from the `KU` of a variable and of the sum with it, which
  `gen_fresh` takes as a fresh name.  That leaf sorts fresh a sum of names with the variable among
  them; the search names the sum and solves its equation for the variable (`nameTerm`, then
  `solveFor`), so it is not stuck there.  Past `rawLeafBound` open leaves the search explores
  each later case by the steps that cost no fuel only, and some leaves end there.  Over the
  model's own source the search does not find the attack either
  (`Tamalean/Test/Attacker/XorGap.lean`);
* **a solved leaf** — nonce secrecy without the compromise escape is false; every leaf the
  search leaves open passes the solved check.  In the one reported, an initiator sends its nonce
  under the key, the responder takes it, and the attacker has the key revealed and decrypts the
  nonce.  The key is registered for the responder, for the initiator and for the reveal, and the
  search identifies each `registerPsk` step with the first when it appears, and in the same step
  the `fr` steps that generate the key (steps 11 and 12 of the path, 24, and 29 and 30): the
  leaf has one of each.  The report is that of `certify_all_traces`, which builds no
  trace and says so, and whose search runs without redundancy criteria, which the report says
  too; `certify` builds the attack from its leaf and prints it (`AttackExtraction`).  The search
  reads the model's source table over every trace: the cases of its entries for the attacker's
  knowledge of the ciphertext, of the nonce and of the key (steps 7, 15 and 27) bring the steps
  that send them, back to the key's registration, and the search identifies these with the
  steps it has, the two receptions of the ciphertext as one (step 26).  The trace read off the
  leaf has a step for each class of its nodes (`SolvedForm.laidTrace`), so the check decides it
  with no search;
* **a solved leaf with a universal guarded by `KU`** — `KU(<'1', x>) ⇒ KU(x)` is false in
  Tamalean's traces (see `Pairing`); the search follows the pair back to an initiator's first
  message and has no move left.  The leaf is solved: the negated lemma's universal
  `∀#1. ¬KU(~?0) @ #1` has no instance, the leaf observing no `KU` of the nonce, and the trace
  read off a solved leaf logs a `KU` only where the leaf observes it, as Tamarin matches a guard
  against every action of a system.  The report says that the lemma is probably false, and that
  the leaf is outside the scope the check is designed for, the search running without criteria.
  The lemma mentions `KU`, so the bridge to non-redundant traces does not apply and `certify`
  refuses it: the report is that of `certify_all_traces`, which searches over every trace and
  builds no trace.  Over non-redundant traces, Tamarin's reading, `certify` proves the lemma
  (`Pairing`); stuck leaves are in `DeadEndsXor`;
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

A report of `certify` where the search stopped at a leaf for want of a move has a line on attack
extraction: `certify` builds a trace from the first such leaf, and from no other, and the line
says why that leaf, the one reported, gives none (the first constraint the construction cannot
meet).  A report where every leaf ran out of fuel has no such line: no trace is built from a leaf
where the fuel ran out.  A report of `certify_all_traces` has none.  (`AttackExtraction` has the
lemmas whose leaves do give an attack.)

A report also lists the headline of every other leaf that fails.  No report names a bound of
the search: past each bound the search defers the move and does not withhold it
(`Search.goalTiers`).  So a path that keeps taking such moves ends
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

open Tamalean.Spec

namespace Tamalean.Test.Search.DeadEnds

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal Tamalean.Test.Attacker

/-! ## An equation between sums, modulo xor

The xor gap's model states a source of its own (`certify using Sources.graphSources`).  The
reports here are those of the search without it, as without a `using` clause, and without the
model's table, which the frontend registers (here left out): the attacker's knowledge is solved by
the rules and by chains. -/

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria XorPairGap.registry := ⟨[]⟩

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: the chain (#60, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: the chain from conclusion 0 at #60 to premise 0 at #52 is open: it has not ended, and it was not unfolded
path from the goal (40 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  3. `origin K` — the step that emitted K(~?0) → isend at #2
  4. `origin KU` — the step that emitted KU(~?0) → case 1 of 6: coerce at #8
  5. `chase KD` — case-split the sources of KD(~?0) → irecv at #9
  6. `chase Out` — case-split the sources of Out(xor(~?7, pair(~?5, ~?6))) → case 1 of 2: R at #10
  7. substitute xor(~?7, pair(~?5, ~?6)) for ?4, which the context defines so
  8. the chain (#9, 0) ~~> (#8, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #16
  9. the chain (#16, 0) ~~> (#8, 0) ends there, or takes a deconstruction step → case 1 of 5
  10. solve xor(xor(~?7, xor(xor(~?0, ~?7), pair(~?5, ~?6))), pair(~?5, ~?6)) = ~?0 for ?9: ?9 = xor(xor(~?0, ~?7), pair(~?5, ~?6))
  11. substitute xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?9, which the context defines so
  12. `origin KU #19` — the step that emitted KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → case 1 of 6: coerce at #19
  13. `chase KD #19` — case-split the sources of KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → irecv at #20
  14. `chase Out #20` — case-split the sources of Out(xor(~?13, pair(~?11, ~?12))) → case 1 of 2: R at #21
  15. substitute xor(~?13, pair(~?11, ~?12)) for ?10, which the context defines so
  16. the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #27
  17. the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  18. solve xor(xor(~?13, xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))), pair(~?11, ~?12)) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?15: ?15 = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))
  19. substitute xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?15, which the context defines so
  20. `origin KU #30` — the step that emitted KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → case 1 of 6: coerce at #30
  21. `chase KD #30` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → irecv at #31
  22. `chase Out #31` — case-split the sources of Out(xor(~?19, pair(~?17, ~?18))) → case 1 of 2: R at #32
  23. substitute xor(~?19, pair(~?17, ~?18)) for ?16, which the context defines so
  24. the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #38
  25. the chain (#38, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 1 of 5
  26. solve xor(xor(~?19, xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))), pair(~?17, ~?18)) = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?21: ?21 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))
  27. substitute xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?21, which the context defines so
  28. `origin KU #41` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → case 1 of 6: coerce at #41
  29. `chase KD #41` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → irecv at #42
  30. `chase Out #42` — case-split the sources of Out(xor(~?25, pair(~?23, ~?24))) → case 1 of 2: R at #43
  31. substitute xor(~?25, pair(~?23, ~?24)) for ?22, which the context defines so
  32. the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #49
  33. the chain (#49, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 1 of 5
  34. solve xor(xor(~?25, xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), pair(~?23, ~?24)) = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?27: ?27 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))
  35. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?27, which the context defines so
  36. `origin KU #52` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → case 1 of 6: coerce at #52
  37. `chase KD #52` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → irecv at #53
  38. `chase Out #53` — case-split the sources of Out(xor(~?31, pair(~?29, ~?30))) → case 1 of 2: R at #54
  39. substitute xor(~?31, pair(~?29, ~?30)) for ?28, which the context defines so
  40. the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #60
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #3  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #5  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #7  fr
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
■ #55  fr
    actions:  FreshBuiltin(~?29)
    ⤷ before #54  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #57  fr
    actions:  FreshBuiltin(~?30)
    ⤷ before #54  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #59  fr
    actions:  FreshBuiltin(~?31)
    ⤷ before #54  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #63  KU(?33)
    ⤷ before #60  [KD(xor(~?31, pair(~?29, ~?30))) ?, KU(?33)]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
■ #10  R
    consumes: Fr(~?5), Fr(~?6), Fr(~?7)
    actions:  Secret(~?5)
    ⤷ before #9  [Out(xor(~?7, pair(~?5, ~?6)))]
■ #21  R
    consumes: Fr(~?11), Fr(~?12), Fr(~?13)
    actions:  Secret(~?11)
    ⤷ before #20  [Out(xor(~?13, pair(~?11, ~?12)))]
■ #32  R
    consumes: Fr(~?17), Fr(~?18), Fr(~?19)
    actions:  Secret(~?17)
    ⤷ before #31  [Out(xor(~?19, pair(~?17, ~?18)))]
■ #43  R
    consumes: Fr(~?23), Fr(~?24), Fr(~?25)
    actions:  Secret(~?23)
    ⤷ before #42  [Out(xor(~?25, pair(~?23, ~?24)))]
■ #54  R
    consumes: Fr(~?29), Fr(~?30), Fr(~?31)
    actions:  Secret(~?29)
    ⤷ before #53  [Out(xor(~?31, pair(~?29, ~?30)))]
■ #9  irecv
    consumes: Out(xor(~?7, pair(~?5, ~?6)))
    ⤷ before #16  [KD(xor(~?7, pair(~?5, ~?6)))]
    ⤷ before #8  [KD(~?0) ?]
■ #20  irecv
    consumes: Out(xor(~?13, pair(~?11, ~?12)))
    ⤷ before #27  [KD(xor(~?13, pair(~?11, ~?12)))]
    ⤷ before #19  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #31  irecv
    consumes: Out(xor(~?19, pair(~?17, ~?18)))
    ⤷ before #38  [KD(xor(~?19, pair(~?17, ~?18)))]
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #42  irecv
    consumes: Out(xor(~?25, pair(~?23, ~?24)))
    ⤷ before #49  [KD(xor(~?25, pair(~?23, ~?24)))]
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #53  irecv
    consumes: Out(xor(~?31, pair(~?29, ~?30)))
    ⤷ before #60  [KD(xor(~?31, pair(~?29, ~?30))) ?]
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) ?]
■ #60  d_xor_0
    consumes: KD(xor(~?31, pair(~?29, ~?30))), KU(?33)
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) ?]
■ #52  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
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
    ⤷ before #8  [KD(~?0) ?]
■ #8  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: (#60, 0) ~~> (#52, 0); (#53, 0) ~~> (#52, 0); (#49, 0) ~~> (#41, 0); (#42, 0) ~~> (#41, 0); (#38, 0) ~~> (#30, 0); (#31, 0) ~~> (#30, 0); (#27, 0) ~~> (#19, 0); (#20, 0) ~~> (#19, 0); (#16, 0) ~~> (#8, 0); (#9, 0) ~~> (#8, 0); (∃#1. K(~?0) @ #1)
28 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?25
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#56, 0) ~~> (#55, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#56, 0) ~~> (#55, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out #56` — case-split the sources of Out(?31)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD #58` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), ?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU #56` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), $?33), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU #56` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), ~?33), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #61` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), ?31), ?33), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #56` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(?33, ?34)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #53` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #58` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), ?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #53` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(?30, ?31)))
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
the search stopped here, at the first leaf with no move left: no plan closes the goal then, and the search does not explore the cases after this leaf
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (41 steps):
  1. open the witness of (∃#1. K(~?14) @ #1) → K(~?14) @ #2
  2. `origin K` — the step that emitted K(~?14) → isend at #2
  3. `origin Secret` — the step that emitted Secret($?0, $?1, ~?14) → case 1 of 2: b2Send at #0
  4. `chase St_R_1` — case-split the sources of St_R_1($?0, ~?4, $?1, ~?6, ~?14) → registerPsk at #11
  5. `origin KU #8` — the step that emitted KU(senc(pair($1, ~?14), ~?6)) → case 1 of 3: registerPsk at #20
  6. substitute senc(pair($1, ~?14), ~?6) for ?9, which the context defines so
  7. substitute ~?6 for ?13, which the context defines so
  8. substitute ~?14 for ?2, which the context defines so
  9. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  10. #11 and #20 are one step: its nodes have one rule, and equal parameters
  11. substitute $?0 for ?12, which the context defines so
  12. substitute $?1 for ?10, which the context defines so
  13. #11 = #20: rename #20 to #11, and keep one copy of what becomes one
  14. #12 = #21: rename #21 to #12, and keep one copy of what becomes one
  15. `origin KU #3` — the step that emitted KU(~?14) → case 2 of 3: kd_snd at #35
  16. substitute senc(pair($1, ~?14), ~?6) for ?16, which the context defines so
  17. substitute ~?14 for ?21, which the context defines so
  18. `collide 14` — the steps that take Fr(~?14) coincide, and so do those that generate it
  19. #14 and #23 are one step: its nodes have one rule, and equal parameters
  20. substitute ~?6 for ?20, which the context defines so
  21. substitute $?0 for ?19, which the context defines so
  22. substitute ~?11 for ?18, which the context defines so
  23. substitute $?1 for ?17, which the context defines so
  24. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  25. `collide 11` — the steps that take Fr(~?11) coincide, and so do those that generate it
  26. the edges #23.1 → #22.0 and #14.1 → #13.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #22
  27. #13 = #22: rename #22 to #13, and keep one copy of what becomes one
  28. #18 = #27: rename #27 to #18, and keep one copy of what becomes one
  29. #19 = #28: rename #28 to #19, and keep one copy of what becomes one
  30. #11 = #29: rename #29 to #11, and keep one copy of what becomes one
  31. #12 = #30: rename #30 to #12, and keep one copy of what becomes one
  32. #14 = #23: rename #23 to #14, and keep one copy of what becomes one
  33. #17 = #26: rename #26 to #17, and keep one copy of what becomes one
  34. `origin KU #34` — the step that emitted KU(~?6) → case 1 of 3: registerPsk at #38
  35. substitute ~?6 for ?23, which the context defines so
  36. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  37. #11 and #38 are one step: its nodes have one rule, and equal parameters
  38. substitute $?0 for ?25, which the context defines so
  39. substitute $?1 for ?24, which the context defines so
  40. #11 = #38: rename #38 to #11, and keep one copy of what becomes one
  41. #12 = #39: rename #39 to #12, and keep one copy of what becomes one
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #10  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #9  [Fr(~?4)]
■ #12  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #11  [Fr(~?6)]
■ #17  fr
    actions:  FreshBuiltin(~?14)
    ⤷ before #14  [Fr(~?14)]
■ #19  fr
    actions:  FreshBuiltin(~?11)
    ⤷ before #18  [Fr(~?11)]
■ #11  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?1, $?0, ~?6)
    ⤷ before #37  [Psk($?1, $?0, ~?6)]
    ⤷ before #18  [Psk($?1, $?0, ~?6)]
    ⤷ before #9  [Psk($?1, $?0, ~?6)]
■ #9  initB
    consumes: Fr(~?4), Psk($?1, $?0, ~?6)
    ⤷ before #4  [Setup_R($?0, ~?4, $?1, ~?6)]
■ #18  initA
    consumes: Fr(~?11), Psk($?1, $?0, ~?6)
    ⤷ before #14  [Setup_I($?1, ~?11, $?0, ~?6)]
■ #37  revealPsk
    consumes: Psk($?1, $?0, ~?6)
    actions:  Reveal($?1), Reveal($?0)
    ⤷ before #36  [Out(~?6)]
■ #14  i1Send
    consumes: Setup_I($?1, ~?11, $?0, ~?6), Fr(~?14)
    actions:  Running($R, $I, pair(pair($?1, $?0), ~?14)), Fresh(~?14)
    ⤷ before #13  [Out(senc(pair($1, ~?14), ~?6))]
■ #36  irecv
    consumes: Out(~?6)
    ⤷ before #34  [KD(~?6)]
■ #13  irecv
    consumes: Out(senc(pair($1, ~?14), ~?6))
    ⤷ before #31  [KD(senc(pair($1, ~?14), ~?6))]
    ⤷ before #3  [KD(~?14) ?]
    ⤷ before #8  [KD(senc(pair($1, ~?14), ~?6))]
■ #34  coerce
    consumes: KD(~?6)
    actions:  KU(~?6)
    ⤷ before #31  [KU(~?6)]
■ #8  coerce
    consumes: KD(senc(pair($1, ~?14), ~?6))
    actions:  KU(senc(pair($1, ~?14), ~?6))
    ⤷ before #7  [KU(senc(pair($1, ~?14), ~?6))]
■ #31  kd_sdec
    consumes: KD(senc(pair($1, ~?14), ~?6)), KU(~?6)
    ⤷ before #35  [KD(pair($1, ~?14))]
    ⤷ before #3  [KD(~?14) ?]
■ #7  isend
    consumes: KU(senc(pair($1, ~?14), ~?6))
    actions:  K(senc(pair($1, ~?14), ~?6))
    ⤷ before #4  [In(senc(pair($1, ~?14), ~?6))]
■ #35  kd_snd
    consumes: KD(pair($1, ~?14))
    ⤷ before #3  [KD(~?14) ?]
■ #3  coerce
    consumes: KD(~?14)
    actions:  KU(~?14)
    ⤷ before #2  [KU(~?14)]
■ #4  r1Receive
    consumes: Setup_R($?0, ~?4, $?1, ~?6), In(senc(pair($1, ~?14), ~?6))
    ⤷ before #0  [St_R_1($?0, ~?4, $?1, ~?6, ~?14)]
■ #0  b2Send
    consumes: St_R_1($?0, ~?4, $?1, ~?6, ~?14)
    actions:  Secret($?0, $?1, ~?14), Running($I, $R, pair(pair($?1, $?0), ~?14)), Commit($R, $I, pair(pair($?1, $?0), ~?14)), Honest($?0), Honest($?1)
■ #2  isend
    consumes: KU(~?14)
    actions:  K(~?14)
constraints: (#36, 0) ~~> (#34, 0); (#35, 0) ~~> (#3, 0); (#31, 0) ~~> (#3, 0); (#13, 0) ~~> (#3, 0); (#13, 0) ~~> (#8, 0); (∃#1. K(~?14) @ #1)
other goals of this leaf that are not solved:
  KU(~?6) at #31: no source
  KU(senc(pair($1, ~?14), ~?6)) at #7: no source
  KU(~?14) at #2: no source
(to continue by hand over every trace, enter the lemma with `refute_enter all_traces`, then `steps?`, `chase`, `certify_leaf` or `refute`.)
-/
#guard_msgs in
open MinimalPSK in
example : model.Holds
    (tamarinFormula All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify_all_traces

/-! ## A solved leaf with a universal guarded by `KU` -/

/--
error: certify_all_traces: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the search runs without redundancy criteria
the search stopped here, at the first leaf with no move left: no plan closes the goal then, and the search does not explore the cases after this leaf
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (11 steps):
  1. `origin KU` — the step that emitted KU(pair($1, ~?8)) → case 1 of 2: kd_sdec at #11
  2. substitute senc(pair($1, ~?8), ~?7) for ?3, which the context defines so
  3. substitute ~?8 for ?0, which the context defines so
  4. `origin KU #14` — the step that emitted KU(~?7) → case 1 of 3: registerPsk at #17
  5. substitute ~?7 for ?10, which the context defines so
  6. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  7. #9 and #17 are one step: its nodes have one rule, and equal parameters
  8. substitute $?6 for ?12, which the context defines so
  9. substitute $?4 for ?11, which the context defines so
  10. #9 = #17: rename #17 to #9, and keep one copy of what becomes one
  11. #10 = #18: rename #18 to #10, and keep one copy of what becomes one
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #3  [Fr(~?8)]
■ #8  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #7  [Fr(~?5)]
■ #10  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #9  [Fr(~?7)]
■ #9  registerPsk
    consumes: Fr(~?7)
    actions:  Register($?4, $?6, ~?7)
    ⤷ before #16  [Psk($?4, $?6, ~?7)]
    ⤷ before #7  [Psk($?4, $?6, ~?7)]
■ #7  initA
    consumes: Fr(~?5), Psk($?4, $?6, ~?7)
    ⤷ before #3  [Setup_I($?4, ~?5, $?6, ~?7)]
■ #16  revealPsk
    consumes: Psk($?4, $?6, ~?7)
    actions:  Reveal($?4), Reveal($?6)
    ⤷ before #15  [Out(~?7)]
■ #3  i1Send
    consumes: Setup_I($?4, ~?5, $?6, ~?7), Fr(~?8)
    actions:  Running($R, $I, pair(pair($?4, $?6), ~?8)), Fresh(~?8)
    ⤷ before #2  [Out(senc(pair($1, ~?8), ~?7))]
■ #15  irecv
    consumes: Out(~?7)
    ⤷ before #14  [KD(~?7)]
■ #2  irecv
    consumes: Out(senc(pair($1, ~?8), ~?7))
    ⤷ before #11  [KD(senc(pair($1, ~?8), ~?7))]
    ⤷ before #0  [KD(pair($1, ~?8)) ?]
■ #14  coerce
    consumes: KD(~?7)
    actions:  KU(~?7)
    ⤷ before #11  [KU(~?7)]
■ #11  kd_sdec
    consumes: KD(senc(pair($1, ~?8), ~?7)), KU(~?7)
    ⤷ before #0  [KD(pair($1, ~?8)) ?]
■ #0  coerce
    consumes: KD(pair($1, ~?8))
    actions:  KU(pair($1, ~?8))
constraints: (#15, 0) ~~> (#14, 0); (#11, 0) ~~> (#0, 0); (#2, 0) ~~> (#0, 0); (∀#1. ¬KU(~?8) @ #1)
other goals of this leaf that are not solved:
  KU(~?7) at #11: no source
(to continue by hand over every trace, enter the lemma with `refute_enter all_traces`, then `steps?`, `chase`, `certify_leaf` or `refute`.)
-/
#guard_msgs in
open MinimalPSK in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- Stated against the textbook attacker, the tactics refuse it
-- before any search (`Tamalean/Test/Textbook/Tactics.lean`).
example : ModuloTheory.Holds registry
    (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify_all_traces

/-! ## Out of fuel -/

/--
error: certify: out of fuel: this path used up the fuel bound of 2 proof steps; the search's next move there: `chase St_I_1` — case-split the sources of St_I_1(?0, ?5, ?1, ?7, ~?2)
  raise it (`certify 4`) or continue by hand
  the leaf is not solved: supplies: no edge ends at the premise St_I_1(?0, ?5, ?1, ?7, ~?2) (position 0) of the step at #0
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
    model.Holds (tamarinFormula
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify 2

/-! ## A chain past its bound, on a model outside the built-in criteria

`chain_exp.spthy` sends a Diffie–Hellman share in a pair, and a model over Diffie–Hellman has no
derived sources: the search solves the attacker's knowledge of the exponent by the rules and by
chains, where `d_exp_0` reads any term and concludes an exponentiation of it, so that a chain can
take it again and again.  The pair's second component is a product of two exponents, outside an
exponent, so `Share` fails the multiplication restriction (`DHGroup.multRestrictedB`).  Normal
deduction, which rests on the restriction and closes a deconstruction of an exponentiation that
follows another, is part of the one set of built-in criteria, so the frontend reports an error
and declares the model without criteria.  `certify` then refuses its lemma; before the one set,
the model had the criteria without normal deduction, and the search ran out of fuel in such a
chain. -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Share`
-/
#guard_msgs (substring := true) in
tamarin_theory_file "../Spthy/spthy/chain_exp.spthy"

#guard Tamalean.Metatheory.Theories.DHGroup.unrestrictedRules ChainExp.theorySymbols ChainExp.registry ==
  ["Share"]

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does not apply to it: the model has no redundancy criteria
-/
#guard_msgs (substring := true) in
example : ChainExp.Lemmas.secret := by
  certify

/-! ## The step tactics -/

/--
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: `origin Secret` — the step that emitted Secret(?0)
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  close_suffix

/-! `refute 15` leaves the branches it does not finish open.  Two of its plans have a leaf that
`grind` proves only from the few constraints the search's closing test needs, and not from the
leaf's whole part: before the leaf tactics tried those first, both stayed open, as plans whose
leaf is not proved.  `close_suffix` at the first open leaf names the move `refute` names there:
the leaf records the opening of `∃#1. K(~?0) @ #1`, which the step tactics do not offer again
(`Tamalean/Test/Tactics/StepsSolved.lean`). -/

/--
info: refute: 40 leaf goal(s) remain open — finish with `realize`/`rstep`, or add sources so the chase can close them:
  1. out of fuel: this path used up its fuel; the search's next move there: the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step
  2. out of fuel: this path used up its fuel; the search's next move there: the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step
  3. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?5
  4. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?5
  5. out of fuel: this path used up its fuel; the search's next move there: `chase Out #34` — case-split the sources of Out(?13)
  6. out of fuel: this path used up its fuel; the search's next move there: `chase KD #31` — case-split the sources of KD(xor(xor(xor(xor(xor(~?0, ~?7), ~?11), $?13), pair(~?5, ~?6)), pair(~?9, ~?10)))
  7. out of fuel: this path used up its fuel; the search's next move there: `origin KU #36` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?11), $?13), ?14), pair(~?5, ~?6)), pair(~?9, ~?10)))
  8. out of fuel: this path used up its fuel; the search's next move there: `chase KD #31` — case-split the sources of KD(xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ~?13), pair(~?5, ~?6)), pair(~?9, ~?10)))
  9. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  10. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: name xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ~?13), pair(~?5, ~?6)), pair(~?9, ~?10)) by a new variable, for isFresh(xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ~?13), pair(~?5, ~?6)), pair(~?9, ~?10)))
  11. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?14, ?15) = xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ~?13), pair(~?5, ~?6)), pair(~?9, ~?10)) for ?15: ?15 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ~?13), ?14), pair(~?5, ~?6)), pair(~?9, ~?10))
  12. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  13. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split pair(?14, ?15) and pair(~?5, ~?6), atoms of pair(?14, ?15) = xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ~?13), pair(~?5, ~?6)), pair(~?9, ~?10)): equal or apart
  14. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?13, ?14) = xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ?12), pair(~?5, ~?6)), pair(~?9, ~?10)) for ?14: ?14 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ?12), ?13), pair(~?5, ~?6)), pair(~?9, ~?10))
  15. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve zero() = xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ?12), pair(~?5, ~?6)), pair(~?9, ~?10)) for ?12: ?12 = xor(xor(xor(xor(~?0, ~?7), ~?11), pair(~?5, ~?6)), pair(~?9, ~?10))
  16. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?13, ?14) = xor(xor(xor(xor(xor(~?0, ~?7), ~?11), ?12), pair(~?5, ~?6)), pair(~?9, ~?10)) for ?12: ?12 = xor(xor(xor(xor(xor(~?0, ~?7), ~?11), pair(~?5, ~?6)), pair(~?9, ~?10)), pair(?13, ?14))
  17. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  18. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split pair(?12, ?13) and pair(~?5, ~?6), atoms of pair(?12, ?13) = xor(xor(xor(xor(~?0, ~?7), ~?11), pair(~?5, ~?6)), pair(~?9, ~?10)): equal or apart
  19. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?14, ?15) = xor(xor(~?11, ?13), pair(~?9, ~?10)) for ?13: ?13 = xor(xor(~?11, pair(~?9, ~?10)), pair(?14, ?15))
  20. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?14, ?15) = xor(xor(~?11, ?13), pair(~?9, ~?10)) for ?13: ?13 = xor(xor(~?11, pair(~?9, ~?10)), pair(?14, ?15))
  21. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#31, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  22. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#31, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  23. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  24. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step
  25. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  26. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: name xor(xor(~?0, ~?7), pair(~?5, ~?6)) by a new variable, for isFresh(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
  27. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?8, ?9) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?9: ?9 = xor(xor(xor(~?0, ~?7), ?8), pair(~?5, ~?6))
  28. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split zero() = xor(xor(~?0, ~?7), pair(~?5, ~?6)) on the ways to identify its nonces
  29. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split pair(?8, ?9) and pair(~?5, ~?6), atoms of pair(?8, ?9) = xor(xor(~?0, ~?7), pair(~?5, ~?6)): equal or apart
  30. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(~?7, ?9), pair(~?5, ~?6)) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  31. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(~?7, ?9), pair(~?5, ~?6)) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  32. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#20, 0) ~~> (#8, 0) ends there, or takes a deconstruction step
  33. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#20, 0) ~~> (#8, 0) ends there, or takes a deconstruction step
  34. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#16, 0) ~~> (#8, 0) ends there, or takes a deconstruction step
  35. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#9, 0) ~~> (#8, 0) ends there, or takes a deconstruction step
  36. no source for the attacker fact KU(~?0) at #2
  37. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `collide 0` — the steps that take Fr(~?0) coincide, and so do those that generate it
  38. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?4, ?5) = xor(?4, ?5) for ?5: ?5 = xor(xor(?4, ?5), ?4)
  39. no source for the attacker fact KU(zero()) at #2
  40. nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
---
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step
-/
#guard_msgs in
set_option maxHeartbeats 1000000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  refute 15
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
