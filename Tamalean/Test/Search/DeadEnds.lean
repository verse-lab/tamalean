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

* **an equation between sums, modulo xor** — `secret_s` of the xor gap is false, and without the
  sources the model registers no source refinement is in use for the attacker's knowledge of
  `~s`: the search solves it by the rules and by chains, from the outputs of `R`.  Every such
  chain can take the theory's deconstructions (`d_xor`), whose `KD` premise `x ⊕ y` the checker
  equates with the output as a whole.  A case that equates the secret, a fresh name, with a sum of
  two summands, or a pair with one, is closed by the degrees of the group of xor
  (`Search.groupConflict`), and the search goes on solving the chains' ends for a variable in
  the group (`solveFor`), through the outputs of `R`.  Past the raw-chase bound the search defers
  the chase of the attacker's knowledge of a sum of their parts to its last tier, and takes the
  chase there.  The reported leaf equates `zero()` with a sum of names and pairs, and no move
  solves that equation: the search is stuck there, outside the scope that its solved check is
  designed for (an equation between sums with no variable among the summands).  The first seven
  other leaves ran out of fuel.  Past `rawLeafBound` open leaves the search explores each later
  case by the steps that cost no fuel only, and the remaining leaves end there.  With the model's
  sources `certify` finds the attack (`Tamalean/Test/Attacker/XorGap.lean`);
* **a solved leaf** — nonce secrecy without the compromise escape is false; every leaf the
  search leaves open passes the solved check.  In the one reported, an initiator sends its nonce
  under the key, the responder takes it, and the attacker has the key revealed and decrypts the
  nonce.  The key is registered for the responder, for the initiator and for the reveal, and the
  search identifies each `registerPsk` step with the first when it appears, and in the same step
  the `fr` steps that generate the key (steps 11 and 12 of the path, and 17 and 18): the leaf
  has one of each.  The report is that of `certify_all_traces`, which builds no
  trace and says so, and whose search runs without redundancy criteria, which the report says
  too; `certify` builds the attack from its leaf and prints it (`AttackExtraction`);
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

The solved leaf comes a second time, with a source table as MinimalPSK's sources over every
trace: there the report leaves three other leaves undecided, and does not search the orders of
their classes (`Search.reportVerdicts`).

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

namespace Tamalean.Test.Search.DeadEnds

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Test.Attacker

/-! ## An equation between sums, modulo xor

The xor gap's model registers sources of its own, with which `certify` finds the attack on
`secret_s`.  The reports here are those of the search on the raw sources, which a model has
when it registers none: the attacker's knowledge is solved by the rules and by chains. -/

local instance (priority := high) : DefaultSources XorPairGap.registry := ⟨[]⟩

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: the chain (#58, 0) ~~> (#57, 0) ends there, or takes a deconstruction step
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: the chain from conclusion 0 at #58 to premise 0 at #57 is open: it has not ended, it was not unfolded, and it starts at no message variable
attack extraction: no trace could be built from this leaf: the step at #57 (coerce): KD(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24))) is not explained: no source case of the leaf derives it (and none of the other 34 open leaves gives one)
path from the goal (44 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin K` — the step that emitted K(~?0) → isend at #2
  3. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  4. `chase KU` — case-split the sources of KU(~?0) → case 1 of 6: coerce at #9
  5. KU(~?0) logged at #3 and #9: one step, #3 = #9 → #3 = #9
  6. `chase KD` — case-split the sources of KD(~?0) → irecv at #10
  7. `chase Out` — case-split the sources of Out(xor(pair(~?5, ~?6), ~?7)) → case 1 of 2: R at #11
  8. substitute xor(pair(~?5, ~?6), ~?7) for ?4, which the context defines so
  9. the chain (#10, 0) ~~> (#9, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #17
  10. the chain (#17, 0) ~~> (#9, 0) ends there, or takes a deconstruction step → case 1 of 5
  11. solve xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6))) = ~?0 for ?9: ?9 = xor(xor(~?0, ~?7), pair(~?5, ~?6))
  12. substitute xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?9, which the context defines so
  13. `chase KU 1` — case-split the sources of KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → case 1 of 6: coerce at #21
  14. KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) logged at #20 and #21: one step, #20 = #21 → #20 = #21
  15. `chase KD 1` — case-split the sources of KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → irecv at #22
  16. `chase Out 1` — case-split the sources of Out(xor(pair(~?11, ~?12), ~?13)) → case 1 of 2: R at #23
  17. substitute xor(pair(~?11, ~?12), ~?13) for ?10, which the context defines so
  18. the chain (#22, 0) ~~> (#21, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #29
  19. the chain (#29, 0) ~~> (#21, 0) ends there, or takes a deconstruction step → case 1 of 5
  20. solve xor(xor(pair(~?11, ~?12), ~?13), xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?15: ?15 = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))
  21. substitute xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?15, which the context defines so
  22. `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → case 1 of 6: coerce at #33
  23. KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) logged at #32 and #33: one step, #32 = #33 → #32 = #33
  24. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → irecv at #34
  25. `chase Out 1` — case-split the sources of Out(xor(pair(~?17, ~?18), ~?19)) → case 1 of 2: R at #35
  26. substitute xor(pair(~?17, ~?18), ~?19) for ?16, which the context defines so
  27. the chain (#34, 0) ~~> (#33, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #41
  28. the chain (#41, 0) ~~> (#33, 0) ends there, or takes a deconstruction step → case 1 of 5
  29. solve xor(xor(pair(~?17, ~?18), ~?19), xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?21: ?21 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))
  30. substitute xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?21, which the context defines so
  31. `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → case 1 of 6: coerce at #45
  32. KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) logged at #44 and #45: one step, #44 = #45 → #44 = #45
  33. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → irecv at #46
  34. `chase Out 1` — case-split the sources of Out(xor(pair(~?23, ~?24), ~?25)) → case 1 of 2: R at #47
  35. substitute xor(pair(~?23, ~?24), ~?25) for ?22, which the context defines so
  36. the chain (#46, 0) ~~> (#45, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #53
  37. the chain (#53, 0) ~~> (#45, 0) ends there, or takes a deconstruction step → case 1 of 5
  38. solve xor(xor(pair(~?23, ~?24), ~?25), xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?27: ?27 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))
  39. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?27, which the context defines so
  40. `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → case 1 of 6: coerce at #57
  41. KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) logged at #56 and #57: one step, #56 = #57 → #56 = #57
  42. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → irecv at #58
  43. `chase Out 1` — case-split the sources of Out(xor(pair(~?29, ~?30), ~?31)) → case 1 of 2: R at #59
  44. substitute xor(pair(~?29, ~?30), ~?31) for ?28, which the context defines so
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
■ #12  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #11  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #14  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #11  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #16  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #11  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #24  fr
    actions:  FreshBuiltin(~?11)
    ⤷ before #23  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #26  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #23  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #28  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #23  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #36  fr
    actions:  FreshBuiltin(~?17)
    ⤷ before #35  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #38  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #35  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #40  fr
    actions:  FreshBuiltin(~?19)
    ⤷ before #35  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #48  fr
    actions:  FreshBuiltin(~?23)
    ⤷ before #47  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #50  fr
    actions:  FreshBuiltin(~?24)
    ⤷ before #47  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #52  fr
    actions:  FreshBuiltin(~?25)
    ⤷ before #47  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #60  fr
    actions:  FreshBuiltin(~?29)
    ⤷ before #59  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #62  fr
    actions:  FreshBuiltin(~?30)
    ⤷ before #59  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #64  fr
    actions:  FreshBuiltin(~?31)
    ⤷ before #59  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
■ #11  R
    consumes: Fr(~?5), Fr(~?6), Fr(~?7)
    actions:  Secret(~?5)
    ⤷ before #10  [Out(xor(pair(~?5, ~?6), ~?7))]
■ #23  R
    consumes: Fr(~?11), Fr(~?12), Fr(~?13)
    actions:  Secret(~?11)
    ⤷ before #22  [Out(xor(pair(~?11, ~?12), ~?13))]
■ #35  R
    consumes: Fr(~?17), Fr(~?18), Fr(~?19)
    actions:  Secret(~?17)
    ⤷ before #34  [Out(xor(pair(~?17, ~?18), ~?19))]
■ #47  R
    consumes: Fr(~?23), Fr(~?24), Fr(~?25)
    actions:  Secret(~?23)
    ⤷ before #46  [Out(xor(pair(~?23, ~?24), ~?25))]
■ #59  R
    consumes: Fr(~?29), Fr(~?30), Fr(~?31)
    actions:  Secret(~?29)
    ⤷ before #58  [Out(xor(pair(~?29, ~?30), ~?31))]
■ #10  irecv
    consumes: Out(xor(pair(~?5, ~?6), ~?7))
    ⤷ before #17  [KD(xor(pair(~?5, ~?6), ~?7))]
    ⤷ before #3  [KD(~?0) ?]
■ #22  irecv
    consumes: Out(xor(pair(~?11, ~?12), ~?13))
    ⤷ before #29  [KD(xor(pair(~?11, ~?12), ~?13))]
    ⤷ before #20  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #34  irecv
    consumes: Out(xor(pair(~?17, ~?18), ~?19))
    ⤷ before #41  [KD(xor(pair(~?17, ~?18), ~?19))]
    ⤷ before #32  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #46  irecv
    consumes: Out(xor(pair(~?23, ~?24), ~?25))
    ⤷ before #53  [KD(xor(pair(~?23, ~?24), ~?25))]
    ⤷ before #44  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #58  irecv
    consumes: Out(xor(pair(~?29, ~?30), ~?31))
    ⤷ before #56  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))]
■ #56 = #57  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #53  [KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))]
■ #53  d_xor_0
    consumes: KD(xor(pair(~?23, ~?24), ~?25)), KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #44  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #44 = #45  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    actions:  KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    ⤷ before #41  [KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))]
■ #41  d_xor_0
    consumes: KD(xor(pair(~?17, ~?18), ~?19)), KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    ⤷ before #32  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #32 = #33  coerce
    consumes: KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    actions:  KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    ⤷ before #29  [KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))]
■ #29  d_xor_0
    consumes: KD(xor(pair(~?11, ~?12), ~?13)), KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    ⤷ before #20  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #20 = #21  coerce
    consumes: KD(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    actions:  KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    ⤷ before #17  [KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))]
■ #17  d_xor_0
    consumes: KD(xor(pair(~?5, ~?6), ~?7)), KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    ⤷ before #3  [KD(~?0) ?]
■ #3 = #9  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: (#58, 0) ~~> (#57, 0); (#53, 0) ~~> (#45, 0); (#46, 0) ~~> (#45, 0); (#41, 0) ~~> (#33, 0); (#34, 0) ~~> (#33, 0); (#29, 0) ~~> (#21, 0); (#22, 0) ~~> (#21, 0); (#17, 0) ~~> (#9, 0); (#10, 0) ~~> (#9, 0); (∃#1. K(~?0) @ #1)
34 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#58, 0) ~~> (#57, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?19
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?19
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?30)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?29), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - out of fuel: this path used up its fuel; the search's next move there: `chase KU 2` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?29), ?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - out of fuel: this path used up its fuel; the search's next move there: `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?29), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 2` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), ?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(?30, ?31)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 1` — case-split the sources of KU(xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29)))
  … and 22 more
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
path from the goal (22 steps):
  1. open the witness of (∃#1. K(~?2) @ #1) → K(~?2) @ #2
  2. `origin K` — the step that emitted K(~?2) → isend at #2
  3. `origin Secret` — the step that emitted Secret($?0, $?1, ~?2) → case 1 of 2: b2Send at #0
  4. `chase St_R_1` — case-split the sources of St_R_1($?0, ~?4, $?1, ~?6, ~?2) → r1Receive at #4
  5. `chase Setup_R` — case-split the sources of Setup_R($?0, ~?4, $?1, ~?6) → initB at #9
  6. `chase Psk` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #11
  7. `chase KU 1` — case-split the sources of KU(senc(pair($1, ~?2), ~?6)) → case 1 of 2: Out(senc(pair($1, ~?2), ~?6)) at #13
  8. `chase Out` — case-split the sources of Out(senc(pair($1, ~?2), ~?6)) → case 2 of 2: i1Send at #15
  9. `chase Setup_I` — case-split the sources of Setup_I($?1, ~?8, $?0, ~?6) → initA at #19
  10. `chase Psk 1` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #21
  11. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  12. #11 and #21 are one step: its nodes have one rule, and equal parameters
  13. substitute $?0 for ?9, which the context defines so
  14. substitute $?1 for ?7, which the context defines so
  15. `chase KU 2` — case-split the sources of KU(~?2) → case 2 of 2: Out(senc(pair($1, ~?2), ~?6)) at #23, KU(~?6) at #24
  16. `chase KU 1` — case-split the sources of KU(~?6) → Out(~?6) at #28
  17. `chase Out 1` — case-split the sources of Out(~?6) → revealPsk at #30
  18. `chase Psk 1` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #31
  19. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  20. #21 and #31 are one step: its nodes have one rule, and equal parameters
  21. substitute $?0 for ?11, which the context defines so
  22. substitute $?1 for ?10, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #3  KU(~?2)
    ⤷ before #2  [KU(~?2) ?]
■ #8  KU(senc(pair($1, ~?2), ~?6))
    ⤷ before #7  [KU(senc(pair($1, ~?2), ~?6)) ?]
■ #10  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #9  [Fr(~?4)]
■ #12 = #22 = #32  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #11  [Fr(~?6)]
■ #14  ?
    concludes: KD(senc(pair($1, ~?2), ~?6))
    ⤷ before #7  [KU(senc(pair($1, ~?2), ~?6)) ?]
■ #18  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #15  [Fr(~?2)]
■ #20  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #19  [Fr(~?8)]
■ #23  ?
    in state: Out(senc(pair($1, ~?2), ~?6))
    ⤷ before #2  [KU(~?2) ?]
■ #25  ?
    concludes: KD(senc(pair($1, ~?2), ~?6))
    ⤷ before #2  [KU(~?2) ?]
■ #26  ?
    concludes: KD(pair($1, ~?2))
    ⤷ before #2  [KU(~?2) ?]
■ #27  ?
    concludes: KD(~?2)
    ⤷ before #2  [KU(~?2) ?]
■ #29  ?
    concludes: KD(~?6)
    ⤷ before #24  [KU(~?6) ?]
■ #11 = #21 = #31  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?1, $?0, ~?6)
    ⤷ before #30  [Psk($?1, $?0, ~?6)]
    ⤷ before #19  [Psk($?1, $?0, ~?6)]
    ⤷ before #9  [Psk($?1, $?0, ~?6)]
■ #9  initB
    consumes: Fr(~?4), Psk($?1, $?0, ~?6)
    ⤷ before #4  [Setup_R($?0, ~?4, $?1, ~?6)]
■ #19  initA
    consumes: Fr(~?8), Psk($?1, $?0, ~?6)
    ⤷ before #15  [Setup_I($?1, ~?8, $?0, ~?6)]
■ #30  revealPsk
    consumes: Psk($?1, $?0, ~?6)
    actions:  Reveal($?1), Reveal($?0)
    ⤷ before #28  [Out(~?6)]
■ #15  i1Send
    consumes: Setup_I($?1, ~?8, $?0, ~?6), Fr(~?2)
    actions:  Running($R, $I, pair(pair($?1, $?0), ~?2)), Fresh(~?2)
    ⤷ before #13  [Out(senc(pair($1, ~?2), ~?6))]
■ #28  ?
    in state: Out(~?6)
    ⤷ before #24  [KU(~?6) ?]
■ #13  ?
    in state: Out(senc(pair($1, ~?2), ~?6))
    ⤷ before #7  [KU(senc(pair($1, ~?2), ~?6)) ?]
■ #24  ?
    in state: KU(~?6)
    ⤷ before #2  [KU(~?2) ?]
■ #2  isend
    consumes: KU(~?2)
    actions:  K(~?2)
■ #7  isend
    consumes: KU(senc(pair($1, ~?2), ~?6))
    actions:  K(senc(pair($1, ~?2), ~?6))
    ⤷ before #4  [In(senc(pair($1, ~?2), ~?6))]
■ #4  r1Receive
    consumes: Setup_R($?0, ~?4, $?1, ~?6), In(senc(pair($1, ~?2), ~?6))
    ⤷ before #0  [St_R_1($?0, ~?4, $?1, ~?6, ~?2)]
■ #0  b2Send
    consumes: St_R_1($?0, ~?4, $?1, ~?6, ~?2)
    actions:  Secret($?0, $?1, ~?2), Running($I, $R, pair(pair($?1, $?0), ~?2)), Commit($R, $I, pair(pair($?1, $?0), ~?2)), Honest($?0), Honest($?1)
constraints: (∃#1. K(~?2) @ #1)
12 other open leaves, in the search's order:
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(?2) logged at #3 and #29: one step, #3 = #29))
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(~?2) logged at #3 and #51: one step, #3 = #51))
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(~?2) logged at #3 and #44: one step, #3 = #44))
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(~?2) logged at #3 and #73: one step, #3 = #73))
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(~?2) logged at #3 and #66: one step, #3 = #66))
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
open MinimalPSK in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify_all_traces

/-! ## A solved leaf, and leaves the report leaves undecided

The same lemma, with MinimalPSK's source table over every trace as its graph sources in place of
the families: the table of the depth-0 unfolding (`tamalean.sourceTableDepth 0`).  Each use of a
table case brings its own reception of an output, and over every trace the search identifies no
two receptions.  So on some leaves the attacker receives the revealed key two or three times,
and the trace's construction derives each message once.  In the order of preference of such a
leaf's classes, a later reception's class gets no time point, and the solved check searches the
other orders of the classes (`SolvedForm.scheduleBack`).  On three of the other leaves, that
search makes between 160 000 and 970 000 assemblies before an order places every class.  The
report runs the check in the order of preference first, and searches the other orders only up to
the first solved leaf (`Search.reportVerdicts`).  The first leaf is solved in the order of
preference, so the report names it, and lists the three leaves as undecided.  When the report
searched the orders on every leaf, this example took 20 seconds more, and went past Lean's
default heartbeats. -/

section DepthZeroTable

open Tamalean.Core.Refutation.Checker

set_option tamalean.sourceTableDepth 0 in
source_table_all_traces minimalPSK_sourceTableAll0 for MinimalPSK.registry

local instance (priority := high) : DefaultGraphSources MinimalPSK.registry :=
  ⟨SourceEntry.graphSources minimalPSK_sourceTableAll0, []⟩

local instance : CertifiedGraphSources MinimalPSK.registry
    (SourceEntry.graphSources minimalPSK_sourceTableAll0) :=
  ⟨SourceEntry.graphSourcesExtendOn_all MinimalPSK.registry [] (by simp) (by simp)
    minimalPSK_sourceTableAll0.checked⟩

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
  KU(~?6) at #23: open
  KU(senc(pair($1, ~?2), ~?6)) at #7: open
  KU(~?2) at #2: open
17 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?34)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Psk 3` — case-split the sources of Psk(?26, ?27, ?25)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#47, 0) ~~> (#28, 0) ends there, or takes a deconstruction step
  - undecided: the leaf passes every condition of the solved check before the assembly, and in the order of preference of its classes the trace's construction is blocked (no step of the trace stands for the class of #43: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); the report tries the other orders only up to the first solved leaf
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (merges: one message is derived at two slots (KU(?2) logged at #3 and #22: one step, #3 = #22))
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#30, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Psk 4` — case-split the sources of Psk(?17, ?18, ?16)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - undecided: the leaf passes every condition of the solved check before the assembly, and in the order of preference of its classes the trace's construction is blocked (no step of the trace stands for the class of #42: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); the report tries the other orders only up to the first solved leaf
  - undecided: the leaf passes every condition of the solved check before the assembly, and in the order of preference of its classes the trace's construction is blocked (no step of the trace stands for the class of #42: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); the report tries the other orders only up to the first solved leaf
  - out of fuel: this path used up its fuel; the search's next move there: `chase Psk 2` — case-split the sources of Psk(?29, ?30, ?28)
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 5` — the step that emitted KU(~?26)
  … and 5 more
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
open MinimalPSK in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify_all_traces

end DepthZeroTable

/-! ## Stuck: a universal guarded by `KU` -/

/--
error: certify_all_traces: stuck: the leaf is not solved, and the search has no move for the condition it fails (formulas: (∀#1. ¬KU(~?0) @ #1) is guarded by `KU` or the built-in `Fresh`: the steps the trace's construction adds log such actions, and the leaf does not record them)
  outside the scope the solved check is designed for: the leaf has a universal guarded by `KU` (or the built-in `Fresh`), or without a guard; the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (12 steps):
  1. KU(pair($1, ~?0)) logged at #0 is known after it → KU(pair($1, ~?0)) at #2
  2. `chase KU` — case-split the sources of KU(pair($1, ~?0)) → Out(senc(pair($1, ~?0), ~?4)) at #4, KU(~?4) at #5
  3. `chase Out` — case-split the sources of Out(senc(pair($1, ~?0), ~?4)) → case 2 of 2: i1Send at #8
  4. `chase Setup_I` — case-split the sources of Setup_I($?5, ~?6, $?7, ~?4) → initA at #12
  5. `chase Psk` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #14
  6. `chase KU 1` — case-split the sources of KU(~?4) → Out(~?4) at #16
  7. `chase Out 1` — case-split the sources of Out(~?4) → revealPsk at #18
  8. `chase Psk 1` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #19
  9. `collide 4` — the steps that take Fr(~?4) coincide, and so do those that generate it
  10. #14 and #19 are one step: its nodes have one rule, and equal parameters
  11. substitute $?7 for ?9, which the context defines so
  12. substitute $?5 for ?8, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(pair($1, ~?0))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #6  ?
    concludes: KD(senc(pair($1, ~?0), ~?4))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #7  ?
    concludes: KD(pair($1, ~?0))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #11  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #8  [Fr(~?0)]
■ #13  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #12  [Fr(~?6)]
■ #15 = #20  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #14  [Fr(~?4)]
■ #17  ?
    concludes: KD(~?4)
    ⤷ before #5  [KU(~?4) ?]
■ #14 = #19  registerPsk
    consumes: Fr(~?4)
    actions:  Register($?5, $?7, ~?4)
    ⤷ before #18  [Psk($?5, $?7, ~?4)]
    ⤷ before #12  [Psk($?5, $?7, ~?4)]
■ #12  initA
    consumes: Fr(~?6), Psk($?5, $?7, ~?4)
    ⤷ before #8  [Setup_I($?5, ~?6, $?7, ~?4)]
■ #18  revealPsk
    consumes: Psk($?5, $?7, ~?4)
    actions:  Reveal($?5), Reveal($?7)
    ⤷ before #16  [Out(~?4)]
■ #8  i1Send
    consumes: Setup_I($?5, ~?6, $?7, ~?4), Fr(~?0)
    actions:  Running($R, $I, pair(pair($?5, $?7), ~?0)), Fresh(~?0)
    ⤷ before #4  [Out(senc(pair($1, ~?0), ~?4))]
■ #16  ?
    in state: Out(~?4)
    ⤷ before #5  [KU(~?4) ?]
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
  the leaf is not solved: supplies: no edge ends at the premise St_I_1(?0, ?5, ?1, ?7, ~?2) (position 0) of the step at #0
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

/-! ## A chain past its bound

`chain_exp.spthy` sends a Diffie–Hellman share in a pair, and a model over Diffie–Hellman has no
derived sources: the search solves the attacker's knowledge of the exponent by the rules and by
chains.  The chain from the output takes the first projection (`kd_fst` at `#13`), a step of a
destructor rule, and then `d_exp_0`, which reads any term and concludes an exponentiation of it,
so that the next step can be `d_exp_0` again.  Where the chain ends after one such step or two,
its end, an exponentiation, is to be a fresh name, and the variants of the exponentiation leave
no case (the splits of `DefVariants`).  After a third step of the theory's deconstruction rules
(at `#22`, after `d_exp_0` at `#14` and again at `#18`; the chain-depth bound counts those three
steps, and not the projection before them) the search defers a chain's next step to its last
tier, and takes the step there.  In the report's leaf the chain takes the first projection of the
exponentiation (`kd_fst` at `#26`).  The variants of the exponentiation leave a case in which the
search substitutes and decomposes one equation in turn until its fuel runs out.  Every other leaf runs out of fuel
too: past eight open leaves the search explores a case by the steps that cost no fuel only.

The pair's second component is a product of two exponents, outside an exponent, so `Share` fails
the multiplication restriction (`DHGroup.multRestrictedB`): a criterion that rests on the
restriction, and would close a deconstruction of an exponentiation that follows another, does
not apply to this model, and the fuel is what ends its chains. -/

tamarin_theory_file "../Spthy/spthy/chain_exp.spthy"

#guard Tamalean.Theories.DHGroup.unrestrictedRules ChainExp.theorySymbols ChainExp.registry ==
  ["Share"]

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: substitute inv(?11) for ?15, which the context defines so
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: equations and sorts: the equation ?16 = pair(?12, ?13) does not hold once the leaf's definitions are substituted: exp(exp($g, ~?4), ?7) ≠ pair(?12, ?13)
attack extraction: no trace could be built from this leaf: the step at #26 (kd_fst): KD(pair(~12, ~13)) is not explained: no source case of the leaf derives it (and none of the other 30 open leaves gives one)
path from the goal (45 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin K` — the step that emitted K(~?0) → isend at #2
  3. `origin Secret` — the step that emitted Secret(~?0) → Share at #0
  4. `chase KU` — case-split the sources of KU(~?0) → case 1 of 9: coerce at #7
  5. KU(~?0) logged at #3 and #7: one step, #3 = #7 → #3 = #7
  6. `chase KD` — case-split the sources of KD(~?0) → irecv at #8
  7. `chase Out` — case-split the sources of Out(pair(exp($g, ~?4), mult(~?4, ~?5))) → Share at #9
  8. substitute pair(exp($g, ~?4), mult(~?4, ~?5)) for ?3, which the context defines so
  9. the chain (#8, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 8: kd_fst at #13
  10. the chain (#13, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 4 of 8: d_exp_0 at #14
  11. the chain (#14, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 4 of 8: d_exp_0 at #18
  12. the chain (#18, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 4 of 8: d_exp_0 at #22
  13. the chain (#22, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 8: kd_fst at #26
  14. split exp(exp(exp(exp($g, ~?4), ?7), inv(?11)), ?11) = pair(?12, ?13) on the variants of exp(exp(exp(exp($g, ~?4), ?7), inv(?11)), ?11) → case 3 of 5
  15. substitute pair(?12, ?13) for ?14, which the context defines so
  16. solve mult(inv(?11), ?11) = one() for ?15: ?15 = inv(?11)
  17. substitute inv(?11) for ?15, which the context defines so
  18. split exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) on the variants of exp(exp(exp($g, ~?4), ?7), inv(?11)) → case 5 of 5
  19. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  20. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  21. substitute inv(?11) for ?15, which the context defines so
  22. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  23. substitute inv(?11) for ?9, which the context defines so
  24. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  25. substitute inv(?11) for ?15, which the context defines so
  26. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  27. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  28. substitute inv(?11) for ?15, which the context defines so
  29. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  30. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  31. substitute inv(?11) for ?15, which the context defines so
  32. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  33. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  34. substitute inv(?11) for ?15, which the context defines so
  35. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  36. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  37. substitute inv(?11) for ?15, which the context defines so
  38. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  39. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  40. substitute inv(?11) for ?15, which the context defines so
  41. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  42. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
  43. substitute inv(?11) for ?15, which the context defines so
  44. substitute exp(exp($g, ~?4), ?7) for ?16, which the context defines so
  45. decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11))
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?]
■ #6  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?]
■ #10  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #9  [Fr(~?4) ?, Fr(~?5) ?]
■ #12  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #9  [Fr(~?4) ?, Fr(~?5) ?]
■ #17  KU(?7)
    ⤷ before #14  [KD(exp($g, ~?4)) ?, KU(?7)]
■ #21  KU(inv(?11))
    ⤷ before #18  [KD(exp(exp($g, ~?4), ?7)) ?, KU(inv(?11))]
■ #25  KU(?11)
    ⤷ before #22  [KD(exp(exp(exp($g, ~?4), ?7), inv(?11))) ?, KU(?11)]
■ #0  Share
    consumes: Fr(~?0), Fr(~?2)
    actions:  Secret(~?0)
■ #9  Share
    consumes: Fr(~?4), Fr(~?5)
    actions:  Secret(~?4)
    ⤷ before #8  [Out(pair(exp($g, ~?4), mult(~?4, ~?5)))]
■ #8  irecv
    consumes: Out(pair(exp($g, ~?4), mult(~?4, ~?5)))
    ⤷ before #13  [KD(pair(exp($g, ~?4), mult(~?4, ~?5)))]
    ⤷ before #3  [KD(~?0) ?]
■ #13  kd_fst
    consumes: KD(pair(exp($g, ~?4), mult(~?4, ~?5)))
    ⤷ before #14  [KD(exp($g, ~?4)) ?]
    ⤷ before #3  [KD(~?0) ?]
■ #14  d_exp_0
    consumes: KD(exp($g, ~?4)), KU(?7)
    ⤷ before #18  [KD(exp(exp($g, ~?4), ?7)) ?]
    ⤷ before #3  [KD(~?0) ?]
■ #18  d_exp_0
    consumes: KD(exp(exp($g, ~?4), ?7)), KU(inv(?11))
    ⤷ before #22  [KD(exp(exp(exp($g, ~?4), ?7), inv(?11))) ?]
    ⤷ before #3  [KD(~?0) ?]
■ #22  d_exp_0
    consumes: KD(exp(exp(exp($g, ~?4), ?7), inv(?11))), KU(?11)
    ⤷ before #26  [KD(pair(?12, ?13))]
    ⤷ before #3  [KD(~?0) ?]
■ #26  kd_fst
    consumes: KD(pair(?12, ?13))
    ⤷ before #3  [KD(~?0) ?]
■ #3 = #7  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: exp(exp($g, ~?4), ?7) = pair(?12, ?13); irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)); exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?12, ?13), inv(?11)); irreducible exp(pair(?12, ?13), inv(?11)); pair(?12, ?13) = exp(exp(exp(exp($g, ~?4), ?7), inv(?11)), ?11); (#26, 0) ~~> (#7, 0); (#22, 0) ~~> (#7, 0); (#18, 0) ~~> (#7, 0); (#14, 0) ~~> (#7, 0); (#13, 0) ~~> (#7, 0); (#8, 0) ~~> (#7, 0); (∃#1. K(~?0) @ #1)
30 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: substitute inv(?11) for ?15, which the context defines so
  - out of fuel: this path used up its fuel; the search's next move there: decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?14, ?15), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?14, ?15), inv(?11))
  - out of fuel: this path used up its fuel; the search's next move there: decompose exp(exp(exp($g, ~?4), ?7), inv(?13)) = exp(pair(?14, ?15), inv(?13)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?13)) = exp(pair(?14, ?15), inv(?13))
  - out of fuel: this path used up its fuel; the search's next move there: substitute exp(exp($g, ~?4), ?7) for ?22, which the context defines so
  - out of fuel: this path used up its fuel; the search's next move there: substitute exp(exp(exp($g, ~?4), ?7), ?9) for ?18, which the context defines so
  - out of fuel: this path used up its fuel; the search's next move there: decompose exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?14, ?15), inv(?11)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?11)) = exp(pair(?14, ?15), inv(?11))
  - out of fuel: this path used up its fuel; the search's next move there: decompose exp(exp(exp($g, ~?4), ?7), inv(?13)) = exp(pair(?14, ?15), inv(?13)) as the irreducible exp(exp(exp($g, ~?4), ?7), inv(?13)) = exp(pair(?14, ?15), inv(?13))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: decompose exp(?18, mult(?19, ?11)) = exp(pair(?14, ?15), inv(?13)) as the irreducible exp(?18, mult(?19, ?11)) = exp(pair(?14, ?15), inv(?13))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: decompose exp(exp(exp(exp($g, ~?4), ?7), ?9), ?11) = exp(pair(?14, ?15), inv(?13)) as the irreducible exp(exp(exp(exp($g, ~?4), ?7), ?9), ?11) = exp(pair(?14, ?15), inv(?13))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#30, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#30, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#30, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  … and 18 more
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
info: refute: 37 leaf goal(s) remain open — finish with `realize`/`rstep`, or add sources so the chase can close them:
  1. out of fuel: this path used up its fuel; the search's next move there: the chain (#34, 0) ~~> (#33, 0) ends there, or takes a deconstruction step
  2. out of fuel: this path used up its fuel; the search's next move there: the chain (#34, 0) ~~> (#33, 0) ends there, or takes a deconstruction step
  3. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?5
  4. out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?5
  5. out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?18)
  6. out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), $?17), pair(~?5, ~?6)), pair(~?11, ~?12)))
  7. out of fuel: this path used up its fuel; the search's next move there: `chase KU 2` — case-split the sources of KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), $?17), ?19), pair(~?5, ~?6)), pair(~?11, ~?12)))
  8. out of fuel: this path used up its fuel; the search's next move there: `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), $?17), pair(~?5, ~?6)), pair(~?11, ~?12)))
  9. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), $?17), pair(~?5, ~?6)), pair(~?11, ~?12)))
  10. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12))) logged at #36 and #37: one step, #36 = #37
  11. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?18, ?19) = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?19: ?19 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), ?18), pair(~?5, ~?6)), pair(~?11, ~?12))
  12. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve zero() = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?16: ?16 = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))
  13. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?18, ?19) = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?16: ?16 = xor(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(?18, ?19))
  14. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: case split on ~?0 = ~?7
  15. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
  16. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?16, ?17) = xor(xor(pair(~?11, ~?12), ~?13), ?15) for ?15: ?15 = xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))
  17. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?16, ?17) = xor(xor(pair(~?11, ~?12), ~?13), ?15) for ?15: ?15 = xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))
  18. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#33, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  19. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#33, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  20. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#29, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  21. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#22, 0) ~~> (#21, 0) ends there, or takes a deconstruction step
  22. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) logged at #20 and #21: one step, #20 = #21
  23. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) logged at #20 and #21: one step, #20 = #21
  24. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve xor(?10, ?11) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?11: ?11 = xor(xor(xor(~?0, ~?7), ?10), pair(~?5, ~?6))
  25. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: split zero() = xor(xor(~?0, ~?7), pair(~?5, ~?6)) on the ways to identify its nonces
  26. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
  27. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(pair(~?5, ~?6), ~?7), ?9) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  28. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: solve pair(?10, ?11) = xor(xor(pair(~?5, ~?6), ~?7), ?9) for ?9: ?9 = xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))
  29. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#21, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  30. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#21, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  31. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#17, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  32. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: the chain (#10, 0) ~~> (#9, 0) ends there, or takes a deconstruction step
  33. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(~?0) logged at #3 and #9: one step, #3 = #9
  34. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: `collide 0` — the steps that take Fr(~?0) coincide, and so do those that generate it
  35. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(xor(?4, ?5)) logged at #3 and #9: one step, #3 = #9
  36. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(zero()) logged at #3 and #9: one step, #3 = #9
  37. not explored: below an attacker move by the rules or a chain the search leaves at most 8 open leaves, and had found as many; the search's next move there: KU(pair(?4, ?5)) logged at #3 and #9: one step, #3 = #9
---
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: the chain (#34, 0) ~~> (#33, 0) ends there, or takes a deconstruction step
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
