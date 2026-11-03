module

public import Tamalean.Examples.Xor.Lemmas
meta import Tamalean.Examples.Xor.Lemmas
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# What `certify` says on a false lemma modulo xor

`certify`'s failure report on LAK06's `noninjectiveagreementREADER`, which Tamarin falsifies
(`Tamalean/Examples/Xor/Lemmas.lean`).
-/

public section

namespace Tamalean.Test.Search.DeadEndsXor

open Tamalean.Core Tamalean.Examples.Xor

/-! ## What `certify` says on `noninjectiveagreementREADER`

The search does not find the attack.  It substitutes the lemma's `t` by the triple the reader's
step defines it as (over xor the search substitutes a context's definitions, as over
Diffie–Hellman), splits the attacker's knowledge of the pair the reader
receives, `<r1, h(~r0 ⊕ r1 ⊕ ~k)>`, into its components' (eager splitting, which the model has
through normal construction: no construction at `⊕` cancels to a pair), and comes to the
attacker's knowledge of the hash `h(~r0 ⊕ r1 ⊕ ~k)`.  The model's one source, the exposure
source of `Tamalean/Examples/Xor/ExposureLaw.lean`, matches every `KU` fact but refines only `KU`
of an honest fresh name, so it declines this one, and the search solves it by the rules: the
`coerce` of its `KD`, by a chain from a received output.  The chain from the reader's nonce takes
`d_xor_0` and then ends at the hash, which equates `~r ⊕ ?7` with the hash.  The search solves
that equation for `?7` in the group of xor (`solveFor`), and the attacker's knowledge of
`~r ⊕ h(…)` is again the `coerce` of a received output, which the search takes from the reader's
nonce.  A leaf that sorts such a sum fresh, of two summands or of three with a hash among them, is
closed: no instance of it is a name (`Checker.groupConflict`, by the degrees of the group of xor).
The search goes on chasing the readers' states.  Past the chase bound on the reader's state
`Reader`, and past the raw-chase bound on the attacker's knowledge of a sum, the search defers
those chases to its last tier and takes them there.  The first eight leaves of the failure run out
of fuel.  Below an attacker move by the rules, past `rawLeafBound` open leaves (`goGreedyBudget`),
here eight, the search explores each later case by the steps that cost no fuel only.  It fails at
25 more leaves.  Most of them are not explored further.  Where a leaf sorts fresh a sum with a
variable among its summands, the search names the sum (`Reduction.nameTerm`) and solves the
equation of the new name for the variable (`solveFor`): four paths take that step, and their
leaves run out of fuel after it, as every other leaf does.  So the search is stuck at none of the
leaves, and the report is about the first, which runs out of fuel. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: case split on ~?5 = ~?7
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: equations and sorts: xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7) is no fresh name, and the leaf sorts it fresh
attack extraction: the trace built from this leaf is no attack: step 0 (fr) cannot fire: its parameter xor(xor(xor(xor(~1, ~2), ~5), ~6), ~7) is not a fresh name (and none of the other 30 open leaves gives one)
path from the goal (42 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)))))) → acceptreader at #0
  2. substitute pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))) for ?0, which the context defines so
  3. split KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?1)))) at #5 into its components' KU, earlier
  4. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #8
  5. `chase Reader` — case-split the sources of Reader(~?1) → setup at #12
  6. `origin KU 2` — the step that emitted KU(h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?1))) → case 1 of 5: coerce at #7
  7. `chase KD` — case-split the sources of KD(h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?1))) → irecv at #14
  8. `chase Out` — case-split the sources of Out(pair(~?6, h(xor(xor(~?5, ~?6), ~?7)))) → case 2 of 3: tag1 at #15
  9. substitute pair(~?6, h(xor(xor(~?7, ~?6), ~?5))) for ?4, which the context defines so
  10. the chain (#14, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 4: kd_snd at #22
  11. the chain (#22, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 3
  12. `chase Tag` — case-split the sources of Tag(~?5) → setup at #23
  13. solve xor(xor(~?5, ~?6), ~?7) = xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)) for ?7: ?7 = xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?5), ~?6)
  14. substitute xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?5), ~?6) for ?7, which the context defines so
  15. rewrite xor(xor(?5, ?6), xor(xor(xor(xor(?1, ?2), ?3), ?5), ?6)) as xor(xor(?1, ?2), ?3), which is equal to it modulo the theory
  16. rewrite xor(xor(xor(xor(xor(?1, ?2), ?3), ?5), ?6), ?6) as xor(xor(xor(?1, ?2), ?3), ?5), which is equal to it modulo the theory
  17. rewrite xor(xor(xor(xor(?1, ?2), ?3), ?5), ?5) as xor(xor(?1, ?2), ?3), which is equal to it modulo the theory
  18. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?5), ~?6)) → case 1 of 7: coerce at #21
  19. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?5), ~?6)) → irecv at #25
  20. `chase Out 1` — case-split the sources of Out(~?7) → case 1 of 3: initiatereader at #26
  21. the chain (#25, 0) ~~> (#21, 0) ends there, or takes a deconstruction step → case 1 of 5
  22. `chase Reader 1` — case-split the sources of Reader(~?9) → setup at #30
  23. solve ~?7 = xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?5), ~?6) for ?3: ?3 = xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)
  24. substitute xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7) for ?3, which the context defines so
  25. rewrite xor(xor(?1, ?2), xor(xor(xor(xor(?1, ?2), ?5), ?6), ?8)) as xor(xor(?5, ?6), ?8), which is equal to it modulo the theory
  26. rewrite xor(xor(xor(?5, ?6), ?8), ?5) as xor(?6, ?8), which is equal to it modulo the theory
  27. rewrite xor(xor(?6, ?8), ?6) as ?8, which is equal to it modulo the theory
  28. substitute ~?7 for ?8, which the context defines so
  29. rewrite xor(?2, xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7)) as xor(xor(xor(?1, ?5), ?6), ?7), which is equal to it modulo the theory
  30. rewrite xor(xor(xor(xor(?1, ?5), ?6), ?7), ?1) as xor(xor(?5, ?6), ?7), which is equal to it modulo the theory
  31. `origin KU 4` — the step that emitted KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)) → case 1 of 7: coerce at #6
  32. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)) → irecv at #32
  33. `chase Out 1` — case-split the sources of Out(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)) → case 1 of 3: initiatereader at #33
  34. the chain (#32, 0) ~~> (#6, 0) ends there, or takes a deconstruction step → case 1 of 5
  35. case split on ~?1 = ~?2 → case 2 of 2: ~?1 ≠ ~?2
  36. case split on ~?1 = ~?5 → case 2 of 2: ~?1 ≠ ~?5
  37. case split on ~?1 = ~?6 → case 2 of 2: ~?1 ≠ ~?6
  38. case split on ~?1 = ~?7 → case 2 of 2: ~?1 ≠ ~?7
  39. case split on ~?2 = ~?5 → case 2 of 2: ~?2 ≠ ~?5
  40. case split on ~?2 = ~?6 → case 2 of 2: ~?2 ≠ ~?6
  41. case split on ~?2 = ~?7 → case 2 of 2: ~?2 ≠ ~?7
  42. case split on ~?5 = ~?6 → case 2 of 2: ~?5 ≠ ~?6
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #11  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #8  [Fr(~?2)]
■ #13  fr
    actions:  FreshBuiltin(~?1)
    ⤷ before #12  [Fr(~?1)]
■ #18  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #15  [Fr(~?6)]
■ #24  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #23  [Fr(~?5)]
■ #29  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #26  [Fr(~?7)]
■ #31  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #30  [Fr(~?9)]
■ #36  fr
    actions:  FreshBuiltin(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))
    ⤷ before #33  [Fr(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))]
■ #12  setup
    consumes: Fr(~?1)
    actions:  OnlyOnce($setup), Create(~?1)
    ⤷ before #8  [Reader(~?1)]
■ #23  setup
    consumes: Fr(~?5)
    actions:  OnlyOnce($setup), Create(~?5)
    ⤷ before #15  [Tag(~?5)]
■ #30  setup
    consumes: Fr(~?9)
    actions:  OnlyOnce($setup), Create(~?9)
    ⤷ before #26  [Reader(~?9)]
■ #33  initiatereader
    consumes: Reader(~?11), Fr(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))
    actions:  OnlyOnce($initiareader)
    ⤷ before #32  [Out(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #26  initiatereader
    consumes: Reader(~?9), Fr(~?7)
    actions:  OnlyOnce($initiareader)
    ⤷ before #25  [Out(~?7)]
■ #32  irecv
    consumes: Out(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))
    ⤷ before #6  [KD(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))]
■ #6  coerce
    consumes: KD(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))
    actions:  KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))
    ⤷ before #5
■ #25  irecv
    consumes: Out(~?7)
    ⤷ before #21  [KD(~?7)]
■ #21  coerce
    consumes: KD(~?7)
    actions:  KU(~?7)
    ⤷ before #20  [KU(~?7)]
■ #20  isend
    consumes: KU(~?7)
    actions:  K(~?7)
    ⤷ before #15  [In(~?7)]
■ #15  tag1
    consumes: Tag(~?5), Fr(~?6), In(~?7)
    actions:  Running(pair($R, pair($T, pair(~?5, pair(~?7, ~?6)))))
    ⤷ before #14  [Out(pair(~?6, h(xor(xor(~?5, ~?6), ~?7))))]
■ #14  irecv
    consumes: Out(pair(~?6, h(xor(xor(~?5, ~?6), ~?7))))
    ⤷ before #22  [KD(pair(~?6, h(xor(xor(~?5, ~?6), ~?7))))]
    ⤷ before #7  [KD(h(xor(xor(~?5, ~?6), ~?7))) ?]
■ #22  kd_snd
    consumes: KD(pair(~?6, h(xor(xor(~?5, ~?6), ~?7))))
    ⤷ before #7  [KD(h(xor(xor(~?5, ~?6), ~?7))) ?]
■ #7  coerce
    consumes: KD(h(xor(xor(~?5, ~?6), ~?7)))
    actions:  KU(h(xor(xor(~?5, ~?6), ~?7)))
    ⤷ before #5
■ #5  KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?5, ~?6), ~?7))))
    ⤷ before #4  [KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?5, ~?6), ~?7))))]
■ #4  isend
    consumes: KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?5, ~?6), ~?7))))
    actions:  K(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?5, ~?6), ~?7))))
    ⤷ before #0  [In(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?1))))]
■ #0  acceptreader
    consumes: ReaderState1(~?1, ~?2), In(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)), ~?1))))
    actions:  Commit(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)))))), Running(pair($T, pair($R, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))))))
constraints: ~?5 ≠ ~?6; ~?2 ≠ ~?7; ~?2 ≠ ~?6; ~?2 ≠ ~?5; ~?1 ≠ ~?7; ~?1 ≠ ~?6; ~?1 ≠ ~?5; ~?1 ≠ ~?2; isFresh(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)); (#32, 0) ~~> (#6, 0); (#25, 0) ~~> (#21, 0); (#22, 0) ~~> (#7, 0); (#14, 0) ~~> (#7, 0); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)))))) @ #1)
30 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?6
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?6
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), ~?15))
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag 1` — case-split the sources of Tag(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag 1` — case-split the sources of Tag(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Reader 1` — case-split the sources of Reader(~?18)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#53, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#53, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#45, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15), ?17))
  … and 18 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
