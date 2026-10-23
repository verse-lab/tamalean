import Tamalean.Examples.Xor.Lemmas

/-!
# What `certify` says on a false lemma modulo xor

`certify`'s failure report on LAK06's `noninjectiveagreementREADER`, which Tamarin falsifies
(`Tamalean/Examples/Xor/Lemmas.lean`).
-/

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
closed: no instance of it is a name (`Search.groupConflict`, by the degrees of the group of xor).
The search goes on chasing the readers' states.  Past the chase bound on the reader's state
`Reader`, and past the raw-chase bound on the attacker's knowledge of a sum, the search defers
those chases to its last tier and takes them there.  The first eight leaves of the failure run out
of fuel.  Below an attacker move by the rules, past `rawLeafBound` open leaves (`goGreedyBudget`),
here eight, the search explores each later case by the steps that cost no fuel only.  It fails at
25 more leaves.  Most of them are not explored further.  At one of them the leaf sorts fresh a sum
with a variable among its summands, which no closer and no move decides.  That leaf also needs the
attacker's knowledge of a sum that nothing explains, whose chase the search's last tier takes
(`Search.explainMoves`), so the search is stuck at none of the leaves, and the report is about the
first, which runs out of fuel. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase Reader 1` — case-split the sources of Reader(~?17)
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: supplies: no edge ends at the premise Reader(~?17) (position 0) of the step at #48
attack extraction: no trace could be built from this leaf: KU(xor(xor(xor(xor(~4, ~8), ~12), ~16), h(xor(xor(~1, ~2), ~3)))) at #55: KU(~16) is not explained: no source case of the leaf derives it (and none of the other 30 open leaves gives one)
path from the goal (36 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) → acceptreader at #0
  2. substitute pair(~?1, pair(~?2, ?3)) for ?0, which the context defines so
  3. split KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #5 into its components' KU, earlier
  4. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #8
  5. `chase Reader` — case-split the sources of Reader(~?1) → setup at #12
  6. `origin KU 2` — the step that emitted KU(h(xor(xor(~?2, ?3), ~?1))) → case 1 of 5: coerce at #7
  7. `chase KD` — case-split the sources of KD(h(xor(xor(~?2, ?3), ~?1))) → irecv at #14
  8. `chase Out` — case-split the sources of Out(~?4) → case 1 of 3: initiatereader at #15
  9. the chain (#14, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #19
  10. the chain (#19, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 5
  11. `chase Reader 1` — case-split the sources of Reader(~?5) → setup at #23
  12. solve xor(~?4, xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) = h(xor(xor(~?2, ?3), ~?1)) for ?7: ?7 = xor(~?4, h(xor(xor(~?1, ~?2), ?3)))
  13. substitute xor(~?4, h(xor(xor(~?1, ~?2), ?3))) for ?7, which the context defines so
  14. `origin KU 1` — the step that emitted KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) → case 1 of 7: coerce at #22
  15. `chase KD 1` — case-split the sources of KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) → irecv at #25
  16. `chase Out 1` — case-split the sources of Out(~?8) → case 1 of 3: initiatereader at #26
  17. the chain (#25, 0) ~~> (#22, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #30
  18. the chain (#30, 0) ~~> (#22, 0) ends there, or takes a deconstruction step → case 1 of 5
  19. `chase Reader 1` — case-split the sources of Reader(~?9) → setup at #34
  20. solve xor(~?8, xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) = xor(~?4, h(xor(xor(~?1, ~?2), ?3))) for ?11: ?11 = xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))
  21. substitute xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))) for ?11, which the context defines so
  22. `origin KU 1` — the step that emitted KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) → case 1 of 7: coerce at #33
  23. `chase KD 1` — case-split the sources of KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) → irecv at #36
  24. `chase Out 1` — case-split the sources of Out(~?12) → case 1 of 3: initiatereader at #37
  25. the chain (#36, 0) ~~> (#33, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #41
  26. the chain (#41, 0) ~~> (#33, 0) ends there, or takes a deconstruction step → case 1 of 5
  27. solve xor(~?12, xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) = xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))) for ?15: ?15 = xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))
  28. substitute xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))) for ?15, which the context defines so
  29. `chase Reader 1` — case-split the sources of Reader(~?13) → setup at #45
  30. `origin KU 1` — the step that emitted KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) → case 1 of 7: coerce at #44
  31. `chase KD 1` — case-split the sources of KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) → irecv at #47
  32. `chase Out 1` — case-split the sources of Out(~?16) → case 1 of 3: initiatereader at #48
  33. the chain (#47, 0) ~~> (#44, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #52
  34. the chain (#52, 0) ~~> (#44, 0) ends there, or takes a deconstruction step → case 1 of 5
  35. solve xor(~?16, xor(xor(xor(xor(~?4, ~?8), ~?12), ~?16), h(xor(xor(~?1, ~?2), ?3)))) = xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))) for ?19: ?19 = xor(xor(xor(xor(~?4, ~?8), ~?12), ~?16), h(xor(xor(~?1, ~?2), ?3)))
  36. substitute xor(xor(xor(xor(~?4, ~?8), ~?12), ~?16), h(xor(xor(~?1, ~?2), ?3))) for ?19, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6  KU(?3)
    ⤷ before #5
■ #11  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #8  [Fr(~?2)]
■ #13  fr
    actions:  FreshBuiltin(~?1)
    ⤷ before #12  [Fr(~?1)]
■ #18  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #15  [Fr(~?4)]
■ #24  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #23  [Fr(~?5)]
■ #29  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #26  [Fr(~?8)]
■ #35  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #34  [Fr(~?9)]
■ #40  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #37  [Fr(~?12)]
■ #46  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #45  [Fr(~?13)]
■ #51  fr
    actions:  FreshBuiltin(~?16)
    ⤷ before #48  [Fr(~?16)]
■ #55  KU(xor(xor(xor(xor(~?4, ~?8), ~?12), ~?16), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #52  [KD(~?16) ?, KU(xor(xor(xor(xor(~?4, ~?8), ~?12), ~?16), h(xor(xor(~?1, ~?2), ?3))))]
■ #12  setup
    consumes: Fr(~?1)
    actions:  OnlyOnce($setup), Create(~?1)
    ⤷ before #8  [Reader(~?1)]
■ #23  setup
    consumes: Fr(~?5)
    actions:  OnlyOnce($setup), Create(~?5)
    ⤷ before #15  [Reader(~?5)]
■ #34  setup
    consumes: Fr(~?9)
    actions:  OnlyOnce($setup), Create(~?9)
    ⤷ before #26  [Reader(~?9)]
■ #45  setup
    consumes: Fr(~?13)
    actions:  OnlyOnce($setup), Create(~?13)
    ⤷ before #37  [Reader(~?13)]
■ #48  initiatereader
    consumes: Reader(~?17), Fr(~?16)
    actions:  OnlyOnce($initiareader)
    ⤷ before #47  [Out(~?16)]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #15  initiatereader
    consumes: Reader(~?5), Fr(~?4)
    actions:  OnlyOnce($initiareader)
    ⤷ before #14  [Out(~?4)]
■ #26  initiatereader
    consumes: Reader(~?9), Fr(~?8)
    actions:  OnlyOnce($initiareader)
    ⤷ before #25  [Out(~?8)]
■ #37  initiatereader
    consumes: Reader(~?13), Fr(~?12)
    actions:  OnlyOnce($initiareader)
    ⤷ before #36  [Out(~?12)]
■ #47  irecv
    consumes: Out(~?16)
    ⤷ before #52  [KD(~?16) ?]
    ⤷ before #44  [KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #14  irecv
    consumes: Out(~?4)
    ⤷ before #19  [KD(~?4)]
    ⤷ before #7  [KD(h(xor(xor(~?2, ?3), ~?1))) ?]
■ #25  irecv
    consumes: Out(~?8)
    ⤷ before #30  [KD(~?8)]
    ⤷ before #22  [KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #36  irecv
    consumes: Out(~?12)
    ⤷ before #41  [KD(~?12)]
    ⤷ before #33  [KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #52  d_xor_0
    consumes: KD(~?16), KU(xor(xor(xor(xor(~?4, ~?8), ~?12), ~?16), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #44  [KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #44  coerce
    consumes: KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
    actions:  KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #41  [KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))]
■ #41  d_xor_0
    consumes: KD(~?12), KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #33  [KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #33  coerce
    consumes: KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))
    actions:  KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #30  [KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))]
■ #30  d_xor_0
    consumes: KD(~?8), KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #22  [KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #22  coerce
    consumes: KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))
    actions:  KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #19  [KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))]
■ #19  d_xor_0
    consumes: KD(~?4), KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #7  [KD(h(xor(xor(~?2, ?3), ~?1))) ?]
■ #7  coerce
    consumes: KD(h(xor(xor(~?2, ?3), ~?1)))
    actions:  KU(h(xor(xor(~?2, ?3), ~?1)))
    ⤷ before #5
■ #5  KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #4  [KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #4  isend
    consumes: KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  K(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #0  [In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #0  acceptreader
    consumes: ReaderState1(~?1, ~?2), In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))), Running(pair($T, pair($R, pair(~?1, pair(~?2, ?3)))))
constraints: (#52, 0) ~~> (#44, 0); (#47, 0) ~~> (#44, 0); (#41, 0) ~~> (#33, 0); (#36, 0) ~~> (#33, 0); (#30, 0) ~~> (#22, 0); (#25, 0) ~~> (#22, 0); (#19, 0) ~~> (#7, 0); (#14, 0) ~~> (#7, 0); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) @ #1)
30 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase Reader 1` — case-split the sources of Reader(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Reader 1` — case-split the sources of Reader(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#56, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#56, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#56, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag` — case-split the sources of Tag(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag` — case-split the sources of Tag(~?17)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase Tag` — case-split the sources of Tag(~?17)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#59, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#47, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(~?4, ~?8), ~?12), ?16), h(xor(xor(~?1, ~?2), ?3))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase Reader 1` — case-split the sources of Reader(~?13)
  … and 18 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
