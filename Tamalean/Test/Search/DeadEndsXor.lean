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
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: the chain (#58, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: supplies: no edge ends at the premise Reader(~?17) (position 0) of the step at #54
attack extraction: no trace could be built from this leaf: Reader(~17), needed at #54, is not in the state: no step of the leaf supplies it (and none of the other 32 open leaves gives one)
path from the goal (38 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) → acceptreader at #0
  2. substitute pair(~?1, pair(~?2, ?3)) for ?0, which the context defines so
  3. split KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #5 into its components' KU, earlier
  4. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #8
  5. `chase Reader` — case-split the sources of Reader(~?1) → setup at #12
  6. KU(h(xor(xor(~?2, ?3), ~?1))) logged at #7 is known after it → KU(h(xor(xor(~?2, ?3), ~?1))) at #14
  7. `chase KU 1` — case-split the sources of KU(h(xor(xor(~?2, ?3), ~?1))) → case 1 of 5: coerce at #16
  8. KU(h(xor(xor(~?2, ?3), ~?1))) logged at #7 and #16: one step, #7 = #16 → #7 = #16
  9. `chase KD` — case-split the sources of KD(h(xor(xor(~?2, ?3), ~?1))) → irecv at #17
  10. `chase Out` — case-split the sources of Out(~?4) → case 1 of 3: initiatereader at #18
  11. the chain (#17, 0) ~~> (#16, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #22
  12. the chain (#22, 0) ~~> (#16, 0) ends there, or takes a deconstruction step → case 1 of 5
  13. `chase Reader 1` — case-split the sources of Reader(~?5) → setup at #26
  14. solve xor(~?4, xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) = h(xor(xor(~?2, ?3), ~?1)) for ?7: ?7 = xor(~?4, h(xor(xor(~?1, ~?2), ?3)))
  15. substitute xor(~?4, h(xor(xor(~?1, ~?2), ?3))) for ?7, which the context defines so
  16. `chase KU 1` — case-split the sources of KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) → case 1 of 7: coerce at #28
  17. KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) logged at #25 and #28: one step, #25 = #28 → #25 = #28
  18. `chase KD 1` — case-split the sources of KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) → irecv at #29
  19. `chase Out 1` — case-split the sources of Out(~?8) → case 1 of 3: initiatereader at #30
  20. the chain (#29, 0) ~~> (#28, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #34
  21. the chain (#34, 0) ~~> (#28, 0) ends there, or takes a deconstruction step → case 1 of 5
  22. `chase Reader 1` — case-split the sources of Reader(~?9) → setup at #38
  23. solve xor(~?8, xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) = xor(~?4, h(xor(xor(~?1, ~?2), ?3))) for ?11: ?11 = xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))
  24. substitute xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))) for ?11, which the context defines so
  25. `chase KU 1` — case-split the sources of KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) → case 1 of 7: coerce at #40
  26. KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) logged at #37 and #40: one step, #37 = #40 → #37 = #40
  27. `chase KD 1` — case-split the sources of KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) → irecv at #41
  28. `chase Out 1` — case-split the sources of Out(~?12) → case 1 of 3: initiatereader at #42
  29. the chain (#41, 0) ~~> (#40, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #46
  30. the chain (#46, 0) ~~> (#40, 0) ends there, or takes a deconstruction step → case 1 of 5
  31. solve xor(~?12, xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) = xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))) for ?15: ?15 = xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))
  32. substitute xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))) for ?15, which the context defines so
  33. `chase Reader 1` — case-split the sources of Reader(~?13) → setup at #50
  34. `chase KU 1` — case-split the sources of KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) → case 1 of 7: coerce at #52
  35. KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) logged at #49 and #52: one step, #49 = #52 → #49 = #52
  36. `chase KD 1` — case-split the sources of KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) → irecv at #53
  37. `chase Out 1` — case-split the sources of Out(~?16) → case 1 of 3: initiatereader at #54
  38. the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #58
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
■ #21  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #18  [Fr(~?4)]
■ #27  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #26  [Fr(~?5)]
■ #33  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #30  [Fr(~?8)]
■ #39  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #38  [Fr(~?9)]
■ #45  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #42  [Fr(~?12)]
■ #51  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #50  [Fr(~?13)]
■ #57  fr
    actions:  FreshBuiltin(~?16)
    ⤷ before #54  [Fr(~?16)]
■ #61  KU(?19)
    ⤷ before #58  [KD(~?16) ?, KU(?19)]
■ #12  setup
    consumes: Fr(~?1)
    actions:  OnlyOnce($setup), Create(~?1)
    ⤷ before #8  [Reader(~?1)]
■ #26  setup
    consumes: Fr(~?5)
    actions:  OnlyOnce($setup), Create(~?5)
    ⤷ before #18  [Reader(~?5)]
■ #38  setup
    consumes: Fr(~?9)
    actions:  OnlyOnce($setup), Create(~?9)
    ⤷ before #30  [Reader(~?9)]
■ #50  setup
    consumes: Fr(~?13)
    actions:  OnlyOnce($setup), Create(~?13)
    ⤷ before #42  [Reader(~?13)]
■ #54  initiatereader
    consumes: Reader(~?17), Fr(~?16)
    actions:  OnlyOnce($initiareader)
    ⤷ before #53  [Out(~?16)]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #18  initiatereader
    consumes: Reader(~?5), Fr(~?4)
    actions:  OnlyOnce($initiareader)
    ⤷ before #17  [Out(~?4)]
■ #30  initiatereader
    consumes: Reader(~?9), Fr(~?8)
    actions:  OnlyOnce($initiareader)
    ⤷ before #29  [Out(~?8)]
■ #42  initiatereader
    consumes: Reader(~?13), Fr(~?12)
    actions:  OnlyOnce($initiareader)
    ⤷ before #41  [Out(~?12)]
■ #53  irecv
    consumes: Out(~?16)
    ⤷ before #58  [KD(~?16) ?]
    ⤷ before #49  [KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #17  irecv
    consumes: Out(~?4)
    ⤷ before #22  [KD(~?4)]
    ⤷ before #7  [KD(h(xor(xor(~?2, ?3), ~?1))) ?]
■ #29  irecv
    consumes: Out(~?8)
    ⤷ before #34  [KD(~?8)]
    ⤷ before #25  [KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #41  irecv
    consumes: Out(~?12)
    ⤷ before #46  [KD(~?12)]
    ⤷ before #37  [KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #58  d_xor_0
    consumes: KD(~?16), KU(?19)
    ⤷ before #49  [KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #49 = #52  coerce
    consumes: KD(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
    actions:  KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #46  [KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))]
■ #46  d_xor_0
    consumes: KD(~?12), KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #37  [KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #37 = #40  coerce
    consumes: KD(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))
    actions:  KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #34  [KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))]
■ #34  d_xor_0
    consumes: KD(~?8), KU(xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #25  [KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3)))) ?]
■ #25 = #28  coerce
    consumes: KD(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))
    actions:  KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #22  [KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))]
■ #22  d_xor_0
    consumes: KD(~?4), KU(xor(~?4, h(xor(xor(~?1, ~?2), ?3))))
    ⤷ before #7  [KD(h(xor(xor(~?2, ?3), ~?1))) ?]
■ #7 = #16  coerce
    consumes: KD(h(xor(xor(~?2, ?3), ~?1)))
    actions:  KU(h(xor(xor(~?2, ?3), ~?1)))
    ⤷ before #14  [KU(h(xor(xor(~?2, ?3), ~?1)))]
    ⤷ before #5
■ #5  KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #4  [KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #14  ?
    in state: KU(h(xor(xor(~?2, ?3), ~?1)))
■ #4  isend
    consumes: KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  K(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #0  [In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #0  acceptreader
    consumes: ReaderState1(~?1, ~?2), In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))), Running(pair($T, pair($R, pair(~?1, pair(~?2, ?3)))))
constraints: (#58, 0) ~~> (#52, 0); (#53, 0) ~~> (#52, 0); (#46, 0) ~~> (#40, 0); (#41, 0) ~~> (#40, 0); (#34, 0) ~~> (#28, 0); (#29, 0) ~~> (#28, 0); (#22, 0) ~~> (#16, 0); (#17, 0) ~~> (#16, 0); (∀#15. (#7 ≮ #15 ∨ #15 ≮ #14)); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) @ #1)
32 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#61, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#61, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#61, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#61, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#57, 0) ~~> (#56, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#57, 0) ~~> (#56, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#57, 0) ~~> (#56, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 1` — case-split the sources of KU(xor(xor(xor(xor(~?4, ~?8), ~?12), $?17), h(xor(xor(~?1, ~?2), ?3))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 3` — case-split the sources of KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 2` — case-split the sources of KU(xor(xor(xor(xor(xor(~?4, ~?8), ~?12), ?16), ?18), h(xor(xor(~?1, ~?2), ?3))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 1` — case-split the sources of KU(xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase KU 2` — case-split the sources of KU(xor(xor(xor(xor(~?4, ~?8), ~?12), h(?18)), h(xor(xor(~?1, ~?2), ?3))))
  … and 20 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
