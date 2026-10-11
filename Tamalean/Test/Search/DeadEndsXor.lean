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
`d_xor_0`, whose `KD` premise `x ⊕ y` the checker equates with the output as a whole, and then
ends at the hash: the leaf it reports equates a sum with the hash, which only the theory tells
apart, and the search is stuck there.  Below an attacker move by the rules the search leaves at
most `rawLeafBound` open leaves (`goGreedyBudget`), here eight. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation xor(~?4, ?7) = h(xor(xor(~?2, ?3), ~?1)) does not hold once the leaf's definitions are substituted: xor(~?4, ?7) ≠ h(xor(xor(~?2, ?3), ~?1)))
  outside the fragment the solved check is designed for: the model has an equational builtin; the criteria are not the four built-in ones
attack extraction: no trace could be built from this leaf: the step at #16 (coerce): KD(h(xor(xor(~1, ~2), ~3))) is not explained: no source case of the leaf derives it (and none of the other 7 open leaves gives one)
path from the goal (13 steps):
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
■ #25  KU(?7)
    ⤷ before #22  [KD(~?4) ?, KU(?7)]
■ #27  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #26  [Fr(~?5)]
■ #12  setup
    consumes: Fr(~?1)
    actions:  OnlyOnce($setup), Create(~?1)
    ⤷ before #8  [Reader(~?1)]
■ #26  setup
    consumes: Fr(~?5)
    actions:  OnlyOnce($setup), Create(~?5)
    ⤷ before #18  [Reader(~?5)]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #18  initiatereader
    consumes: Reader(~?5), Fr(~?4)
    actions:  OnlyOnce($initiareader)
    ⤷ before #17  [Out(~?4)]
■ #17  irecv
    consumes: Out(~?4)
    ⤷ before #22  [KD(~?4) ?]
    ⤷ before #7  [KD(h(xor(xor(~?2, ?3), ~?1))) ?]
■ #22  d_xor_0
    consumes: KD(~?4), KU(?7)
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
constraints: xor(~?4, ?7) = h(xor(xor(~?2, ?3), ~?1)); (#22, 0) ~~> (#16, 0); (#17, 0) ~~> (#16, 0); (∀#15. (#7 ≮ #15 ∨ #15 ≮ #14)); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) @ #1)
7 other open leaves, in the search's order:
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?8, ?9) = xor(~?4, ?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(~?4, ?7))
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?8, ?9) = xor(~?4, ?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(~?4, ?7))
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation xor(xor(~?4, ?7), ?9) = h(xor(xor(~?2, ?3), ~?1)) does not hold once the leaf's definitions are substituted: xor(xor(~?4, ?7), ?9) ≠ h(xor(xor(~?2, ?3), ~?1)))
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?10, ?11) = xor(xor(~?4, ?7), ?9) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(~?4, ?7), ?9))
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation pair(?10, ?11) = xor(xor(~?4, ?7), ?9) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(~?4, ?7), ?9))
  - the chain-depth bound withholds the chain (#30, 0) ~~> (#16, 0): the chains toward its end took 3 deconstruction steps (chainDepthBound = 3)
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation xor(~?6, ?9) = h(xor(xor(~?2, ?3), ~?1)) does not hold once the leaf's definitions are substituted: xor(~?6, ?9) ≠ h(xor(xor(~?2, ?3), ~?1)))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
