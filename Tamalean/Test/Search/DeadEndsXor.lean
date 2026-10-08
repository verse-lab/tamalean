import Tamalean.Examples.Xor.Lemmas

/-!
# What `certify` says on a false lemma modulo xor

`certify`'s failure report on LAK06's `noninjectiveagreementREADER`, which Tamarin falsifies
(`Tamalean/Examples/Xor/Lemmas.lean`).
-/

namespace Tamalean.Test.Search.DeadEndsXor

open Tamalean.Core Tamalean.Examples.Xor

/-! ## What `certify` says on `noninjectiveagreementREADER`

The search does not find the attack.  It splits the attacker's knowledge of the pair the reader
receives, `<r1, h(~r0 ⊕ r1 ⊕ ~k)>`, into its components' (eager splitting, which the model has
through normal construction: no construction at `⊕` cancels to a pair), and stops at the
attacker's knowledge of the hash `h(~r0 ⊕ r1 ⊕ ~k)`.  The model's one source, the exposure
source of `Tamalean/Examples/Xor/ExposureLaw.lean`, matches every `KU` fact but refines only `KU` of an honest fresh
name, so it declines this one.  The failure names that fact and the source that declines it. -/

/--
error: certify: no source for the attacker fact KU(h(xor(xor(~?2, ?3), ~?1))) at #10
  the source refinement for KU(?0) (#1 of the 1 in use) matches it but declines this context, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
  the leaf is not solved: attacker facts: nothing explains KU(h(xor(xor(~?2, ?3), ~?1))), needed at #10: no step of the leaf concludes it, and no source case solved it
attack extraction: no trace could be built from this leaf: KU(h(xor(xor(~1, ~2), ~3))) at #7: KU(~1) is not explained: no source case of the leaf derives it
path from the goal (10 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) → acceptreader at #0
  2. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #2
  3. `chase Reader` — case-split the sources of Reader(~?1) → setup at #3
  4. `chase In` — case-split the sources of In(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) → isend at #4
  5. KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #4 was logged earlier
  6. split KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #5 into its components' KU, earlier
  7. rewrite KU(?4) along ?4 = pair(?3, h(xor(xor(~?2, ?3), ~?1))) → KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #4
  8. `chase Fr 1` — case-split the sources of Fr(~?1) → fr at #8
  9. `chase Fr 2` — case-split the sources of Fr(~?2) → fr at #9
  10. KU(h(xor(xor(~?2, ?3), ~?1))) logged at #7 is known after it → KU(h(xor(xor(~?2, ?3), ~?1))) at #10
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6  KU(?3)
    ⤷ before #5
■ #7  KU(h(xor(xor(~?2, ?3), ~?1)))
    ⤷ before #10  [KU(h(xor(xor(~?2, ?3), ~?1)))]
    ⤷ before #5
■ #8  fr
    actions:  FreshBuiltin(~?1)
    ⤷ before #3  [Fr(~?1)]
■ #9  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #2  [Fr(~?2)]
■ #3  setup
    consumes: Fr(~?1)
    actions:  OnlyOnce($setup), Create(~?1)
    ⤷ before #2  [Reader(~?1)]
■ #5  KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #4  [KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #10  ?
    in state: KU(h(xor(xor(~?2, ?3), ~?1)))
■ #2  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #4  isend
    consumes: KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  K(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #0  [In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #0  acceptreader
    consumes: ReaderState1(~?1, ~?2), In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))), Running(pair($T, pair($R, pair(~?1, pair(~?2, ?3)))))
constraints: (∀#11. (#7 ≮ #11 ∨ #11 ≮ #10)); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) @ #1)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
