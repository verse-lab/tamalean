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
through normal construction: no construction at `⊕` cancels to a pair), and stops at the
attacker's knowledge of the hash `h(~r0 ⊕ r1 ⊕ ~k)`.  The model's one source, the exposure
source of `Tamalean/Examples/Xor/ExposureLaw.lean`, matches every `KU` fact but refines only `KU` of an honest fresh
name, so it declines this one.  The failure names that fact and the source that declines it. -/

/--
error: certify: no source for the attacker fact KU(h(xor(xor(~?2, ?3), ~?1))) at #14
  the source refinement for KU(?0) (#1 of the 1 in use) matches it but declines this context, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
  the leaf is not solved: attacker facts: nothing explains KU(h(xor(xor(~?2, ?3), ~?1))), needed at #14: no step of the leaf concludes it, and no source case solved it
attack extraction: no trace could be built from this leaf: KU(h(xor(xor(~1, ~2), ~3))) at #7: KU(~1) is not explained: no source case of the leaf derives it
path from the goal (6 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) → acceptreader at #0
  2. substitute pair(~?1, pair(~?2, ?3)) for ?0, which the context defines so
  3. split KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #5 into its components' KU, earlier
  4. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #8
  5. `chase Reader` — case-split the sources of Reader(~?1) → setup at #12
  6. KU(h(xor(xor(~?2, ?3), ~?1))) logged at #7 is known after it → KU(h(xor(xor(~?2, ?3), ~?1))) at #14
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6  KU(?3)
    ⤷ before #5
■ #7  KU(h(xor(xor(~?2, ?3), ~?1)))
    ⤷ before #14  [KU(h(xor(xor(~?2, ?3), ~?1)))]
    ⤷ before #5
■ #11  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #8  [Fr(~?2)]
■ #13  fr
    actions:  FreshBuiltin(~?1)
    ⤷ before #12  [Fr(~?1)]
■ #5  KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #4  [KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #12  setup
    consumes: Fr(~?1)
    actions:  OnlyOnce($setup), Create(~?1)
    ⤷ before #8  [Reader(~?1)]
■ #14  ?
    in state: KU(h(xor(xor(~?2, ?3), ~?1)))
■ #4  isend
    consumes: KU(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  K(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    ⤷ before #0  [In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #0  acceptreader
    consumes: ReaderState1(~?1, ~?2), In(pair(?3, h(xor(xor(~?2, ?3), ~?1))))
    actions:  Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))), Running(pair($T, pair($R, pair(~?1, pair(~?2, ?3)))))
constraints: (∀#15. (#7 ≮ #15 ∨ #15 ≮ #14)); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) @ #1)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
