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
those chases to its last tier and takes them there.  The search fails at 31 leaves.  Below an
attacker move by the rules, past `rawLeafBound` open leaves (`goGreedyBudget`), here eight, the
search explores each later case by the steps that cost no fuel only, and most leaves are not
explored further; eight run out of fuel.  The search reads a step's facts in normal form, so at
two leaves the attacker's knowledge of a sum of names with a public variable among them,
`~r0 ⊕ … ⊕ $x`, is explained by the attacker's own steps: by `pub` at one, by `gen_fresh` at the
other.  Each leaf then sorts the sum, public or fresh, and whether it is such a name is a group
equation, `$y = ~r0 ⊕ … ⊕ $x`, decided by splitting its names into equal or apart.  No move of
the search takes that split on a sorted variable equal to a sum: it is the gap the completeness
statement names for group equations, which the generic procedure for them closes.  So the search
is stuck at those two leaves, and the report is about the first. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15) is no public name, and the leaf sorts it public)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: step 0 (pub) cannot fire: its parameter xor(xor(xor(xor(xor(xor(~1, ~2), ~5), ~6), ~7), ~11), $A') is not a public name (and none of the other 30 open leaves gives one)
path from the goal (53 steps):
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
  31. `origin KU 4` — the step that emitted KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)) → case 4 of 7: ku_xor at #6
  32. solve xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), ~?11) = xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7) for ?11: ?11 = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11))
  33. substitute xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)) for ?11, which the context defines so
  34. rewrite xor(?10, xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), ?10)) as xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), which is equal to it modulo the theory
  35. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11))) → case 1 of 7: coerce at #34
  36. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11))) → irecv at #35
  37. `chase Out 1` — case-split the sources of Out(~?11) → case 1 of 3: initiatereader at #36
  38. the chain (#35, 0) ~~> (#34, 0) ends there, or takes a deconstruction step → case 1 of 5
  39. `chase Reader 1` — case-split the sources of Reader(~?13) → setup at #40
  40. solve ~?11 = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)) for ?10: ?10 = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)
  41. substitute xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11) for ?10, which the context defines so
  42. rewrite xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), ?12)) as ?12, which is equal to it modulo the theory
  43. substitute ~?11 for ?12, which the context defines so
  44. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)) → case 4 of 7: ku_xor at #32
  45. solve xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15), $?15) = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11) for ?15: ?15 = xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15))
  46. substitute xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)) for ?15, which the context defines so
  47. rewrite xor(?14, xor(xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), ?11), ?14)) as xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), ?11), which is equal to it modulo the theory
  48. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15))) → case 2 of 7: pub at #44
  49. solve $?15 = xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)) for ?14: ?14 = xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)
  50. substitute xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15) for ?14, which the context defines so
  51. rewrite xor(xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), ?11), xor(xor(xor(xor(xor(xor(?1, ?2), ?5), ?6), ?7), ?11), ?16)) as ?16, which is equal to it modulo the theory
  52. substitute $?15 for ?16, which the context defines so
  53. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)) → case 2 of 7: pub at #42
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
■ #39  fr
    actions:  FreshBuiltin(~?11)
    ⤷ before #36  [Fr(~?11)]
■ #41  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #40  [Fr(~?13)]
■ #42  pub
    actions:  KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15))
    ⤷ before #32  [KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)) ?, KU($?15) ?]
■ #44  pub
    actions:  KU($?15)
    ⤷ before #32  [KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)) ?, KU($?15) ?]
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
■ #32  ku_xor
    consumes: KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)), KU($?15)
    actions:  KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11))
    ⤷ before #6  [KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)) ?, KU(~?11) ?]
■ #40  setup
    consumes: Fr(~?13)
    actions:  OnlyOnce($setup), Create(~?13)
    ⤷ before #36  [Reader(~?13)]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #26  initiatereader
    consumes: Reader(~?9), Fr(~?7)
    actions:  OnlyOnce($initiareader)
    ⤷ before #25  [Out(~?7)]
■ #36  initiatereader
    consumes: Reader(~?13), Fr(~?11)
    actions:  OnlyOnce($initiareader)
    ⤷ before #35  [Out(~?11)]
■ #25  irecv
    consumes: Out(~?7)
    ⤷ before #21  [KD(~?7)]
■ #35  irecv
    consumes: Out(~?11)
    ⤷ before #34  [KD(~?11)]
■ #21  coerce
    consumes: KD(~?7)
    actions:  KU(~?7)
    ⤷ before #20  [KU(~?7)]
■ #34  coerce
    consumes: KD(~?11)
    actions:  KU(~?11)
    ⤷ before #6  [KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)) ?, KU(~?11) ?]
■ #6  ku_xor
    consumes: KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)), KU(~?11)
    actions:  KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7))
    ⤷ before #5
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
constraints: isConst(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)); (#35, 0) ~~> (#34, 0); (#25, 0) ~~> (#21, 0); (#22, 0) ~~> (#7, 0); (#14, 0) ~~> (#7, 0); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7)))))) @ #1)
other goals of this leaf that are not solved:
  KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15)) at #32: no source
  KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11)) at #6: no source
  KU(~?11) at #6: no source
  KU(~?7) at #20: no source
30 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?7
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?6
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?6
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), ~?15))
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag 1` — case-split the sources of Tag(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag 1` — case-split the sources of Tag(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Reader 1` — case-split the sources of Reader(~?18)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#53, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#53, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#45, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15) is no fresh name, and the leaf sorts it fresh)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?7), ~?11), $?15), ?17))
  … and 18 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
