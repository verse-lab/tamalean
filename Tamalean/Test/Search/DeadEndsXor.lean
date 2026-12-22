module

public import Tamalean.Examples.Xor.Lemmas
meta import Tamalean.Examples.Xor.Lemmas
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# What `certify` says on a false lemma modulo xor

`certify`'s failure report on LAK06's `noninjectiveagreementREADER`, which Tamarin falsifies
(`Tamalean/Examples/Xor/Lemmas.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Search.DeadEndsXor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Xor

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker LAK06 in
/-- The model's sources the report below is about: its table's entry of a fresh name alone
(`LAK06.registry_sourceTable.entry1`).  With the whole table, the entry of `KU(h(?0))` too, the
failing search below takes long before its report: out of fuel, with 1,024 other
open leaves. -/
local instance (priority := high) : DefaultGraphSourcesUnderCriteria registry :=
  ⟨SourceEntry.graphSources [registry_sourceTable.entry1]⟩

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker LAK06 in
local instance (priority := high) : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    (SourceEntry.graphSources [registry_sourceTable.entry1]) :=
  ⟨SourceEntry.graphSourcesExtendOn registry _ fun e he => registry_sourceTable.checked e (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; simp [registry_sourceTable])⟩

/-! ## What `certify` says on `noninjectiveagreementREADER`

The search does not find the attack.  It substitutes the lemma's `t` by the triple the reader's
step defines it as (over xor the search substitutes a context's definitions, as over
Diffie–Hellman), splits the attacker's knowledge of the pair the reader
receives, `<r1, h(~r0 ⊕ r1 ⊕ ~k)>`, into its components' (eager splitting, which the model has
through normal construction: no construction at `⊕` cancels to a pair), and comes to the
attacker's knowledge of the hash `h(~r0 ⊕ r1 ⊕ ~k)`.  The model's one source, the table entry
of `KU` of a fresh name (`Tamalean/Examples/Xor/ExposureLaw.lean`), answers only a fresh name, so
it declines this one, and the search solves it by the rules: the
`coerce` of its `KD`, by a chain from a received output.  The chain from the reader's nonce takes
`d_xor_0` and then ends at the hash, which equates `~r ⊕ ?7` with the hash.  The search solves
that equation for `?7` in the group of xor (`solveFor`), and the attacker's knowledge of
`~r ⊕ h(…)` is again the `coerce` of a received output, which the search takes from the reader's
nonce.  A leaf that sorts such a sum fresh, of two summands or of three with a hash among them, is
closed: no instance of it is a name (`Checker.groupConflict`, by the degrees of the group of xor).
The search goes on chasing the readers' states.  Past the chase bound on the reader's state
`Reader`, and past the raw-chase bound on the attacker's knowledge of a sum, the search defers
those chases to its last tier and takes them there.  Below an attacker move by the rules, past
`rawLeafBound` open leaves (`goUntil`), here eight, the search explores each later case by the
steps that cost no fuel only, and most leaves are not explored further.  The search reads a
step's facts in normal form, so the attacker's knowledge of a sum of names with a public or fresh
variable among them, `~r0 ⊕ … ⊕ $x`, may be explained by the attacker's own steps, `pub` or
`gen_fresh`.  Such a leaf sorts the sum, and once the search has split its names into equal or
apart, the closer refutes it as an equation of the sum with a name (`Checker.atomConflict`).  So
those leaves close, and the report is a path that ran out of fuel. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `origin KU #42` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16))
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)), needed at #32: no step of the leaf concludes it, and no source case solved it
path from the goal (41 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)))))) → acceptreader at #0
  2. substitute pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8))) for ?0, which the context defines so
  3. split KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8))))) at #5 into its components' KU, earlier
  4. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #8
  5. `chase Reader` — case-split the sources of Reader(~?1) → setup at #12
  6. `origin KU #7` — the step that emitted KU(h(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)))) → case 1 of 5: coerce at #7
  7. `chase KD` — case-split the sources of KD(h(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)))) → irecv at #14
  8. `chase Out` — case-split the sources of Out(pair(~?6, h(xor(xor(~?5, ~?6), ~?8)))) → case 2 of 3: tag1 at #15
  9. substitute pair(~?6, h(xor(xor(~?5, ~?6), ~?8))) for ?4, which the context defines so
  10. the chain (#14, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 4: kd_snd at #22
  11. the chain (#22, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 3
  12. solve xor(xor(~?5, ~?6), ~?8) = xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)) for ?7: ?7 = xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?5), ~?6)
  13. substitute xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?5), ~?6) for ?7, which the context defines so
  14. `chase Tag` — case-split the sources of Tag(~?5) → setup at #23
  15. `origin KU #21` — the step that emitted KU(xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?5), ~?6)) → case 1 of 7: coerce at #21
  16. `chase KD #21` — case-split the sources of KD(xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?5), ~?6)) → irecv at #25
  17. `chase Out #25` — case-split the sources of Out(~?8) → case 1 of 3: initiatereader at #26
  18. the chain (#25, 0) ~~> (#21, 0) ends there, or takes a deconstruction step → case 1 of 5
  19. solve ~?8 = xor(xor(xor(xor(~?1, ~?2), xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?5), ~?6) for ?3: ?3 = xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)
  20. substitute xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8) for ?3, which the context defines so
  21. `chase Reader #26` — case-split the sources of Reader(~?9) → setup at #30
  22. `origin KU #6` — the step that emitted KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)) → case 4 of 7: ku_xor at #6
  23. solve xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?12) = xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8) for ?11: ?11 = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12))
  24. substitute xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)) for ?11, which the context defines so
  25. `origin KU #34` — the step that emitted KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12))) → case 1 of 7: coerce at #34
  26. `chase KD #34` — case-split the sources of KD(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12))) → irecv at #35
  27. `chase Out #35` — case-split the sources of Out(~?12) → case 1 of 3: initiatereader at #36
  28. the chain (#35, 0) ~~> (#34, 0) ends there, or takes a deconstruction step → case 1 of 5
  29. solve ~?12 = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)) for ?10: ?10 = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)
  30. substitute xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12) for ?10, which the context defines so
  31. `chase Reader #36` — case-split the sources of Reader(~?13) → setup at #40
  32. `origin KU #32` — the step that emitted KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)) → case 4 of 7: ku_xor at #32
  33. solve xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16), ~?16) = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12) for ?15: ?15 = xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16))
  34. substitute xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)) for ?15, which the context defines so
  35. `origin KU #44` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16))) → case 1 of 7: coerce at #44
  36. `chase KD #44` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16))) → irecv at #45
  37. `chase Out #45` — case-split the sources of Out(~?16) → case 1 of 3: initiatereader at #46
  38. the chain (#45, 0) ~~> (#44, 0) ends there, or takes a deconstruction step → case 1 of 5
  39. solve ~?16 = xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)) for ?14: ?14 = xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)
  40. substitute xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16) for ?14, which the context defines so
  41. `chase Reader #46` — case-split the sources of Reader(~?17) → setup at #50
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
    actions:  FreshBuiltin(~?8)
    ⤷ before #26  [Fr(~?8)]
■ #31  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #30  [Fr(~?9)]
■ #39  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #36  [Fr(~?12)]
■ #41  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #40  [Fr(~?13)]
■ #42  KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16))
    ⤷ before #32  [KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)) ?, KU(~?16) ?]
■ #49  fr
    actions:  FreshBuiltin(~?16)
    ⤷ before #46  [Fr(~?16)]
■ #51  fr
    actions:  FreshBuiltin(~?17)
    ⤷ before #50  [Fr(~?17)]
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
■ #40  setup
    consumes: Fr(~?13)
    actions:  OnlyOnce($setup), Create(~?13)
    ⤷ before #36  [Reader(~?13)]
■ #50  setup
    consumes: Fr(~?17)
    actions:  OnlyOnce($setup), Create(~?17)
    ⤷ before #46  [Reader(~?17)]
■ #8  initiatereader
    consumes: Reader(~?1), Fr(~?2)
    actions:  OnlyOnce($initiareader)
    ⤷ before #0  [ReaderState1(~?1, ~?2)]
■ #26  initiatereader
    consumes: Reader(~?9), Fr(~?8)
    actions:  OnlyOnce($initiareader)
    ⤷ before #25  [Out(~?8)]
■ #36  initiatereader
    consumes: Reader(~?13), Fr(~?12)
    actions:  OnlyOnce($initiareader)
    ⤷ before #35  [Out(~?12)]
■ #46  initiatereader
    consumes: Reader(~?17), Fr(~?16)
    actions:  OnlyOnce($initiareader)
    ⤷ before #45  [Out(~?16)]
■ #25  irecv
    consumes: Out(~?8)
    ⤷ before #21  [KD(~?8)]
■ #35  irecv
    consumes: Out(~?12)
    ⤷ before #34  [KD(~?12)]
■ #45  irecv
    consumes: Out(~?16)
    ⤷ before #44  [KD(~?16)]
■ #21  coerce
    consumes: KD(~?8)
    actions:  KU(~?8)
    ⤷ before #20  [KU(~?8)]
■ #34  coerce
    consumes: KD(~?12)
    actions:  KU(~?12)
    ⤷ before #6  [KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)) ?, KU(~?12) ?]
■ #44  coerce
    consumes: KD(~?16)
    actions:  KU(~?16)
    ⤷ before #32  [KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)) ?, KU(~?16) ?]
■ #20  isend
    consumes: KU(~?8)
    actions:  K(~?8)
    ⤷ before #15  [In(~?8)]
■ #32  ku_xor
    consumes: KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)), KU(~?16)
    actions:  KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12))
    ⤷ before #6  [KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)) ?, KU(~?12) ?]
■ #6  ku_xor
    consumes: KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)), KU(~?12)
    actions:  KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8))
    ⤷ before #5
■ #15  tag1
    consumes: Tag(~?5), Fr(~?6), In(~?8)
    actions:  Running(pair($R, pair($T, pair(~?5, pair(~?8, ~?6)))))
    ⤷ before #14  [Out(pair(~?6, h(xor(xor(~?5, ~?6), ~?8))))]
■ #14  irecv
    consumes: Out(pair(~?6, h(xor(xor(~?5, ~?6), ~?8))))
    ⤷ before #22  [KD(pair(~?6, h(xor(xor(~?5, ~?6), ~?8))))]
    ⤷ before #7  [KD(h(xor(xor(~?5, ~?6), ~?8))) ?]
■ #22  kd_snd
    consumes: KD(pair(~?6, h(xor(xor(~?5, ~?6), ~?8))))
    ⤷ before #7  [KD(h(xor(xor(~?5, ~?6), ~?8))) ?]
■ #7  coerce
    consumes: KD(h(xor(xor(~?5, ~?6), ~?8)))
    actions:  KU(h(xor(xor(~?5, ~?6), ~?8)))
    ⤷ before #5
■ #5  KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?5, ~?6), ~?8))))
    ⤷ before #4  [KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?5, ~?6), ~?8))))]
■ #4  isend
    consumes: KU(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?5, ~?6), ~?8))))
    actions:  K(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?5, ~?6), ~?8))))
    ⤷ before #0  [In(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?1))))]
■ #0  acceptreader
    consumes: ReaderState1(~?1, ~?2), In(pair(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), h(xor(xor(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), ~?1))))
    actions:  Commit(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)))))), Running(pair($T, pair($R, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8))))))
constraints: (#45, 0) ~~> (#44, 0); (#35, 0) ~~> (#34, 0); (#25, 0) ~~> (#21, 0); (#22, 0) ~~> (#7, 0); (#14, 0) ~~> (#7, 0); (∀#1. ¬Running(pair($R, pair($T, pair(~?1, pair(~?2, xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)))))) @ #1)
27 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase Tag #46` — case-split the sources of Tag(~?17)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#53, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#53, 0) ~~> (#42, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#48, 0) ~~> (#47, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#48, 0) ~~> (#47, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#48, 0) ~~> (#47, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out #48` — case-split the sources of Out(?20)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #50` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16), $?19), ?20))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #45` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16), ~?19))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #50` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16), ?17), ?19))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #42` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #47` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ?14), ?16))
  … and 15 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Test.Search.DeadEndsXor
