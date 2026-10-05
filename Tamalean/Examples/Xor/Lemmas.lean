import Tamalean.Examples.Xor.Traces
import Tamalean.Examples.Xor.Secrecy
import Tamalean.Examples.Xor.AgreementTag

/-!
# The four lemmas of `LAK06.spthy`, settled as Tamarin settles them

Every `lemma` of the upstream theory `LAK06.spthy` (`tamarin-prover/examples/csf18-xor/`),
each stated in `Properties.lean` in source order and settled here over the model of
`Model.lean`: Tamarin's xor theory (`builtins: xor`: `⊕` AC with unit `zero` and
nilpotence, `Tamalean.Theories.Xor`), together with the model's two pair projections.

| upstream lemma                      | Tamarin 1.10.0 | here                                     |
|-------------------------------------|----------------|------------------------------------------|
| `executable` (exists-trace)         | verified       | `executable`: a 17-step honest run       |
| `helpingSecrecy`                    | verified       | `certify`, exposure source               |
| `noninjectiveagreementTAG`          | verified       | `noninjectiveagreementTAG`               |
| `noninjectiveagreementREADER`       | **falsified**  | `noninjectiveagreementREADER_falsified`: its negation, by the attack trace |

The trace lemmas are `tamarinProperty`s, i.e. statements **modulo the equations**, over
equivalence classes and consulting no normalizer (`ModuloTheory.Holds`).  Each is proved in
the checker's normalized reading and transferred by the registry's faithfulness certificate
(`ModuloTheory.holds_of_checker`, `ModuloTheory.holds_iff`).  `executable` is stated with
`ModuloTheory.Sat`, the exists-trace statement modulo the same equations.

**Attacker fidelity.**  The attacker is Tamarin's: construction steps log `KU`, as Tamarin's
`c_f` rules do, and the xor symbols have KD-side deconstruction rules, as Tamarin's `d_xor`
(`LAK06.registry_rules`).  `helpingSecrecy` is found by the plan search: its source, the
generic exposure analysis (`LAK06.ExposureLaw`), is checked over every rule of the registry,
those included, with the xor theory's exposure law.  The invariant proof of
`noninjectiveagreementTAG` handles them in its theory-deconstruction case, by the same xor
layer-atom law as construction at `xor` (`Tamalean.Theories.Xor.theory_head_closure`).

**Model fidelity.**  The model matches upstream up to the lexical deviations listed in
`Model.lean`: `hashing` and Tamarin's built-in pairing are declared as `functions:` and
`equations:`, and `XOR` and `>>` are respelled.

Every theorem below has axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Tamalean.Examples.Xor.Lemmas

open Tamalean.Core Tamalean.Examples.Xor

/-- `lemma executable: exists-trace " (Ex #i. FinTag()@i) & (All x #i1 #i2. OnlyOnce(x)@i1 &
OnlyOnce(x)@i2 ==> #i1 = #i2)"`, modulo the model's equations. -/
theorem executable : Properties.executable := Traces.executable_holds

/-- `lemma helpingSecrecy[reuse]: "All k #i. Create(k)@i ==> not(Ex #j. K(k)@j)"`. -/
theorem helpingSecrecy : Properties.helpingSecrecy := LAK06.helpingSecrecy_proved

/-- `lemma noninjectiveagreementTAG[use_induction]:
"All t #i. Commit(<'T','R',t>) @i ==> (Ex #j. Running(<'T','R',t>) @j)"`. -/
theorem noninjectiveagreementTAG : Properties.noninjectiveagreementTAG :=
  LAK06.noninjectiveagreementTAG_proved

/-- `lemma noninjectiveagreementREADER[use_induction]:
"All t #i. Commit(<'R','T',t>) @i ==> (Ex #j. Running(<'R','T',t>) @j)"` is **false**, as
Tamarin finds: the reader accepts a response whose hash matches the tag's only modulo xor. -/
theorem noninjectiveagreementREADER_falsified : ¬ Properties.noninjectiveagreementREADER :=
  Traces.noninjectiveagreementREADER_falsified

/-! ## What `certify` says on `noninjectiveagreementREADER`

The search does not find the attack.  It splits the attacker's knowledge of the pair the reader
receives, `<r1, h(~r0 ⊕ r1 ⊕ ~k)>`, into its components' (eager splitting, which the model has
through normal construction: no construction at `⊕` cancels to a pair), and stops at the
attacker's knowledge of the hash `h(~r0 ⊕ r1 ⊕ ~k)`.  The model's one source, the exposure
source of `ExposureLaw.lean`, matches every `KU` fact but refines only `KU` of an honest fresh
name, so it declines this one.  The failure names that fact and the source that declines it. -/

/--
error: certify: no source for the attacker fact KU(h(xor(xor(~?2, ?3), ~?1))) at #10
  the source refinement for KU(?0) (#1 of the 1 in use) matches it but declines this context, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
path from the goal (10 steps):
  1. `origin Commit` — the step that emitted Commit(pair($R, pair($T, pair(~?1, pair(~?2, ?3))))) → acceptreader at #0
  2. `chase ReaderState1` — case-split the sources of ReaderState1(~?1, ~?2) → initiatereader at #2
  3. `chase Reader` — case-split the sources of Reader(~?1) → setup at #3
  4. `chase In` — case-split the sources of In(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) → isend at #4
  5. rewrite KU(?4) along ?4 = pair(?3, h(xor(xor(~?2, ?3), ~?1))) → KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #4
  6. KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #4 was logged earlier
  7. split KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #5 into its components' KU, earlier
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
other goals of this leaf that are not solved:
  KU(pair(?3, h(xor(xor(~?2, ?3), ~?1)))) at #4: no source
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  certify

end Tamalean.Examples.Xor.Lemmas
