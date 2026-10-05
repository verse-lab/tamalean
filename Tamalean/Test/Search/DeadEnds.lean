import Tamalean.Test.Attacker.XorGap
import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Engine.Tactics.RefutationVisualize

/-!
# Dead ends: what a failed search says

The search never backtracks, so a lemma it does not prove ends in a leaf it could not close,
and its failure names that leaf's dead end (`Tamalean.Engine.Search.SearchGoals`): the goal that blocks it
and why, the path of moves from the goal to it, and the leaf, drawn as the visualizer draws a
context — its term patterns resolved through the leaf's definitions, `~?n` a fresh-sorted and
`$?n` a public-sorted metavariable.  The messages below are pinned
(`Tamalean/Test/Spthy/MinimalSpthy.lean` and `Tamalean/Examples/Xor/Lemmas.lean` pin two more missing
sources, on their own models).  `certify`'s full report, for four of its dead ends:

* **a missing source** — `secret_s` of the xor gap is false, and the search stops at the
  attacker's knowledge of `~s`, for which no source refinement is in use; the report says why
  the model has no default sources (an equational builtin, `SourcesDiagnostic`);
* **nothing left to do** — nonce secrecy without the compromise escape is false; the search
  reaches a leaf where no goal it tracks is open or blocked: the attacker, after a reveal of the
  key, encrypts a value of its own for the responder, who then claims it secret.  No attack
  trace is built from this leaf: it has two `registerPsk` steps that take the key, a collision of
  fresh values the search does not take at an open leaf (`AttackExtraction` takes it by hand, and
  the attack comes out);
* **the chase bound** — `KU(<'1', x>) ⇒ KU(x)` is false in Tamalean's traces (see
  `Pairing`); the search follows the pair back to an initiator's first message, and the
  chase bound withholds that initiator's `Fr`, the third `Fr` on the path.  The lemma mentions
  `KU`, so the bridge to non-redundant traces does not apply, and the report notes how to state
  Tamarin's reading, over non-redundant traces, where `certify` proves it (`Pairing`);
* **the fuel** — injective agreement with the fuel bound 3, with the move that would come next.

Each report of `certify` has a line on attack extraction: `certify` builds a trace from every
open leaf in turn, and the line says why the reported leaf gives none (the first constraint the
construction cannot meet), and that no other leaf gives one.  (`AttackExtraction` has the lemmas
whose leaves do give an attack.)

A report also lists the headline of every other leaf that fails: the nonce-secrecy report below
lists the chase bound among them.  That lemma is bridgeable, so its search runs over
non-redundant traces, where the pair the attacker builds for the responder is split into its
components' `KU` (`KU($1)`, trivial, and `KU(?2)`) rather than chased, and the `KU(?2)` the
attacker's `isend` needs is logged and merged with the component's.  The step tactics report on their
leaf in the same terms: `refute` gives the headline of each leaf it leaves open, `close_suffix`
names the move the search would take, and at a leaf where no move is accepted `chase` prints the
full report and `steps?` and `visualize` the headline.  One dead end is reached by no test: the
lemma-chaining bound (`reuseChainBound`), which needs lemmas whose instances feed each other.
-/

namespace Tamalean.Test.Search.DeadEnds

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Test.Attacker

/-! ## A missing source -/

/--
error: certify: no source for the attacker fact KU(~?0) at #2
  consumed by isend at #2
  no source refinement matches it, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
attack extraction: no trace could be built from this leaf: the step at #2 (isend): KU(~0) is not explained: no source case of the leaf derives it
path from the goal (7 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. K(~?0) consumes KU(~?0) from the state → KU(~?0) at #2
  3. Secret(~?0) consumes Fr(~?0) from the state
  4. `origin K` — the step that emitted K(~?0) → isend at #2
  5. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  6. `chase Fr 1` — case-split the sources of Fr(~?0) → fr at #3
  7. `chase Fr 2` — case-split the sources of Fr(~?2) → fr at #4
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
■ #3  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #4  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
constraints: (∃#1. K(~?0) @ #1)
other goals of this leaf that are not solved:
  Fr(~?3) at #0: chaseBound reached
no default sources: the frontend derived none for this model, since the derivation is for models without an equational builtin, and this one has `xor`
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  certify

/-! ## Nothing left to do -/

/--
error: certify: nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU($1) at #10, KU(?2) at #11, KU(?2) at #2
  fresh values consumed at several steps the leaf does not identify (no goal of the search; identifying them does not close the branch): Fr(~?6) at #5, #15
attack extraction: no trace could be built from this leaf: the step at #15 (registerPsk): the fresh name ~6 is consumed a second time: two steps of the leaf take Fr(~6), and the leaf does not identify them (a pending collision of fresh values) (and none of the other 6 open leaves gives one)
path from the goal (18 steps):
  1. open the witness of (∃#1. K(?2) @ #1) → K(?2) @ #2
  2. K(?2) consumes KU(?2) from the state → KU(?2) at #2
  3. `origin K` — the step that emitted K(?2) → isend at #2
  4. `origin Secret` — the step that emitted Secret($?0, $?1, ?2) → case 1 of 2: b2Send at #0
  5. `chase St_R_1` — case-split the sources of St_R_1($?0, ~?4, $?1, ~?6, ?2) → r1Receive at #3
  6. `chase Setup_R` — case-split the sources of Setup_R($?0, ~?4, $?1, ~?6) → initB at #4
  7. `chase Psk` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #5
  8. `chase In` — case-split the sources of In(senc(pair($1, ?2), ~?6)) → isend at #6
  9. `chase KU 1` — case-split the sources of KU(senc(pair($1, ?2), ~?6)) → case 2 of 2: KU(pair($1, ?2)) at #7, KU(~?6) at #8
  10. KU(pair($1, ?2)) at #7 was logged earlier
  11. split KU(pair($1, ?2)) at #9 into its components' KU, earlier
  12. KU(?2) at #2 was logged earlier
  13. KU(?2) logged at #11 and #12: one step, #11 = #12 → #11 = #12
  14. `chase KU 2` — case-split the sources of KU(~?6) → Out(~?6) at #13
  15. `chase Out` — case-split the sources of Out(~?6) → revealPsk at #14
  16. `chase Psk 1` — case-split the sources of Psk($?7, $?8, ~?6) → registerPsk at #15
  17. `chase Fr 1` — case-split the sources of Fr(~?6) → fr at #16
  18. `chase Fr 3` — case-split the sources of Fr(~?4) → fr at #17
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #5  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?1, $?0, ~?6)
    ⤷ before #4  [Psk($?1, $?0, ~?6)]
■ #10  KU($1)
    ⤷ before #9
■ #11 = #12  KU(?2)
    ⤷ before #2  [KU(?2)]
    ⤷ before #9
■ #16  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #15  [Fr(~?6)]
■ #17  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #4  [Fr(~?4)]
■ #2  isend
    consumes: KU(?2)
    actions:  K(?2)
■ #4  initB
    consumes: Fr(~?4), Psk($?1, $?0, ~?6)
    ⤷ before #3  [Setup_R($?0, ~?4, $?1, ~?6)]
■ #9  KU(pair($1, ?2))
    ⤷ before #7  [KU(pair($1, ?2))]
■ #15  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?7, $?8, ~?6)
    ⤷ before #14  [Psk($?7, $?8, ~?6)]
■ #7  ?
    in state: KU(pair($1, ?2))
    ⤷ before #6  [KU(senc(pair($1, ?2), ~?6)) ?]
■ #14  revealPsk
    consumes: Psk($?7, $?8, ~?6)
    actions:  Reveal($?7), Reveal($?8)
    ⤷ before #13  [Out(~?6)]
■ #13  ?
    in state: Out(~?6)
    ⤷ before #8  [KU(~?6)]
■ #8  ?
    in state: KU(~?6)
    ⤷ before #6  [KU(senc(pair($1, ?2), ~?6)) ?]
■ #6  isend
    consumes: KU(senc(pair($1, ?2), ~?6))
    actions:  K(senc(pair($1, ?2), ~?6))
    ⤷ before #3  [In(senc(pair($1, ?2), ~?6))]
■ #3  r1Receive
    consumes: Setup_R($?0, ~?4, $?1, ~?6), In(senc(pair($1, ?2), ~?6))
    ⤷ before #0  [St_R_1($?0, ~?4, $?1, ~?6, ?2)]
■ #0  b2Send
    consumes: St_R_1($?0, ~?4, $?1, ~?6, ?2)
    actions:  Secret($?0, $?1, ?2), Running($I, $R, pair(pair($?1, $?0), ?2)), Commit($R, $I, pair(pair($?1, $?0), ?2)), Honest($?0), Honest($?1)
constraints: (∃#1. K(?2) @ #1)
6 other open leaves, in the search's order:
  - the chase bound withholds Psk(?10, ?11, ~?6) at #14: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?13, ?14, ~?6) at #19: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk($?12, $?14, ~?6) at #24: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk($?9, $?11, ~?6) at #18: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Setup_I(?19, ?20, ?21, ?15) at #30: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds KU(?15) at #30: facts of its shape were chased 2 times on this path already (chaseBound = 2)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify

/-! ## The chase bound -/

/--
error: certify: the chase bound withholds Fr(~?0) at #6: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  needed by i1Send at #6
note: the search ran over all traces, because the bridge to non-redundant traces does not apply: the lemma mentions `KU`.  Tamarin reads such a lemma over its normal dependency graphs, where it may hold although it fails over all traces.  To prove that reading, state the theorem as `ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`; or restate the lemma without `KU`, e.g. with `K`, the action logged when the attacker sends a message.
attack extraction: no trace could be built from this leaf: the step at #11 (registerPsk): the fresh name ~4 is consumed a second time: two steps of the leaf take Fr(~4), and the leaf does not identify them (a pending collision of fresh values)
path from the goal (10 steps):
  1. KU(pair($1, ~?0)) logged at #0 is known after it → KU(pair($1, ~?0)) at #2
  2. `chase KU` — case-split the sources of KU(pair($1, ~?0)) → case 2 of 2: Out(senc(pair($1, ~?0), ~?4)) at #4, KU(~?4) at #5
  3. `chase Out` — case-split the sources of Out(senc(pair($1, ~?0), ~?4)) → case 2 of 2: i1Send at #6
  4. `chase Setup_I` — case-split the sources of Setup_I($?5, ~?6, $?7, ~?4) → initA at #7
  5. `chase Psk` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #8
  6. `chase KU 1` — case-split the sources of KU(~?4) → Out(~?4) at #9
  7. `chase Out 1` — case-split the sources of Out(~?4) → revealPsk at #10
  8. `chase Psk 1` — case-split the sources of Psk($?8, $?9, ~?4) → registerPsk at #11
  9. `chase Fr 1` — case-split the sources of Fr(~?4) → fr at #12
  10. `chase Fr 3` — case-split the sources of Fr(~?6) → fr at #13
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(pair($1, ~?0))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #8  registerPsk
    consumes: Fr(~?4)
    actions:  Register($?5, $?7, ~?4)
    ⤷ before #7  [Psk($?5, $?7, ~?4)]
■ #12  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #11  [Fr(~?4)]
■ #13  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #7  [Fr(~?6)]
■ #7  initA
    consumes: Fr(~?6), Psk($?5, $?7, ~?4)
    ⤷ before #6  [Setup_I($?5, ~?6, $?7, ~?4)]
■ #11  registerPsk
    consumes: Fr(~?4)
    actions:  Register($?8, $?9, ~?4)
    ⤷ before #10  [Psk($?8, $?9, ~?4)]
■ #6  i1Send
    consumes: Setup_I($?5, ~?6, $?7, ~?4), Fr(~?0)
    actions:  Running($R, $I, pair(pair($?5, $?7), ~?0)), Fresh(~?0)
    ⤷ before #4  [Out(senc(pair($1, ~?0), ~?4))]
■ #10  revealPsk
    consumes: Psk($?8, $?9, ~?4)
    actions:  Reveal($?8), Reveal($?9)
    ⤷ before #9  [Out(~?4)]
■ #4  ?
    in state: Out(senc(pair($1, ~?0), ~?4))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #9  ?
    in state: Out(~?4)
    ⤷ before #5  [KU(~?4)]
■ #5  ?
    in state: KU(~?4)
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #2  ?
    in state: KU(pair($1, ~?0))
constraints: (∀#3. (#0 ≮ #3 ∨ #3 ≮ #2)); (∀#1. ¬KU(~?0) @ #1)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
example : tamarinProperty All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j := by
  certify

/-! ## Out of fuel -/

/--
error: certify: out of fuel: this path used up the fuel bound of 3 proof steps; the search's next move there: `chase St_I_1` — case-split the sources of St_I_1(?0, ?5, ?1, ?7, ~?2)
  raise it (`certify 6`) or continue by hand
attack extraction: no trace could be built from this leaf: St_I_1(~0, ~5, ~1, ~7, ~2), needed at #0, is not in the state: no step of the leaf supplies it
path from the goal (3 steps):
  1. decompose (((∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1) ∨ (∃#1. (Commit($I, $R, pair(pair(?0, ?1), ~?2)) @ #1 ∧ #0 ≠ #1))) ∧ (∀?3. (∀#1. (¬Reveal(?3) @ #1 ∨ ¬Honest(?3) @ #0))))
  2. decompose ((∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1) ∨ (∃#1. (Commit($I, $R, pair(pair(?0, ?1), ~?2)) @ #1 ∧ #0 ≠ #1))) → case 1 of 2: (∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1)
  3. `origin Commit` — the step that emitted Commit($I, $R, pair(pair(?0, ?1), ~?2)) → a2Receive at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  a2Receive
    consumes: St_I_1(?0, ?5, ?1, ?7, ~?2), In(senc(pair($2, h(~?2)), ?7))
    actions:  Finish(), Secret(?0, ?1, ~?2), Commit($I, $R, pair(pair(?0, ?1), ~?2)), Honest(?0), Honest(?1)
constraints: (∀#1. ¬Running($I, $R, pair(pair(?0, ?1), ~?2)) @ #1); (∀?3. (∀#1. (¬Reveal(?3) @ #1 ∨ ¬Honest(?3) @ #0)))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
example :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify 3

/-! ## The step tactics -/

/--
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: open the witness of (∃#1. K(?0) @ #1)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  close_suffix

/--
info: refute: 1 leaf goal(s) remain open — finish with `realize`/`rstep`, or add sources so the chase can close them:
  1. no source for the attacker fact KU(~?0) at #2
---
error: close_suffix: the saturation suffix did not reach a contradiction here; this leaf is no dead end: the search's next move here: `chase Fr 1` — case-split the sources of Fr(~?0)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  refute_enter
  refute
  close_suffix

/-! At the goal's root, `KU(x) ⇒ K(x)` has no move: the attacker's knowledge of `x` is a trivial
goal, and nothing else is to be done.  The lemma is false (the attacker knows a public name
without sending it). -/

/--
info: no applicable steps — the search is stuck here; inspect the context with `visualize`, or realize the leaf (`realize!`) and close it by hand
dead end: nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
---
info: ── constraint graph (happens-before order) ──
■ #0  KU(?0)
constraints: (∀#1. ¬K(?0) @ #1)
no applicable steps — the search is stuck here
dead end: nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
---
error: chase: nothing left to do on this branch: no goal the search tracks is open or blocked, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU(?0) at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
constraints: (∀#1. ¬K(?0) @ #1)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
example : tamarinProperty All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j := by
  refute_enter
  steps?
  visualize
  chase

end Tamalean.Test.Search.DeadEnds
