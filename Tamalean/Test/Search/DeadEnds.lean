import Tamalean.Test.Attacker.XorGap
import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Engine.Tactics.RefutationVisualize

/-!
# Dead ends: what a failed search says

The search never backtracks, so a lemma it does not prove ends in a leaf it could not close,
and its failure names that leaf's dead end (`Tamalean.Engine.Search.SearchGoals`): whether the
leaf is solved (the solved check, `Tamalean/Engine/Search/SolvedCheck.lean`), and if not, the
first condition of the check it fails and what keeps the search from it; the path of moves from
the goal to the leaf; and the leaf, drawn as the visualizer draws a context — its term patterns
resolved through the leaf's definitions, `~?n` a fresh-sorted and `$?n` a public-sorted
metavariable.  The messages below are pinned (`Tamalean/Test/Spthy/MinimalSpthy.lean` and
`Tamalean/Examples/Xor/Lemmas.lean` pin two more missing sources, on their own models).  The
full report of `certify`, and of `certify_all_traces` for the second and the third, for four
dead ends:

* **a missing source** — `secret_s` of the xor gap is false, and without the sources the model
  registers the search stops at the attacker's knowledge of `~s`, for which no source refinement
  is in use; the report says why the frontend derives no default sources for the model (an
  equational builtin, `SourcesDiagnostic`), and names the condition the leaf fails: nothing
  explains that knowledge.  With the model's sources `certify` finds the attack
  (`Tamalean/Test/Attacker/XorGap.lean`);
* **a solved leaf** — nonce secrecy without the compromise escape is false; the search reaches
  a leaf that passes the solved check: the attacker, after a reveal of the key, encrypts a value
  of its own for the responder, who then claims it secret.  The key is registered once for the
  responder and once for the reveal, and the search identifies the two `registerPsk` steps when
  the second appears (steps 13 and 14 of the path): the leaf has one.  The report is that of
  `certify_all_traces`, which builds no trace and says so, and whose search runs without
  redundancy criteria, which the report says too; `certify` builds the attack from its leaf and
  prints it (`AttackExtraction`).  One of the other leaves is solved as well: the initiator's
  side of the same attack;
* **stuck** — `KU(<'1', x>) ⇒ KU(x)` is false in Tamalean's traces (see `Pairing`); the search
  follows the pair back to an initiator's first message and has no move left.  The leaf is not
  solved: the negated lemma has a universal guarded by `KU`, which the check does not decide,
  since the steps the trace's construction adds log `KU` too.  The search has no move for that,
  and the report says that it is stuck, and that the leaf is outside the fragment the check is
  designed for; it lists the goal the chase bound withholds, that initiator's `Fr`, among the
  leaf's other goals.  The lemma mentions `KU`, so the bridge to non-redundant traces does not
  apply and `certify` refuses it: the report is that of `certify_all_traces`, which searches
  over every trace and builds no trace.  Over non-redundant traces, Tamarin's reading, `certify`
  proves the lemma (`Pairing`);
* **the fuel** — injective agreement with the fuel bound 3, with the move that would come next,
  and the condition the leaf fails: no step supplies the initiator's state.

Each report of `certify` has a line on attack extraction: `certify` builds a trace from every
open leaf in turn, and the line says why the reported leaf gives none (the first constraint the
construction cannot meet), and that no other leaf gives one.  A report of `certify_all_traces`
has none.  (`AttackExtraction` has the lemmas
whose leaves do give an attack.)

A report also lists the headline of every other leaf that fails: the nonce-secrecy report below
lists the chase bound among them.  The step tactics report on their leaf in the same terms:
`refute` gives the headline of each leaf it leaves open, `close_suffix` names the move the
search would take, and at a leaf where no move is accepted `chase` prints the full report and
`steps?` and `visualize` the headline (on a lemma about `KU` stated over non-redundant traces,
where a goal is entered by hand).  A step tactic records no path, so the check has no
certificate for the steps of its leaf; the leaf of the last test has no step, and is solved.
One dead end is reached by no test: the lemma-chaining bound (`reuseChainBound`), which needs
lemmas whose instances feed each other.  The leaves the search is stuck at for a gap it is known
to have, and the check on every open leaf of these searches, are in `SolvedCheck.lean`.
-/

namespace Tamalean.Test.Search.DeadEnds

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Test.Attacker

/-! ## A missing source

The xor gap's model registers sources of its own, with which `certify` finds the attack on
`secret_s`.  The reports here are those of the search on the raw sources, which a model has
when it registers none. -/

local instance (priority := high) : DefaultSources XorPairGap.registry := ⟨[]⟩

/--
error: certify: no source for the attacker fact KU(~?0) at #2
  consumed by isend at #2
  no source refinement matches it, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
  the leaf is not solved: attacker facts: nothing explains KU(~?0), needed at #2: no step of the leaf concludes it, and no source case solved it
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

/-! ## A solved leaf -/

/--
error: certify_all_traces: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU($1) at #14, KU(?2) at #15
  outside the fragment the solved check is designed for: the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (17 steps):
  1. open the witness of (∃#1. K(?2) @ #1) → K(?2) @ #2
  2. K(?2) consumes KU(?2) from the state → KU(?2) at #2
  3. `origin K` — the step that emitted K(?2) → isend at #2
  4. `origin Secret` — the step that emitted Secret($?0, $?1, ?2) → case 1 of 2: b2Send at #0
  5. `chase St_R_1` — case-split the sources of St_R_1($?0, ~?4, $?1, ~?6, ?2) → r1Receive at #3
  6. `chase Setup_R` — case-split the sources of Setup_R($?0, ~?4, $?1, ~?6) → initB at #4
  7. `chase Psk` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #5
  8. `chase In` — case-split the sources of In(senc(pair($1, ?2), ~?6)) → isend at #6
  9. `chase KU 1` — case-split the sources of KU(senc(pair($1, ?2), ~?6)) → case 2 of 2: KU(pair($1, ?2)) at #7, KU(~?6) at #8
  10. `chase KU 2` — case-split the sources of KU(~?6) → Out(~?6) at #9
  11. `chase Out` — case-split the sources of Out(~?6) → revealPsk at #10
  12. `chase Psk 1` — case-split the sources of Psk($?1, $?0, ~?6) → registerPsk at #11
  13. `collide 6` — the two consumers of Fr(~?6) coincide → #5 = #11
  14. #11 and #5 are one step: Psk($?7, $?8, ~?6) = Psk($?1, $?0, ~?6)
  15. `chase Fr 1` — case-split the sources of Fr(~?6) → fr at #12
  16. `chase Fr 3` — case-split the sources of Fr(~?4) → fr at #13
  17. `chase KU 1` — case-split the sources of KU(pair($1, ?2)) → case 1 of 2: KU($1) at #14, KU(?2) at #15
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  isend
    consumes: KU(?2)
    actions:  K(?2)
■ #12  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #5  [Fr(~?6)]
■ #13  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #4  [Fr(~?4)]
■ #14  ?
    in state: KU($1)
    ⤷ before #7  [KU(pair($1, ?2)) ?]
■ #15  ?
    in state: KU(?2)
    ⤷ before #7  [KU(pair($1, ?2)) ?]
■ #5 = #11  registerPsk
    consumes: Fr(~?6)
    actions:  Register($?1, $?0, ~?6)
    ⤷ before #10  [Psk($?1, $?0, ~?6)]
    ⤷ before #4  [Psk($?1, $?0, ~?6)]
■ #7  ?
    in state: KU(pair($1, ?2))
    ⤷ before #6  [KU(senc(pair($1, ?2), ~?6)) ?]
■ #4  initB
    consumes: Fr(~?4), Psk($?1, $?0, ~?6)
    ⤷ before #3  [Setup_R($?0, ~?4, $?1, ~?6)]
■ #10  revealPsk
    consumes: Psk($?1, $?0, ~?6)
    actions:  Reveal($?1), Reveal($?0)
    ⤷ before #9  [Out(~?6)]
■ #9  ?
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
8 other open leaves, in the search's order:
  - the chase bound withholds Psk(?10, ?11, ~?6) at #14: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk($?13, $?15, ?12) at #17: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?13, ?14, ~?6) at #18: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?10, ?11, ~?6) at #16: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk(?10, ?11, ~?6) at #16: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  - the chase bound withholds Psk($?18, $?16, ~?6) at #21: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Psk($?18, $?16, ?15) at #21: facts of its shape were chased 2 times on this path already (chaseBound = 2)
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify_all_traces

/-! ## Stuck: a universal guarded by `KU` -/

/--
error: certify_all_traces: stuck: the leaf is not solved, and the search has no move for the condition it fails (formulas: (∀#1. ¬KU(~?0) @ #1) is guarded by `KU` or the built-in `Fresh`: the steps the trace's construction adds log such actions, and the leaf does not record them)
  outside the fragment the solved check is designed for: the leaf has a universal guarded by `KU` (or the built-in `Fresh`); the search runs without redundancy criteria
note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a search over non-redundant traces, and has the kernel check it: run it on the negated goal (`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every trace.
path from the goal (12 steps):
  1. KU(pair($1, ~?0)) logged at #0 is known after it → KU(pair($1, ~?0)) at #2
  2. `chase KU` — case-split the sources of KU(pair($1, ~?0)) → case 2 of 2: Out(senc(pair($1, ~?0), ~?4)) at #4, KU(~?4) at #5
  3. `chase Out` — case-split the sources of Out(senc(pair($1, ~?0), ~?4)) → case 2 of 2: i1Send at #6
  4. `chase Setup_I` — case-split the sources of Setup_I($?5, ~?6, $?7, ~?4) → initA at #7
  5. `chase Psk` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #8
  6. `chase KU 1` — case-split the sources of KU(~?4) → Out(~?4) at #9
  7. `chase Out 1` — case-split the sources of Out(~?4) → revealPsk at #10
  8. `chase Psk 1` — case-split the sources of Psk($?5, $?7, ~?4) → registerPsk at #11
  9. `collide 4` — the two consumers of Fr(~?4) coincide → #8 = #11
  10. #11 and #8 are one step: Psk($?8, $?9, ~?4) = Psk($?5, $?7, ~?4)
  11. `chase Fr 1` — case-split the sources of Fr(~?4) → fr at #12
  12. `chase Fr 3` — case-split the sources of Fr(~?6) → fr at #13
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(pair($1, ~?0))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #12  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #8  [Fr(~?4)]
■ #13  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #7  [Fr(~?6)]
■ #8 = #11  registerPsk
    consumes: Fr(~?4)
    actions:  Register($?5, $?7, ~?4)
    ⤷ before #10  [Psk($?5, $?7, ~?4)]
    ⤷ before #7  [Psk($?5, $?7, ~?4)]
■ #7  initA
    consumes: Fr(~?6), Psk($?5, $?7, ~?4)
    ⤷ before #6  [Setup_I($?5, ~?6, $?7, ~?4)]
■ #10  revealPsk
    consumes: Psk($?5, $?7, ~?4)
    actions:  Reveal($?5), Reveal($?7)
    ⤷ before #9  [Out(~?4)]
■ #6  i1Send
    consumes: Setup_I($?5, ~?6, $?7, ~?4), Fr(~?0)
    actions:  Running($R, $I, pair(pair($?5, $?7), ~?0)), Fresh(~?0)
    ⤷ before #4  [Out(senc(pair($1, ~?0), ~?4))]
■ #9  ?
    in state: Out(~?4)
    ⤷ before #5  [KU(~?4)]
■ #4  ?
    in state: Out(senc(pair($1, ~?0), ~?4))
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #5  ?
    in state: KU(~?4)
    ⤷ before #2  [KU(pair($1, ~?0)) ?]
■ #2  ?
    in state: KU(pair($1, ~?0))
constraints: (∀#3. (#0 ≮ #3 ∨ #3 ≮ #2)); (∀#1. ¬KU(~?0) @ #1)
other goals of this leaf that are not solved:
  Fr(~?0) at #6: chaseBound reached
(there are no step tactics over every trace: to continue by hand, state the lemma over non-redundant traces and enter it with `refute_enter`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
-- A lemma on `KU`: stated explicitly against the registry's attacker, which this report is about.
-- As `tamarinProperty` states it, against the full attacker, the tactics refuse it before any
-- search (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ModuloTheory.Holds registry
    (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify_all_traces

/-! ## Out of fuel -/

/--
error: certify: out of fuel: this path used up the fuel bound of 3 proof steps; the search's next move there: `chase St_I_1` — case-split the sources of St_I_1(?0, ?5, ?1, ?7, ~?2)
  raise it (`certify 6`) or continue by hand
  the leaf is not solved: supplies: no step supplies St_I_1(?0, ?5, ?1, ?7, ~?2) at #0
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
goal, and nothing else is to be done.  The leaf is solved, and the lemma false (the attacker
knows a name of his own without sending it). -/

/--
info: no applicable steps — the search is stuck here; inspect the context with `visualize`, or close the leaf in Lean's context (`grind_leaf`, or `realize` and by hand)
dead end: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
---
info: ── constraint graph (happens-before order) ──
■ #0  KU(?0)
constraints: (∀#1. ¬K(?0) @ #1)
no applicable steps — the search is stuck here
dead end: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
---
error: chase: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  trivial goals left, as in Tamarin: KU(?0) at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(?0)
constraints: (∀#1. ¬K(?0) @ #1)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
open MinimalPSK in
example : ModuloTheory.HoldsNonRedundant MinimalPSK.registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  refute_enter
  steps?
  visualize
  chase

end Tamalean.Test.Search.DeadEnds
