import TamaleanMinimalExample.AnchoredIntegration
import TamaleanCore.RefutationInteractive

/-!
# Interactive refutation tactics — parity with the whole-plan `check`

Each theorem re-proves a property that `RefutationPlans.lean` already proves with a
whole-plan `check`, but builds the refutation **one reduction at a time** with
`refute_enter` / `rstep` / `rclose`.  The interactive script is the `Plan` literal
read as a tactic sequence: each `.reduce r [cases]` becomes `rstep r` (one subgoal
per case), each `.close .contra` becomes `rclose`.

Note on metavariable numbering: with no plan to name the observation patterns,
`refute_enter` numbers the universal term variables in binder order.  For
`All a b c d n …` that is `a=0, b=1, c=2, d=3, n=4`; the reductions below reference
that numbering (read it off the goal after `refute_enter`).  This differs from the
hand-tuned numbering the plan authors chose in `regQ_ab`/`regQ_cd`, but is
equivalent — and predictable.
-/

namespace TamaleanMinimalExample.InteractiveRefutation

open TamaleanCore TamaleanCore.Refutation.Checker
  TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry TamaleanMinimalExample.NonceSources
  TamaleanMinimalExample.RefutationPlans TamaleanMinimalExample.AnchoredIntegration
open TamaleanCore.Refutation.Interactive

/-- `Register(a,b,n)` in the seed's binder-order numbering (`a=0,b=1,n=4`). -/
private def obsAB : GActionPattern protocolSig := .ProtoAction .register [mv 0, mv 1, mv 4]
/-- `Register(c,d,n)` in the seed's binder-order numbering (`c=2,d=3,n=4`). -/
private def obsCD : GActionPattern protocolSig := .ProtoAction .register [mv 2, mv 3, mv 4]

-- The register-collision lemma, built interactively.  This is `registerPlan`
-- (consumes ×2 → freshUnique → contra) applied step by step.
set_option maxRecDepth 8000 in
theorem register_fresh_unique_interactive :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  rstep (.consumes obsAB (.Fr (mv 4)) 5)
  rstep (.consumes obsCD (.Fr (mv 4)) 7)
  rstep (.freshUnique (mv 4))
  -- `freshUnique`'s only branch is contra-closable, so the pruned step closes the proof

-- The same lemma, fully automatic: `refute` greedily chases and closes, the
-- interactive analogue of `synthesize`.  No reduction is named by hand.
set_option maxRecDepth 8000 in
theorem register_fresh_unique_auto :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  refute

-- A reachability lemma via `refute`: exercises `actionOrigin` (branching over
-- emitter rules), `producer` (chasing `Fr n` to `fr`), and the universal-negative
-- closer — the greedy chase reproduces `runningPlan` with no reduction named by hand.
set_option maxRecDepth 8000 in
theorem running_implies_fresh_auto :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  refute

/-!
## Source-guarded goals and performance

`refute_enter using minimalPSKSources` reflects source-refined goals correctly (same
front-end as `check … using`), and `chase`/`refute` thread `using` down to the
source-abstraction guard `hasRefinement`.  On the *largest* source-guarded goals
(full nonce secrecy with the reveal-escape) the greedy `refute` loop is currently
**performance-bound**: it kernel-evaluates `acceptedMoves`/`tryCloseSuffix`
at every node on a growing context, and accumulates enough elaborator work to exceed
a normal heartbeat budget (the whole-plan `check` of the same property already takes
~60 s here).  For those goals prefer the whole-plan `check`/`check_open`
(see `CheckVsCheckOpen.lean`) or the manual `rstep` spine.  Speeding up the combinator
(wrapping per-node evaluation in the `unlimited` reader, memoising the reflected
context across nodes) is the natural next step.
-/

/-!
## The named surface

The same proofs in the protocol's own vocabulary: `origin <action>` and
`chase <fact>` name their argument the way the registry does — `Sig.factName` /
`Sig.actionName` for protocol symbols (`Running`, `Psk`, `St_R_1`), the builtin's
own name otherwise (`In`, `Out`, `Fr`, `KU`, `KD`) — which is exactly what the
goal, `visualize`, `steps?` and the graph panel print.  `collide <n>` is
`freshUnique` on `?n`; ambiguity is an error listing the candidates with 1-based
indices, and a miss lists the names the context does offer.  Every step still
runs through the verified `checkReduction_step` — the names only *select*, they
never trust. -/

set_option maxRecDepth 8000 in
/-- The reachability lemma, step by step, no constructor syntax: chase the
`Running` emitter, then its consumed freshness resource, and close. -/
theorem running_implies_fresh_named :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  origin Running
  chase Fr
  -- the surviving branch emits the `Fresh` witness, so the pruned step closes the proof

set_option maxRecDepth 8000 in
/-- The collision lemma with the named collider: the two `consumes` steps still
name their patterns (they introduce facts, so there is nothing in the context
to select yet), then `collide 4` is `freshUnique` on the shared nonce `?4`. -/
theorem register_fresh_unique_named :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  rstep (.consumes obsAB (.Fr (mv 4)) 5)
  rstep (.consumes obsCD (.Fr (mv 4)) 7)
  collide 4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Regression**: a step tactic applied in a multi-goal state (no `·` focus)
must leave the sibling goals alone.  While the step tactics reset the whole goal
list instead of replacing the main goal, the siblings were silently dropped: the
script "succeeded" and the finished declaration carried metavariables, which the
kernel rejected far from the cause.  This proof closes only if the second
`Secret` branch survives the unfocused `chase`. -/
theorem unfocused_step_keeps_siblings : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter
  chase
  chase
  chase
  origin Secret     -- two goals: b2Send | a2Receive
  chase St_R_1      -- unfocused step on the first
  all_goals refute! -- closes both only if the sibling is still there

/-!
## `check?` — state the property, synthesize the proof

The fully automatic mode: reflect, run the kernel-reducible greedy search, hand
the emitted plan to the verified checker.  On failure it reports the exact
attacker fact no source engages for, and the named surface above continues from
`refute_enter` by hand. -/

set_option maxRecDepth 8000 in
theorem running_implies_fresh_check? :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  check?

set_option maxRecDepth 8000 in
theorem register_fresh_unique_check? :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  check?

/-!
## `check!` — the native mode, at protocol scale

Where `check?` keeps the axiom footprint of `check` by synthesizing *inside the
kernel* (and is therefore bounded by kernel evaluation), `check!` lets the plan
appear as a closed `synthPlan` term and discharges its acceptance with
`native_decide`: full nonce secrecy and the agreements each close in seconds,
at the usual `native_decide` trust (`Lean.ofReduceBool`). -/

-- The explicit `using` below is deliberate — it shows the fully spelled-out form.
-- Since `AnchoredIntegration` registers `minimalPSKSourcesFlat` as the registry's
-- `DefaultSources` instance, bare `check!` is equivalent (see `TacticShowcase`).
set_option maxRecDepth 8000 in
/-- **Full nonce secrecy — stated, synthesized, checked.** -/
theorem nonce_secrecy_check! : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check! using minimalPSKSourcesFlat

set_option maxRecDepth 8000 in
/-- **Noninjective agreement (initiator) — stated, synthesized, checked.** -/
theorem noninjective_agreement_A_check! :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check! using minimalPSKSourcesFlat

end TamaleanMinimalExample.InteractiveRefutation

-- Trust check: same axiom footprint as the whole-plan `check`.
#print axioms TamaleanMinimalExample.InteractiveRefutation.register_fresh_unique_interactive
#print axioms TamaleanMinimalExample.InteractiveRefutation.running_implies_fresh_named
#print axioms TamaleanMinimalExample.InteractiveRefutation.running_implies_fresh_check?
#print axioms TamaleanMinimalExample.InteractiveRefutation.nonce_secrecy_check!
