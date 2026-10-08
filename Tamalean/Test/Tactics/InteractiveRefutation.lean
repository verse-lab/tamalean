import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Interactive refutation tactics — parity with the whole-plan `check`

The first theorems re-prove a property that `Tamalean/Test/Checker/CheckVsCheckOpen.lean` proves with a
whole-plan `check`, but build the refutation **one reduction at a time** with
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

namespace Tamalean.Test.Tactics.InteractiveRefutation

open Tamalean.Core Tamalean.Core.Refutation.Checker
  Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-- `Register(a,b,n)` in the seed's binder-order numbering (`a=0,b=1,n=4`). -/
private def obsAB : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 4]
/-- `Register(c,d,n)` in the seed's binder-order numbering (`c=2,d=3,n=4`). -/
private def obsCD : GActionPattern protocolSig := .ProtoAction .Register [mv 2, mv 3, mv 4]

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
  -- the search judges `freshUnique`'s only case closed, so the step closes it in Lean's context

-- The same lemma, fully automatic: `refute` greedily chases and closes, the
-- interactive analogue of the plan search.  No reduction is named by hand.
set_option maxRecDepth 8000 in
theorem register_fresh_unique_auto :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  refute

-- A reachability lemma via `refute`: exercises `actionOrigin` (branching over
-- emitter rules) and the universal-negative closer — the only emitter, `i1Send`, logs
-- the `Fresh` witness itself — with no reduction named by hand.
set_option maxRecDepth 8000 in
theorem running_implies_fresh_auto :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  refute

/-!
## Source-guarded goals

`refute_enter using refs` reflects source-refined goals correctly (same
front-end as `check … using`), and `chase`/`refute` thread `using` down to the
source-abstraction guard `hasRefinement`.  `refute` asks the search once, compiled, for
the whole refutation and replays its answer: each subtree the search closes becomes one
plan the kernel checks, and only the steps above a stuck leaf are taken one by one.  On a
goal the search closes outright, such as full nonce secrecy, it costs what `certify_leaf`
costs.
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
runs through the verified `checkReductionR_step` — the names only *select*, they
never trust. -/

set_option maxRecDepth 8000 in
/-- The reachability lemma, step by step, no constructor syntax: find the `Running`
emitter, and close. -/
theorem running_implies_fresh_named :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  origin Running
  -- the only emitter, `i1Send`, logs the `Fresh` witness: the step closes its case in Lean's
  -- context at once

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
  all_goals certify_leaf -- closes both only if the sibling is still there

/-!
## `certify` — state the property, synthesize the proof

The fully automatic mode: reflect, run the plan search compiled, and have the kernel
check the plan it emits.  On failure it reports the exact attacker fact no source
engages for, and the named surface above continues from `refute_enter` by hand. -/

set_option maxRecDepth 8000 in
theorem running_implies_fresh_certified :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify

set_option maxRecDepth 8000 in
theorem register_fresh_unique_certified :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  certify

-- The explicit `using` below is deliberate — it shows the fully spelled-out form.
-- Since the frontend registers the derived sources as the registry's `DefaultSources`
-- instance (`MinimalPSK.lean`), bare `certify` is equivalent (see `TacticShowcase`).
set_option maxRecDepth 8000 in
/-- **Full nonce secrecy — stated, synthesized, checked.** -/
theorem nonce_secrecy_certified : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify using DefaultSources.sources

set_option maxRecDepth 8000 in
/-- **Noninjective agreement (initiator) — stated, synthesized, checked.** -/
theorem noninjective_agreement_A_certified :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify using DefaultSources.sources

/-!
### Disjunctive consequents, escapes and ordered witnesses

`certify` reflects the whole consequent and seeds its negated NNF: a disjunction becomes a
conjunction of the negated disjuncts, in either order; the escape used by the security lemmas,
`Ex X #r. Reveal(X)@r & Honest(X)@i`, becomes a universal over a disjunction of negative
atoms; and a witness with an ordering, `Ex #j. … & #j < #i`, a universal the context's
producer edges refute. -/

set_option maxRecDepth 8000 in
theorem running_implies_fresh_or_finish :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex #k. Finish() @ #k) := by
  certify

set_option maxRecDepth 8000 in
theorem running_implies_finish_or_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #k. Finish() @ #k) | (Ex #j. Fresh(n) @ #j) := by
  certify

set_option maxRecDepth 8000 in
theorem running_implies_fresh_or_reveal :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j)
          | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify

set_option maxRecDepth 8000 in
/-- **Witness ordering**: the commit's `St_I_1` producer is `i1Send`, whose `Running` sibling
plus the producer edge witnesses `∃#j … ∧ #j < #i`. -/
theorem commit_implies_running_before :
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i := by
  certify

set_option maxRecDepth 8000 in
/-- **Fresh-witness ordering**: the commit's `St_I_1` producer is `i1Send`, which logs the
`Fresh` witness itself (`minimal.spthy`'s `I_1_send`). -/
theorem commit_implies_fresh_before :
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Fresh(t) @ #j & #j < #i := by
  certify

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Ordered noninjective agreement (initiator)**: the `Running` witness is not merely
reachable but strictly precedes the commit. -/
theorem noninjective_agreement_A_ordered :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify

/-!
### A consequent a cycle of orderings refutes

The negation of a negated ordering is the ordering itself, and the context then orders its
slots in a cycle: the commit's producer is the `Running` step (`#j = #p`) and comes before the
commit (`#p < #i`).  The search's closer finds the cycle through the slot equation, and
`omega` closes the leaf in Lean's context. -/

set_option maxRecDepth 8000 in
/-- The commit is not before the `Running` it agrees with: `#i < #j`, `#j = #p`, `#p < #i`. -/
theorem commit_not_before_running :
    tamarinProperty
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> not (#i < #j) := by
  certify

end Tamalean.Test.Tactics.InteractiveRefutation

-- Trust check: same axiom footprint as the whole-plan `check`.
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.register_fresh_unique_interactive
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.running_implies_fresh_named
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.running_implies_fresh_certified
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.nonce_secrecy_certified
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.noninjective_agreement_A_certified
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.unfocused_step_keeps_siblings
#print axioms Tamalean.Test.Tactics.InteractiveRefutation.commit_not_before_running
