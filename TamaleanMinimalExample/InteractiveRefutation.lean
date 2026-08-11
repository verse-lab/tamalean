import TamaleanMinimalExample.RefutationPlans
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
  TamaleanMinimalExample.RefutationPlans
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
  rclose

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
**performance-bound**: it kernel-evaluates `acceptedMoves`/`tryCloseSuffixNoChain`
at every node on a growing context, and accumulates enough elaborator work to exceed
a normal heartbeat budget (the whole-plan `check` of the same property already takes
~60 s here).  For those goals prefer the whole-plan `check`/`check_open`
(see `CheckVsCheckOpen.lean`) or the manual `rstep` spine.  Speeding up the combinator
(wrapping per-node evaluation in the `unlimited` reader, memoising the reflected
context across nodes) is the natural next step.
-/

end TamaleanMinimalExample.InteractiveRefutation

-- Trust check: same axiom footprint as the whole-plan `check`.
#print axioms TamaleanMinimalExample.InteractiveRefutation.register_fresh_unique_interactive
