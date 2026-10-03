import Tamalean.Examples.Minimal.RefutationPlans
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `check` vs `check_open`: the same secrecy proof, three ways

This file proves **the same** nonce-secrecy property three times so the
difference between the fully-reified checker (`check`) and the design-3 hybrid
checker (`check_open` / `check_open_partial`) is visible **interactively in the info
view**.  Put your cursor on the indicated lines and watch the goal state.

All three produce a kernel-checked proof depending only on
`propext`, `Classical.choice`, `Quot.sound` (see the `#print axioms` at the
end) — the difference is *where the leaf reasoning happens*, not the trust.

The property (from `minimal.spthy`):

    Secret(A,B,s)@i  ⟹  (¬∃#j. K(s)@j)  ∨  (∃X #r. Reveal(X)@r ∧ Honest(X)@i)
-/

namespace Tamalean.Examples.Minimal.CheckVsCheckOpen

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern Tamalean.Examples.Minimal.NonceSources Tamalean.Examples.Minimal.RefutationPlans
open Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/- Tripwire: the interactive replays below (`refute_enter; rstep …`) assume raw
sources, so this file restores them locally over the frontend's derived sources (see the
twin note in `RefutationPlans.lean`). -/
local instance (priority := high) : DefaultSources registry := ⟨[]⟩

example : (Tamalean.Core.DefaultSources.sources : List (SourceRefinement registry)) = [] := rfl

/-!
## 1. `check` — the whole refutation is ONE decidable step

`check` reflects the negated property into a constraint context and discharges
it with a single kernel `decide` on `checkPlan … = true`, lifted to the goal by
`checkPlan_sound`.  The plan (`nonceSecrecyFullPlan`) is *fully closed*: every
leaf ends in `.close .contra`, recognised by the syntactic `checkCloser`,
including the reveal-escape bookkeeping (`stepActionEq → rewriteObserved →
or-escape closer`).

**Info view:** place the cursor at the start of `check …` to see the single
`⊢ nonceSecrecyProperty`-shaped goal; place it just after — the goal is gone in
one opaque step.  There are no intermediate goals: the entire proof lives inside
the kernel evaluation of `checkPlan`.
-/
set_option maxRecDepth 8000 in
theorem secrecy_check : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlan using minimalPSKSources

/-!
## 2. `check_open_partial` — the decidable SPINE, with the leaves handed back

`check_open_partial` uses the *shortened* plan (`nonceSecrecyFullPlanShort`): its
reveal-escape bookkeeping suffix is dropped, so the three compromise leaves are
**not** closed by `checkCloser`.  The spine is still kernel-checked exactly as
in `check`, but each open leaf is realized as an ordinary Lean goal — the
compromise context turned into hypotheses (`tv`, `iv`, and `henv` : the
conjunction of the leaf's constraints), reduced to `⊢ False`.

**Info view (the interactive showpiece):** put your cursor on the blank line
immediately **after** `check_open_partial` and **before** the `·` bullets.  The info
view shows the **three open leaf goals** — you can read off the realized
`Reveal`/`Register`/`Honest` observations and the negated escape that the leaf
must contradict.  This is the constraint store made visible: what the fixed
cocktail (or a human) then has to discharge.
-/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem secrecy_check_open_hatch : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open_partial nonceSecrecyFullPlanShort using minimalPSKSources
  -- ┌─ CURSOR HERE: the info view shows the 3 open compromise leaves,
  -- │  each `tv iv henv ⊢ False`, with the realized constraints in `henv`.
  -- └─ Below, we discharge them by hand / with `grind` (any tactic works —
  --    these are ordinary goals now):
  · -- responder escape leaf: name the `stepActionEq` agent equations, then close
    grind
  · grind
  · grind

/-!
## 3. `check_open` — same spine, leaves closed by the fixed cocktail

`check_open` is `check_open_partial` followed by the **frozen cocktail**
(`simp` unfolding + `omega`/`grind`/`simp_all`) applied to every open leaf
automatically.  Nothing is left for the user.

**Info view:** identical to `check` from the outside — the goal closes with no
residual goals — but the proof is now *spine `decide` + one kernel proof per
leaf* rather than one monolithic `decide`.  Compare its elaboration time with
`secrecy_check`: the spine is cheaper, the leaves pay `grind`.
-/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem secrecy_check_open : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open nonceSecrecyFullPlanShort using minimalPSKSources

/-!
## 4. Interactive mode — step through the reductions, watch the constraint store

`check` runs the *whole* plan in one opaque kernel step (no intermediate goals).
The **interactive** tactics from `RefutationInteractive` expose the interpreter's
per-step transition, so you apply one reduction at a time and see the reflected
constraint store (`⊢ CtxRealized registry dt ctx → False`) evolve in the info view —
the plan literal read as a tactic script.

We demo it on the simplest refutation, the register-collision `#i = #j`, so every
step is legible (nonce secrecy works the same way but its contexts are large).
`refute_enter` numbers the universal term variables in binder order, so for
`All a b c d n …` the observation patterns are `a=0, b=1, c=2, d=3, n=4`: -/

/-- `Register(a,b,n)` in `refute_enter`'s binder-order numbering. -/
private def iobsAB : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 4]
/-- `Register(c,d,n)` in `refute_enter`'s binder-order numbering. -/
private def iobsCD : GActionPattern protocolSig := .ProtoAction .Register [mv 2, mv 3, mv 4]

set_option maxRecDepth 8000

/-- **The showpiece.**  Put your cursor at the start of each line and watch the
goal in the info view:

* after `refute_enter` — `⊢ CtxRealized … [Register…@0, Register…@1, ¬(#0 = #1)] → False`
  (the two antecedent observations and the negated consequent, reflected as a `Ctx`);
* after the first `rstep (.consumes …)` — a `frPremise (Fr n)` for the first
  `Register`'s emitter (`registerPsk`) is prepended to the context;
* after the second — the same for the other `Register`;
* after `rstep (.freshUnique …)` — the two fresh premises coincide, adding `#0 = #1`;
* after `rclose` — the closer refutes `#0 = #1` against `¬(#0 = #1)`; goal solved.

The whole script is exactly `registerPlan` (from `RefutationPlans`) read top-to-bottom. -/
theorem register_collision_interactive :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  rstep (.consumes iobsAB (.Fr (mv 4)) 5)
  rstep (.consumes iobsCD (.Fr (mv 4)) 7)
  rstep (.freshUnique (mv 4))
  -- the pruned step closes the proof: its only branch is contra-closable

/-- **The greedy combinator.**  `refute` picks the reductions itself (the
interactive analogue of the plan synthesizer): place the cursor after
`refute_enter` to see the seed, then after `refute` to see it closed — with no
reduction named by hand. -/
theorem register_collision_auto :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  refute

/-!
## Same trust, three routes

All three are kernel-checked and axiom-clean.  `check` decides the whole plan;
`check_open` decides the spine and closes leaves with automation; `check_open_partial`
decides the spine and lets you finish the leaves interactively — the leaves are
the *only* difference, and it is visible above in the info view.
-/
#print axioms secrecy_check
#print axioms secrecy_check_open
#print axioms secrecy_check_open_hatch

end Tamalean.Examples.Minimal.CheckVsCheckOpen
