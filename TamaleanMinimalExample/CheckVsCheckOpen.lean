import TamaleanMinimalExample.RefutationPlans

/-!
# `check` vs `check_open`: the same secrecy proof, three ways

This file proves **the same** nonce-secrecy property three times so the
difference between the fully-reified checker (`check`) and the design-3 hybrid
checker (`check_open` / `check_open?`) is visible **interactively in the info
view**.  Put your cursor on the indicated lines and watch the goal state.

All three produce a kernel-checked proof depending only on
`propext`, `Classical.choice`, `Quot.sound` (see the `#print axioms` at the
end) — the difference is *where the leaf reasoning happens*, not the trust.

The property (from `minimal.spthy`):

    Secret(A,B,s)@i  ⟹  (¬∃#j. K(s)@j)  ∨  (∃X #r. Reveal(X)@r ∧ Honest(X)@i)
-/

namespace TamaleanMinimalExample.CheckVsCheckOpen

open TamaleanCore TamaleanMinimalExample.Signature
  TamaleanMinimalExample.Pattern TamaleanMinimalExample.Registry
  TamaleanMinimalExample.NonceSources TamaleanMinimalExample.RefutationPlans
open TamaleanCore.Refutation TamaleanCore.Refutation.Checker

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
## 2. `check_open?` — the decidable SPINE, with the leaves handed back

`check_open?` uses the *shortened* plan (`nonceSecrecyFullPlanShort`): its
reveal-escape bookkeeping suffix is dropped, so the three compromise leaves are
**not** closed by `checkCloser`.  The spine is still kernel-checked exactly as
in `check`, but each open leaf is realized as an ordinary Lean goal — the
compromise context turned into hypotheses (`tv`, `iv`, and `henv` : the
conjunction of the leaf's constraints), reduced to `⊢ False`.

**Info view (the interactive showpiece):** put your cursor on the blank line
immediately **after** `check_open?` and **before** the `·` bullets.  The info
view shows the **three open leaf goals** — you can read off the realized
`Reveal`/`Register`/`Honest` observations and the negated escape that the leaf
must contradict.  This is the constraint store made visible: what the fixed
cocktail (or a human) then has to discharge.
-/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem secrecy_check_open_hatch : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open? nonceSecrecyFullPlanShort using minimalPSKSources
  -- ┌─ CURSOR HERE: the info view shows the 3 open compromise leaves,
  -- │  each `tv iv henv ⊢ False`, with the realized constraints in `henv`.
  -- └─ Below, we discharge them by hand / with `grind` (any tactic works —
  --    these are ordinary goals now):
  · -- responder escape leaf: name the `stepActionEq` agent equations, then close
    obtain ⟨hagent₁, hagent₂, henv⟩ := henv
    grind
  · grind
  · grind

/-!
## 3. `check_open` — same spine, leaves closed by the fixed cocktail

`check_open` is `check_open?` followed by the **frozen cocktail**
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
## Same trust, three routes

All three are kernel-checked and axiom-clean.  `check` decides the whole plan;
`check_open` decides the spine and closes leaves with automation; `check_open?`
decides the spine and lets you finish the leaves interactively — the leaves are
the *only* difference, and it is visible above in the info view.
-/
#print axioms secrecy_check
#print axioms secrecy_check_open
#print axioms secrecy_check_open_hatch

end TamaleanMinimalExample.CheckVsCheckOpen
