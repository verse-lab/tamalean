import Tamalean.Examples.Minimal.RefutationPlans

/-!
# Design-3 hybrid checks: decidable spine, Lean-context leaves

The two acid-test theorems for the hybrid architecture (`check_open`): the
plan's reduction spine is evaluated exactly as in `check`, but leaves the
syntactic closer does not discharge are realized as ordinary Lean goals and
closed by the fixed cocktail (`simp` unfolding + `omega`/`grind`/`simp_all`) —
no per-leaf hints.

Compared with the shipped plans, the `*Short` variants drop every
`rewriteObserved` node (and their probe-determined freshened metas) and no
longer rely on the or-escape / universal-negative closer matches:

* `nonceSecrecyFullPlanShort` — three open compromise leaves; each contains
  the `Register` collision equations from `stepActionEq`, the `Reveal`
  observation, the antecedent's `Honest` sibling, and the negated escape
  `∀X #r. ¬Reveal(X)@r ∨ ¬Honest(X)@#i`; `grind` instantiates the universal
  and closes through the equations.
* `noninjectiveAgreementAPlanShort` — additionally leaves the `Running`
  witness leaf open: `grind` instantiates the negated witness universal
  `∀#j. ¬Running(…⟨⟨A,B⟩,t⟩)@#j` with the surfaced responder `Running`
  observation, transporting the agents through the `stepActionEq` equations.

Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (printed at the end of
this file).
-/

namespace Tamalean.Examples.Minimal.HybridChecks

open Tamalean.Core Tamalean.Core.Refutation.Checker
  Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
  Tamalean.Examples.Minimal.NonceSources
  Tamalean.Examples.Minimal.RefutationPlans
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/- Tripwire: the bare `check_open` plans below were synthesized against raw
sources, so this file restores them locally over the frontend's derived sources (see the
twin note in `RefutationPlans.lean`). -/
local instance (priority := high) : DefaultSources registry := ⟨[]⟩

example : (Tamalean.Core.DefaultSources.sources : List (SourceRefinement registry)) = [] := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Full nonce secrecy through the hybrid path**: kernel-checked spine,
three open compromise leaves closed in the Lean context. -/
theorem nonce_secrecy_full_check_open : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open nonceSecrecyFullPlanShort using minimalPSKSources

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Noninjective agreement (initiator) through the hybrid path**: the
`Running` witness leaf and the compromise escape leaf both close in the Lean
context. -/
theorem noninjective_agreement_A_check_open :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check_open noninjectiveAgreementAPlanShort using minimalPSKSources

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Escape-hatch mode** (`check_open_partial`): the spine is still kernel-checked,
but every open leaf is handed to the user as an ordinary goal — realized
hypotheses under the accessible name `henv`, valuations `tv`/`iv` in scope —
so a human can finish with arbitrary tactics when the fixed cocktail fails.
Here the first leaf is closed by a hand-written script and the rest by
`grind`. -/
theorem nonce_secrecy_escape_hatch : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open_partial nonceSecrecyFullPlanShort using minimalPSKSources
  · -- responder escape leaf: name the `stepActionEq` agent equations
    -- (newest constraints lead), then close from them
    obtain ⟨hagent₁, hagent₂, henv⟩ := henv
    grind
  · grind
  · grind

/-!
## Timepoint ordering, leaf-first

The `producer` reduction surfaces `ltIdx p slot` (the producing step is
strictly before the consuming one); the leaves realize it as a `Nat`
inequality and the fixed cocktail closes.  The checker's own ordering is
small — `before` (`TimeGuard.lean`) chains the context's `<`, `=` and adjacency
atoms for the closers `timeGuardClash` and `orderClash` — and where it does
not close a leaf, `omega`/`grind` do the arithmetic.
-/

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Witness ordering**: the commit's `St_I_1` producer is `i1Send`, whose
`Running` sibling plus the producer edge witnesses `∃#j … ∧ #j < #i`. -/
theorem commit_implies_running_before :
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i := by
  check_open commitRunningBeforePlan

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Antecedent-pair ordering**: the antecedent `Running` and the commit's
`i1Send` producer consume the same `Fr` nonce, so `freshUnique` collides them
and the producer edge orders the pair (`iv j = iv p < iv i` by omega). -/
theorem running_before_commit :
    tamarinProperty
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> #j < #i := by
  check_open runningBeforeCommitPlan

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Fresh-witness ordering**: the commit's `St_I_1` producer is `i1Send`, which logs the
`Fresh` witness itself (`minimal.spthy`'s `I_1_send`); the leaf combines a universal
instantiation with the producer edge (`p < i`). -/
theorem commit_implies_fresh_before :
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Fresh(t) @ #j & #j < #i := by
  check_open commitFreshBeforePlan

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Ordered noninjective agreement (initiator)**: the `Running` witness is
not merely reachable but strictly precedes the commit.  The witness leaf
chains the producer edges and the refined KU/KD ingredient edges
(`p_b2Send < q_Out < q_KD < p_isend < #i`) against the ordered negated
witness, transporting the agents through the `stepActionEq` equations —
all inside the fixed cocktail. -/
theorem noninjective_agreement_A_ordered :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check_open noninjectiveAgreementAOrderedPlanShort using minimalPSKSources

#print axioms nonce_secrecy_full_check_open
#print axioms noninjective_agreement_A_check_open
#print axioms nonce_secrecy_escape_hatch
#print axioms commit_implies_running_before
#print axioms running_before_commit
#print axioms commit_implies_fresh_before
#print axioms noninjective_agreement_A_ordered

end Tamalean.Examples.Minimal.HybridChecks
