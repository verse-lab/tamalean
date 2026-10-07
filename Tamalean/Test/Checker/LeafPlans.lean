import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Plans with an explicit leaf for every case

`certify` hands the kernel its search's plan with an explicit leaf for every case, each with a
hint (`LeafPlan`, `checkLeafPlan`, `Tamalean/Engine/Proof/Checker/LeafPlanChecker.lean`).  Here,
on MinimalPSK:

* what the checker returns for a leaf: the leaf itself, as an obligation, for a leaf hinted to
  Lean's context; nothing for a leaf the closer its hint names closes; and a rejection of the
  plan for a leaf that closer does not close (§1);
* the tactic's report when a leaf the search sends to Lean's context is one `omega` and `grind`
  do not close: an error that names the closer that judged it closed, and no fallback (§2);
* the axioms of the soundness theorem and of the lemma that refutes a leaf from a part of it
  (§3).

The plans of `certify` itself are tested wherever it proves a lemma: every proof of the corpus by
`certify` goes through `checkLeafPlan_sound`, and `Tamalean/Test/Tactics/GrindLeaves*.lean` pin
where the search sends the leaves of the benchmark files' plans.
-/

namespace Tamalean.Test.Checker.LeafPlans

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

set_option maxRecDepth 8000

/-! ## 1. What the checker returns for a leaf -/

/-- `Register(a,b,n)` as a pattern. -/
def regQ : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 2]

/-- A context the syntactic closer closes: `Register(a,b,n)` observed, and observed nowhere. -/
def contraCtx : Ctx protocolSig := [Constraint.observed regQ ⟨1⟩, Constraint.noAction regQ]

/-- A leaf hinted to Lean's context is an obligation: the checker returns it. -/
example : checkLeafPlan registry [] {} contraCtx (.leaf .lean) = some [contraCtx] := by decide

/-- A leaf hinted to the syntactic closer, which closes it: no obligation. -/
example : checkLeafPlan registry [] {} contraCtx (.leaf (.closer .syntactic)) = some [] := by
  decide

/-- A leaf hinted to a closer that does not close it (the occurs check, here) rejects the plan:
the kernel evaluates the named closer and nothing else. -/
example : checkLeafPlan registry [] {} contraCtx (.leaf (.closer .occurs)) = none := by decide

/-- A leaf hinted to a forbidden pattern the criteria do not have rejects the plan too. -/
example : checkLeafPlan registry [] {} contraCtx (.leaf (.closer (.pattern 0))) = none := by
  decide

/-- Cases and sub-plans must match in number: a leaf for a reduction that has none is a
rejection. -/
example : checkLeafPlan registry [] {} contraCtx
    (.reduce (.freshUnique (mv 2)) [.leaf .lean]) = none := by decide

/-! ## 2. A leaf the search judges closed and Lean's automation does not close

The seed of the register collision is no contradiction by itself (its proof needs the source of
`Register`, a reduction), so `omega` and `grind` do not close it (`grind_leaf` fails on it,
`CheckVsCheckOpen.lean`).  Handed to the tactic as a leaf the search sent to Lean's context,
judged closed by the syntactic closer, it makes the tactic fail with the error that names that
closer; nothing falls back to a reflected closer.  (The search sends no such leaf: it judges a
leaf closed by a closer, which does not close this one.) -/

open Lean Meta Elab Tactic in
private unsafe def evalCtxDImpl (e : Expr) : MetaM (Option (List ConstraintD)) := do
  evalExpr (Option (List ConstraintD))
    (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``ConstraintD]]) e

open Lean Meta Elab Tactic in
@[implemented_by evalCtxDImpl]
private def evalCtxD (_e : Expr) : MetaM (Option (List ConstraintD)) := return none

open Lean Meta Elab Tactic in
/-- Close the current leaf with a plan that is that one leaf, sent to Lean's context and said to
be judged closed by the syntactic closer; report the error `certify` would give, in short. -/
elab "close_as_judged_closed" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refs ← elabRefs registry none
    let some leaf ← evalCtxD (← mkAppM ``encodeCtx #[registry, ctx])
      | throwError "the leaf could not be encoded"
    try
      closeWithLeafPlan "certify" g sig registry dt ctx htr hfu refs
        { plan := .leaf .lean, leaves := [leaf], reasons := [.syntactic],
          keep := [leaf.map fun _ => true], closers := [], nodes := 1 }
    catch e =>
      let msg ← e.toMessageData.toString
      let expected := "certify: the search judged leaf 1 of the 1 it closes in Lean's context \
        closed (`the syntactic closer` closes it), and `omega` and `grind` (with the translation \
        lemmas `tamalean_leaf`) do not close it: the search's judgement and Lean's automation \
        disagree here, so the goal is not proved.  The leaf's constraints, realized:"
      unless msg.startsWith expected do throw e
      throwError "reported: the search's judgement and Lean's automation disagree"
  replaceMainGoal []

/-- error: reported: the search's judgement and Lean's automation disagree -/
#guard_msgs in
example : tamarinProperty
    All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  close_as_judged_closed

/-! ## 3. Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkLeafPlan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_sound

/--
info: 'Tamalean.Core.Refutation.Leaf.ctxRealized_sublist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Leaf.ctxRealized_sublist

end Tamalean.Test.Checker.LeafPlans
