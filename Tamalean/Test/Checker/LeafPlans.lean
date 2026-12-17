module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Plans with an explicit leaf for every case

`certify` hands the kernel its search's plan with an explicit leaf for every case, each with a
hint (`LeafPlan`, `checkLeafPlan`, `Tamalean/Engine/Proof/Checker/LeafPlanChecker.lean`).  Here,
on MinimalPSK:

* what the checker returns for a leaf: the leaf itself, as an obligation, for a leaf hinted to
  Lean's context, which a closer closes there (`rclose`); nothing for a leaf the closer its hint
  names closes on the constraints at the positions the hint names, the ones the search finds it
  needs, the syntactic closer among them; and a rejection of the plan for a leaf the closer does
  not close on those (§1);
* the tactic's report when a leaf the search sends to Lean's context, one a test of a theory
  judged closed, is one `omega` and `grind` do not close: an error that names that test (§2);
* the axioms of the soundness theorem and of the lemma that refutes a leaf from a part of it
  (§3).

The plans of `certify` itself are tested wherever it proves a lemma: every proof of the corpus by
`certify` goes through `checkLeafPlan_sound`, and `Tamalean/Test/Tactics/GrindLeaves*.lean` pin
where the search sends the leaves of the benchmark files' plans.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.LeafPlans

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern
open Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Interactive

/-! ## 1. What the checker returns for a leaf -/

/-- `Register(a,b,n)` as a pattern. -/
def regQ : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 2]

/-- A context the search's syntactic closer closes: `Register(a,b,n)` observed, and observed
nowhere. -/
def contraCtx : Ctx protocolSig := [Constraint.observed regQ ⟨1⟩, Constraint.noAction regQ]

/-- **The syntactic closer is a reflected closer**: the leaf hinted to it, on the two constraints it
needs, leaves no obligation.  It is the closer the search hints that leaf to. -/
example : checkLeafPlan registry {} contraCtx (.leaf (.closer .syntactic [0, 1])) = some [] := by
  decide

example : Search.leafHint registry {} contraCtx =
    some (.closer .syntactic [0, 1], .syntactic) := by
  decide

/-- A leaf hinted to Lean's context is an obligation: the checker returns it. -/
example : checkLeafPlan registry {} contraCtx (.leaf .lean) = some [contraCtx] := by decide

/-- Lean's context closes that obligation: `rclose`, by the syntactic closer. -/
example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt contraCtx → False := by
  rclose

/-- A leaf hinted to a closer that does not close it (the clash of an equation, here) rejects the
plan: the kernel evaluates the named closer and nothing else. -/
example : checkLeafPlan registry {} contraCtx (.leaf (.closer .clashEquation [0, 1])) = none := by
  decide

/-- A leaf hinted to a forbidden pattern the criteria do not have rejects the plan too. -/
example : checkLeafPlan registry {} contraCtx (.leaf (.closer (.pattern 0) [0, 1])) = none := by
  decide

/-- The context with an equation in front that no closer needs. -/
def paddedCtx : Ctx protocolSig := Constraint.eqTerm (mv 3) (mv 4) :: contraCtx

/-- **A closer reads the constraints at the positions its leaf names**: the observed action and
the negative one, at positions 1 and 2, contradict each other (`openContra`), and the plan leaves
no obligation. -/
example : checkLeafPlan registry {} paddedCtx (.leaf (.closer .openContra [1, 2])) = some [] := by
  decide

/-- Those are the positions the search names for that closer: the constraints it needs
(`Search.closerPositions`, `Search.leafKeep`). -/
example : Search.closerPositions registry {} .openContra paddedCtx = [1, 2] := by decide

/-- And the closer reads nothing else: the observed action alone is no contradiction, and a
position past the end of the leaf names no constraint. -/
example : checkLeafPlan registry {} paddedCtx (.leaf (.closer .openContra [0, 1, 3])) = none := by
  decide

/-- Cases and sub-plans must match in number: a leaf for a reduction that has none is a
rejection. -/
example : checkLeafPlan registry {} contraCtx
    (.reduce (.freshUnique (mv 2)) [.leaf .lean]) = none := by decide

/-! ## 2. A leaf the search judges closed and Lean's automation does not close

The seed of the register collision is no contradiction by itself (its proof needs the source of
`Register`, a reduction), so `omega` and `grind` do not close it, nor does a closer (`rclose`
fails on it, `CheckVsCheckOpen.lean`).  Handed to the tactic as a leaf sent to Lean's context, said to be
judged closed by a closer (`groupConflict`), it makes the tactic fail with the error that names
that closer.  (The search sends no such leaf: every leaf a closer judges closed goes to that
closer, and no closer closes this one.) -/

open Lean Meta Elab Tactic in
private meta unsafe def evalCtxDImpl (e : Expr) : MetaM (Option (List ConstraintD)) := do
  evalExpr (Option (List ConstraintD))
    (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``ConstraintD]]) e

open Lean Meta Elab Tactic in
@[implemented_by evalCtxDImpl]
private meta def evalCtxD (_e : Expr) : MetaM (Option (List ConstraintD)) := return none

open Lean Meta Elab Tactic in
/-- Close the current leaf with a plan that is that one leaf, sent to Lean's context, said to be
judged closed by `reason`; report the error `certify` would give, in short, if it starts with
`expected`. -/
private meta def closeAsJudged (reason : NamedCloser) (expected : String) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let some leaf ← evalCtxD (← mkAppM ``encodeCtx #[registry, ctx])
      | throwError "the leaf could not be encoded"
    try
      discard <| closeWithLeafPlan "certify" g sig registry dt ctx htr hfu
        { plan := .leaf .lean, leaves := [leaf], reasons := [some reason],
          keep := [leaf.map fun _ => true], closers := [], nodes := 1 }
    catch e =>
      let msg ← e.toMessageData.toString
      unless msg.startsWith expected do throw e
      throwError "reported: the search's judgement and Lean's automation disagree"
  replaceMainGoal []

/-- The leaf, said to be judged closed by the group conflict. -/
elab "close_as_judged_closed" : tactic =>
  closeAsJudged .groupConflict "certify: leaf 1 of the 1 the plan closes in Lean's context: the \
    search judged it closed (by groupConflict), and `omega` and `grind` (with the translation \
    lemmas `tamalean_leaf`) do not close it, so the goal is not proved.  The leaf's \
    constraints, realized:"

/-- error: reported: the search's judgement and Lean's automation disagree -/
#guard_msgs in
example : model.Holds (tamarinFormula
    All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  close_as_judged_closed

/-! ## 3. Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_sound

/--
info: 'Tamalean.Metatheory.Refutation.Leaf.ctxRealized_sublist' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Leaf.ctxRealized_sublist

end Tamalean.Test.Checker.LeafPlans
