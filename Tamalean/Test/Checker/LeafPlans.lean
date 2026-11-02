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
  Lean's context, which `omega` and `grind` close; nothing for a leaf the closer its hint names
  closes on the constraints at the positions the hint names, the ones the search finds it needs;
  and a rejection of the plan for a leaf the closer does not close on those (§1);
* the tactic's report when a leaf the search sends to Lean's context is one `omega` and `grind`
  do not close: an error that names the closer that judged it closed, when that closer is a
  generic one, which has no fallback, and when the leaf's fallback, its reflected closer, does not
  accept it either (§2; `Test/Tactics/GrindLeavesFallback.lean` has a fallback that does);
* the axioms of the soundness theorem and of the lemma that refutes a leaf from a part of it
  (§3).

The plans of `certify` itself are tested wherever it proves a lemma: every proof of the corpus by
`certify` goes through `checkLeafPlan_sound`, and `Tamalean/Test/Tactics/GrindLeaves*.lean` pin
where the search sends the leaves of the benchmark files' plans.
-/

@[expose] public section

namespace Tamalean.Test.Checker.LeafPlans

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

/-! ## 1. What the checker returns for a leaf -/

/-- `Register(a,b,n)` as a pattern. -/
def regQ : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 2]

/-- A context the search's syntactic closer closes: `Register(a,b,n)` observed, and observed
nowhere. -/
def contraCtx : Ctx protocolSig := [Constraint.observed regQ ⟨1⟩, Constraint.noAction regQ]

/-- A leaf hinted to Lean's context is an obligation: the checker returns it. -/
example : checkLeafPlan registry {} contraCtx (.leaf .lean) = some [contraCtx] := by decide

/-- Lean's context closes that obligation: `omega` and `grind`, with the translation lemmas. -/
example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt contraCtx → False := by
  grind_leaf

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
`Register`, a reduction), so `omega` and `grind` do not close it (`grind_leaf` fails on it,
`CheckVsCheckOpen.lean`).  Handed to the tactic as a leaf the search sent to Lean's context,
judged closed by the syntactic closer, it makes the tactic fail with the error that names that
closer: a generic closer has no kernel version, so nothing falls back.  Said to be judged closed
by `clashEquation` instead, with that closer as its fallback, it fails too: the kernel's evaluator
does not accept the leaf by `clashEquation`, so the tactic does not hint the leaf to it, and
reports the gap.  (The search sends no such leaf: it judges a leaf closed by a closer, which does
not close this one.) -/

open Lean Meta Elab Tactic in
private meta unsafe def evalCtxDImpl (e : Expr) : MetaM (Option (List ConstraintD)) := do
  evalExpr (Option (List ConstraintD))
    (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``ConstraintD]]) e

open Lean Meta Elab Tactic in
@[implemented_by evalCtxDImpl]
private meta def evalCtxD (_e : Expr) : MetaM (Option (List ConstraintD)) := return none

open Lean Meta Elab Tactic in
/-- Close the current leaf with a plan that is that one leaf, sent to Lean's context, said to be
judged closed by `reason` and to fall back to `fallback`; report the error `certify` would give,
in short, if it starts with `expected`. -/
private meta def closeAsJudged (reason : Search.SearchCloser) (fallback : Option NamedCloser)
    (expected : String) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let some leaf ← evalCtxD (← mkAppM ``encodeCtx #[registry, ctx])
      | throwError "the leaf could not be encoded"
    try
      discard <| closeWithLeafPlan "certify" g sig registry dt ctx htr hfu
        { plan := .leaf .lean, leaves := [leaf], reasons := [some reason],
          keep := [leaf.map fun _ => true], closers := [], nodes := 1,
          -- the fallback on the whole leaf
          fallbacks := [fallback.map (·, List.range leaf.length)] }
    catch e =>
      let msg ← e.toMessageData.toString
      unless msg.startsWith expected do throw e
      throwError "reported: the search's judgement and Lean's automation disagree"
  replaceMainGoal []

/-- The leaf, said to be judged closed by the syntactic closer: no fallback. -/
elab "close_as_judged_closed" : tactic =>
  closeAsJudged .syntactic none "certify: leaf 1 of the 1 the plan closes in Lean's context: the \
    search judged it closed (by the syntactic closer), and `omega` and `grind` (with the \
    translation lemmas `tamalean_leaf`) do not close it, so the goal is not proved.  The leaf's \
    constraints, realized:"

/-- The leaf, said to be judged closed by `clashEquation`, its fallback, which does not accept
it. -/
elab "close_as_judged_by_clash" : tactic =>
  closeAsJudged .clashEquation (some .clashEquation) "certify: leaf 1 of the 1 the plan closes in \
    Lean's context: the search judged it closed (by clashEquation), and `omega` and `grind` (with \
    the translation lemmas `tamalean_leaf`) do not close it, and its reflected closer \
    `clashEquation` does not accept it either, so the goal is not proved.  The leaf's \
    constraints, realized:"

/-- error: reported: the search's judgement and Lean's automation disagree -/
#guard_msgs in
example : tamarinProperty
    All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  close_as_judged_closed

/-- error: reported: the search's judgement and Lean's automation disagree -/
#guard_msgs in
example : tamarinProperty
    All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  close_as_judged_by_clash

/-! ## 3. Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkLeafPlan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_sound

/--
info: 'Tamalean.Core.Refutation.Leaf.ctxRealized_sublist' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Leaf.ctxRealized_sublist

end Tamalean.Test.Checker.LeafPlans
