import Tamalean.Test.LeanLeaves.Closers
import Tamalean.Engine.Search.RefutationSearch

/-!
# Experiment: the plan checker with some closers switched off

`checkPlanLeavesM pm lm` walks a plan as `checkPlanLeavesR` does, with two sets of disjuncts:

* `pm`, the pruning filter inside a reduction: a branch one of its disjuncts closes takes no
  sub-plan;
* `lm`, the leaf closer: an explicit `.close` leaf none of its disjuncts closes is collected.

With `pm = lm = CloserSet.all` it is `checkPlanLeavesR`.  A plan of `certify` has no sub-plan
for a branch the full pruning filter closes, so for a smaller `pm` the plan is first given an
explicit leaf there (`explicitPlan`, untrusted, run by the tactic): the checker then collects
it like any other leaf.

The soundness of the checker is in `Sound.lean`.
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

mutual
/-- Walk the plan, collecting the contexts of the leaves the closer `lm` does not discharge.
A reduction the checker rejects, or a case count that does not match, is rejection (`none`). -/
def checkPlanLeavesM (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet)
    (ctx : Ctx Sig) : Plan Sig → Option (List (Ctx Sig))
  | .close .contra =>
      if closerM lm registry D ctx then some [] else some [ctx]
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => none
      | some ctxs =>
          checkPlanLeavesListM registry refs D pm lm
            (ctxs.filter fun br => !prunerM pm registry br) cases
/-- Companion of `checkPlanLeavesM`: the contexts and the sub-plans, pair by pair; a count
that does not match is rejection. -/
def checkPlanLeavesListM (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet) :
    List (Ctx Sig) → List (Plan Sig) → Option (List (Ctx Sig))
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | ctx :: ctxs, plan :: plans =>
      match checkPlanLeavesM registry refs D pm lm ctx plan,
            checkPlanLeavesListM registry refs D pm lm ctxs plans with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
end

/-! ## Untrusted helpers, run by the tactic -/

mutual
/-- Give the plan an explicit leaf for every branch the full pruning filter closes and `pm`
does not, so that `checkPlanLeavesM pm` finds a sub-plan there. -/
partial def explicitPlan (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm : CloserSet)
    (ctx : Ctx Sig) : Plan Sig → Plan Sig
  | .close c => .close c
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => .reduce r cases
      | some ctxs => .reduce r (explicitList registry refs D pm ctxs cases)
partial def explicitList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm : CloserSet) :
    List (Ctx Sig) → List (Plan Sig) → List (Plan Sig)
  | [], _ => []
  | br :: brs, cases =>
      if prunerM .all registry br then
        if prunerM pm registry br then explicitList registry refs D pm brs cases
        else .close .contra :: explicitList registry refs D pm brs cases
      else match cases with
        | [] => []
        | p :: ps => explicitPlan registry refs D pm br p :: explicitList registry refs D pm brs ps
end

mutual
/-- What `checkPlanLeavesM pm lm` collects, in its order, as text: for each open leaf, the
disjuncts of the full closer that fire on it (the first is the one that closes it in
`certify`) and its size. -/
partial def openLeafInfo (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet)
    (ctx : Ctx Sig) : Plan Sig → List String
  | .close _ =>
      if closerM lm registry D ctx then []
      else [s!"size={ctx.length} all={",".intercalate (firing registry D ctx)}"]
  -- (evaluates every disjunct on every open leaf: for the statistics only, see `leavesData`)
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => []
      | some ctxs =>
          openLeafInfoList registry refs D pm lm
            (ctxs.filter fun br => !prunerM pm registry br) cases
partial def openLeafInfoList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet) :
    List (Ctx Sig) → List (Plan Sig) → List String
  | ctx :: ctxs, p :: ps =>
      openLeafInfo registry refs D pm lm ctx p ++ openLeafInfoList registry refs D pm lm ctxs ps
  | _, _ => []
end

/-! ## The open leaves, as data

The kernel can evaluate the masked checker to its list of open leaves, but a tactic that reads
that list back term by term (`peelList`, `literalCtx`) restarts the kernel's evaluation at every
term, with nothing shared.  So the compiled walk hands the leaves over as data (`ConD`), the
tactic rebuilds them as literal terms, and the kernel compares its own result with them once,
when it checks the proof. -/

/-- A constraint with every signature-specific part replaced by an index (as `Checker.RedD`).
A rule is its index in the registry's rules. -/
inductive ConD where
  | formula (f : Checker.FmlD)
  | frPremise (n : Checker.PatD) (slot : Nat)
  | factInState (F : Checker.FactD) (slot : Nat)
  | premiseAt (F : Checker.FactD) (slot : Nat)
  | isFresh (p : Checker.PatD)
  | isConst (p : Checker.PatD)
  | ruleAt (rule : Nat) (slot : Nat)
  | conclusionAt (F : Checker.FactD) (slot : Nat)
  deriving Inhabited

def encCon (registry : GRuleRegistry Sig) : Constraint Sig → Option ConD
  | .formula φ => (Checker.encFml registry φ).map .formula
  | .frPremise n s => (Checker.encPat Sig n).map (.frPremise · s.val)
  | .factInState F s => (Checker.encFact registry F).map (.factInState · s.val)
  | .premiseAt F s => (Checker.encFact registry F).map (.premiseAt · s.val)
  | .termCondition (.isFresh p) => (Checker.encPat Sig p).map .isFresh
  | .termCondition (.isConst p) => (Checker.encPat Sig p).map .isConst
  | .ruleAt rule s => (registry.rules.findIdx? (decide <| · = rule)).map (.ruleAt · s.val)
  | .conclusionAt F s => (Checker.encFact registry F).map (.conclusionAt · s.val)

mutual
/-- The contexts `checkPlanLeavesM pm lm` collects, in its order. -/
partial def openLeafCtxs (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet)
    (ctx : Ctx Sig) : Plan Sig → List (Ctx Sig)
  | .close _ => if closerM lm registry D ctx then [] else [ctx]
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => []
      | some ctxs =>
          openLeafCtxsList registry refs D pm lm
            (ctxs.filter fun br => !prunerM pm registry br) cases
partial def openLeafCtxsList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet) :
    List (Ctx Sig) → List (Plan Sig) → List (Ctx Sig)
  | ctx :: ctxs, p :: ps =>
      openLeafCtxs registry refs D pm lm ctx p ++ openLeafCtxsList registry refs D pm lm ctxs ps
  | _, _ => []
end

/-- What the prototype asks the search: the plan (certify's, given explicit leaves for `pm`),
encoded, the open leaves' contexts, encoded, and their descriptions; or the report of the
failure. -/
structure LeavesD where
  plan : Option Checker.PlanD
  leaves : List String
  ctxs : Option (List (List ConD))
  nodes : Nat
  report : String
  deriving Inhabited

/-- Run `certify`'s search from `ctx`, and prepare its plan for `checkPlanLeavesM pm lm`. -/
def leavesData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (pm lm : CloserSet) (measure : Bool) (ctx : Ctx Sig) : LeavesD :=
  match synthPlanE registry refs D fuel ctx with
  | .error _ =>
      { plan := none, leaves := [], ctxs := none, nodes := 0, report := "the search failed" }
  | .ok plan =>
      let plan' := if pm.synAll then plan else explicitPlan registry refs D pm ctx plan
      match Checker.encodePlan registry plan' with
      | none =>
          { plan := none, leaves := [], ctxs := none, nodes := 0,
            report := "the plan could not be encoded" }
      | some d =>
          let leafCtxs := openLeafCtxs registry refs D pm lm ctx plan'
          { plan := some d,
            -- which disjuncts of the reflected closer fire on each leaf: only when measuring
            leaves := if measure then openLeafInfo registry refs D pm lm ctx plan'
              else leafCtxs.map fun c => s!"size={c.length} all=unmeasured",
            ctxs := leafCtxs.mapM fun leaf => leaf.mapM (encCon registry),
            nodes := planSize plan', report := "" }

end Tamalean.Test.LeanLeaves
