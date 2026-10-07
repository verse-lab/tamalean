import Tamalean.Test.LeanLeaves.Census
import Tamalean.Test.LeanLeaves.Checker

/-!
# Experiment: plans with less in them

Two untrusted transformations of the plan `certify` finds, for the experiments on what Lean's
automation can take over from the plan itself.  The kernel checks the spine of whatever they
return with `checkPlanLeavesM`, and every leaf it leaves open is a goal in Lean's context.

* `cutSuffix`: stop the plan where the search starts its closing suffix (the nodes
  `goGreedyMinA` annotates `suffix`); with `keepProducers`, keep the suffix's leading `producer`
  steps, which look a source up, and cut at its first step of another kind.
* `minimizeSpine`: drop every single-branch reduction of a chosen kind (`Droppable`) whose
  continuation the checker still accepts as a spine without it.  A step the continuation's
  *reductions* need stays; a step only a *closer* needed goes, and the leaves below must then be
  closed without what it added.
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

def isProducer : Reduction Sig → Bool
  | .producer _ | .producerAt _ _ => true
  | _ => false

mutual
/-- The plan up to the closing suffix: a suffix node becomes a leaf. -/
def cutSuffix (keepProducers : Bool) : APlan Sig → Plan Sig
  | .close => .close .contra
  | .reduce r fam cases =>
      if fam == "suffix" && !(keepProducers && isProducer r) then .close .contra
      else .reduce r (cutSuffixList keepProducers cases)
def cutSuffixList (keepProducers : Bool) : List (APlan Sig) → List (Plan Sig)
  | [] => []
  | p :: ps => cutSuffix keepProducers p :: cutSuffixList keepProducers ps
end

/-- The kinds of reduction `minimizeSpine` may drop. -/
structure Droppable where
  /-- Two slots are one: `freshUnique`, `chainUnique`, `consumerCollide`, `kuUnique`,
  `kdUnique`. -/
  merges : Bool := false
  /-- `kdBeforeKu`. -/
  orderings : Bool := false
  /-- Equations between what one step records: `conclusionEq`, `stepActionEq`, `instanceEq`,
  and `decomposeTermEq`. -/
  equations : Bool := false
  /-- `rewriteObserved`, `rewriteFact`. -/
  rewrites : Bool := false
  /-- `kuLog`, `inLog`, `kuFact`, `kuImplicit`: a logged or reachable `KU` from another. -/
  knowledge : Bool := false
  /-- `instantiate`. -/
  instances : Bool := false
  deriving Repr, Inhabited

def Droppable.drops (d : Droppable) : Reduction Sig → Bool
  | .freshUnique _ | .chainUnique _ _ _ _ | .consumerCollide _ _ _ | .kuUnique _ _ _
  | .kdUnique _ _ _ => d.merges
  | .kdBeforeKu _ _ _ => d.orderings
  | .conclusionEq _ _ _ _ | .stepActionEq _ _ | .instanceEq _ _ | .decomposeTermEq _ _ =>
      d.equations
  | .rewriteObserved _ _ _ | .rewriteFact _ _ _ => d.rewrites
  | .kuLog _ _ | .inLog _ _ | .kuFact _ _ | .kuImplicit _ _ => d.knowledge
  | .instantiate _ _ _ => d.instances
  | _ => false

def Droppable.none : Droppable := {}
def Droppable.merges' : Droppable := { merges := true }
def Droppable.consequences : Droppable :=
  { merges := true, orderings := true, equations := true, rewrites := true }
def Droppable.everything : Droppable :=
  { merges := true, orderings := true, equations := true, rewrites := true, knowledge := true,
    instances := true }

mutual
/-- Drop the droppable single-branch steps the spine does not need, bottom-up. -/
partial def minimizeSpine (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet)
    (d : Droppable) (ctx : Ctx Sig) : Plan Sig → Plan Sig
  | .close c => .close c
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => .reduce r cases
      | some ctxs =>
          let kept := ctxs.filter fun br => !prunerM pm registry br
          let cases' := minimizeSpineList registry refs D pm lm d kept cases
          if d.drops r then
            match cases' with
            | [] =>
                -- the step's only branch closed at once: without the step, the leaf is here
                if ctxs.length ≤ 1 then .close .contra else .reduce r cases'
            | [sub] =>
                if (checkPlanLeavesM registry refs D pm lm ctx sub).isSome then sub
                else .reduce r [sub]
            | _ => .reduce r cases'
          else .reduce r cases'
partial def minimizeSpineList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (pm lm : CloserSet)
    (d : Droppable) : List (Ctx Sig) → List (Plan Sig) → List (Plan Sig)
  | ctx :: ctxs, p :: ps =>
      minimizeSpine registry refs D pm lm d ctx p
        :: minimizeSpineList registry refs D pm lm d ctxs ps
  | _, ps => ps
end

/-- How a run of the prototype changes the plan before the kernel checks its spine. -/
structure PlanCut where
  /-- 0: the plan as it is; 1: cut the closing suffix; 2: cut it after its `producer` steps. -/
  suffix : Nat := 0
  drop : Droppable := {}
  deriving Repr, Inhabited

/-- `leavesData` with the plan cut by `cut` first.  `nodes` is then the size of the plan the
kernel checks, and `report` (on success) says how many nodes the search's plan had. -/
def leavesDataCut (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (pm lm : CloserSet) (cut : PlanCut) (measure : Bool) (ctx : Ctx Sig) : LeavesD :=
  match goGreedyMinA registry refs D fuel ctx {} with
  | .none =>
      { plan := .none, leaves := [], ctxs := .none, nodes := 0, report := "the search failed" }
  | some ap =>
      let full := ap.erase
      let plan := match cut.suffix with
        | 0 => full
        | 1 => cutSuffix false ap
        | _ => cutSuffix true ap
      let plan := if pm.synAll then plan else explicitPlan registry refs D pm ctx plan
      let plan := minimizeSpine registry refs D pm lm cut.drop ctx plan
      match Checker.encodePlan registry plan with
      | .none =>
          { plan := .none, leaves := [], ctxs := .none, nodes := 0,
            report := "the plan could not be encoded" }
      | some d =>
          let leafCtxs := openLeafCtxs registry refs D pm lm ctx plan
          { plan := some d,
            leaves := if measure then openLeafInfo registry refs D pm lm ctx plan
              else leafCtxs.map fun c => s!"size={c.length} all=unmeasured",
            ctxs := leafCtxs.mapM fun leaf => leaf.mapM (encCon registry),
            nodes := planSize plan, report := s!"{planSize full}" }

end Tamalean.Test.LeanLeaves
