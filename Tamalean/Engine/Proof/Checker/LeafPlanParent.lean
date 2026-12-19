module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker

/-!
# The plan checker with the node's context given to its leaves

A leaf's hint names the constraints its closer reads by their positions in the case's context
(`Ctx.atPositions`).  The case's context is the reduction's new constraints in front of the
node's: a constraint of the node's context deep in the case is reached by evaluating the whole
front, each new constraint renamed and tested against the goal.  In NSLPK3's real pieces that
walk is half of what producing a closer's constraints costs.

`checkLeafPlanFromP` is `checkLeafPlanFrom` with the context of the node above a leaf passed down
(`parent`): a position `p` of a leaf's hint below `parentBase` reads the case, and a position
`parentBase + q` reads the node's context at `q`, which the kernel has evaluated already
(`Ctx.pickP`).  It is sound in the extending form (`checkLeafPlanFromP_extends`,
`LeafPlanParentSound.lean`): the node's constraints hold under the case's valuations, which
agree with the node's below its supply.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Positions from `parentBase` up name constraints of the node's context. -/
def parentBase : Nat := 100000

/-- **The constraints a leaf keeps**: a position below `parentBase` of the case's context
`ctx`, a position `parentBase + q` of the node's context `parent` at `q`. -/
def Ctx.pickP (parent ctx : Ctx Sig) (keep : List Nat) : Ctx Sig :=
  keep.filterMap fun p => if p < parentBase then ctx[p]? else parent[p - parentBase]?

mutual
/-- **`checkLeafPlanFrom`, with the node's context given to the leaves below it**: a closer reads
the constraints its hint keeps from the case and from `parent` (`Ctx.pickP`). -/
def checkLeafPlanFromP (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (parent : Ctx Sig) (next : Supply) (ctx : Ctx Sig) :
    LeafPlan Sig → Option (List (Ctx Sig))
  | .leaf .lean => some [ctx]
  | .leaf (.closer c keep) =>
      if c.check registry D (Ctx.pickP parent ctx keep) then some [] else none
  | .reduce r cases =>
      match checkReductionFromG registry D next ctx r with
      | none => none
      | some ctxs =>
          if r.marksConstruction && !LeafPlan.closesAllList cases then none
          else checkLeafPlanListFromP registry D ctx ctxs cases
/-- Companion of `checkLeafPlanFromP`: each case, from its supply, with its sub-plan, the node's
context given to it. -/
def checkLeafPlanListFromP (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (parent : Ctx Sig) :
    List (Supply × Ctx Sig) → List (LeafPlan Sig) → Option (List (Ctx Sig))
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | c :: ctxs, plan :: plans =>
      match checkLeafPlanFromP registry D parent c.1 c.2 plan,
          checkLeafPlanListFromP registry D parent ctxs plans with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
end

/-- A kept position of a leaf's case, renamed to the node's context where the constraint there is
one of the node's (`parentBase + q`, the first such `q`). -/
def parentPosition (parent ctx : Ctx Sig) (p : Nat) : Nat :=
  match ctx[p]? with
  | some x =>
      match parent.findIdx? (fun y => decide (y = x)) with
      | some q => parentBase + q
      | none => p
  | none => p

mutual
/-- **A plan's leaf hints with the node's context named** (compiled code, for the search): every
kept constraint of a closer leaf that is one of the node's context is named by its position there
(`parentPosition`), for `checkLeafPlanFromP`.  The reductions are run as the checker runs them; a
plan they do not accept is returned as it is. -/
partial def LeafPlan.withParentKeeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (parent : Ctx Sig) (next : Supply)
    (ctx : Ctx Sig) : LeafPlan Sig → LeafPlan Sig
  | .leaf .lean => .leaf .lean
  | .leaf (.closer c keep) => .leaf (.closer c (keep.map (parentPosition parent ctx)))
  | .reduce r cases =>
      match checkReductionFromG registry D next ctx r with
      | none => .reduce r cases
      | some ctxs => .reduce r (LeafPlan.withParentKeepsList registry D ctx ctxs cases)
/-- Companion of `LeafPlan.withParentKeeps`, case by case. -/
partial def LeafPlan.withParentKeepsList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (parent : Ctx Sig) :
    List (Supply × Ctx Sig) → List (LeafPlan Sig) → List (LeafPlan Sig)
  | c :: cs, p :: ps =>
      LeafPlan.withParentKeeps registry D parent c.1 c.2 p ::
        LeafPlan.withParentKeepsList registry D parent cs ps
  | _, ps => ps
end

end Tamalean.Engine.Refutation.Checker
