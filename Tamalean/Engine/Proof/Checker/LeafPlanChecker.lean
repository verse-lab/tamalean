import Tamalean.Engine.Proof.Checker.RedundancyChecker

/-!
# The checker of plans with an explicit leaf for every branch

`checkPlanR` checks a `Plan`: at every reduction it evaluates the syntactic closer on every case
and drops the cases it closes (`checkReductionPrunedR`), and at every leaf it evaluates the whole
leaf closer `checkCloserR`, disjunct after disjunct until one fires.  So the kernel runs a closer
on every branch of every reduction, the branches that go on included, and on a leaf it runs every
disjunct before the one that closes it.

`checkLeafPlan` checks a `LeafPlan`, which has a sub-plan for **every** case of every reduction,
and at each leaf a **hint** (`LeafHint`) that says how that leaf is closed:

* `lean`: the leaf is an obligation.  The checker collects its context, and the soundness theorem
  (`checkLeafPlan_sound`, in the proof library) asks for a proof that no valuation realizes it on
  the trace.  `certify` proves each such obligation in Lean's context, with `omega` and `grind`
  on the leaf's constraints as hypotheses (`Leaf.closeLeaf`, `LeafAutomation.lean`).
* `closer c`: the kernel evaluates the one disjunct `c` of `checkCloserR` that the hint names
  (`NamedCloser.check`), and nothing else; a leaf it does not close rejects the plan.

The reductions are checked unpruned (`checkReductionR`): no closer runs on a branch that is not a
leaf.  The checker returns the obligations in the order of the plan's leaves, or `none` when it
rejects the plan.  It accepts the same reductions as `checkPlanR`, over the same data `D` of the
criteria and the same evidence of the registry (`RegistryEvidence`).

The proofs about these definitions are in `LeafPlanCheckerSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The named disjunct of the leaf closer**, on `ctx`: the one disjunct of `checkCloserR` that
`c` names (`syntactic` is `checkCloserF`, with the freshness flags `checkCloserT` gives it;
`pattern k` the `k`-th forbidden pattern of the criteria, false when there is none). -/
def _root_.Tamalean.Core.Refutation.NamedCloser.check (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (ctx : Ctx Sig) : NamedCloser → Bool
  | .syntactic =>
      checkCloserF registry.theory.freshSafe ctx .contra registry.theory.constructorStructural
  | .clashEquation => clashEquation registry ctx
  | .openContra => openContra registry ctx
  | .sortedClash => sortedClash registry ctx
  | .atomDistinct => atomDistinctClash registry ctx
  | .timeGuard => timeGuardClash registry ctx
  | .order => orderClash ctx
  | .cyclic => cyclicOrder ctx
  | .slotEq => slotEqClash ctx
  | .adjacent => adjacentClash ctx
  | .occurs => occursClash registry ctx
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p ctx
      | none => false

mutual
/-- **The checker of a plan with explicit, hinted leaves**, over the traces criteria with the
data `D` keep: the contexts of its leaves hinted `lean`, in the plan's order, or `none` if it
rejects the plan (a reduction does not apply, a reduction's cases and the sub-plans differ in
number, or a named closer does not close its leaf). -/
def checkLeafPlan (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    LeafPlan Sig → Option (List (Ctx Sig))
  | .leaf .lean => some [ctx]
  | .leaf (.closer c) => if c.check registry D ctx then some [] else none
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => none
      | some ctxs => checkLeafPlanList registry refs D ctxs cases
/-- Companion of `checkLeafPlan`: each case with its sub-plan, the obligations appended. -/
def checkLeafPlanList (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    List (Ctx Sig) → List (LeafPlan Sig) → Option (List (Ctx Sig))
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | ctx :: ctxs, plan :: plans =>
      match checkLeafPlan registry refs D ctx plan,
          checkLeafPlanList registry refs D ctxs plans with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
end

end Tamalean.Core.Refutation.Checker
