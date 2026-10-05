import Tamalean.Engine.Search.PlanEncoding
import Tamalean.Core.Proof.Checker.RefutationCheckerSound

/-!
# Transported plans: the proofs

`checkPlanData_sound`: a transported plan the checker accepts after decoding refutes its context.
The code they are about is in `PlanEncoding.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The verified front door -/

theorem checkPlanData_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (d : PlanD)
    (h : checkPlanData registry refs ctx d = true) :
    CtxRealized registry dt ctx → False := by
  unfold checkPlanData at h
  split at h
  · exact checkPlan_sound registry refs hrefs htr hfu _ ctx h
  · exact absurd h (by simp)

end Tamalean.Core.Refutation.Checker
