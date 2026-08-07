import TamaleanCore.RefutationSearch
import TamaleanMinimalExample.RefutationPlans

/-!
# Synthesized refutation plans (Phase A acid tests)

Each test seeds the checker's constraint context exactly as the `check`
tactic would, runs the untrusted synthesizer, and verifies the emitted plan
with the verified `checkPlan` — search and acceptance both compiled
(`native_decide`); the search itself is never kernel-evaluated.
-/

namespace TamaleanMinimalExample.SynthesizedPlans

open TamaleanCore TamaleanMinimalExample.Signature
  TamaleanMinimalExample.Pattern TamaleanMinimalExample.Registry
  TamaleanMinimalExample.NonceSources TamaleanMinimalExample.RefutationPlans
open TamaleanCore.Refutation TamaleanCore.Refutation.Checker
  TamaleanCore.Refutation.Search

/-- A synthesized plan is accepted by the verified checker. -/
def synthOk (refs : List (SourceRefinement registry)) (seed : Ctx protocolSig) : Bool :=
  match synthesize registry refs seed with
  | .ok plan => checkPlan registry refs seed plan
  | .error _ => false

/-! ## Stage 1: collision + reachability primitives -/

/-- Seed of `register_fresh_unique`: two `Register` observations sharing the
nonce, negated consequent `#i ≠ #j`. -/
def registerSeed : Ctx protocolSig :=
  [.observed regQ_ab ⟨0⟩, .observed regQ_cd ⟨1⟩,
   .formula (.atom false (.tEq ⟨0⟩ ⟨1⟩))]

/-- Seed of `running_implies_fresh`: the `Running` observation, negated
consequent `∀#j. ¬Fresh(n)@#j`. -/
def runningSeed : Ctx protocolSig :=
  [.observed runningQ ⟨0⟩,
   .formula (.allT ⟨1⟩ (.atom false (.action (.Fresh (mv 2)) ⟨1⟩)))]

#eval (synthesize registry [] registerSeed).toOption.map planRender
#eval (synthesize registry [] runningSeed).toOption.map planRender

example : synthOk [] registerSeed = true := by native_decide
example : synthOk [] runningSeed = true := by native_decide

/-! ## Stage 2: weak nonce secrecy -/

#eval (synthesize registry minimalPSKSources nonceSecrecySeed).toOption.map planRender

example : synthOk minimalPSKSources nonceSecrecySeed = true := by native_decide

end TamaleanMinimalExample.SynthesizedPlans
