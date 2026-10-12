import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The checker on MinimalPSK's registry: small computations

Kernel-reduction tests over MinimalPSK's registry of the search's judgement of a plan
(`checkPlan`): the propositional reductions on formula constraints, the closer, and how a source
refinement's schema is resolved against a query.
-/

namespace Tamalean.Test.Checker.MinimalPSKChecks

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern
open Tamalean.Core.Refutation.Interactive

/-- `Running("R","I",⟨⟨I,R⟩,n⟩)` as a pattern, `I=?0, R=?1, n=?2`. -/
private def runningQ : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- `Fresh(n)`, sharing `n=?2`. -/
private def freshC : GActionPattern protocolSig := .ProtoAction .Fresh [mv 2]

/-!
## Formula constraints and checked propositional reductions

These small kernel-reduction tests exercise the general logical layer used by
negated consequents.  They deliberately call `checkPlan` directly: acceptance
comes from the verified structural checker, not from the interactive replay
tactic or from proof-search automation.
-/

private def atomA : FormulaAtom protocolSig := .action runningQ ⟨0⟩
private def atomB : FormulaAtom protocolSig := .action freshC ⟨1⟩
private def formulaA : NNFFormula protocolSig := .atom true atomA
private def formulaB : NNFFormula protocolSig := .atom true atomB
private def notFormulaA : NNFFormula protocolSig := .atom false atomA

example : checkPlan registry []
    [.formula formulaA, .formula notFormulaA] (.close .contra) = true := by
  rfl

example : checkPlan registry []
    [.observed runningQ ⟨0⟩, .formula notFormulaA] (.close .contra) = true := by
  rfl

example : checkPlan registry []
    [.formula (.and formulaA formulaB), .formula notFormulaA]
    (.reduce (.decomposeFormula (.and formulaA formulaB)) []) = true := by
  rfl

example : checkPlan registry []
    [.formula (.or formulaA formulaB), .formula notFormulaA,
      .formula (.atom false atomB)]
    (.reduce (.decomposeFormula (.or formulaA formulaB)) []) = true := by
  rfl

example :
    (TraceFormula.neg (.or (.action runningQ ⟨0⟩) (.action freshC ⟨1⟩))).toNNF true =
      NNFFormula.and (.atom false atomA) (.atom false atomB) := by rfl

/-!
## Source-refinement schema matching

This deliberately uses the conservative source set for each instance; the point
of the examples is applicability. One schema `KU(?0)` resolves queries with a
renamed meta and with a structured term, while a `KD` query correctly falls back.
-/

private def reversedSources {F : GFactPattern protocolSig}
    (sources : Sources registry F) : Sources registry F where
  rules := sources.rules.reverse

private theorem reversedSources_sound {F : GFactPattern protocolSig}
    {sources : Sources registry F} (h : sources.Sound) : (reversedSources sources).Sound where
  subset := fun _ hr => h.subset (by simpa [reversedSources] using hr)
  complete := by
    intro dt htr k hk qv hproduces
    simpa [reversedSources] using h.complete htr hk hproduces
  refined := fun _ hr => nomatch hr

private def anyKUSources : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    reversedSources (registry.rawSources (.KU ((mv 0).subst σ.toSubst)))

private instance : CertifiedSources [anyKUSources] := ⟨by
  simp only [List.mem_singleton, forall_eq]
  exact fun _ => reversedSources_sound (registry.rawSources_sound _)⟩

private def kuSourceCtx : Ctx protocolSig :=
  [.factInState (.KU (mv 17)) ⟨0⟩]

example :
    checkReduction registry [anyKUSources] kuSourceCtx (.producer (.KU (mv 17))) =
      some (caseCtxs (producerBranches registry [anyKUSources] (Supply.ofCtx kuSourceCtx)
        kuSourceCtx (.KU (mv 17)) ⟨0⟩)) := by
  rfl

example : (anyKUSources.resolve? (.KU (mv 17))).isSome = true := by
  rfl

example :
    (anyKUSources.resolve? (.KU (pairP (mv 4) (constP "tag")))).isSome = true := by
  rfl

example : (anyKUSources.resolve? (.KD (mv 17))).isNone = true := by
  rfl

example :
    (registry.resolveSources [anyKUSources] (.KU (mv 17))).rules =
      (registry.rawSources (.KU (mv 17))).rules.reverse := by
  rfl

example :
    (registry.resolveSources [anyKUSources] (.KD (mv 17))).rules =
      (registry.rawSources (.KD (mv 17))).rules := by
  rfl

example (F : GFactPattern protocolSig) :
    (registry.resolveSources [] F).rules = (registry.rawSources F).rules := by
  rfl

set_option maxRecDepth 8000 in
theorem running_implies_fresh_check_with_sources :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify using [anyKUSources]

end Tamalean.Test.Checker.MinimalPSKChecks
