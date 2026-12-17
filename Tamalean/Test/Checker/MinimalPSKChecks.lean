module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The checker on MinimalPSK's registry: small computations

Kernel-reduction tests over MinimalPSK's registry of the search's judgement of a plan
(`checkPlan`): the propositional reductions on formula constraints, the closer, and how a source
refinement's schema is resolved against a query.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.MinimalPSKChecks

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern
open Tamalean.Engine.Refutation.Interactive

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

example : checkPlan registry
    [.formula formulaA, .formula notFormulaA] (.close .contra) = true := by
  rfl

example : checkPlan registry
    [.observed runningQ ⟨0⟩, .formula notFormulaA] (.close .contra) = true := by
  rfl

example : checkPlan registry
    [.formula (.and formulaA formulaB), .formula notFormulaA]
    (.reduce (.decomposeFormula (.and formulaA formulaB)) []) = true := by
  rfl

example : checkPlan registry
    [.formula (.or formulaA formulaB), .formula notFormulaA,
      .formula (.atom false atomB)]
    (.reduce (.decomposeFormula (.or formulaA formulaB)) []) = true := by
  rfl

example :
    (TraceFormula.neg (.or (.action runningQ ⟨0⟩) (.action freshC ⟨1⟩))).toNNF true =
      NNFFormula.and (.atom false atomA) (.atom false atomB) := by rfl

theorem running_implies_fresh_check_with_sources :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify

end Tamalean.Test.Checker.MinimalPSKChecks
