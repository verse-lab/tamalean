import TamaleanCore.TraceFormula
import TamaleanMinimalExample.Properties

/-!
# MinimalPSK: deep ↔ shallow bridge

`running_implies_fresh` as a `TraceFormula`, with its deep meaning `Holds`
discharged from the shallow theorem — validating that the interpreter mirrors
the shallow proposition.
-/

namespace TamaleanMinimalExample.Formula

open TamaleanCore TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Properties

/-- `All I R n #i. Running("R","I",⟨⟨I,R⟩,n⟩)@#i ==> Ex #j. Fresh(n)@#j`,
with message vars `I=?0, R=?1, n=?2` and timepoints `i=#0, j=#1`. -/
def runningImpliesFresh : TraceFormula protocolSig :=
  .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩ (.allT ⟨0⟩
    (.imp
      (.action (.ProtoAction .Running
        [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]) ⟨0⟩)
      (.exT ⟨1⟩ (.action (.Fresh (mv 2)) ⟨1⟩))))))

/-- The formula's deep meaning holds — discharged from the shallow theorem,
witnessing that `⟦·⟧` is exactly the shallow proposition (modulo quantifier
order).

The carrier is no longer `GTheory.free`, so `evalT` does not collapse to `eval`:
`.allM` binds the *normal form* of its witness and `.action` observes the
normalized instance.  Both sides move together — `registry.actionAtIdx` normalizes
its query too — so the shallow theorem still discharges this, instantiated at the
witnesses' normal forms. -/
theorem runningImpliesFresh_holds : runningImpliesFresh.Holds registry := by
  intro dt htr hvalid
  simp only [runningImpliesFresh, TraceFormula.evalT, VarSort.ok, true_implies,
    TermValuation.set, TimeValuation.set, GActionPattern.evalT, GActionPattern.eval,
    GTermPattern.eval, mv, pairP, constP]
  intro I R n i hrun
  exact running_implies_fresh _ _ _ i dt htr hvalid hrun

end TamaleanMinimalExample.Formula
