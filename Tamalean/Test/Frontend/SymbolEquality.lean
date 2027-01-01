module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Frontend: the search compares the generated facts and actions by compiled code

The search runs over the model's numbered twin, whose function symbols are positions that
compiled code compares as numbers; its facts and actions are the model's own enums, with derived
instances, which the kernel and every check read.  The search runs over a copy of the facts and
actions whose equalities are compiled closures (`enumBoxedFA`,
`Tamalean/Engine/Syntax/EnumDecEq.lean`).  On MinimalPSK:

* the facts and actions have the derived instances, and the copy is them to the kernel (`rfl`);
* the copy's closures agree with the derived instances on every pair (`#guard` evaluates both as
  compiled code does, the closures from the engine's precompiled library);
* the search tactics evaluate the search over the copy (`SearchCompiled.boxSymbols`);
* `certify` finds the plan it found before (pinned statistics).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.SymbolEquality

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Examples.Minimal.MinimalPSK

/-! ## The facts and actions have the derived instances, and the copy is them -/

example : protocolSig.deqFact = instDecidableEqFact := rfl
example : protocolSig.deqAction = instDecidableEqAction := rfl
example : enumBoxedFA FA = FA := rfl

/-! ## The copy's closures agree with the derived instances -/

/-- `deq` and `inst` give the same answer on every pair of `xs`. -/
def agreeOn {α : Type} (deq inst : DecidableEq α) (xs : List α) : Bool :=
  xs.all fun a => xs.all fun b => @decide (a = b) (deq a b) == @decide (a = b) (inst a b)

-- every constructor: 7 fact symbols, 8 action symbols
#guard (factSyms registry).length == 7
#guard agreeOn (α := Fact) (enumBoxedFA FA).deqFact instDecidableEqFact (factSyms registry)
#guard (actionSyms registry).length == 8
#guard agreeOn (α := Action) (enumBoxedFA FA).deqAction instDecidableEqAction
  (actionSyms registry)

/-! ## The search runs over the copy -/

open Lean Meta in
/--
info: Tamalean.Engine.numberedSig (Tamalean.Spec.Model.sig Tamalean.Examples.Minimal.MinimalPSK.theories (Tamalean.Engine.enumBoxedFA Tamalean.Examples.Minimal.MinimalPSK.FA)) Tamalean.Examples.Minimal.MinimalPSK.symbols
-/
#guard_msgs in
run_meta do
  let e ← SearchCompiled.boxSymbols (mkConst ``protocolSig)
  logInfo m!"{toString e}"

/-! ## `certify`'s plan -/

open Tamalean.Engine.Refutation.Interactive in
set_option tamalean.certifyStats true in
/--
info: certify: plan of 21 nodes, 6 leaves, all by a reflected closer: clashEquation ×1, openContra ×1, syntactic ×2, freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 5, solveAction 3, decomposeFormula 2, freshUnique 2, nodeEq 2, chainUnique 1, kuImplicit 1, openExistsFormula 1, solvePremise 1; 4 substitute steps right after a source case or table entry; 7 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example :
    model.Holds (tamarinFormula
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify

end Tamalean.Test.Frontend.SymbolEquality
