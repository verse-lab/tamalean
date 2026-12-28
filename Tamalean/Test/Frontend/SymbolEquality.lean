module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Frontend: the search compares the generated symbols by compiled code

The frontend gives a model's signature the derived instances of its symbols, which the kernel
and every check read; the search runs over a copy whose equalities are compiled closures
(`enumBoxed`, `Tamalean/Engine/Syntax/EnumDecEq.lean`).  On MinimalPSK:

* the signature has the derived instances, and the copy is the signature to the kernel (`rfl`);
* the copy's closures agree with the derived instances on every pair of symbols (`#guard`
  evaluates both as compiled code does, the closures from the engine's precompiled library);
* the search tactics evaluate the search over the copy (`SearchCompiled.boxSymbols`);
* `certify` finds the plan it found before (pinned statistics).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.SymbolEquality

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Examples.Minimal.MinimalPSK

/-! ## The signature has the derived instances, and the copy is the signature -/

example : protocolSig.deqFun = instDecidableEqFun := rfl
example : protocolSig.deqFact = instDecidableEqFact := rfl
example : protocolSig.deqAction = instDecidableEqAction := rfl
example : enumBoxed protocolSig = protocolSig := rfl

/-! ## The copy's closures agree with the derived instances -/

/-- `deq` and `inst` give the same answer on every pair of `xs`. -/
def agreeOn {α : Type} (deq inst : DecidableEq α) (xs : List α) : Bool :=
  xs.all fun a => xs.all fun b => @decide (a = b) (deq a b) == @decide (a = b) (inst a b)

-- every constructor: 6 function symbols, 7 fact symbols, 8 action symbols
#guard protocolSig.funSymbols.length == 6
#guard agreeOn (enumBoxed protocolSig).deqFun instDecidableEqFun protocolSig.funSymbols
#guard (factSyms registry).length == 7
#guard agreeOn (α := Fact) (enumBoxed protocolSig).deqFact instDecidableEqFact
  (factSyms registry)
#guard (actionSyms registry).length == 8
#guard agreeOn (α := Action) (enumBoxed protocolSig).deqAction instDecidableEqAction
  (actionSyms registry)

/-! ## The search runs over the copy -/

open Lean Meta in
/--
info: Tamalean.Engine.enumBoxed Tamalean.Examples.Minimal.MinimalPSK.protocolSig Bool.true Bool.true Bool.true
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
