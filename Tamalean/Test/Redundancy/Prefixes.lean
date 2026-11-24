module

public import Tamalean.Test.Tactics.TraceInduction
public import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Test.Tactics.TraceInduction
meta import Tamalean.Test.Spthy.DHExponent

/-!
# Prefixes of a trace: what they keep

What survives cutting a trace down to a prefix (`Tamalean/Core/NonRedundant/Prefixes.lean`), each
fact decided by the kernel, on the manual's `InductionExample` (`spthy/induction_example.spthy`):

* **restrictions that hold on every prefix** (`NNFFormula.safeIn`): "a value starts once", whose
  universals are guarded; "every loop is preceded by a start", whose witness lies before the loop;
  not "every loop is followed by an end", whose witness may lie past a prefix's end;
* **existentials whose witness on a prefix lies in it** (`NNFFormula.exGuardedIn`): those of
  `AlwaysStarts`; not an existential time point no action guards;
* **the criteria the frontend declares keep prefixes**: instance search finds the package's
  instance once the model's `HasRedundancyCriteria` instance is unfolded, with the package's
  arguments at the types its binders state (`findCertificate`), for the built-in criteria
  (`Builtin.criteria`), of a model without theory symbols and of a model over Diffie–Hellman.
-/

@[expose] public section

namespace Tamalean.Test.Redundancy.Prefixes

open Tamalean.Core
open Tamalean.Test.Tactics.TraceInduction.InductionExample

/-! ## Restrictions that hold on every prefix -/

example : (startsOnce.toNNF true).safeIn [] = true := by decide +kernel

/-- Every loop is preceded by a start: the witness lies before the loop. -/
abbrev startsBefore : TraceFormula protocolSig :=
  tamarinFormula All x #i. Loop(x) @ #i ==> Ex #j. Start(x) @ #j & #j < #i

/-- Every loop is followed by an end: on a prefix the end may be missing. -/
abbrev endsAfter : TraceFormula protocolSig :=
  tamarinFormula All x #i. Loop(x) @ #i ==> Ex #j. End(x) @ #j & #i < #j

example : (startsBefore.toNNF true).safeIn [] = true := by decide +kernel
example : (endsAfter.toNNF true).safeIn [] = false := by decide +kernel

/-! ## Existentials whose witness on a prefix lies in it -/

example : (alwaysStartsFormula.toNNF true).exGuardedIn [] = true := by decide +kernel

/-- An existential time point no action guards. -/
abbrev unguardedWitness : TraceFormula protocolSig :=
  tamarinFormula All x #i. Loop(x) @ #i ==> Ex #j. #i < #j

example : (unguardedWitness.toNNF true).exGuardedIn [] = false := by decide +kernel

/-! ## The criteria the frontend declares keep prefixes -/

open Lean Meta Elab Tactic in
/-- Close `PrefixClosed R`, `R` a model's criteria, by instance search on the package the model's
`HasRedundancyCriteria` instance names, with its arguments at the types the package's binders
state (`findCertificate`). -/
elab "prefix_closed" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some R ← unfoldProjInst? ty.appArg! | throwError "not the criteria of a model"
  let some inst ← Tamalean.Core.Refutation.Checker.findCertificate
      ``RedundancyCriteria.PrefixClosed R (fuel := 0)
    | throwError "no instance of `RedundancyCriteria.PrefixClosed` for{indentExpr R}"
  g.assign inst

example : (HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Tactics.TraceInduction.InductionExample.registry)).PrefixClosed := by
  prefix_closed

example : (HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Spthy.DHExponent.registry)).PrefixClosed := by
  prefix_closed

/-! ## Axioms -/

/--
info: 'Tamalean.Core.NNFFormula.evalT_take_of_safeIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NNFFormula.evalT_take_of_safeIn

end Tamalean.Test.Redundancy.Prefixes
