module

public import Tamalean.Test.Tactics.TraceInduction
meta import Tamalean.Test.Tactics.TraceInduction

/-!
# Tamarin's induction: the step cases

The step cases of Tamarin's induction (`Tamalean/Engine/Search/InductionStep.lean`) on the
manual's `InductionExample` (`spthy/induction_example.spthy`), each fact decided by the kernel:

* **what the induction takes** (`casesReady`): `AlwaysStarts`, and a conjunction with `⊤`, whose
  conjunct has no action but holds on the empty trace; not a lemma that fails on the empty trace,
  where the induction starts (the base case), nor one with an existential time point no action
  guards (a witness on a prefix may lie past it);
* **the step case** of `AlwaysStarts`: its seed, the hypothesis, `∀x #i. ¬(#i < L) ∨ ¬Loop(x) @ #i ∨
  ∃#j. #j < L ∧ Start(x) @ #j`, and `last L`, with `L` above the seed's slots; under a
  restriction that does not hold on every prefix ("every loop is followed by an end"), the
  hypothesis is the lemma under it, and under one that does ("a value starts once"), the lemma;
* the entry theorems rest on the standard axioms only.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.InductionStep

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Induction Tamalean.Engine.Refutation.Induction
open Tamalean.Test.Tactics.TraceInduction.InductionExample

/-! ## What the induction takes -/

example : casesReady [] alwaysStartsFormula = true := by decide +kernel

/-- A conjunct without an action, `⊤`, holds on the empty trace: the base case takes it. -/
example : casesReady [] (.and alwaysStartsFormula .tt) = true := by decide +kernel

/-- No action in the antecedent, `∀x. x = x ⇒ ∃#j. Start(x) @ #j`: on the empty trace the lemma
fails, and the base case refuses it.  (The frontend refuses it as unguarded; it is written out
here.) -/
abbrev failsOnEmpty : TraceFormula protocolSig :=
  .allM .msg ⟨0⟩ (.imp (.mEq (.metaVar ⟨0⟩) (.metaVar ⟨0⟩))
    (.exT ⟨1⟩ (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨1⟩)))

example : casesReady [] failsOnEmpty = false := by decide +kernel

/-- The base case is a sufficient check: `∀#i. ∃#j. #i < #j` holds on the empty trace, time points
ranging over the naturals, but no atom of it is true at every valuation (Tamarin refuses it as
unguarded). -/
example : holdsOnEmpty ((TraceFormula.allT (Sig := protocolSig) ⟨0⟩
    (.exT ⟨1⟩ (.tLt ⟨0⟩ ⟨1⟩))).toNNF true) = false := by decide +kernel

/-- An existential time point no action guards: the witness of a prefix may lie past its end.  `All x #i. Loop(x) @ #i ==> Ex #j. #i < #j`,
written with the constructors, since `tamarinFormula` rejects it as unguarded, as Tamarin does. -/
abbrev unguardedWitness : TraceFormula protocolSig :=
  .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Loop [.metaVar ⟨0⟩]) ⟨0⟩)
    (.exT ⟨1⟩ (.tLt ⟨0⟩ ⟨1⟩))))

example : casesReady [] unguardedWitness = false := by decide +kernel

/-- Every loop is followed by an end: a restriction that does not hold on every prefix
(`Test/Redundancy/Prefixes.lean`). -/
abbrev endsAfter : TraceFormula protocolSig :=
  tamarinFormula All x #i. Loop(x) @ #i ==> Ex #j. End(x) @ #j & #i < #j

/-! ## The step case -/

/-- One conjunct, one step case. -/
example : (stepCases [] alwaysStartsFormula).length = 1 := by decide +kernel

/-- The step case ends with the last position, at the slot above its seed's. -/
example : (stepCases [] alwaysStartsFormula).map (·.getLast?) =
    [some (.last (lastSlot [] alwaysStartsFormula))] := by decide +kernel

/-- The hypothesis: the lemma on the positions before `L`, one block of universals with its
guard atom in front, and an existential block with its own. -/
example : hypothesisIn [] alwaysStartsFormula alwaysStartsFormula =
    relativize (lastSlot [] alwaysStartsFormula)
      (hypothesisBody (ctxTermCeil (caseSeed [] alwaysStartsFormula))
        ((lastSlot [] alwaysStartsFormula).val + 1) [] alwaysStartsFormula) := rfl

/-- The shape of `AlwaysStarts`' hypothesis: `∀x #i. ¬(#i < L) ∨ ¬Loop(x) @ #i ∨
∃#j. #j < L ∧ Start(x) @ #j`. -/
def hypothesisShape (L : TimeMetaId) : NNFFormula protocolSig → Bool
  | .allM .msg x (.allT i (.or (.atom false (.tLt i' L'))
      (.or (.atom false (.action (.ProtoAction .Loop [.metaVar x']) i''))
        (.exT j (.and (.atom true (.tLt j' L''))
          (.atom true (.action (.ProtoAction .Start [.metaVar x'']) j''))))))) =>
      i == i' && i == i'' && L == L' && L == L'' && x == x' && x == x'' && j == j' && j == j''
  | _ => false

example : hypothesisShape (lastSlot [] alwaysStartsFormula)
    (hypothesisIn [] alwaysStartsFormula alwaysStartsFormula) = true := by decide +kernel

/-- A restriction that is not safe is part of the hypothesis, and a formula of the step case. -/
example : casesReady [endsAfter] alwaysStartsFormula = true := by decide +kernel
example : underOthers [endsAfter] alwaysStartsFormula = .imp endsAfter alwaysStartsFormula := rfl
example : underOthers [startsOnce] alwaysStartsFormula = alwaysStartsFormula := by decide +kernel

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holdsNonRedundant_of_stepCases

/--
info: 'Tamalean.Metatheory.Refutation.Induction.holds_of_stepCases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms holds_of_stepCases

end Tamalean.Test.Search.InductionStep
