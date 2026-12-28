module

public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Metatheory.Proof.Leaves.Lemmas
public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Test.Checker.OpenEquality
meta import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
meta import Tamalean.Metatheory.Proof.Leaves.Lemmas
meta import Tamalean.Engine.Search.RefutationSearch
meta import Tamalean.Engine.Tactics.LeafAutomation
meta import Tamalean.Test.Checker.OpenEquality
import Tamalean.Metatheory.NonRedundant.TraceSurgery
import Tamalean.Engine.Search.PlanEncoding
import Tamalean.Metatheory
meta import Tamalean.Metatheory.NonRedundant.TraceSurgery
meta import Tamalean.Engine.Search.PlanEncoding
meta import Tamalean.Metatheory

/-!
# The closers on time points: regression examples

Regression examples for `Tamalean/Engine/Proof/Constraints/SlotClasses.lean` and
`TimeGuard.lean`, on the signature of `Tamalean/Test/Checker/OpenEquality.lean`: the classes of the
slots a context's equalities identify, and the closers on time points that read them, alone and
through the search's leaf closer; and the instance of a universal, whose time equality guard the
classes refute.  The kernel evaluates these closers as reflected closers: `rclose` closes a leaf
they close, and Lean's context the one no closer closes, where `omega` decides its time points
(the last section).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.SlotClasses

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

open Tamalean.Test.Checker.OpenEquality (sig freeReg)

private def lt (a b : Nat) : Constraint sig := Constraint.ltIdx ⟨a⟩ ⟨b⟩

private def eq (a b : Nat) : Constraint sig := .formula (.atom true (.tEq ⟨a⟩ ⟨b⟩))

/-! ## The classes -/

/-- `#1 = #2`, `#3 = #4`, then `#2 = #3`: one class, whose least slot is `#1`. -/
example :
    (List.range 6).map (classRep (slotClasses [eq 2 3, eq 3 4, eq 1 2])) = [0, 1, 1, 1, 1, 5] := by
  decide

/-- The orderings are taken between classes. -/
example : classOrderings [lt 4 0, eq 2 3, eq 3 4, eq 1 2, lt 5 3] = [(1, 0), (5, 1)] := by decide

/-! ## A cycle of orderings -/

/-- `#0 < #1`, `#1 < #2`, `#2 = #0`: a cycle through an equality. -/
def cycleCtx : Ctx sig := [lt 0 1, lt 1 2, eq 2 0]

example : cyclicOrder cycleCtx = true := by decide

/-- The plan checker's closer closes it, and no other disjunct of it does. -/
example : checkCloserT freeReg cycleCtx .contra = true := by decide

example : orderClash cycleCtx = false := by decide

/-- A chain, with an equality that closes no cycle. -/
example : cyclicOrder [lt 0 1, lt 1 2, lt 0 2, eq 3 0] = false := by decide

/-- A diamond. -/
example : cyclicOrder [lt 0 1, lt 0 2, lt 1 3, lt 2 3] = false := by decide

example : checkCloserT freeReg [lt 0 1, lt 0 2, lt 1 3, lt 2 3] .contra = false := by decide

/-- A slot before itself, as it stands and through an equality. -/
example : cyclicOrder [lt 0 0] = true := by decide

example : cyclicOrder [lt 0 1, eq 1 0] = true := by decide

/-- The equalities are followed transitively, and in either orientation: `#3 < #0` with
`#0 = #5 = #7 = #3`. -/
example : cyclicOrder [lt 3 0, eq 0 5, eq 7 5, eq 7 3] = true := by decide

/-- Without the middle equality the two classes are apart. -/
example : cyclicOrder [lt 3 0, eq 0 5, eq 7 3] = false := by decide

/-- A cycle with an ordering before it and one after it. -/
example : cyclicOrder [lt 9 0, lt 0 1, lt 1 2, lt 2 0, lt 2 8] = true := by decide

/-- The orderings after a cycle are left with it, and an ordering before it is dropped. -/
example :
    cycleCore 5 [(9, 0), (0, 1), (1, 2), (2, 0), (2, 8)] = [(0, 1), (1, 2), (2, 0), (2, 8)] := by
  decide

example : cyclicOrder ([] : Ctx sig) = false := by decide

/-! ## A negated equality inside one class -/

private def ne (a b : Nat) : Constraint sig := .formula (.atom false (.tEq ⟨a⟩ ⟨b⟩))

/-- `¬(#0 = #2)` with `#0 = #1` and `#1 = #2`: the equalities identify the two slots. -/
def sameClassCtx : Ctx sig := [ne 0 2, eq 0 1, eq 1 2]

example : slotEqClash sameClassCtx = true := by decide

/-- The plan checker's closer closes it.  The syntactic closer does not: it compares the
negated atom with the atoms of the context as they stand. -/
example : checkCloserT freeReg sameClassCtx .contra = true := by decide

example : checkCloserF true sameClassCtx .contra = false := by decide

/-- Nor does it see one equality in the other orientation. -/
example : checkCloserF true [ne 2 0, eq 0 2] .contra = false := by decide

example : slotEqClash [ne 2 0, eq 0 2] = true := by decide

/-- A slot is in its own class. -/
example : slotEqClash [ne 0 0] = true := by decide

/-- One equality short, the two slots are apart. -/
example : slotEqClash [ne 0 2, eq 0 1] = false := by decide

example : checkCloserT freeReg [ne 0 2, eq 0 1] .contra = false := by decide

/-- An ordering between the slots identifies nothing. -/
example : slotEqClash [ne 0 1, lt 0 1] = false := by decide

/-! ## What the other closers on time points read

A negated ordering is refuted through the classes too: the ordering of `TimeGuard.lean`
(`before`) follows the context's equalities, in either orientation. -/

/-- `¬(#0 < #1)` with `#2 < #3`, `#0 = #2` and `#1 = #3`. -/
example :
    orderClash [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), lt 2 3, eq 0 2, eq 1 3] = true := by
  decide

/-! ## A slot between two adjacent ones

A statement that no step lies between two slots (`Constraint.adjacent`) is no ordering atom: a
slot the context places strictly between two adjacent ones is no cycle of orderings.  The
ordering of `TimeGuard.lean` reads it (`before`: `#5` is at or before `#0`, so `#0` is before
itself), and the adjacency closer closes the branch (`adjacentClash`). -/

/-- `#0 < #5 < #1`, with no step between `#0` and `#1`. -/
def betweenCtx : Ctx sig := [lt 0 5, lt 5 1, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩]

example : cyclicOrder betweenCtx = false := by decide

example : before betweenCtx ⟨0⟩ ⟨0⟩ = true := by decide

example : adjacentClash betweenCtx = true := by decide

example : checkCloserT freeReg betweenCtx .contra = true := by decide

/-- A plan could close that branch before, by naming the instance of the adjacency at the
slot in between, whose two disjuncts the context refutes (`instantiate`).  The search proposes
no such instance: the adjacency has no action and no equation for it to match. -/
example :
    checkReduction freeReg betweenCtx
      (.instantiate (.allT ⟨9⟩ (.or (.atom false (.tLt ⟨0⟩ ⟨9⟩)) (.atom false (.tLt ⟨9⟩ ⟨1⟩)))) []
      [(⟨9⟩, ⟨5⟩)]) = some [] := by decide

/-- The slot in between may be reached through an equality, or through a chain. -/
example :
    adjacentClash [lt 0 5, eq 5 6, lt 6 1, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] = true := by decide

example :
    adjacentClash [lt 0 4, lt 4 5, lt 5 1, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] = true := by decide

/-- A slot after `#0`, or before `#1`, is not between them: with nothing between `#0` and `#1`
it is at or after `#1`, or at or before `#0`. -/
example : adjacentClash [lt 0 5, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] = false := by decide

example : adjacentClash [lt 5 1, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] = false := by decide

example :
    checkCloserT freeReg [lt 0 5, lt 4 1, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] .contra = false := by
  decide

/-- **Not read**: the adjacency's own slots reached through an equality only.  `#2 < #5 < #3`
with `#0 = #2` and `#1 = #3` has no trace, and the closer does not see it. -/
example :
    adjacentClash [lt 2 5, lt 5 3, eq 0 2, eq 1 3, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] = false := by
  decide

/-! ## What `instantiate` reads of the classes

The reduction that instantiates a universal drops the disjuncts the context refutes
(`refutedIn`).  It refutes a negated slot equality where the context's equalities make the two
slots one class (`sameSlot`), as Tamarin, which substitutes them into one slot; it does not
refute an ordering between two slots of one class.  Such a disjunct stays in the instance, and
the closers above read it once it is an atom of the context. -/

example :
    refutedIn freeReg [] 1 [eq 2 0] (.atom false (.tEq ⟨0⟩ ⟨2⟩)) = true := by decide

/-- Two equalities make `#0` and `#2` one class.  The reduction used to refute the negated
equality by one equality of the context only. -/
example :
    refutedIn freeReg [] 1 [eq 0 1, eq 1 2] (.atom false (.tEq ⟨0⟩ ⟨2⟩)) = true := by decide

/-- One equality short, the two slots are apart. -/
example :
    refutedIn freeReg [] 1 [eq 0 1] (.atom false (.tEq ⟨0⟩ ⟨2⟩)) = false := by decide

example : refutedIn freeReg [] 1 [eq 0 1] (.atom true (.tLt ⟨0⟩ ⟨1⟩)) = false := by decide

/-- `Run(g)`, the action the universal below is guarded by. -/
private def runG : GActionPattern sig := .ProtoAction .run [.const "g"]

/-- `∀#9. (¬Run(g) @ #9 ∨ ¬(#9 = #1)) ∨ ⊥`, the negation normal form of Tamarin's
`All #x. Run(g) @ #x & #x = #1 ==> F`: an action guard, and an equation guard between two slots
on the antecedent's side (`Search.guardedOf`). -/
def chainUniversal : NNFFormula sig :=
  .allT ⟨9⟩ (.or (.or (.atom false (.action runG ⟨9⟩)) (.atom false (.tEq ⟨9⟩ ⟨1⟩))) .ff)

/-- The equality is a guard, whose instance the search's test of a useful instance asks the
checker to refute. -/
example : (Search.guardedOf chainUniversal).map (·.eqs) = some [.tEq ⟨9⟩ ⟨1⟩] := by decide

/-- **A time equality guard refuted through a chain of equalities**: `#1 = #2`, `#2 = #3`, and
`Run(g)` observed at `#3`.  The instance at `#9 ↦ #3` has the guard `Run(g) @ #3`, which the
observation refutes, the guard `#3 = #1`, which the two equalities refute, and `⊥`: no disjunct
is left, and the branch closes.  The reduction used to keep `¬(#3 = #1)`, and the search found
the instance of no use, since a guard was left; but a trace gives the three slots one time
point, where the universal is false. -/
def chainCtx : Ctx sig := [.formula chainUniversal, eq 1 2, eq 2 3, .observed runG ⟨3⟩]

example :
    checkReduction freeReg chainCtx (.instantiate chainUniversal [] [(⟨9⟩, ⟨3⟩)]) =
      some [] := by
  decide

/-- One equality short, the instance keeps the guard `¬(#1 = #3)`. -/
example :
    checkReduction freeReg (chainCtx.erase (eq 2 3))
      (.instantiate chainUniversal [] [(⟨9⟩, ⟨3⟩)]) =
      some [.formula (.atom false (.tEq ⟨1⟩ ⟨3⟩)) :: chainCtx.erase (eq 2 3)] := by
  decide

/-- The move is the instance of `φ` at `σ`/`ρ`. -/
private def isInstance (φ : NNFFormula sig) (σ : Bindings sig)
    (ρ : List (TimeMetaId × TimeMetaId)) : Option (Reduction sig) → Bool
  | some (.instantiate φ' σ' ρ') => decide (φ' = φ ∧ σ' = σ ∧ ρ' = ρ)
  | _ => false

/-- The search takes that instance (`saturationMove?`, whose test of a useful instance asks the
checker to refute every equation guard); one equality short, it takes none, since the guard is
left. -/
example :
    isInstance chainUniversal [] [(⟨9⟩, ⟨3⟩)] (Search.saturationMove? freeReg chainCtx {}) =
      true := by
  decide

example : (Search.saturationMove? freeReg (chainCtx.erase (eq 2 3)) {}).isNone = true := by
  decide

/-! ## The leaves, closed

A leaf the closers on time points close is closed by them (`rclose`): the cycle (`cyclicOrder`),
the class with a disequality (`slotEqClash`), the slot between adjacent ones (`adjacentClash`).
The last leaf no closer closes: no step lies between `#0` and `#1`, and `#5` lies between `#2`
and `#3`, which equations of slots identify with `#0` and `#1`; the adjacency closer reads the
orderings that name the adjacency's slots as they stand (`adjacentClash`), and none does.
Lean's context closes it: its time points are `Nat`s, an adjacency is `b ≤ a + 1`, and `omega`
decides them (`grind_leaf`). -/

example (dt : GDetailedTrace sig) : CtxRealized freeReg dt cycleCtx → False := by rclose

example (dt : GDetailedTrace sig) : CtxRealized freeReg dt sameClassCtx → False := by rclose

example (dt : GDetailedTrace sig) : CtxRealized freeReg dt betweenCtx → False := by rclose

example (dt : GDetailedTrace sig) :
    CtxRealized freeReg dt [lt 2 5, lt 5 3, eq 0 2, eq 1 3, Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩] →
      False := by
  grind_leaf

/-! ## Soundness

A context the closers judge closed has no realization; the kernel evaluates the test. -/

example (dt : GDetailedTrace sig) : CtxRealized freeReg dt cycleCtx → False :=
  cyclicOrder_sound freeReg cycleCtx (by decide)

example (dt : GDetailedTrace sig) : CtxRealized freeReg dt sameClassCtx → False :=
  slotEqClash_sound freeReg sameClassCtx (by decide)

example (dt : GDetailedTrace sig) : CtxRealized freeReg dt betweenCtx → False :=
  adjacentClash_sound freeReg betweenCtx (by decide)

end Tamalean.Test.Checker.SlotClasses
