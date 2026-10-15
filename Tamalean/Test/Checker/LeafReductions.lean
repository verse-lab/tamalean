import Tamalean.Core.Proof.Checker.LeafPlanCheckerSound
import Tamalean.Examples.Minimal.MinimalPSK
import Tamalean.Test.Checker.OpenEquality

/-!
# The reductions for a leaf that is not yet a trace: regression examples

Regression examples for the reductions of the plan checker
(`Tamalean/Engine/Proof/Checker/RefutationChecker.lean`) that a leaf of a failed search needs
before it is a trace, each on small contexts: where the checker accepts it, with its cases, and
where it must refuse.

* `producerAt`: the producer of a fact at a named slot, where `producer` takes the frontmost
  occurrence of the fact;
* `splitNotBefore`: the case split of a negated ordering;
* `decomposeTermEq` on an equation one side of which is no application as recorded: it is read
  after the context's definitions are substituted.

The searches that need them are in `Tamalean/Test/Search/LeafMoves.lean`.
-/

namespace Tamalean.Test.Checker.LeafReductions

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-! ## The producer of a fact at a slot -/

section ProducerAt

variable {Sig : GProtocolSignature}

/-- `In(m)` is in the state at `#0` and at `#3`: `producer` asks for the producer of the
frontmost occurrence, at `#0`, and `producerAt` for the one at the slot it names. -/
example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩, .factInState F ⟨3⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkReduction registry [] ctx (.producerAt F ⟨3⟩) =
      some [[.ltIdx ⟨4⟩ ⟨3⟩, .node ⟨4⟩ ⟨AttackerRules.isend Sig, [t]⟩,
        .observed (.K t) ⟨4⟩, .observed (.KU t) ⟨5⟩, .ltIdx ⟨5⟩ ⟨4⟩,
        .factInState F ⟨0⟩, .factInState F ⟨3⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩, .factInState F ⟨3⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkReduction registry [] ctx (.producer F) =
      some [[.ltIdx ⟨4⟩ ⟨0⟩, .node ⟨4⟩ ⟨AttackerRules.isend Sig, [t]⟩,
        .observed (.K t) ⟨4⟩, .observed (.KU t) ⟨5⟩, .ltIdx ⟨5⟩ ⟨4⟩,
        .factInState F ⟨0⟩, .factInState F ⟨3⟩]] := by
  rfl

/-- At the frontmost occurrence the two are one reduction. -/
example (registry : GRuleRegistry Sig) (F : GFactPattern Sig) (s : TimeMetaId)
    (rest : Ctx Sig) :
    checkReduction registry [] (.factInState F s :: rest) (.producerAt F s) =
      checkReduction registry [] (.factInState F s :: rest) (.producer F) := by
  rcases Ctx.expand_eq_flatMap_or (.factInState F s :: rest) with h | h <;>
    simp [checkReduction, checkReductionFrom, checkProducerAtReduction, checkProducerReduction,
      consumedSlot?, h,
      List.flatMap_cons, Constraint.expandOne]

/-- It is refused at a slot where the context does not place the fact. -/
example :
    let F : GFactPattern Sig := .In (.concrete (.const "m"))
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkReduction registry [] [.factInState F ⟨0⟩, .premiseAt F ⟨3⟩] (.producerAt F ⟨3⟩) =
      none := by
  rfl

end ProducerAt

/-! ## A negated ordering -/

section NotBefore

open Tamalean.Test.Checker.OpenEquality (sig freeReg)

private def lt (a b : Nat) : Constraint sig := Constraint.ltIdx ⟨a⟩ ⟨b⟩
private def nlt (a b : Nat) : Constraint sig := .formula (.atom false (.tLt ⟨a⟩ ⟨b⟩))
private def eq (a b : Nat) : Constraint sig := .formula (.atom true (.tEq ⟨a⟩ ⟨b⟩))
private def ne (a b : Nat) : Constraint sig := .formula (.atom false (.tEq ⟨a⟩ ⟨b⟩))

/-- `¬(#0 < #1)`: `#0 = #1`, or `#1 < #0`. -/
example : checkReduction freeReg [] [nlt 0 1] (.splitNotBefore ⟨0⟩ ⟨1⟩) =
    some [[eq 0 1, nlt 0 1], [lt 1 0, nlt 0 1]] := by decide

/-- The equality is recorded with its lesser slot first, as every slot equation is. -/
example : checkReduction freeReg [] [nlt 1 0] (.splitNotBefore ⟨1⟩ ⟨0⟩) =
    some [[eq 0 1, nlt 1 0], [lt 0 1, nlt 1 0]] := by decide

/-- It is refused without the negated ordering: for the ordering the other way round, and for
the ordering itself. -/
example : checkReduction freeReg [] [nlt 1 0] (.splitNotBefore ⟨0⟩ ⟨1⟩) = none := by decide

example : checkReduction freeReg [] [lt 0 1] (.splitNotBefore ⟨0⟩ ⟨1⟩) = none := by decide

/-- Two slots with no order left: neither before the other, and not equal.  No closer reads
that off the three atoms; after the split of one negated ordering both cases close, the first
on the negated equality and the second on the other negated ordering. -/
def noOrderCtx : Ctx sig := [nlt 0 1, nlt 1 0, ne 0 1]

example : checkCloserT freeReg noOrderCtx .contra = false := by decide

example : checkPlan freeReg [] noOrderCtx (.reduce (.splitNotBefore ⟨0⟩ ⟨1⟩) []) = true := by
  decide

/-- With the negated equality the other way round, the first case is closed at the leaf, by the
closer that reads the classes of the slots. -/
example : checkPlan freeReg [] [nlt 0 1, nlt 1 0, ne 1 0]
    (.reduce (.splitNotBefore ⟨0⟩ ⟨1⟩) [.close .contra]) = true := by decide

end NotBefore

/-! ## An equation on its substituted sides -/

section Resolved

open Tamalean.Test.Checker.OpenEquality (sig freeReg acReg)

private abbrev P := sig.GTermPattern
private def mv (i : Nat) : P := .metaVar ⟨i⟩
private def g : P := .concrete (.const "g")
private def pr (s t : P) : P := .func .pair [s, t]
private def un (s t : P) : P := .func .mun [s, t]

/-- `?1 = <?0, g>`, and then `?1 = <<?0, g>, g>`.  The first defines `?1`, so the second is no
definition, and as it is recorded it has nothing to decompose.  With the definition
substituted it is `<?0, g> = <<?0, g>, g>`, an equation between two pairs. -/
def twiceDefined : Ctx sig :=
  [Constraint.eqTerm (mv 1) (pr (pr (mv 0) g) g), Constraint.eqTerm (mv 1) (pr (mv 0) g)]

example : checkReduction freeReg [] twiceDefined (.decomposeTermEq (mv 1) (pr (pr (mv 0) g) g)) =
    some [[Constraint.eqTerm (mv 0) (pr (mv 0) g), Constraint.eqTerm g g] ++ twiceDefined] := by
  decide

/-- Neither side of the first component's equation, `?0 = <?0, g>`, has a solution: the occurs
check closes the branch, which no closer does before the decomposition. -/
example : checkCloserT freeReg twiceDefined .contra = false := by decide

example : checkPlan freeReg [] twiceDefined
    (.reduce (.decomposeTermEq (mv 1) (pr (pr (mv 0) g) g)) [.close .contra]) = true := by decide

/-- The equation may be named in either orientation. -/
example : (checkReduction freeReg [] twiceDefined
    (.decomposeTermEq (pr (pr (mv 0) g) g) (mv 1))).isSome = true := by decide

/-- `?2 = ?1`, and then `?2 = <g, g>`: the second is no definition of `?2`, which has one, nor
of `?1`, which it does not mention.  With the definition substituted it is `?1 = <g, g>`, which
is added, and which the definitions then read: `?2` is `<g, g>`. -/
def aliased : Ctx sig := [Constraint.eqTerm (mv 2) (pr g g), Constraint.eqTerm (mv 2) (mv 1)]

example : resolveN (ctxDefs freeReg.theory aliased) 3 (mv 2) = mv 1 := by decide

example : checkReduction freeReg [] aliased (.decomposeTermEq (mv 2) (pr g g)) =
    some [Constraint.eqTerm (mv 1) (pr g g) :: aliased] := by decide

example : resolveN (ctxDefs freeReg.theory (Constraint.eqTerm (mv 1) (pr g g) :: aliased)) 3
    (mv 2) = pr g g := by decide

/-- An equation the context records between two applications is decomposed as it stands, as
before. -/
example : checkReduction freeReg []
      [Constraint.eqTerm (pr (mv 0) g) (pr g (mv 1)), Constraint.eqTerm (mv 0) (mv 1)]
      (.decomposeTermEq (pr (mv 0) g) (pr g (mv 1))) =
    some [[Constraint.eqTerm (mv 0) g, Constraint.eqTerm g (mv 1),
      Constraint.eqTerm (pr (mv 0) g) (pr g (mv 1)), Constraint.eqTerm (mv 0) (mv 1)]] := by
  decide

/-- It is refused for an equation the context does not have; for substituted sides with two
symbols; and for two applications of a symbol at which the theory does not normalize
argument-wise: `g ∪ ?0 = ?0 ∪ g` holds for every `?0` under the AC carrier. -/
example : checkReduction freeReg [] twiceDefined (.decomposeTermEq (mv 1) (pr g g)) = none := by
  decide

example : checkReduction freeReg []
    [Constraint.eqTerm (mv 1) (un g g), Constraint.eqTerm (mv 1) (pr g g)]
    (.decomposeTermEq (mv 1) (un g g)) = none := by decide

example : checkReduction acReg []
    [Constraint.eqTerm (mv 1) (un (mv 0) g), Constraint.eqTerm (mv 1) (un g (mv 0))]
    (.decomposeTermEq (mv 1) (un (mv 0) g)) = none := by decide

/-- Under the free theory the same equation is decomposed. -/
example : (checkReduction freeReg []
    [Constraint.eqTerm (mv 1) (un (mv 0) g), Constraint.eqTerm (mv 1) (un g (mv 0))]
    (.decomposeTermEq (mv 1) (un (mv 0) g))).isSome = true := by decide

end Resolved

/-! ## Axioms

The soundness of the reductions above, and of the two checkers that dispatch to them. -/

/--
info: 'Tamalean.Core.Refutation.Checker.producerAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms producerAt_sound

/--
info: 'Tamalean.Core.Refutation.Checker.splitNotBefore_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms splitNotBefore_sound

/--
info: 'Tamalean.Core.Refutation.Checker.decomposeTermEq_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decomposeTermEq_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkLeafPlan_sound_all

/--
info: 'Tamalean.Core.Refutation.Checker.checkReductionR_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkReductionR_step

end Tamalean.Test.Checker.LeafReductions
