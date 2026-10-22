import Tamalean.Examples.Minimal
import Tamalean.Examples.DH
import Tamalean.Examples.Xor
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Core
import Tamalean.Test.DSL.Equalities
import Tamalean.Test.Spthy.SpthyReader
import Tamalean.Test.Spthy.DeepDestructors

/-!
# Time points guarded by equalities

Tamarin's guarded fragment (`formulaToGuarded`, `Theory/Constraint/System/Guarded.hs`) reads a
block of quantifiers of one kind at once, and guards a variable of the block by an action among
its guard's atoms, or by an equality among them whose other side has no variable of the block
that is still unguarded: the actions first, then the equalities once each, in order.  A variable
bound outside the block counts as guarded.  The bridges to non-redundant traces and to the full
attacker guard time points the same way (`NNFFormula.timeGuarded`, in `TraceFormula.bridgeableB`
and `TraceFormula.stuckInvariantB`), and so does the property DSL for a lemma's `All` prefix
(`checkGuarded`, through the same `remainingUnguarded`).

Each formula below was added as a lemma to `minimal.spthy` and checked with Tamarin 1.10.0's
wellformedness check; the bridges' verdicts on time points are Tamarin's:

| formula (on MinimalPSK)                                          | Tamarin | before | now |
|------------------------------------------------------------------|---------|--------|-----|
| `All A B s #i #j. Secret(A,B,s)@i & #j = #i ==> Honest(A)@j`     | accepts | no     | yes |
| `Ex A B s #i #j. Secret(A,B,s)@i & #j = #i & not Reveal(A)@j`    | accepts | no     | yes |
| `All A B s #i. Secret(A,B,s)@i ==> Ex #j. #j = #i & Honest(A)@j` | accepts | yes    | yes |
| `All A B s #i. Secret(A,B,s)@i ==> (All #j. #j = #i ==> Honest(A)@j)` | accepts | no | yes |
| `All A B s #i #j. #j = #i & Secret(A,B,s)@i ==> Honest(A)@j`     | accepts | no     | yes |
| `All A B s #i #j #k. Secret(A,B,s)@i & #j = #i & #k = #j ==> …`  | accepts | no     | yes |
| `All A B s #i #j #k. Secret(A,B,s)@i & #j = #k ==> Honest(A)@j`  | rejects | no     | no  |
| `All A B s #i #j. Secret(A,B,s)@i & #j < #i ==> Honest(A)@j`     | rejects | no     | no  |
| `All A B s #i #j #k. Secret(A,B,s)@i & #k = #j & #j = #i ==> …`  | rejects | no     | no  |
| `All A B s #i #j. Secret(A,B,s)@i & not (#j = #i) ==> …`         | rejects | no     | no  |
| `All A B s #i #j. Secret(A,B,s)@i & (#j = #i | #j < #i) ==> …`   | rejects | no     | no  |
| `Ex A B s #i #j #k. Secret(A,B,s)@i & #j = #k`                   | rejects | no     | no  |

The equalities are read once, in order, as Tamarin reads them: `#k = #j & #j = #i` leaves `#k`
unguarded, since `#j` is not guarded yet when `#k = #j` is read.  Lemmas of the accepted shapes
are proved by `certify`, through the bridge to non-redundant traces; the rejected ones are
refused by it, and the DSL rejects those it can write.  A false lemma of an accepted shape is
refuted by an attack, and an exists-trace lemma proved by a witness, whose check decides a time
point an equality guards (`TraceEval.posTimeGuards`), in any order of the quantifiers.
-/

namespace Tamalean.Test.Semantics.GuardedEqualities

open Tamalean.Core Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Secret(A, B, s) @ #i`, `Honest(A) @ #i` and `Reveal(A) @ #i`, with `A`, `B`, `s` the message
variables `0`, `1`, `2`. -/
private def secretAt (i : Nat) : TraceFormula S :=
  .action (.ProtoAction .Secret [mv 0, mv 1, mv 2]) ⟨i⟩
private def honestAt (i : Nat) : TraceFormula S := .action (.ProtoAction .Honest [mv 0]) ⟨i⟩
private def revealAt (i : Nat) : TraceFormula S := .action (.ProtoAction .Reveal [mv 0]) ⟨i⟩

/-- `All A B s #0 … #(n-1). body`, as the DSL writes a lemma's prefix. -/
private def allABs (n : Nat) (body : TraceFormula S) : TraceFormula S :=
  .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩
    ((List.range n).foldr (fun t φ => .allT ⟨t⟩ φ) body)))

/-! ## Accepted, as by Tamarin -/

/-- `secret_step_honest`: `#j` is guarded by its equality with `#i`, which `Secret` guards. -/
private def stepHonest : TraceFormula S :=
  tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j

example : stepHonest = allABs 2 (.imp (.and (secretAt 0) (.tEq ⟨1⟩ ⟨0⟩)) (honestAt 1)) := rfl
example : stepHonest.bridgeableB = true := by decide
example : stepHonest.stuckInvariantB = true := by decide

/-- No action guards `#j`: the check by actions alone (`negGuard`) does not guard it, the block's
guard does (`negBlockGuards`). -/
example : ((NNFFormula.or (.or (.atom false (.action (.ProtoAction .Secret [mv 0, mv 1, mv 2]) ⟨0⟩))
      (.atom false (.tEq ⟨1⟩ ⟨0⟩))) (.atom true (.action (.ProtoAction .Honest [mv 0]) ⟨1⟩)) :
      NNFFormula S).negGuard ⟨1⟩, (stepHonest.toNNF true).timeGuarded) = (false, true) := by
  decide

theorem secret_step_honest :
    tamarinProperty All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j := by
  certify

set_option maxHeartbeats 1000000 in
/-- An exists-trace lemma: `Ex A B s #i #j. Secret(A, B, s) @ #i & #j = #i & Honest(A) @ #j`. -/
theorem step_honest_exists : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.and (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.tEq ⟨1⟩ ⟨0⟩)) (.action (.ProtoAction .Honest [.metaVar ⟨0⟩]) ⟨1⟩))))))) := by
  certify

/-- Through the bridge, its witness becomes one the model's criteria keep. -/
example : ModuloTheory.SatNonRedundant registry
    (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.and (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.tEq ⟨1⟩ ⟨0⟩)) (.action (.ProtoAction .Honest [.metaVar ⟨0⟩]) ⟨1⟩))))))) :=
  (ModuloTheory.sat_iff_satNonRedundant (by decide)).mp step_honest_exists

/-- `Ex A B s #i #j. Secret(A, B, s) @ #i & #j = #i & not (Reveal(A) @ #j)`: a secret step that
logs no reveal of `A`, where only the equality guards `#j`.  It is bridgeable, so a witness over
every trace is one over the non-redundant traces. -/
private def stepUnrevealed : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
    (.and (.and (secretAt 0) (.tEq ⟨1⟩ ⟨0⟩)) (.neg (revealAt 1)))))))

example : stepUnrevealed.bridgeableB = true := by decide

example : ModuloTheory.Sat registry stepUnrevealed ↔
    ModuloTheory.SatNonRedundant registry stepUnrevealed :=
  ModuloTheory.sat_iff_satNonRedundant (by decide)

/-- `certify` finds its witness: the evaluator that checks a witness decides `∃ #j` from the
equality with `#i` (`TraceEval.posTimeGuards`). -/
theorem step_unrevealed_exists : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.and (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.tEq ⟨1⟩ ⟨0⟩)) (.neg (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨1⟩)))))))) := by
  certify

example : ModuloTheory.Sat registry stepUnrevealed := step_unrevealed_exists

/-- A time point bound further out counts as guarded: `#j`, guarded here by its action too. -/
theorem secret_honest_later :
    tamarinProperty
      All A B s #i. Secret(A, B, s) @ #i ==> Ex #j. #j = #i & Honest(A) @ #j := by
  certify

/-- The same with `#j` guarded by its equality with `#i`, bound further out, alone.  The search
opens the negated consequent's `#j`, equal to `#i`, and the leaf has `¬ Honest(A) @ #j` next to
the step at `#i`, which logs `Honest(A)`: `openContra` closes it, taking the two slots of one
class of the equalities for one time point (`sameSlot`), where Tamarin substitutes `#j` by `#i`. -/
example : (tamarinFormula
    All A B s #i. Secret(A, B, s) @ #i ==> (All #j. #j = #i ==> Honest(A) @ #j) :
    TraceFormula S).bridgeableB = true := by decide

theorem secret_honest_all_eq :
    tamarinProperty
      All A B s #i. Secret(A, B, s) @ #i ==> (All #j. #j = #i ==> Honest(A) @ #j) := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 4 nodes, 2 leaves, all closed in Lean's context, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: openExistsFormula 1, solveAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example :
    tamarinProperty
      All A B s #i. Secret(A, B, s) @ #i ==> (All #j. #j = #i ==> Honest(A) @ #j) := by
  certify

/-- The order of the guard's atoms does not matter between actions and equalities: the actions
are read first. -/
theorem secret_step_honest_eq_first :
    tamarinProperty All A B s #i #j. #j = #i & Secret(A, B, s) @ #i ==> Honest(A) @ #j := by
  certify

/-- A chain of equalities, in an order that reads each after the time point it rests on. -/
example : (tamarinFormula
    All A B s #i #j #k. Secret(A, B, s) @ #i & #j = #i & #k = #j ==> Honest(A) @ #k :
    TraceFormula S).bridgeableB = true := by decide

/-- Either side of an equality may be the guarded one. -/
example : (tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #i = #j ==> Honest(A) @ #j :
    TraceFormula S).bridgeableB = true := by decide

/-! ## Rejected, as by Tamarin -/

/-- `All A B s #i #j #k. Secret(A, B, s) @ #i & #j = #k ==> Honest(A) @ #j`: an equality between
two unguarded time points guards neither. -/
private def eqUnguarded : TraceFormula S :=
  allABs 3 (.imp (.and (secretAt 0) (.tEq ⟨1⟩ ⟨2⟩)) (honestAt 1))

/-- `All A B s #i #j. Secret(A, B, s) @ #i & #j < #i ==> Honest(A) @ #j`: an ordering is no
guard. -/
private def lessOnly : TraceFormula S :=
  allABs 2 (.imp (.and (secretAt 0) (.tLt ⟨1⟩ ⟨0⟩)) (honestAt 1))

/-- `#k = #j & #j = #i`: when `#k = #j` is read, neither side is guarded yet. -/
private def chainOutOfOrder : TraceFormula S :=
  allABs 3 (.imp (.and (.and (secretAt 0) (.tEq ⟨2⟩ ⟨1⟩)) (.tEq ⟨1⟩ ⟨0⟩)) (honestAt 2))

/-- A negated equality is no guard. -/
private def negatedEq : TraceFormula S :=
  allABs 2 (.imp (.and (secretAt 0) (.neg (.tEq ⟨1⟩ ⟨0⟩))) (honestAt 1))

/-- An equality under a disjunction is no guard. -/
private def eqInDisjunction : TraceFormula S :=
  allABs 2 (.imp (.and (secretAt 0) (.or (.tEq ⟨1⟩ ⟨0⟩) (.tLt ⟨1⟩ ⟨0⟩))) (honestAt 1))

/-- `Ex A B s #i #j #k. Secret(A, B, s) @ #i & #j = #k`. -/
private def exEqUnguarded : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩ (.exT ⟨2⟩
    (.and (secretAt 0) (.tEq ⟨1⟩ ⟨2⟩)))))))

example : [eqUnguarded, lessOnly, chainOutOfOrder, negatedEq, eqInDisjunction,
    exEqUnguarded].map (·.bridgeableB) = [false, false, false, false, false, false] := by decide

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula has a time point that no action or equality with a guarded time point
guards.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace
with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry eqUnguarded := by
  certify

/--
error: certify: this lemma is stated over every trace, and the bridge to non-redundant traces does
not apply to it: its formula has a time point that no action or equality with a guarded time point
guards.
`certify` works over non-redundant traces only.  Either state the lemma over them, as
`ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over every trace
with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry lessOnly := by
  certify

-- The DSL rejects them too, by the same rule.
/--
error: unguarded variable(s) #j, #k in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula
  All A B s #i #j #k. Secret(A, B, s) @ #i & #j = #k ==> Honest(A) @ #j

/--
error: unguarded variable(s) #k in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula
  All A B s #i #j #k. Secret(A, B, s) @ #i & #k = #j & #j = #i ==> Honest(A) @ #k

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_step_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_step_honest

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.step_honest_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_honest_exists

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.step_unrevealed_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_unrevealed_exists

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_honest_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_honest_later

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_step_honest_eq_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_step_honest_eq_first

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.secret_honest_all_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secret_honest_all_eq

/-! ## The DSL and the bridges agree on time points, on the corpus

The property DSL applies Tamarin's rule to a lemma's `All` prefix (`checkGuarded`), and the
`.spthy` reader reads files Tamarin accepts.  Every lemma that the examples, the DSL's tests and
the reader's tests state by name, over every trace or exists-trace, is time-guarded in the
bridges' sense.  (A lemma that mentions `KU` is still not bridgeable.) -/

/-- The formula of a statement `ModuloTheory.Holds registry φ` or `ModuloTheory.Sat registry φ`,
or their negations, looking through definitions. -/
private partial def statementFormula? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let e ← Lean.instantiateMVars e
  if e.hasLooseBVars then return none
  if e.isAppOfArity ``Not 1 then return ← statementFormula? e.appArg!
  if e.isAppOfArity ``ModuloTheory.Holds 4 || e.isAppOfArity ``ModuloTheory.Sat 4 then
    return some e.appArg!
  match ← Lean.Meta.unfoldDefinition? e with
  | some e' => statementFormula? e'
  | none => return none

open Lean Meta in
run_meta do
  let env ← getEnv
  let scope := [`Tamalean.Examples, `Tamalean.Test.DSL, `Tamalean.Test.Spthy]
  let mut checked : Std.HashSet Expr := {}
  let mut unguarded : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless scope.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!) do continue
    let stmt? := match ci with
      | .thmInfo t => some t.type
      | .defnInfo d => if d.type.isProp then some d.value else none
      | _ => none
    let some stmt := stmt? | continue
    let some φ ← statementFormula? stmt | continue
    if checked.contains φ then continue
    checked := checked.insert φ
    let g ← mkAppM ``NNFFormula.timeGuarded #[← mkAppM ``TraceFormula.toNNF #[mkConst ``true, φ]]
    unless (← Refutation.Checker.kernelWhnf g).isConstOf ``true do unguarded := unguarded.push n
  unless unguarded.isEmpty do throwError "not time-guarded: {unguarded}"
  unless checked.size ≥ 40 do throwError "only {checked.size} formulas found"

/-! The bridges and the lemmas behind the widened check. -/

/--
info: 'Tamalean.Core.TraceFormula.evalT_congr_kuFreeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.evalT_congr_kuFreeLabels

/--
info: 'Tamalean.Core.TraceFormula.evalT_congr_renaming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.evalT_congr_renaming

/--
info: 'Tamalean.Core.TraceFormula.bridgeableB_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.bridgeableB_neg

/--
info: 'Tamalean.Core.RedundancyCriteria.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RedundancyCriteria.holds_iff

/--
info: 'Tamalean.Core.RedundancyCriteria.sat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RedundancyCriteria.sat_iff

/--
info: 'Tamalean.Core.ModuloTheory.holds_withDestructorConstructions_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ModuloTheory.holds_withDestructorConstructions_iff

/--
info: 'Tamalean.Core.remainingUnguarded_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms remainingUnguarded_sound

/--
info: 'Tamalean.Core.NNFFormula.evalT_of_negBlockGuards' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NNFFormula.evalT_of_negBlockGuards

/--
info: 'Tamalean.Core.NNFFormula.visible_of_posBlockGuards' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms NNFFormula.visible_of_posBlockGuards

/--
info: 'Tamalean.Core.TraceFormula.timeGuardedIn_toNNF_not' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.timeGuardedIn_toNNF_not

end Tamalean.Test.Semantics.GuardedEqualities

/-! ## Attacks on a variable that only an equality guards

A false lemma whose negation has `∃ #j` guarded by `#j = #i` alone: the search ends at a solved
leaf, and the trace built from it is an attack only if the evaluator that checks it decides
`∃ #j`.  It does, from the equality: with `#i` bound further out, the position of `#i`; with `#i`
bound after `#j`, through `#i`'s action (`TraceEval.posTimeGuards`).  So does a universal that
only an equality guards, which the solved leaf keeps and the trace must satisfy
(`TraceEval.negTimeGuards`), and so does a message variable that only an equality with one bound
after it guards (`TraceEval.posGuards`, `negGuards`). -/

namespace Tamalean.Test.Semantics.GuardedEqualities

open Tamalean.Core.Frontend

/-! Two rules, each with a fresh name and an action of its own. -/
tamarin_theory TimeEq
rule RA:
  [ Fr(~a) ]
  --[ Act(~a) ]->
  [ ]
rule RB:
  [ Fr(~b) ]
  --[ Other(~b) ]->
  [ ]
end

end Tamalean.Test.Semantics.GuardedEqualities

namespace Tamalean.Test.Semantics.GuardedEqualities.TimeEq

open Tamalean.Core

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (2 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. RA: [Fr(~0)] --[Act(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All a #i #j. Act(a) @ #i & #j = #i ==> Other(a) @ #j := by
  certify

theorem act_other :
    ¬ (tamarinProperty All a #i #j. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  certify

/-- `#j` bound before `#i`: the equality guards `#j` through `#i`, which `Act` guards. -/
theorem act_other_reversed :
    ¬ (tamarinProperty All a #j #i. Act(a) @ #i & #j = #i ==> Other(a) @ #j) := by
  certify

/-- A chain of equalities. -/
theorem act_other_chain :
    ¬ (tamarinProperty All a #i #j #k. Act(a) @ #i & #j = #i & #k = #j ==> Other(a) @ #k) := by
  certify

/-- A universal that the solved leaf keeps, and that only an equality guards: the negation has
`∀ #j. ¬(#j = #i) ∨ Act(a) @ #j`, which the trace built from the leaf must satisfy. -/
theorem act_not_act :
    ¬ (tamarinProperty All a #i. Act(a) @ #i ==> (Ex #j. #j = #i & not (Act(a) @ #j))) := by
  certify

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms act_other

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_reversed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_reversed

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_chain

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_not_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_not_act

/-! A message variable that only an equality with one bound after it guards: `∃x`, guarded by
`x = y`, where `y` is bound after `x` and `Act(y)` guards it, is decided through `y`
(`TraceEval.posGuards`), so the trace built from the solved leaf is an attack, in either order of
`x` and `y`. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (2 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. RA: [Fr(~0)] --[Act(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i := by
  certify

theorem act_other_msg_later :
    ¬ (tamarinProperty All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  certify

theorem act_other_msg :
    ¬ (tamarinProperty All y x #i. Act(y) @ #i & x = y ==> Other(x) @ #i) := by
  certify

/-- A chain of equalities, bound in reverse, and the other orientation. -/
theorem act_other_msg_chain :
    ¬ (tamarinProperty All x z y #i. Act(y) @ #i & z = y & x = z ==> Other(x) @ #i) := by
  certify

theorem act_other_msg_reversed :
    ¬ (tamarinProperty All x y #i. Act(y) @ #i & y = x ==> Other(x) @ #i) := by
  certify

/-- Through a pair: `x`'s candidates are `⟨y, y⟩` at each value `Act` admits for `y`. -/
theorem act_other_msg_pair :
    ¬ (tamarinProperty All x y #i. Act(y) @ #i & x = ⟨y, y⟩ ==> Other(x) @ #i) := by
  certify

/-- A universal that the solved leaf keeps, and that only an equality with a variable bound after
it guards: the negation has `∀ y b #j. ¬ Other(b) @ #j ∨ y ≠ b`, which the trace built from the
leaf must satisfy (`TraceEval.negGuards`). -/
theorem act_other_exists :
    ¬ (tamarinProperty All a #i. Act(a) @ #i ==> (Ex y b #j. Other(b) @ #j & y = b)) := by
  certify

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_msg_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_msg_later

/--
info: 'Tamalean.Test.Semantics.GuardedEqualities.TimeEq.act_other_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms act_other_exists

/-! What the evaluator leaves undecided: a quantifier with no guard, a lemma outside the scope
of the completeness statements, which asks the seed's existentials to be guarded as the evaluator
decides them (`SeedScope.guardedExistentials`, in `Tamalean/Core/Search/Completeness.lean`).
This lemma, which Tamarin's wellformedness check rejects as unguarded, has no guard for `y`: its
one leaf is solved and keeps `∃y. ¬ Other(y) @ #i`, so the trace built from it is no attack, and
the report says the leaf is outside the scope. -/

/--
error: certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the leaf has an existential without a guard the witness evaluator reads
attack extraction: the trace built from this leaf is no attack: the formula is outside the fragment the evaluator decides: the quantifier ∃?1 of (∃?1. ¬Other(?1) @ #0) is not decided: ?1 has no guard, an action of its body in which it occurs where normalization keeps it (not under a theory symbol), or an equation whose other side is fixed further out or guarded in turn
path from the goal (2 steps):
  1. open (∃?1. ¬Other(?1) @ #0) → ¬Other(?2) @ #0
  2. `origin Act` — the step that emitted Act(~?0) → RA at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #1  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0)]
■ #0  RA
    consumes: Fr(~?0)
    actions:  Act(~?0)
constraints: ¬Other(?2) @ #0; (∃?1. ¬Other(?1) @ #0)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : tamarinProperty All a #i. Act(a) @ #i ==> not (Ex y. not (Other(y) @ #i)) := by
  certify

end Tamalean.Test.Semantics.GuardedEqualities.TimeEq
