module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Leaves proved by one lemma

For a leaf the test `sortedClash` judges closed, the search names the constraints the clash is
between (`Search.sortedWitness`), and the tactics prove the leaf by one lemma of the proof library
applied to them (`Leaf.directProof`), instead of by `grind`.  For each shape of witness, on a leaf
written by hand over a model with Diffie–Hellman and a hash, these tests check the witness the
search finds, and prove the leaf by its direct proof, as `certify` does, as a theorem the kernel
checks:

* a sort condition about a hash, directly;
* a fresh name defined as a hash; a public name equated with a hash, the equation the other way
  round;
* a fresh name reached through a chain of equations between metavariables, in both orientations;
* an exponentiation of two atoms equated with a hash, which the alien-head law forbids, with the
  exponentiation on either side and its atoms a public constant, a fresh name or a public name.

A leaf of another shape gets no witness, and the tactics prove it by `grind`.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.DirectLeaves

open Tamalean.Core.Frontend

tamarin_theory Hashed

builtins: diffie-hellman, hashing

rule Send:
  [ Fr(~x) ] --[ Sent(h(~x)) ]-> [ Out('g'^~x) ]

end

open Lean Meta Elab Tactic
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Hashed

private meta unsafe def evalWitnessImpl (e : Expr) : MetaM (Option LeafWitness) := do
  evalExpr (Option LeafWitness) (← mkAppM ``Option #[mkConst ``LeafWitness]) e

/-- The search's witness, evaluated by the engine's code. -/
@[implemented_by evalWitnessImpl]
private meta def evalWitness (_e : Expr) : MetaM (Option LeafWitness) := pure none

/-- `direct_leaf` — prove the goal `CtxRealized registry dt ctx → False` by the direct proof of the
search's witness for `ctx` (`Search.sortedWitness`, `Leaf.closeLeafDirect`), as `certify` proves a
leaf whose constraints are the witness's; fail if there is no witness or the proof does not
check. -/
elab "direct_leaf" : tactic => do
  let g ← getMainGoal
  let (_, registry, _, ctx) ← g.withContext <| Interactive.parseInteractiveGoal g
  let some w ← evalWitness (← mkAppM ``sortedWitness #[registry, ctx])
    | throwError "direct_leaf: the search has no witness for this leaf"
  -- the leaf is realized from all of its constraints, so a position is a hypothesis's index
  let dw : Leaf.DirectWitness := match w with
    | .sortFunc c chain => .sortFunc c chain
    | .alienHead e l atoms => .alienHead e l atoms
  unless ← Leaf.closeLeafDirect (← Leaf.Cache.new) g dw do
    throwError "direct_leaf: the direct proof of the witness does not prove the leaf"
  replaceMainGoal []

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def g : Pat := .const "g"
private def hP (a : Pat) : Pat := .func .h [a]
private def expP (b e : Pat) : Pat := .func .exp [b, e]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def isConst (t : Pat) : Constraint S := .termCondition (.isConst t)

/-- A leaf of this model refuted on every trace. -/
abbrev Refuted (ctx : Ctx S) : Prop :=
  ∀ dt : GDetailedTrace S, registry.DetailedTraces dt → CtxRealized registry dt ctx → False

/-! ## A sort condition about an application -/

/-- A hash is no fresh name. -/
private def direct : Ctx S := [isFresh (hP (mv 1))]

#guard sortedWitness registry direct == some (.sortFunc 0 [])
example : Refuted direct := by intro dt _; direct_leaf

/-- `?1` is a fresh name and the hash `h(?2)`. -/
private def defined : Ctx S := [isFresh (mv 1), eq (mv 1) (hP (mv 2))]

#guard sortedWitness registry defined == some (.sortFunc 0 [(1, true)])
example : Refuted defined := by intro dt _; direct_leaf

/-- `?1` is a public name and the hash `h(?2)`, the equation the other way round. -/
private def definedConst : Ctx S := [isConst (mv 1), eq (hP (mv 2)) (mv 1)]

#guard sortedWitness registry definedConst == some (.sortFunc 0 [(1, false)])
example : Refuted definedConst := by intro dt _; direct_leaf

/-- `?1` is a fresh name and, through `?3` and `?4`, the hash `h(?2)`: a chain of three equations,
in both orientations, with an equation the clash does not read before it. -/
private def chained : Ctx S :=
  [isFresh (mv 1), eq (mv 5) (mv 6), eq (mv 3) (mv 1), eq (mv 3) (mv 4), eq (hP (mv 2)) (mv 4)]

#guard sortedWitness registry chained == some (.sortFunc 0 [(2, false), (3, true), (4, false)])
example : Refuted chained := by intro dt _; direct_leaf

/-! ## The alien-head law -/

/-- `'g'^?1`, with `?1` a fresh name, is the hash `h(?2)`. -/
private def alien : Ctx S := [isFresh (mv 1), eq (expP g (mv 1)) (hP (mv 2))]

#guard sortedWitness registry alien == some (.alienHead 1 true [none, some 0])
example : Refuted alien := by intro dt _; direct_leaf

/-- The hash `h(?2)` is `?1^'g'`, with `?1` a public name: the exponentiation on the right. -/
private def alienRight : Ctx S := [isConst (mv 1), eq (hP (mv 2)) (expP (mv 1) g)]

#guard sortedWitness registry alienRight == some (.alienHead 1 false [some 0, none])
example : Refuted alienRight := by intro dt _; direct_leaf

/-! ## Another shape -/

/-- `?1` is a fresh name and `'g'^?2`, which the alien-head law does not refute (the exponentiation
of two atoms is no hash, but it may be anything else), and no sort condition is about an
application: no witness. -/
private def other : Ctx S := [isFresh (mv 1), eq (mv 1) (expP g (mv 2))]

#guard sortedWitness registry other == none

end Tamalean.Test.Tactics.DirectLeaves
