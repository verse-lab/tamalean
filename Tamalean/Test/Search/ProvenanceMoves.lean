module

public import Tamalean.Metatheory.Search.ProvenanceMoves
public import Tamalean.Metatheory.Search.VariableWalk
public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Search.ProvenanceMoves
meta import Tamalean.Metatheory.Search.VariableWalk
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The moves that record where a message variable comes from

The solved check fails a leaf that has a `KD` of a message variable nothing constrains
(`kdOfVariable`): in a model whose rules bind their variables, such a variable came from a
message the attacker sent, so its `KU` comes before the `KD`, and the forbidden chain closes the
leaf once the leaf records that way.  The search's last tier proposes the moves that record it
(`Search.provenanceMoves`).  This file has

* **two leaves**, built by hand, at which the earlier tiers of the search have no move, with the
  bookkeeping of a path that chased the leaf's facts once:
  * an echo that passes what it receives through two persistent facts, whose premises no edge
    ends at, and nothing orders the middle step.  The check reads those premises by their edges,
    and fails the leaf at them; the moves are the solutions of the premises (`solvePremise`),
    which add the edges, and which `provenanceMoves` proposes too, as the variable's way;
  * an echo that receives a pair.  The step that sent the pair comes with the echo's node, with
    the pair's `KU` logged before it (`withExploit`), so the eager moves log and split it, and no
    move of the last tier is needed: the leaf closes;
* **models of these kinds**, and one that binds the variable by an `Fr`, whose secrecy `certify`
  proves with their source tables;
* **a rule that binds a variable of an output in no premise**, `[] --> [!St(x)]`: such a variable
  has no way to come from, and the search does not prove secrecy (it runs out of fuel).  The scope excludes the
  model: its rules are not grounded (`GRuleRegistry.Grounded`), so it has no fresh-names
  criterion, which the scope asks for;
* the axioms of the theorems that the search accepts the moves, and that a leaf where they are
  done has a cycle of orderings (`VariableWalk.cyclicOrder_of_kdOfVariable`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.ProvenanceMoves

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend

-- An echo that stores what it receives, moves it to another persistent fact, and sends it.
tamarin_theory StoreEcho
functions: h/1
rule Gen: [ Fr(~n) ] --[ Secret(~n) ]-> [ Out(h(~n)) ]
rule Store: [ In(y) ] --> [ !S(y) ]
rule Move: [ !S(y) ] --> [ !T(y) ]
rule Send: [ !T(y) ] --> [ Out(y) ]
end

-- An echo that receives a pair and sends its first component.
tamarin_theory PairEcho
functions: h/1
rule Gen: [ Fr(~n) ] --[ Secret(~n) ]-> [ Out(h(~n)) ]
rule Echo: [ In(<y, z>) ] --> [ Out(y) ]
end

-- A step that stores a fresh name of its own under a message variable, and one that sends it.
tamarin_theory FrStore
functions: h/1
rule Gen: [ Fr(~n) ] --[ Secret(~n) ]-> [ Out(h(~n)) ]
rule Init: [ Fr(y) ] --> [ !S(y) ]
rule Send: [ !S(x) ] --> [ Out(x) ]
end

-- A rule that binds the variable of what it stores in no premise.  Fresh names, among the
-- built-in criteria, are unsound for it, so the frontend reports an error and declares the model
-- without criteria.
/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: fresh names' requirements: these of its rules have a variable of a conclusion in no subterm that a premise has below argument-wise symbols, nor from a side condition: `Init`.
-/
#guard_msgs (substring := true) in
tamarin_theory Unbound
functions: h/1
rule Gen: [ Fr(~n) ] --[ Secret(~n) ]-> [ Out(h(~n)) ]
rule Init: [ ] --> [ !St(x) ]
rule Leak: [ !St(x) ] --> [ Out(x) ]
end

end Tamalean.Test.Search.ProvenanceMoves

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
open Tamalean.Metatheory.Refutation.Search.FormulaMoves Tamalean.Engine.Refutation.Interactive

namespace Tamalean.Test.Search.ProvenanceMoves

/-- A move, as its kind and the slot and position it is at. -/
def moveKey {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] : Reduction Sig → String
  | .solvePremise s l => s!"solvePremise #{s.val} {l}"
  | r => reductionTag r

/-! ## Persistent facts the check supplies by counting -/

namespace Stored

open StoreEcho

abbrev S := protocolSig
abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Store` at `#4` receives `?0` and stores it, `Move` at `#3` moves it, `Send` at `#1` sends
it, and the attacker receives the output at `#2`, where the leaf records the conclusion `KD(?0)`,
as it records a step of a chain.  The attacker sent `?0` at `#5`, before `#4`, by `isend`; the
eager moves have logged its `KU` at `#6`, and ordered `#2` before `#6`.  No edge leads into the
premises of `Send`, `Move` and `Store`, and nothing orders `Move`. -/
private def stored : Ctx S :=
  [Constraint.ltIdx ⟨2⟩ ⟨6⟩, .observed (.KU (mv 0)) ⟨6⟩, Constraint.ltIdx ⟨6⟩ ⟨5⟩,
    Constraint.ltIdx ⟨5⟩ ⟨4⟩] ++
  matchedRuleBody (AttackerRules.isend S) [(⟨0⟩, mv 0)] 0 ⟨5⟩ ++
  stepRecord (AttackerRules.irecv S) (fun _ => mv 0) ⟨2⟩ ++ [Constraint.edge ⟨1⟩ 0 ⟨2⟩ 0] ++
  matchedRuleBody Send [] 0 ⟨1⟩ ++ matchedRuleBody Move [] 0 ⟨3⟩ ++
  matchedRuleBody Store [] 0 ⟨4⟩

-- the check fails the leaf at the premise of `Send`, which it reads by its edge, and the leaf
-- test leaves it open
#guard firstFailure registry D [] stored {} matches
  some (.goal (.premise (.unsupplied _ ⟨1⟩ 0)))
#guard !leafCloses registry stored

-- the moves for the premises without an edge: their solutions; those of `Send` and `Move`, which
-- carry the variable, record where it comes from, and the search accepts them
#guard (supplyMoves stored).map moveKey ==
  ["solvePremise #1 0", "solvePremise #3 0", "solvePremise #4 0"]
#guard (provenanceMoves registry D stored).map moveKey ==
  ["solvePremise #1 0", "solvePremise #3 0"]
#guard (provenanceMoves registry D stored).all fun r =>
  (searchAccept registry D (Supply.ofCtx stored) stored r).isSome

/-- The path's bookkeeping, as the search has it when it has chased the two premises and the
received message once. -/
private def chased : Memo S :=
  { chased := [.ProtoFact .T [mv 0], .ProtoFact .S [mv 0], .In (mv 0)] }

/-- The kinds of the moves the search takes from `ctx`, each the first it accepts and of one case,
until the leaf closes or it has none (at most `n`); and whether the leaf closes. -/
private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c.2 (memo.update registry D ctx r)
          (reductionTag r :: rest.1, rest.2)
      | _ => ([], false)

-- where the path has chased the facts, the search's moves are the solutions of the premises, of
-- its last tier
#guard (acceptedMoves registry D stored chased).map (moveKey ·.1) ==
  (supplyMoves stored).map moveKey

-- the search solves `Send`'s premise and the new `Move` step's, which adds a `Store` step with
-- the sending of what it receives (`withExploit`); the merge of the two loggings of `KU(?0)`
-- orders the step at `#2` before the new steps, and the orderings have a cycle
#guard movesFrom 16 stored chased == (["solvePremise", "solvePremise", "kuUnique"], true)

end Stored

/-! ## A received pair whose components nothing logs -/

namespace Paired

open PairEcho

abbrev S := protocolSig
abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Echo` at `#1` receives `<?0, ?1>` and sends `?0`, which the attacker receives at `#2`, where
the leaf records the conclusion `KD(?0)`.  The node of `Echo` has its `In` premise exploited, as
every reduction that adds a node adds it (`withExploit`): the step of `isend` at `#3` that sent
the pair, with the edge into the premise, and the pair's `KU` logged at `#4`, before it. -/
private def paired : Ctx S :=
  stepRecord (AttackerRules.irecv S) (fun _ => mv 0) ⟨2⟩ ++ [Constraint.edge ⟨1⟩ 0 ⟨2⟩ 0] ++
    withExploit registry (matchedRuleBody Echo [] 0 ⟨1⟩) 3

#guard !leafCloses registry paired

-- no move of the last tier: a received message has its sending step already
#guard (provenanceMoves registry D paired).isEmpty

/-- The path's bookkeeping, as the search has it when it has chased the received pair once. -/
private def chased : Memo S := { chased := [.In (.func Fun.pair [mv 0, mv 1])] }

private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c.2 (memo.update registry D ctx r)
          (reductionTag r :: rest.1, rest.2)
      | _ => ([], false)

-- the search splits the pair's logged `KU`, orders the step at `#2` before the logging of
-- `KU(?0)`, and the orderings have a cycle
#guard movesFrom 12 paired chased == (["kuImplicit", "kdBeforeKu"], true)

end Paired

/-! ## Models of these kinds -/

namespace Proofs

/-- How many leaves of the search with `fuel` from `ctx` fail the check with a `KD` of a message
variable and have no move. -/
def stuckKD {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : Nat :=
  match synthPlanE registry D fuel ctx with
  | .ok _ => 0
  | .error leaves => (leaves.filter fun l => !l.fuelOut &&
      match SolvedForm.leafFailure registry D [] l with
      | .ok (some (.normalForm (.kdOfVariable ..))) => true
      | _ => false).length

open Lean Meta in
private meta unsafe def evalNatImpl (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e

open Lean Meta in
@[implemented_by evalNatImpl]
private meta def evalNat (_e : Expr) : MetaM Nat := return 0

open Lean Meta Elab Tactic in
/-- `stuck_kd_leaves fuel` reports, as an error, how many leaves of the search with `fuel`, with
the sources of no refinement, from the current refutation leaf fail the check with a `KD` of a
message variable and have no move (`stuckKD`). -/
elab "stuck_kd_leaves " fuel:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    throwError m!"{← evalNat (← mkAppM ``stuckKD
      #[registry, ← searchCriteria, mkNatLit fuel.getNat, ctx])}"

namespace S
open StoreEcho
theorem secrecy : model.Holds
    (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify
end S

namespace P
open PairEcho
theorem secrecy : model.Holds
    (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify
end P

namespace F
open FrStore
theorem secrecy : model.Holds
    (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify
end F

namespace U
open Unbound

-- the rule `Init` binds `x` in no premise: the registry is not grounded, so the scope excludes it
#guard !decide registry.Grounded

-- the model has no criteria, so `refute_enter` enters its lemma over every trace; the search from
-- there, with the data of no criteria, has no leaf stuck at the `KD` of a message variable
/--
info: refute_enter: entered over every trace, since the bridge to non-redundant traces does not
apply (the model has no redundancy criteria): the step tactics work with the data of no redundancy
criteria and the sources certified over every trace.
---
error: 0
-/
#guard_msgs in
example : model.Holds (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  refute_enter
  stuck_kd_leaves 26

end U

end Proofs

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Search.accept_of_provenanceMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms accept_of_provenanceMoves

/--
info: 'Tamalean.Metatheory.Refutation.Search.acceptedMoves_ne_nil_of_provenanceMoves_ne_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_provenanceMoves_ne_nil

/--
info: 'Tamalean.Metatheory.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_provenanceMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_provenanceMoves

-- where the moves are done, the walk closes the leaf
/--
info: 'Tamalean.Metatheory.Refutation.Search.VariableWalk.cyclicOrder_of_kdOfVariable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VariableWalk.cyclicOrder_of_kdOfVariable

end Tamalean.Test.Search.ProvenanceMoves
