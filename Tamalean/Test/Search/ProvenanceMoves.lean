import Tamalean.Core.Search.ProvenanceMoves
import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The moves that record where a message variable comes from

The solved check fails a leaf that has a `KD` of a message variable nothing constrains
(`kdOfVariable`): in a model whose rules bind their variables, such a variable came from a
message the attacker sent, so its `KU` comes before the `KD`, and the forbidden chain closes the
leaf once the leaf records that way.  The search's last tier proposes the moves that record it
(`Search.provenanceMoves`).  This file has

* **two leaves**, built by hand, that the check fails with such a `KD` only, and at which the
  earlier tiers of the search have no move, with the bookkeeping of a path that chased the leaf's
  facts once.  The new moves lead the search to close them:
  * an echo that passes what it receives through two persistent facts, where the check supplies
    each step's premise by counting, and nothing orders the middle step.  The moves are the
    solutions of the premises (`solvePremise`), which add the edges;
  * an echo that receives a pair, with no step that sends the pair: the check takes the `KU` of
    a pair of variables as trivial, so that nothing logs the `KU` of the pair's components.  The
    move is the sending of the pair (`inLog`), whose `KU` the eager moves then log and split.  (A
    step the search inserts by a rule has its `In` premise sent already, `withExploit`; the leaf
    leaves that sending out, as an `In` that the leaf has otherwise would be);
* **models of these kinds**, and one that binds the variable by an `Fr`, whose secrecy `certify`
  proves with the sources of no refinement (`using []`);
* **a rule that binds a variable of an output in no premise**, `[] --> [!St(x)]`: such a variable
  has no way to come from, and the search stops at leaves with its `KD`.  The scope excludes the
  model: its rules are not grounded (`GRuleRegistry.Grounded`), so it has no fresh-names
  criterion, which the scope asks for;
* the axioms of the theorems that the search accepts the moves.
-/

namespace Tamalean.Test.Search.ProvenanceMoves

open Tamalean.Core Tamalean.Core.Frontend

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

-- A rule that binds the variable of what it stores in no premise.
tamarin_theory Unbound
functions: h/1
rule Gen: [ Fr(~n) ] --[ Secret(~n) ]-> [ Out(h(~n)) ]
rule Init: [ ] --> [ !St(x) ]
rule Leak: [ !St(x) ] --> [ Out(x) ]
end

end Tamalean.Test.Search.ProvenanceMoves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Refutation.SolvedForm
open Tamalean.Core.Refutation.Search.FormulaMoves Tamalean.Core.Refutation.Interactive

namespace Tamalean.Test.Search.ProvenanceMoves

/-- A move, as its kind and the slot and position it is at. -/
def moveKey {Sig : GProtocolSignature} : Reduction Sig → String
  | .solvePremise s l => s!"solvePremise #{s.val} {l}"
  | .inLog _ s => s!"inLog #{s.val}"
  | r => reductionTag r

/-! ## Persistent facts the check supplies by counting -/

namespace Stored

open StoreEcho

private abbrev S := protocolSig
private abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Store` at `#4` receives `?0` and stores it, `Move` at `#3` moves it, `Send` at `#1` sends
it, and the attacker receives the output at `#2`, where the leaf records the conclusion `KD(?0)`,
as it records a step of a chain.  The attacker sent `?0` at `#5`, before `#4`, by `isend`; the
eager moves have logged its `KU` at `#6`, and ordered `#2` before `#6`.  No edge leads into the
premises of `Send` and `Move`: the check counts `Move` and `Store` as their suppliers, and nothing
orders `Move`. -/
private def stored : Ctx S :=
  [Constraint.ltIdx ⟨2⟩ ⟨6⟩, .observed (.KU (mv 0)) ⟨6⟩, Constraint.ltIdx ⟨6⟩ ⟨5⟩,
    Constraint.ltIdx ⟨5⟩ ⟨4⟩] ++
  matchedRuleBody (AttackerRules.isend S) [(⟨0⟩, mv 0)] 0 ⟨5⟩ ++
  stepRecord (AttackerRules.irecv S) (fun _ => mv 0) ⟨2⟩ ++ [Constraint.edge ⟨1⟩ 0 ⟨2⟩ 0] ++
  matchedRuleBody Send [] 0 ⟨1⟩ ++ matchedRuleBody Move [] 0 ⟨3⟩ ++
  matchedRuleBody Store [] 0 ⟨4⟩

-- the check fails the leaf with the `KD` of `?0` only, and the leaf test leaves it open
#guard firstFailure registry D [] stored {} matches some (.normalForm (.kdOfVariable ..))
#guard !leafCloses registry stored

-- the moves: the solutions of the premises of `Send` and `Move`, which the search accepts
#guard (provenanceMoves registry D stored).map moveKey ==
  ["solvePremise #1 0", "solvePremise #3 0"]
#guard (provenanceMoves registry D stored).all fun r =>
  (searchAccept registry [] D (Supply.ofCtx stored) stored r).isSome

/-- The path's bookkeeping, as the search has it when it has chased the two premises and the
received message once. -/
private def chased : Memo S :=
  { chased := [.ProtoFact .T [mv 0], .ProtoFact .S [mv 0], .In (mv 0)]
    chasedAt := [(.ProtoFact .T [mv 0], ⟨1⟩), (.ProtoFact .S [mv 0], ⟨3⟩), (.In (mv 0), ⟨4⟩)] }

/-- The kinds of the moves the search takes from `ctx`, each the first it accepts and of one case,
until the leaf closes or it has none (at most `n`); and whether the leaf closes. -/
private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry [] D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c.2 (memo.update registry [] ctx r)
          (reductionTag r :: rest.1, rest.2)
      | _ => ([], false)

-- where the path has chased the facts, the search's moves are the solutions of the premises, of
-- its last tier
#guard (acceptedMoves registry [] D stored chased).map (moveKey ·.1) ==
  (provenanceMoves registry D stored).map moveKey

-- the search solves `Send`'s premise and the new `Move` step's, which adds a `Store` step with
-- the sending of what it receives (`withExploit`); the merge of the two loggings of `KU(?0)`
-- orders the step at `#2` before the new steps, and the orderings have a cycle
#guard movesFrom 16 stored chased == (["solvePremise", "solvePremise", "kuUnique"], true)

end Stored

/-! ## A received pair whose components nothing logs -/

namespace Paired

open PairEcho

private abbrev S := protocolSig
private abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Echo` at `#1` receives `<?0, ?1>` and sends `?0`, which the attacker receives at `#2`, where
the leaf records the conclusion `KD(?0)`.  No step sends the pair, and the check takes its `KU`
as trivial. -/
private def paired : Ctx S :=
  stepRecord (AttackerRules.irecv S) (fun _ => mv 0) ⟨2⟩ ++ [Constraint.edge ⟨1⟩ 0 ⟨2⟩ 0] ++
    matchedRuleBody Echo [] 0 ⟨1⟩

#guard firstFailure registry D [] paired {} matches some (.normalForm (.kdOfVariable ..))
#guard !leafCloses registry paired

-- the move: the sending of the pair, which the search takes where the path has chased the pair
#guard (provenanceMoves registry D paired).map moveKey == ["inLog #1"]

/-- The path's bookkeeping, as the search has it when it has chased the received pair once. -/
private def chased : Memo S := { chased := [.In (.func .pair [mv 0, mv 1])] }

private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry [] D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c.2 (memo.update registry [] ctx r)
          (reductionTag r :: rest.1, rest.2)
      | _ => ([], false)

#guard (acceptedMoves registry [] D paired chased).map (moveKey ·.1) ==
  (provenanceMoves registry D paired).map moveKey

-- the search sends the pair, logs and splits its `KU`, orders the step at `#2` before the
-- logging of `KU(?0)`, and the orderings have a cycle
#guard movesFrom 12 paired chased == (["inLog", "kuLog", "kuImplicit", "kdBeforeKu"], true)

end Paired

/-! ## Models of these kinds -/

namespace Proofs

/-- How many leaves of the search with `fuel` from `ctx` fail the check with a `KD` of a message
variable and have no move. -/
def stuckKD {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Nat :=
  match synthPlanE registry refs D fuel ctx with
  | .ok _ => 0
  | .error leaves => (leaves.filter fun l => !l.fuelOut &&
      match SolvedForm.leafFailure registry refs D [] l with
      | .ok (some (.normalForm (.kdOfVariable ..))) => true
      | _ => false).length

open Lean Meta in
private unsafe def evalNatImpl (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e

open Lean Meta in
@[implemented_by evalNatImpl]
private def evalNat (_e : Expr) : MetaM Nat := return 0

open Lean Meta Elab Tactic in
/-- `stuck_kd_leaves fuel` reports, as an error, how many leaves of the search with `fuel`, with
the sources of no refinement, from the current refutation leaf fail the check with a `KD` of a
message variable and have no move (`stuckKD`). -/
elab "stuck_kd_leaves " fuel:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    let refs ← elabRefs registry (some (← `([])))
    throwError m!"{← evalNat (← mkAppM ``stuckKD
      #[registry, refs, ← searchCriteria, mkNatLit fuel.getNat, ctx])}"

namespace S
open StoreEcho
theorem secrecy : tamarinProperty All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j) := by
  certify using []
end S

namespace P
open PairEcho
theorem secrecy : tamarinProperty All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j) := by
  certify using []
end P

namespace F
open FrStore
theorem secrecy : tamarinProperty All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j) := by
  certify using []
end F

namespace U
open Unbound

-- the rule `Init` binds `x` in no premise: the registry is not grounded, so the scope excludes it
#guard !decide registry.Grounded

-- the search stops at leaves with a `KD` of the variable `Init` stores
/-- error: 5 -/
#guard_msgs in
example : tamarinProperty All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j) := by
  refute_enter using []
  stuck_kd_leaves 26

end U

end Proofs

/-! ## Axioms -/

/--
info: 'Tamalean.Core.Refutation.Search.accept_inLog_of_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms accept_inLog_of_bounds

/--
info: 'Tamalean.Core.Refutation.Search.accept_of_provenanceMoves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms accept_of_provenanceMoves

/--
info: 'Tamalean.Core.Refutation.Search.acceptedMoves_ne_nil_of_provenanceMoves_ne_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acceptedMoves_ne_nil_of_provenanceMoves_ne_nil

/--
info: 'Tamalean.Core.Refutation.Search.AttackerMoves.acceptedMoves_ne_nil_of_provenanceMoves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AttackerMoves.acceptedMoves_ne_nil_of_provenanceMoves

end Tamalean.Test.Search.ProvenanceMoves
