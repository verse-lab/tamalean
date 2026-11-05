module

public import Tamalean.Engine.Proof.Checker.Refutation
public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# Heuristics: the order in which the search takes its moves

The search is greedy: at a leaf it does not close at once, it takes one of the moves it accepts
there and never backtracks over the choice (`Search.searchStep`).  Which one it takes is its
order, the search's own by default (`Search.rankedMoves`).  A **heuristic** reorders the moves of a
leaf: it sees each move as a candidate, with the goal it answers, the cases it opens, its age and
its place in the search's own order, and returns one key per candidate.  The search sorts the
moves by the keys, stably, so equal keys keep its own order (`Search.orderMoves`).  A heuristic
cannot drop a move, add one, or read the fuel: the completeness statements hold whatever the
order (`Search.SearchReachable`), and a heuristic changes only which leaves the search reaches,
and so the plan's size and whether the fuel suffices.

* A model supplies its heuristic as an instance (`DefaultHeuristic`), like its sources; a
  blanket low-priority instance gives the search's own order.  `certify … ranked_by h` overrides
  it for one call, and the step tactics read the instance.
* The search carries the heuristic in its data (`CriteriaData.heuristic`), which no checker
  reads.
* Built-in orders: the search's own (`Heuristic.searchOrder`, the default), the oldest goal
  first (`oldestFirst`, Tamarin's presort `C`), the fewest cases first (`fewestCases`), the
  reverse of the search's own (`reverse`, for stress tests), and the lexicographic combination
  of two (`Heuristic.then`).

The candidates are the moves of one tier of the search: its main tier with the equation splits,
or one of the tiers it falls back to.  Moves that close the leaf at once (no case) stay first,
unranked, as Tamarin checks contradictions before it consults its heuristic; the simplification
tiers return one move each and are not ranked.
-/

@[expose] public section

namespace Tamalean.Core.Refutation

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A term as a heuristic reads it**: names as the model wrote them. -/
inductive TermView where
  /-- A fresh name, `~n`. -/
  | fresh (name : String)
  /-- A public name, `'c'`. -/
  | pub (name : String)
  /-- A metavariable, `?n`. -/
  | var (name : String)
  /-- An application. -/
  | app (f : String) (args : List TermView)
  deriving Repr, BEq, Inhabited

/-- **The goal a move answers, as a heuristic reads it**: Tamarin's goal kinds, with the names the
model gave. -/
inductive GoalView where
  /-- A premise goal `F( … ) ▶ᵢ #j`: the fact, whether it is persistent, its arguments, and the
  premise's position. -/
  | premise (fact : String) (persistent : Bool) (args : List TermView) (position : Nat)
  /-- An action goal `A( … ) @ #i`. -/
  | action (name : String) (args : List TermView)
  /-- Attacker knowledge, `!KU( t ) @ #vk`. -/
  | ku (t : TermView)
  /-- A deconstruction, `!KD( t )`. -/
  | kd (t : TermView)
  /-- A chain goal `(#vl, 0) ~~> (#vr, 1)`. -/
  | chain
  /-- A disjunction `(φ)  ∥ (ψ)`. -/
  | disjunction
  /-- An equation split, `splitEqs(n)`. -/
  | split
  /-- A move with no Tamarin goal, by its kind. -/
  | other (kind : String)
  deriving Repr, BEq, Inhabited

/-- **One move the search may take at a leaf, as a heuristic sees it.** -/
structure Candidate (Sig : GProtocolSignature) where
  /-- The move. -/
  move : Reduction Sig
  /-- The goal it answers. -/
  view : GoalView
  /-- The same goal in Tamarin's syntax, built only when read. -/
  text : Thunk String
  /-- The cases it opens, after the checker prunes the closed ones. -/
  cases : Nat
  /-- The goal's age, smaller for an older goal: the slot of its step, slots being numbered in
  the order the search adds them, and the leaf's next slot for a goal of no step. -/
  age : Nat
  /-- The move's place in the search's own order. -/
  order : Nat

/-- **The leaf as a heuristic sees it.**  It has no fuel: a heuristic that read the fuel could
make more fuel change the search's answer (`synthPlanE_more_fuel`). -/
structure LeafInfo (Sig : GProtocolSignature) where
  /-- The lemma's name, which Tamarin passes to an oracle. -/
  lemma : String
  /-- The moves on the path that cost fuel. -/
  depth : Nat
  /-- The leaf. -/
  ctx : Ctx Sig

/-- **A heuristic**: one key per candidate, compared lexicographically, larger first, a missing
component counting as `0`; `none` keeps the search's own order and computes no candidate.  The
candidates are given with the whole list in view, as an oracle reads Tamarin's goals. -/
structure Heuristic (Sig : GProtocolSignature) where
  /-- Its name, for reports. -/
  name : String
  /-- The lemma it ranks for (`LeafInfo.lemma`). -/
  lemma : String := ""
  /-- The keys, or `none` for the search's own order. -/
  keys : Option (LeafInfo Sig → List (Candidate Sig) → List (List Int)) := none

namespace Heuristic

/-- **The search's own order**: the default. -/
def searchOrder : Heuristic Sig := { name := "search order" }

/-- **The oldest goal first**: Tamarin's presort `C`. -/
def oldestFirst : Heuristic Sig :=
  { name := "oldest first", keys := some fun _ cs => cs.map fun c => [-(c.age : Int)] }

/-- **The fewest cases first.** -/
def fewestCases : Heuristic Sig :=
  { name := "fewest cases", keys := some fun _ cs => cs.map fun c => [-(c.cases : Int)] }

/-- **The reverse of the search's own order**, for stress tests. -/
def reverse : Heuristic Sig :=
  { name := "reverse", keys := some fun _ cs => cs.map fun c => [(c.order : Int)] }

/-- **`h₁`, and `h₂` among moves `h₁` ranks alike**: the two keys one after the other. -/
def «then» (h₁ h₂ : Heuristic Sig) : Heuristic Sig :=
  { name := s!"{h₁.name}, then {h₂.name}"
    keys := some fun info cs =>
      let own := cs.map fun (c : Candidate Sig) => [-(c.order : Int)]
      let k₁ := match h₁.keys with
        | some k => k info cs
        | none => own
      let k₂ := match h₂.keys with
        | some k => k info cs
        | none => own
      (List.range cs.length).map fun i => k₁.getD i [0] ++ k₂.getD i [] }

/-- The heuristic for the lemma `name`. -/
def forLemma (h : Heuristic Sig) (name : String) : Heuristic Sig := { h with lemma := name }

end Heuristic

/-- **The heuristic a model's search runs with by default**, an instance on its registry, as its
sources are (`DefaultSources`).  `certify … ranked_by h` overrides it for one call. -/
class DefaultHeuristic (registry : GRuleRegistry Sig) where
  heuristic : Heuristic Sig

/-- The search's own order, for a registry with no heuristic of its own. -/
instance (priority := low) DefaultHeuristic.ofSearchOrder {registry : GRuleRegistry Sig} :
    DefaultHeuristic registry :=
  ⟨.searchOrder⟩

/-- **Keys compared lexicographically, the larger first**: `true` where `a` comes no later than
`b`.  A missing component counts as `0`. -/
def keyGE : List Int → List Int → Bool
  | [], [] => true
  | [], b :: bs => 0 ≥ b && (0 > b || keyGE [] bs)
  | a :: as, [] => a ≥ 0 && (a > 0 || keyGE as [])
  | a :: as, b :: bs => a ≥ b && (a > b || keyGE as bs)

end Tamalean.Core.Refutation
