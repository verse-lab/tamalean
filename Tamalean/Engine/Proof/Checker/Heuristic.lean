module

public import Tamalean.Engine.Proof.Checker.Refutation
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# Heuristics: the order in which the search takes its moves

The search is greedy: at a leaf it does not close at once, it takes one of the moves it accepts
there and never backtracks over the choice (`Search.searchStep`).  Which one it takes is its order,
the search's own where no heuristic ranks the moves (`Search.goalTiers`).  A **heuristic** reorders
the goal moves of a leaf: it sees each move as a candidate, with the goal it answers, its age and
its place in the search's own order, and returns one key per candidate.  The search sorts the moves
by the keys, stably, so equal keys keep its own order (`Search.orderGoalMoves`), and takes the first
whose cases the checker gives with progress, computing the cases of no move it does not take
(`Search.pickedMove?`), as Tamarin ranks its goals by what they are and computes the cases of the
goal it solves only (`rankProofMethods`,
`lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:523-545`).  A heuristic cannot drop a move,
add one, or read the fuel: the completeness statements hold whatever the order
(`Search.SearchReachable`), and a heuristic changes only which leaves the search reaches, and so the
plan's size and whether the fuel suffices.

* A model supplies its heuristic as an instance (`DefaultHeuristic`), like its sources; a
  blanket low-priority instance gives Tamarin's default, its smart ranking on the model's registry
  (`DefaultHeuristic.ofTamarinSmart`, `Search/TamarinRanking.lean`), as Tamarin ranks every
  lemma by it unless told otherwise (`defaultHeuristic`,
  `lib/theory/src/Theory/Constraint/System.hs:518-524`; `selectHeuristic`,
  `lib/theory/src/Theory/Proof.hs:758-760`).  `certify … ranked_by h` overrides it for one call,
  and the step tactics read the instance.
* The search carries the heuristic in its data (`CriteriaData.heuristic`), which no checker
  reads.
* Built-in orders: the search's own (`Heuristic.searchOrder`), the oldest goal
  first (`oldestFirst`, Tamarin's presort `C`), the fewest cases first (`fewestCases`, the one
  order that reads the cases of every move, which the search then computes for each), the
  reverse of the search's own (`reverse`, for stress tests), Tamarin's treatment of an induction
  hypothesis within the search's own order (`induction`, what `certify by_induction` ranks a step
  case by where the model's heuristic is the search's own order, `Heuristic.forInduction`),
  Tamarin's default (`tamarinSmart`, `Search/TamarinRanking.lean`, which reads the model's
  registry, the default of every model), and the lexicographic combination of two
  (`Heuristic.then`).

The candidates are the moves of one tier of the search: its main tier with the equation splits
and the chases, or one of the tiers it falls back to where no move of an earlier tier is taken
(`Search.goalTiers`).  A heuristic that ranks across tiers (`acrossTiers`) sees the moves of every
tier after the simplification tiers at once, as Tamarin, which has no tiers, ranks every open
goal (`Search.goalMovesAcross`).  A move that closes the leaf at once (all its cases closed) is
ranked as any other, as Tamarin ranks its goals without their cases and finds a contradiction in
a system only once it is there (`isFinished`, `ProofMethod.hs:508-518`); the simplification tiers
return one move each and are not ranked, as Tamarin's simplifier runs before its heuristic.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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
  /-- The cases it opens, after the checker prunes the closed ones (`0` where the search does not
  take the move), computed only where read: the search computes the cases of the moves a
  heuristic reads them of, and of the move it takes only otherwise. -/
  cases : Thunk Nat
  /-- The cases the checker computes for it, before it prunes the closed ones: the size of an
  equation split as Tamarin stores it (`splitSize`), computed only where read. -/
  rawCases : Thunk Nat := cases
  /-- **The goal's age**, smaller for an older goal: the place of the constraint it is about
  among the leaf's constraints, oldest first (`Search.goalAge`): the node whose premise it
  solves, the action, the formula or the equation, which the checker adds in front of a context
  as the search adds goals.  Tamarin numbers its goals in the order it adds them (`gsNr`).
  Before this was the age, a goal's age was the slot of its step, so `oldestFirst` orders
  formulas and equations among the other goals now.  One difference to Tamarin remains: a move
  that replaces a constraint by another (`solveFor`, a substitution) puts the new one in front of
  the context, so a goal on it is the newest, where Tamarin keeps the goal's number. -/
  age : Nat
  /-- The move's place in the search's own order. -/
  order : Nat
  /-- The move works on an instance of an induction hypothesis of a step case
  (`CriteriaData.hypotheses`): it splits or opens a formula such an instance added, or solves a
  goal that a step on one added (the action its branch observes, the premises of the step that
  logs it). -/
  hypothesis : Bool := false
  /-- **The move unifies a source case with its use**: it works on an equation or a sort
  condition that the path's case of a graph source (a model's table entry among them) added where
  the search used the source, or that the path's case of such a move added
  (`Search.Memo.caseTarget`).  Tamarin unifies
  a source case's substitution as it applies the source, with a case per unifier
  (`solveSubstEqs SplitNow`).  Computed only for a heuristic that reads it
  (`Heuristic.readsSourceCases`). -/
  sourceCase : Bool := false

/-- **The leaf as a heuristic sees it.**  It has no fuel: a heuristic that read the fuel could
make more fuel change the search's answer (`synthPlanE_more_fuel`). -/
structure LeafInfo (Sig : GProtocolSignature) where
  /-- The lemma's name, which Tamarin passes to an oracle. -/
  lemma : String
  /-- The moves on the path that cost fuel. -/
  depth : Nat
  /-- The leaf. -/
  ctx : Ctx Sig
  /-- **The cases of the model's source of each symbol's `KU`**, Tamarin's precomputed source of
  `KU(f(t₁, …, tₙ))` (`pcSources`): the entry of the model's table for `f`, or, where the model
  has none, the cases of the unfolding that computes such an entry
  (`Search.Heuristic.withSources`); empty unless the heuristic reads them (`readsSources`). -/
  symbolCases : List (Sig.FunSym × Thunk (Option Nat)) := []
  /-- **The constructors whose logged `KU` the search splits at once**, as the criteria's data
  say (`CriteriaData.transparent`): implicit pairing's `pair`, Tamarin's pair. -/
  transparent : List Sig.FunSym := []
  /-- **The union symbols** of the criteria's data (`CriteriaData.unions`): multiset union,
  Tamarin's union. -/
  unions : List Sig.FunSym := []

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
  /-- **It ranks across tiers**: the search offers it the moves of every tier after its
  simplification tiers at once (`Search.acrossTierMoves`), not those of the first tier that has
  one, as Tamarin ranks every open goal.  The search's own order keeps its tiers. -/
  acrossTiers : Bool := false
  /-- **No collision through a lineage**, as Tamarin has none: the search proposes no
  `chainUnique` and no `consumerCollide` (`Search.chainUniqueMoves`,
  `Search.consumerCollideMoves`), and merges the steps that take one fresh name once it has
  solved their premises down to it, as Tamarin does; for a search as close to Tamarin's as it
  allows.  Tamarin's own use of its injective facts (`injectiveFactSyms`: a contradiction, and
  orderings and equalities between their instances) is the search's in both modes. -/
  tamarinLineage : Bool := false
  /-- It reads the cases of the model's sources (`LeafInfo.symbolCases`), which the search
  computes once per call where it is asked to (`Search.Heuristic.withSources`). -/
  readsSources : Bool := false
  /-- The cases of the model's source of each symbol's `KU`, each computed where first read
  (`Search.Heuristic.withSources`); none until the search is asked for them. -/
  symbolCases : List (Sig.FunSym × Thunk (Option Nat)) := []
  /-- It reads which moves unify a source case with its use (`Candidate.sourceCase`), which the
  search records on a path only where it is asked to (`Search.Memo.caseEqs`). -/
  readsSourceCases : Bool := false

namespace Heuristic

/-- The heuristic `h` under the name `name`. -/
def withName (h : Heuristic Sig) (name : String) : Heuristic Sig := { h with name }

/-- **The search's own order**: no key, each tier's moves as the search lists them. -/
def searchOrder : Heuristic Sig := { name := "search order" }

/-- **The oldest goal first**: Tamarin's presort `C`, by the goal's age (`Candidate.age`). -/
def oldestFirst : Heuristic Sig :=
  { name := "oldest first", keys := some fun _ cs => cs.map fun c => [-(c.age : Int)] }

/-- **The fewest cases first**: the one built-in order that reads the cases of every move
(`Candidate.cases`), which Tamarin's heuristics never do. -/
def fewestCases : Heuristic Sig :=
  { name := "fewest cases", keys := some fun _ cs => cs.map fun c => [-(c.cases.get : Int)] }

/-- **The reverse of the search's own order**, for stress tests. -/
def reverse : Heuristic Sig :=
  { name := "reverse", keys := some fun _ cs => cs.map fun c => [(c.order : Int)] }

/-- **Tamarin's treatment of the induction hypothesis, within the search's own order**, what
`certify by_induction` ranks a step case by where the model's heuristic is the search's own order
(`forInduction`): the disjunction an instance of the hypothesis left is split right after the chain
goals and the formulas already open, and the moves on what its branch adds come next, before the
goal's own action goals (a fresh value's `KU` among them) and premises and before the other `KU`
goals, as Tamarin ranks a disjunction right after the chain goals and its action goals before its
`KU` goals.  The search's own order defers such a split where it branches, and ranks those moves
after the other `KU` goals, as for every instance (`Search.chaseMoves`).  Otherwise the moves keep
the search's order: those before its first goal (a premise, an action or attacker knowledge), then
the hypothesis's, then the others. -/
def induction : Heuristic Sig :=
  { name := "induction"
    keys := some fun _ cs =>
      let isGoal := fun (c : Candidate Sig) => match c.view with
        | .premise .. | .action .. | .ku _ | .kd _ => true
        | _ => false
      let first := ((cs.filter isGoal).map (·.order)).foldl min cs.length
      cs.map fun c =>
        if c.order < first || (c.hypothesis && c.view == .disjunction) then [2]
        else if c.hypothesis then [1] else [0] }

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
      (List.range cs.length).map fun i => k₁.getD i [0] ++ k₂.getD i []
    acrossTiers := h₁.acrossTiers || h₂.acrossTiers
    readsSources := h₁.readsSources || h₂.readsSources
    readsSourceCases := h₁.readsSourceCases || h₂.readsSourceCases
    symbolCases := if h₁.symbolCases.isEmpty then h₂.symbolCases else h₁.symbolCases }

/-- **The heuristic of a step case of `certify by_induction`**, given the model's `h`: `h` itself
where it ranks the moves, as Tamarin ranks the goals of a step case by the heuristic it ranks every
system by, with nothing of its own for the hypothesis (the step case is the system with the
inductive formula, `ginduct`, `lib/theory/src/Theory/Constraint/System/Guarded.hs:625`, and
`execInduction`, `lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:310-327`; its goals are
ranked by `rankProofMethods`, `ProofMethod.hs:486-500`; an instance of the hypothesis is a
disjunction goal, `insertImpliedFormulas`, `Solver/Simplify.hs:410`, and `insertGoal (DisjG …)`,
`Solver/Reduction.hs:451`, ranked right after the chain goals, `smartRanking`,
`ProofMethod.hs:1104-1106`).
Where `h` is the search's own order, which keeps its tiers, Tamarin's treatment of the hypothesis
within it (`induction`). -/
def forInduction (h : Heuristic Sig) : Heuristic Sig :=
  match h.keys with
  | some _ => h
  | none => induction

/-- The heuristic for the lemma `name`, unless it is for a lemma already: the theorems of a
lemma's step cases (`step_case k of L`) rank as the lemma does with `h.forLemma "L"`. -/
def forLemma (h : Heuristic Sig) (name : String) : Heuristic Sig :=
  if h.lemma.isEmpty then { h with lemma := name } else h

end Heuristic

/-- **The heuristic a model's search runs with by default**, an instance on its registry, as its
sources are (`DefaultSources`).  `certify … ranked_by h` overrides it for one call.  A registry
with no heuristic of its own ranks by Tamarin's smart ranking (`DefaultHeuristic.ofTamarinSmart`,
`Search/TamarinRanking.lean`). -/
class DefaultHeuristic (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  heuristic : Heuristic Sig

/-- **Keys compared lexicographically, the larger first**: `true` where `a` comes no later than
`b`.  A missing component counts as `0`. -/
def keyGE : List Int → List Int → Bool
  | [], [] => true
  | [], b :: bs => 0 ≥ b && (0 > b || keyGE [] bs)
  | a :: as, [] => a ≥ 0 && (a > 0 || keyGE as [])
  | a :: as, b :: bs => a ≥ b && (a > b || keyGE as bs)

end Tamalean.Engine.Refutation
