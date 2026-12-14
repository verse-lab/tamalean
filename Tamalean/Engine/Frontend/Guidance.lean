module

/-!
# The guidance a Tamarin model gives its proof search, as data

A Tamarin model can steer Tamarin's proof search: a `heuristic:` line ranks the goals of every
lemma, a lemma's attribute `heuristic=…` ranks its own, a `tactic:` block defines a ranking that a
heuristic names as `{name}`, and the fact marks `[+]` and `[-]` make Tamarin's smart ranking solve
a fact first or last.  None of it changes the model or what a lemma states.

`tamarin_theory_file` reads all of it as Tamarin does and keeps it, as written, in the definition
`NAME.guidance : Guidance` of a model that gives any (`Tamalean/Engine/Frontend/TamarinFile.lean`).
No ranking of Tamalean reads it: `certify` ranks by its `ranked_by` clause or by the model's
`DefaultHeuristic`, Tamarin's smart ranking unless the model declares another.  The data is there
for a ranking that ports the model's guidance, which can read which ranking Tamarin gives each
lemma (`Guidance.rankingOf`) and which facts the model marks (`Guidance.marks`).
-/

@[expose] public section

namespace Tamalean.Core.Frontend.Spthy

/-- **One ranking of Tamarin's proof search**, as a `heuristic:` line or a lemma's `heuristic=`
names it (`goalRanking`, `lib/theory/src/Theory/Text/Parser/Signature.hs`). -/
inductive Ranking where
  /-- A built-in ranking, by its letter: `s` (smart, Tamarin's default), `S` (smart, loop breakers
  not delayed), `p`, `P` (SAPIC), `c`, `C` (goal number), `i`, `I` (injective). -/
  | builtin (letter : Char)
  /-- An oracle: `o` after a goal-number presort, `O` (`smart`) after a smart presort, with the
  oracle's path as written (`o "oracle.py"`), if the ranking gives one. -/
  | oracle (smart : Bool) (path : Option String)
  /-- A tactic of the model, `{name}` (its `tactic: name` block). -/
  | tactic (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- One `prio:` or `deprio:` clause of a `tactic:` block: the ranking function it names
(`{smallest}`), if any, and its tests, each a disjunction as written (`regex "…" | isFactName
"…"`). -/
structure TacticClause where
  ranking : Option String := none
  tests : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- **A `tactic:` block** (`tactic`, `lib/theory/src/Theory/Text/Parser/Tactics.hs`): its name,
its `presort:` ranking (a letter, as written), and its `prio:` and `deprio:` clauses. -/
structure TacticBlock where
  name : String
  presort : Option String := none
  prio : List TacticClause := []
  deprio : List TacticClause := []
  deriving Repr, DecidableEq, Inhabited

/-- Where a marked fact is: a premise, an action or a conclusion of a rule, or an action atom of a
lemma. -/
inductive MarkPlace where
  | premise | action | conclusion | lemma
  deriving Repr, DecidableEq, Inhabited

/-- **A fact mark** `[+]` or `[-]` (`isSolveFirstFact`, `isSolveLastFact`,
`lib/theory/src/Theory/Model/Fact.hs`): the rule or lemma it is in (`owner`), where in it, the
fact's position there (from `0`: among the rule's premises, actions or conclusions, or among the
lemma's action atoms), the fact's name, and whether it is `[+]` (`first`, solved first) or `[-]`
(solved last). -/
structure FactMark where
  place : MarkPlace
  owner : String
  index : Nat
  fact : String
  first : Bool
  deriving Repr, DecidableEq, Inhabited

/-- **The guidance a model gives Tamarin's proof search**: the rankings of its `heuristic:` line,
each lemma's `heuristic=` rankings (the first such attribute, as Tamarin takes it), its `tactic:`
blocks, and its fact marks, in the order of the file. -/
structure Guidance where
  heuristic : List Ranking := []
  lemmas : List (String × List Ranking) := []
  tactics : List TacticBlock := []
  marks : List FactMark := []
  deriving Repr, DecidableEq, Inhabited

/-- **The rankings Tamarin gives the lemma `lemma`**, by its precedence without a command line
(`selectHeuristic`, `lib/theory/src/Theory/Proof.hs`): the lemma's `heuristic=`, else the theory's
`heuristic:` line, else its default, the smart ranking `s`.  A ranking string is used one letter
per proof depth, in turn. -/
def Guidance.rankingOf (g : Guidance) (lemma : String) : List Ranking :=
  match g.lemmas.lookup lemma with
  | some r => r
  | none => if g.heuristic.isEmpty then [.builtin 's'] else g.heuristic

/-- The marked premises of the rules, as `(rule, premise position)`, for the marks `[+]`
(`first`) or `[-]`: the facts Tamarin's smart ranking solves first, or last, when their premise
is a goal. -/
def Guidance.markedPremises (g : Guidance) (first : Bool := true) : List (String × Nat) :=
  g.marks.filterMap fun m =>
    if m.place == .premise && m.first == first then some (m.owner, m.index) else none

end Tamalean.Core.Frontend.Spthy
