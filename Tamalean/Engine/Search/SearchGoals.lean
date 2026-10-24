import Tamalean.Engine.Search.Driver
import Tamalean.Engine.Search.LeafHints
import Tamalean.Engine.Search.RefutationGraph
import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Engine.Search.Reachable
import Tamalean.Engine.Proof.Checker.LemmaReuse

/-!
# Why a search fails: the solved check, the goal table, and the dead ends

The search never backtracks: at every node it commits to the first accepted move, and only the
checker's case splits branch (`RefutationSearch`).  So when it fails, some branch ends in a
leaf it could not close, and what matters is *why*.  A leaf is **solved** when it passes the
solved check (`SolvedForm.solvedB`, `SolvedCheck.lean`): it then describes a non-redundant trace
that the trace's construction builds, the lemma is probably false, and the leaf is a candidate
attack.  A leaf that is neither closed nor solved fails a condition of the check, and its
report names the first one, and says what the search has for it (`leafDeadEnd`):

* **the fuel** — the path used up its proof steps, with the move the search would take next;
* **a gate of the search** withholds the move for that condition: **a missing source** (an
  attacker fact no source refinement abstracts in this context and that is no premise of a
  node, which the search solves by the rules and by chains, or a fact whose last-resort schema
  declines it: the fact, resolved, who consumes it, and which refinement declined), or a chain that
  waits at a message variable.  No bound of the search withholds a move: past each bound, the
  search takes the move in a later tier (`deferredMoves`, `backstopMoves`), and the goal table
  reads the gates of the last tier;
* **unverifiable** — the fact was solved by a source case that records no derivation, so no
  trace can be built from the leaf, and it is no attack;
* **a move the search does not propose** — the checker accepts a move for the condition, and no
  generator of the search proposes it at this leaf;
* **stuck** — the checker accepts no move for the condition: the search has no way on, and the
  report says so in that word, with the reason where the failure is a gap the search is known
  to have, or the leaf is outside the scope the check is designed for (`stuckReason`,
  `scopeNotes`).  A leaf whose path does not replay has no certificate, and the report says so.

Which reductions answer a failing condition is a table of this module (`answers`).  It is for
the reports only: nothing is proved about it, and it decides no move.

**The goal table.**  Like Tamarin, which classifies a constraint system by its open goals
(`openGoals`, `Theory/Constraint/Solver/Goals.hs`), `openGoals` reads the goals of a leaf off
its context and its path's bookkeeping.  It reads the context, as everything here does, through
its expansion (`readCtx`), as the search reads it.  It is not a second implementation of the search: it
runs the move generators' own gates (`premiseGate`, `lastResortGate`, `originMove?`,
`formulaMove?`, `saturationMove?`) and records what they decide instead of dropping
the goals they withhold.  A goal is `open` when a generator proposes a move for it that the
checker accepts, `blocked` when a gate withholds it (or the checker refuses the move), `solved`
when the gates say the path is done with it, and `trivial` when it is one of Tamarin's trivial
goals: `KU` of a message variable nothing constrains, or of a public name.  A goal's `solved` is
the search's notion, not the check's: an action is solved when its slot has a rule, a reachable
fact when its pattern was chased on the path (the search does not chase it again; the table has
one entry per fact pattern, at its frontmost occurrence, as the search's `dedupFirst` does, not
one per occurrence), a formula when it was opened.  The table says which gate withholds the
move for a failing condition, and a report lists its other blocked goals.

**The order in which leaves are tried for a trace** is the table's alone (`tableRank`): a leaf
where no goal is open or blocked first, then a missing source, a move the checker refuses, and
the fuel last.
`certify` builds a trace from every leaf in that order, whatever the check says of it, and takes
the first on which the Boolean the kernel then evaluates is true (`Wanted.accepts`).

**A leaf of a step tactic** has no recorded path, and so no certificate for the check: the
instances of its steps and the source cases that solved its facts are read off the path.  The
check runs on it with an empty certificate.  Where it fails, the dead end is the goal table's:
its most telling blocked goal, or **nothing left to do** when no goal is open or blocked, with
the note that the leaf is not checked.

**What a leaf of a report is not.**  The search closes a branch as soon as the checker's
closer does (`leafCloses`), so no report shows a leaf with a contradiction the closer
recognizes.  Among those: a cycle among its orderings through its slot equalities
(`cyclicOrder`), a negated equality of two slots it identifies (`slotEqClash`), a slot between
two that no step lies between (`adjacentClash`), and an equation of a metavariable with a term
that has it strictly inside, below symbols the theory cannot remove (`occursClash`).  Two nodes
of one step the search equates parameter by parameter (`nodeEq`), and the check reads the leaf
as it is: two instances whose parameters are equal, or equal modulo the theory, are one.

When several leaves fail, the report names the most telling: a solved leaf first, then a leaf
the search is stuck at, a missing source, a source case without a derivation, a chain that
waits at a variable, a move the checker refuses or the search does not propose, and the fuel
last.  The report runs the solved check on its leaves with the assembly in the order of
preference of the classes first, and searches the other orders only where the leaf it names
depends on them (`reportVerdicts`): on a leaf whose order of preference fails, that search can
take hundreds of thousands of assemblies.  A leaf whose order of preference fails, and which
comes after the first solved leaf, is left **undecided**: no other headline differs from the one
the solved check gives.  Everything here is untrusted and display only: it decides no move, so
the search's choices, and the plans it emits, are what they were.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Graph (Printer stepText buildGraphWith renderText)

variable {Sig : GProtocolSignature}

/-! ## Goals, and what blocks them -/

/-- A goal of a leaf, the counterpart of one of Tamarin's goals. -/
inductive GoalKey (Sig : GProtocolSignature) where
  /-- An observed action whose step is not known (no rule at its slot). -/
  | action (A : GActionPattern Sig) (slot : TimeMetaId)
  /-- A reachable fact, its producer to chase: one entry per fact pattern, at its frontmost
  occurrence `slot` (the one `producer` consumes), as the search tracks facts. -/
  | premise (F : GFactPattern Sig) (slot : TimeMetaId)
  /-- A conjunction or disjunction not decomposed, an existential not opened. -/
  | formula (φ : NNFFormula Sig)
  /-- A pending instance of a guarded universal. -/
  | inst (φ : NNFFormula Sig) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
  /-- An equation a split or a decomposition solves. -/
  | equation (l r : Sig.GTermPattern)
  /-- A `KU t` to log, which a guard match needs. -/
  | log (t : Sig.GTermPattern) (slot : TimeMetaId)
  /-- A chain from conclusion `k` of `#s` to premise `l` of `#t` (`Constraint.chain`), Tamarin's
  chain goal. -/
  | chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)

/-- What keeps the search from a goal. -/
inductive Blocked (Sig : GProtocolSignature) where
  /-- No source covers the fact `F` in this context: an attacker fact no source refinement
  abstracts, or a fact whose last-resort schema declines it; `declined` names the refinement
  that matches it and declines. -/
  | noSource (F : GFactPattern Sig) (declined : List String)
  /-- The checker refuses the move the search proposes. -/
  | notAccepted (r : Reduction Sig)
  /-- The fact was solved by the source case `caseDesc` of `source`, which records no
  derivation: the leaf is unverifiable there (the solved check's `AttackerFailure.inexact`). -/
  | inexact (source caseDesc : String)
  /-- A chain that starts at the message variable `x`: it waits until the variable has a value,
  as Tamarin's chain goals do (`openGoals`). -/
  | openChain (x : TermMetaId)

/-- The status of a goal, as the move generators' gates decide it. -/
inductive GoalStatus (Sig : GProtocolSignature) where
  /-- The gates say the path is done with it (see the module doc for what that means). -/
  | solved
  /-- One of Tamarin's trivial goals, which the search does not solve. -/
  | trivial
  /-- A generator proposes `moves` for it, which the checker accepts. -/
  | open (moves : List (Reduction Sig))
  /-- A gate withholds it, or the checker refuses its move. -/
  | blocked (b : Blocked Sig)

/-- Why a leaf is a dead end.  A leaf is solved, or it fails a condition of the solved check
(`SolvedForm.firstFailure`), and the other constructors say what keeps the search from that
condition; or a report left it undecided. -/
inductive DeadEnd (Sig : GProtocolSignature) where
  /-- The leaf is solved: it passes the solved check (`SolvedForm.solvedB`). -/
  | solved
  /-- The checker accepts no move for the condition the leaf fails: the search is stuck. -/
  | stuck
  /-- A gate of the search withholds its move for the condition the leaf fails: the goal `g` is
  blocked by `why`. -/
  | withheld (g : GoalKey Sig) (why : Blocked Sig)
  /-- The checker accepts the move `r` for the condition the leaf fails, and the search does not
  propose it there. -/
  | notProposed (r : Reduction Sig)
  /-- The fuel ran out; `next` is the move the search would take. -/
  | fuel (next : Option (Reduction Sig))
  /-- The search did not explore the case further.  Below an attacker move by the rules or a chain,
  the search leaves `rawLeafBound` open leaves.  Past that budget, `certify`'s search explores a
  case by the steps that cost no fuel only (`free` is true), and `refute`'s outline leaves the case
  open (`free` is false).  `next` is the move the search would take. -/
  | unexplored (next : Option (Reduction Sig)) (free : Bool)
  /-- A leaf of a step tactic, whose path is not recorded, so that the solved check has no
  certificate for its steps, and at which no goal of the table is open or blocked. -/
  | unchecked
  /-- The leaf's path does not replay (`why`), so that the solved check has no certificate for
  it (`SolvedForm.leafFailure`). -/
  | unreplayed (why : String)
  /-- A report did not decide whether the leaf is solved (`reportVerdicts`): the leaf passes
  every condition of the solved check before the assembly, the trace's construction in the order
  of preference of its classes is blocked (`why`), and a leaf before it is solved. -/
  | undecided (why : String)

/-- Ranking of what blocks a goal: a missing source first, then a source case without a
derivation, a chain that waits at a variable, then a move the checker refuses. -/
def Blocked.priority : Blocked Sig → Nat
  | .noSource .. => 4
  | .inexact .. => 3
  | .openChain .. => 2
  | .notAccepted .. => 1

/-- Ranking of dead ends: a solved leaf > a leaf the search is stuck at (or, for a step tactic's
leaf, nothing left to do) > a missing source > a source case without a derivation > a chain
from a variable > a move the checker refuses, or one the search does not propose > the fuel.  A
leaf a report leaves undecided ranks with the fuel: a solved leaf comes before it. -/
def DeadEnd.priority : DeadEnd Sig → Nat
  | .solved => 6
  | .stuck | .unchecked | .unreplayed _ => 5
  | .withheld _ b => b.priority
  | .notProposed _ => 1
  | .fuel _ | .unexplored _ _ | .undecided _ => 0

/-- The first element of `xs` whose rank is highest. -/
def firstBest (rank : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
      match firstBest rank xs with
      | some y => if rank y ≤ rank x then some x else some y
      | none => some x

/-! ## The goal table -/

/-- The status of a goal the move `r` works on, at `ctx` whose supply is `next`: `open` when the
checker accepts it with progress (as `acceptedMoves` does), `solved` when it accepts it and it
adds nothing the context does not hold, `blocked` when it refuses it. -/
def moveStatus (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) : GoalStatus Sig :=
  match prunedCases registry refs next ctx r with
  | none => .blocked (.notAccepted r)
  | some [] => .open [r]
  | some ctxs => if progresses ctx ctxs then .open [r] else .solved

/-- The source refinement that matches the attacker fact `F` first (the one `resolveSources`
takes) and gives it no finite source cases in `ctx`, described. -/
def declinedBy (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) (F : GFactPattern Sig) : List String :=
  match refs.zipIdx.find? (fun (r, _) => (matchFactPat r.pattern F []).isSome) with
  | none => []
  | some (r, i) =>
      let why := match (registry.resolveSources refs F).refined with
        | some rs =>
            if (rs.alternatives next (readCtx ctx)).isSome then none
            else some "declines this context"
        | none => some "has no refinement"
      why.toList.map fun why =>
        s!"the source refinement for {r.pattern} (#{i + 1} of the {refs.length} in use) \
matches it but {why}"

/-- The goal table of `ctx`, whose path's bookkeeping is `memo` and whose supply is `next`: its
formulas, its observed actions, its reachable facts, the pending instance of a guarded universal,
and the equations a move solves, each with its status as the move generators' gates decide it. -/
def openGoals (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (GoalKey Sig × GoalStatus Sig) :=
  -- the checker's cases are those of the context as it is; the goals are read off its expansion
  let status := moveStatus registry refs next ctx
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let fresh := freshMetasR defs n rc
  -- Tamarin's trivial `KU` goals: a message variable nothing constrains, or a public name
  let trivialKU := fun (t : Sig.GTermPattern) => unconstrainedMeta defs n fresh t ||
    match resolveN defs n t with
    | .const _ => true
    | _ => false
  let formulas := (formulaList rc).eraseDups.filterMap fun φ =>
    (formulaMove? rc memo φ).map fun m => match m with
      | none => (GoalKey.formula φ, GoalStatus.solved)
      | some r => (.formula φ, status r)
  let obs := observedList rc
  let actions := obs.eraseDups.map fun (A, s) =>
    let r := Reduction.solveAction s A
    (GoalKey.action A s, match originMove? (kuSettled registry D ctx) ctx A s r
        (kdForbidden D) with
      | none =>
          -- a logged `KU` that no source solves is solved with the premises, by the rules
          match A with
          | .KU t =>
              if (loggedKUGoals rc).contains (t, s) then
                match rawLoggedKUMove? registry D ctx t s with
                | some m => status m
                | none => .trivial
              else GoalStatus.solved
          | _ => GoalStatus.solved
      | some m =>
          -- `kuDiscipline` drops an origin on `KU` of an unconstrained variable or a public name
          if (kuOriginOf m).any fun p => unconstrainedMeta defs n fresh p || publicName defs n p
          then .trivial
          else status m)
  let worth := lastResortWorth registry ctx
  let premises := (openPremises registry ctx).map fun (F, s) =>
    -- the gates of the search's last tier (`bounded := false`, `backstops := false`): the last
    -- tier proposes a chase that a bound deferred, as it proposes any other
    let gate := match premiseGate registry refs D ctx memo F next (bounded := false)
        (backstops := false) with
      | .lastResort => lastResortGate registry refs D ctx memo worth F next (bounded := false)
          (backstops := false)
      | g => g
    (GoalKey.premise F s,
      match gate with
      -- (`lastResortGate` never answers `.lastResort`: a last-resort fact it lets through is
      -- proposed, as a fact `premiseGate` lets through; and with `bounded := false` and
      -- `backstops := false` neither answers `.deferred`)
      | .chase | .lastResort | .deferred => status (premiseMove refs ctx F s)
      | .chased => .solved
      -- split into its components' `KU` (`eagerSplitMoves`), as Tamarin's `insertAction` does
      | .split => .solved
      | .trivial => .trivial
      | .noSource =>
          -- solved by the rules and by chains (`rawAttackerMove?`), if it is a goal
          match rawAttackerMove? registry refs D ctx F s with
          | some r => status r
          | none =>
            match F with
            | .KU t => if trivialKU t then .trivial
                else .blocked (.noSource F (declinedBy registry refs next ctx F))
            | _ => .blocked (.noSource F (declinedBy registry refs next ctx F)))
  let satKey := fun (r : Reduction Sig) => match r with
    | .instantiate φ σ ρ => GoalKey.inst φ σ ρ
    | .kuLog t s => .log t s
    | _ => .formula .tt
  -- the instances that the search's last tier proposes: past `reuseChainBound` too
  let saturation := match saturationStep? registry ctx memo next (chainBound := false) with
    | some r => [(satKey r, status r)]
    | none => []
  let equations := (equationMoves registry ctx ++ splitAtomsMoves registry ctx
      ++ splitEqMoves registry ctx ++ variantEquationMoves registry ctx memo).filterMap fun r =>
    let key : Option (GoalKey Sig) := match r with
      | .splitAtoms l r => some (.equation l r)
      | .splitEq a b => some (.equation (.metaVar a) (.metaVar b))
      | .decomposeTermEq l r => some (.equation l r)
      | .variants l r => some (.equation l r)
      | .irreducibleEq l r _ _ => some (.equation l r)
      | .rewriteObserved _ src dst => some (.equation src dst)
      | _ => none
    key.map (·, status r)
  -- the chains: unfolded, waiting at a message variable, or a goal
  let chains := rc.filterMap fun c => match c with
    | .chain s k t l => some (GoalKey.chain s k t l,
        if chainUnfolded rc s k t l then GoalStatus.solved
        else match chainWaitsAt? registry ctx s k with
          | some x => .blocked (.openChain x)
          | none =>
              -- the receiving node's output first, as `chainMoves` proposes it, and the next step
              -- past `chainDepthBound` too, as the search's last tier does
              match (chainMoves registry ctx (backstops := false)).find? fun r => match r with
                | .chainStep s' k' t' l' => s' == s && k' == k && t' == t && l' == l
                | .solvePremise s' _ => s' == s
                | _ => false with
              | some r => status r
              | none => .solved)
    | _ => none
  chains ++ formulas ++ actions ++ premises ++ saturation ++ equations

/-- The most telling blocked goal of a goal table: what a gate of the search withholds.  (An
`open` goal cannot occur at a leaf with no accepted move, as the table runs the search's own
generators; it would be reported as a move the search did not take.) -/
def blockedGoal (goals : List (GoalKey Sig × GoalStatus Sig)) :
    Option (GoalKey Sig × Blocked Sig) :=
  let blocked := goals.filterMap fun (g, st) => match st with
    | .blocked b => some (g, b)
    | .open (r :: _) => some (g, .notAccepted r)
    | _ => none
  firstBest (·.2.priority) blocked

/-- **The order in which the open leaves are tried for a trace**: the rank of a leaf as its goal
table alone ranks it, without the solved check: out of fuel 0, a blocked goal by what blocks it,
and 5 for a leaf where no goal is open or blocked. -/
def tableRank (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Nat :=
  let move := if l.fuelOut || l.unexplored then
      (acceptedMoves registry refs D l.ctx l.memo l.next).head?
    else none
  match move with
  | some _ => 0
  | none =>
      match blockedGoal (openGoals registry refs D l.ctx l.memo l.next) with
      | some (_, b) => b.priority
      | none => 5

/-! ## From a failing condition to the search

A leaf that is not solved fails a condition of the solved check, and the report says what the
search has for it: a move the fuel or a gate kept it from, a move the checker accepts and the
search does not propose, or none.  The map from a failure to the reductions that answer it is
display only: nothing is proved about it, and it decides no move. -/

/-- **The reductions that answer a failure** of the solved check at `ctx`, in the order the
search would try them; none for a failure a closer answers, or nothing does. -/
def answers (ctx : Ctx Sig) : SolvedForm.Failure Sig → List (Reduction Sig)
  | .equations (.equation l r) => [.decomposeTermEq l r, .variants l r, .variants r l]
  | .graph (.twoRules _ _ s t) => if s.val ≤ t.val then [.nodeEq s t] else [.nodeEq t s]
  | .graph (.twoInstances _ s t) => if s.val ≤ t.val then [.nodeEq s t] else [.nodeEq t s]
  | .graph (.notBefore i j) => [.splitNotBefore i j]
  | .goal (.premise (.unsupplied _ s (some l))) => [Reduction.solvePremise s l]
  | .goal (.premise (.unsupplied F s none)) =>
      (match openPosition? ctx F s with
        | some l => [Reduction.solvePremise s l]
        | none => []) ++ [.producerAt F s, .producer F]
  | .goal (.premise (.freshTwice n s t)) =>
      [.freshUnique n] ++ (if s.val ≤ t.val then [.nodeEq s t] else [.nodeEq t s])
  | .goal (.action (.foreignAction A s)) => [.solveAction s A]
  | .goal (.action (.actionWithoutStep A s)) => [.solveAction s A]
  | .goal (.attacker (.unexplained F s)) =>
      let rc := readCtx ctx
      match F with
      | .KU t =>
          (if rc.contains (Constraint.observed (.KU t) s) then [Reduction.solveAction s (.KU t)]
            else []) ++
          match loggedKUBefore? rc id t s with
          | some (p, t') => [Reduction.solveAction p (.KU t')]
          | none => []
      | .KD _ =>
          match openPosition? ctx F s with
          | some l => [Reduction.solvePremise s l]
          | none => []
      | _ => []
  | .goal (.formula (.unopened φ)) =>
      match φ with
      | .and _ _ | .or _ _ => [.decomposeFormula φ]
      | .exT _ _ => [.openExistsAction φ, .openExistsFormula φ]
      | .exM _ _ _ => [.openExistsMsg φ]
      | _ => []
  | .goal (.formula (.uninstantiated r)) | .normalForm (.unsplit r) | .normalForm (.unmerged r)
  | .normalForm (.unordered r) => [r]
  | .goal (.attacker (.openChainAt s k t l)) => [.chainStep s k t l]
  | _ => []

/-- The checker over the traces the criteria keep accepts the move `r` at `ctx`, whose supply is
`next`, with progress: it closes every case, or adds a constraint the context does not hold. -/
def acceptsMove (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) : Bool :=
  match prunedCasesR registry refs D next ctx r with
  | some [] => true
  | some ctxs => progresses ctx ctxs
  | none => false

/-- The goal of the table that the move `r` works on, if a gate blocks it. -/
def gateOf (goals : List (GoalKey Sig × GoalStatus Sig)) (r : Reduction Sig) :
    Option (GoalKey Sig × Blocked Sig) :=
  goals.findSome? fun (g, st) =>
    match st with
    | .blocked b =>
        let mine : Bool := match r, g with
          | .producer F, .premise F' _ | .producerAt F _, .premise F' _ => F == F'
          | .solvePremise t _, .premise _ s => t == s
          | .solveAction s A, .action A' s' => A == A' && s == s'
          | .kuFact t s, .action A' s' => A' == .KU t && s == s'
          | .chainStep s k t l, .chain s' k' t' l' => s == s' && k == k' && t == t' && l == l'
          | .instantiate .., .inst .. | .kuLog .., .log .. => true
          | .decomposeFormula φ, .formula φ' | .openExistsAction φ, .formula φ'
          | .openExistsFormula φ, .formula φ' | .openExistsMsg φ, .formula φ' => φ == φ'
          | _, _ => false
        if mine then some (g, b) else none
    | _ => none

/-- The source refinement that resolves the fact `F` (the first whose pattern matches it), as
a report names it. -/
def sourceOf {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) : String :=
  match refs.zipIdx.find? (fun (r, _) => (matchFactPat r.pattern F []).isSome) with
  | some (r, i) => s!"the source refinement for {r.pattern} (#{i + 1} of the {refs.length} in use)"
  | none => "the raw sources"

/-- **What a leaf is to a report**: its dead end, the first condition of the solved check it
fails (none for a solved leaf, for a leaf whose path does not replay, and for a step tactic's
leaf whose check has no certificate), and its goal table. -/
structure Verdict (Sig : GProtocolSignature) where
  deadEnd : DeadEnd Sig
  unsolved : Option (SolvedForm.Failure Sig) := none
  goals : List (GoalKey Sig × GoalStatus Sig) := []

/-- **The dead end of an open leaf whose solved check gives `failure`**
(`SolvedForm.leafFailure`).  The leaf is solved when it passes the check.  A leaf whose path does
not replay has no certificate, and its dead end says so.
Otherwise it fails a condition, and the dead end says what the search has for it: out of fuel
with the next move when the fuel ran out where a move is accepted; a source case without a
derivation; else the first reduction that answers the failure (`answers`) and that the checker
accepts, with the gate of the search that withholds it (`gateOf`), or as a move the search does
not propose; and stuck when there is none.

`recorded` says that the leaf's path is recorded, as it is for a leaf of `certify`'s search.  A
step tactic's leaf has none, and with it no certificate for its steps: when the check fails
there, the dead end is the goal table's, as before the check (`blockedGoal`, else `unchecked`). -/
def leafVerdict (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (recorded : Bool) (l : OpenLeaf Sig)
    (failure : Except String (Option (SolvedForm.Failure Sig))) : Verdict Sig :=
  match failure with
  | .error why =>
      { deadEnd := .unreplayed why, goals := openGoals registry refs D l.ctx l.memo l.next }
  | .ok none => { deadEnd := .solved, goals := openGoals registry refs D l.ctx l.memo l.next }
  | .ok (some f) =>
      let move := if l.fuelOut || l.unexplored then
          (acceptedMoves registry refs D l.ctx l.memo l.next).head?
        else none
      match move with
      | some (r, _) =>
          { deadEnd := if l.unexplored then .unexplored (some r) l.fuelOut else .fuel (some r),
            unsolved := some f }
      | none =>
          let goals := openGoals registry refs D l.ctx l.memo l.next
          if !recorded then
            match blockedGoal goals with
            | some (g, b) => { deadEnd := .withheld g b, goals }
            | none => { deadEnd := .unchecked, goals }
          else
            let deadEnd := match f with
              | .goal (.attacker (.inexact F s case)) =>
                  DeadEnd.withheld (.premise F s) (.inexact (sourceOf refs F) case)
              | f =>
                  match (answers l.ctx f).find? (acceptsMove registry refs D l.next l.ctx) with
                  | some r =>
                      match gateOf goals r with
                      | some (g, b) => .withheld g b
                      | none => .notProposed r
                  | none => .stuck
            { deadEnd, unsolved := some f, goals }

/-- **The dead end of an open leaf**: its verdict (`leafVerdict`) on the solved check, with the
certificate its path gives and the seeded lemmas `lemmas` (`SolvedForm.leafFailure`). -/
def leafDeadEnd (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (recorded : Bool)
    (l : OpenLeaf Sig) : Verdict Sig :=
  leafVerdict registry refs D recorded l (SolvedForm.leafFailure registry refs D lemmas l)

/-! ## Failures -/

/-- A failed search, reported at one of its leaves: the leaf's dead end and the first condition
of the solved check it fails, the leaf and its path's bookkeeping, the path of moves from the
root, the leaf's goal table, and the headlines of the dead ends of the other leaves that fail,
in the search's order. -/
structure Failure (Sig : GProtocolSignature) where
  deadEnd : DeadEnd Sig
  unsolved : Option (SolvedForm.Failure Sig) := none
  leaf : Ctx Sig
  memo : Memo Sig
  path : List (PathStep Sig)
  others : List (GoalKey Sig × GoalStatus Sig)
  rest : List String := []

/-- The rank of a failure: its dead end's. -/
def Failure.priority (f : Failure Sig) : Nat := f.deadEnd.priority

/-! ## Rendering

A report prints the leaf as the visualizer prints a context (`RefutationGraph`), with its
term patterns resolved through the leaf's definitions — the value of a metavariable the context
knows is printed instead of the metavariable — and each remaining metavariable marked with the
sort the context gives it: `~?n` fresh, `$?n` public. -/

section Sorted
variable {TSig : GTermSignature}

mutual
/-- A term pattern, printed as `toString` prints it, with each metavariable's sort marked by
`sigil` (`~` fresh, `$` public, or nothing). -/
def sortedPat (sigil : TermMetaId → String) : GTermPattern TSig → String
  | .metaVar id => s!"{sigil id}?{id.val}"
  | .fresh n => s!"~{n}"
  | .const s => s!"${s}"
  | .func f args => s!"{TSig.funName f}({String.intercalate ", " (sortedPats sigil args)})"

/-- `sortedPat` on each pattern. -/
def sortedPats (sigil : TermMetaId → String) : List (GTermPattern TSig) → List String
  | [] => []
  | p :: ps => sortedPat sigil p :: sortedPats sigil ps
end

end Sorted

/-- The printers of a report on the leaf `ctx`: every pattern resolved through the leaf's
definitions, and every pattern as it stands (for the steps that solve equations, which the
resolution would print as trivial), both with the metavariables marked with their sorts. -/
def leafPrinters (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Printer Sig × Printer Sig :=
  let ctx := readCtx ctx
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let sorted := fun (fresh : Bool) => ctx.filterMap fun c =>
    let subject := match c with
      | .termCondition (.isFresh p) => if fresh then some p else none
      | .termCondition (.isConst p) => if fresh then none else some p
      | _ => none
    subject.bind fun p => match resolveN defs n p with
      | .metaVar m => some m
      | _ => none
  let fresh := sorted true
  let pub := sorted false
  let sigil := fun (m : TermMetaId) =>
    if fresh.contains m then "~" else if pub.contains m then "$" else ""
  -- a metavariable printed as it stands has the sort of what it resolves to
  let rawSigil := fun (m : TermMetaId) => match resolveN defs n (.metaVar m) with
    | .metaVar m' => sigil m'
    | _ => ""
  (⟨fun p => sortedPat sigil (resolveN defs n p)⟩, ⟨sortedPat rawSigil⟩)

/-- The printer of a report on the leaf `ctx`: every pattern resolved through the leaf's
definitions, its metavariables marked with their sorts. -/
def leafPrinter (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Printer Sig :=
  (leafPrinters registry ctx).1

/-- A move, as the tactic that selects it and what it does, printed with `pr`, or with `raw` when
it solves an equation. -/
def moveText (pr raw : Printer Sig) (ctx : Ctx Sig) (r : Reduction Sig) : String :=
  let (t, d) := match r with
    | .rewriteFact .. | .rewriteObserved .. | .decomposeTermEq .. | .splitEq .. | .splitAtoms ..
    | .nodeEq .. =>
        stepText raw ctx r
    | _ => stepText pr ctx r
  if t.isEmpty then d else s!"`{t}` — {d}"

/-- The leaf as a report draws it: its expansion (`readCtx`), without the equations that define a
metavariable (the printer substitutes them) and without the sort conditions on metavariables (it
marks them). -/
def displayCtx (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Ctx Sig :=
  let ctx := readCtx ctx
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  ctx.filter fun c => match c with
    | .formula (.atom true (.mEq a b)) => resolveN defs n a != resolveN defs n b
    | .termCondition (.isFresh p) | .termCondition (.isConst p) =>
        match resolveN defs n p with
        | .metaVar _ | .fresh _ | .const _ => false
        | _ => true
    | _ => true

/-- `n` and the noun, singular or plural. -/
def plural (n : Nat) (one many : String) : String :=
  s!"{n} {if n == 1 then one else many}"

/-- A goal, printed. -/
def GoalKey.render (pr : Printer Sig) : GoalKey Sig → String
  | .action A s => s!"{pr.act A} at #{s.val}"
  | .premise F s => s!"{pr.fact F} at #{s.val}"
  | .formula φ => pr.formula φ
  | .inst φ _ _ => s!"an instance of {pr.formula φ}"
  | .equation l r => s!"{pr.pat l} = {pr.pat r}"
  | .log t s => s!"logging KU({pr.pat t}) at #{s.val}"
  | .chain s k t l => s!"the chain (#{s.val}, {k}) ~~> (#{t.val}, {l})"

/-- The rule instance at `slot`, if the context has one. -/
def ruleAtSlot (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (readCtx ctx).findSome? fun c => match c with
    | .ruleAt R q => if q == slot then some R else none
    | _ => none

/-- The rule instances the step at `slot` feeds, following a happens-before edge to a slot with
a rule while the steps are the attacker's, at most `fuel` edges. -/
def feedsFrom (ctx : Ctx Sig) : Nat → TimeMetaId → List String
  | 0, _ => []
  | fuel + 1, slot =>
      let next := (readCtx ctx).findSome? fun c => match c with
        | .formula (.atom true (.tLt a b)) =>
            if a == slot then (ruleAtSlot ctx b).map (b, ·) else none
        | _ => none
      match next with
      | some (b, R) =>
          s!"{R.rule.name} at #{b.val}"
            :: (if R.role matches .attacker then feedsFrom ctx fuel b else [])
      | none => []

/-- Who needs the fact `F` at `#s`: the step consuming it there and, when that is the attacker's,
the steps its conclusion feeds; or, at a slot without a step (an ingredient of a source case),
the steps it is needed before. -/
def consumerText (pr : Printer Sig) (ctx : Ctx Sig) (F : GFactPattern Sig) (s : TimeMetaId) :
    Option String :=
  let ctx := readCtx ctx
  let feeds := fun (xs : List String) => String.join (xs.map (", which feeds " ++ ·))
  match ruleAtSlot ctx s with
  | some R =>
      let consumed := ctx.any fun c => match c with
        | .premiseAt F' q => q == s && pr.fact F' == pr.fact F
        | _ => false
      let tail := if R.role matches .attacker then feedsFrom ctx ctx.length s else []
      some ((if consumed then s!"consumed by {R.rule.name} at #{s.val}"
        else s!"needed by {R.rule.name} at #{s.val}") ++ feeds tail)
  | none =>
      match feedsFrom ctx ctx.length s with
      | [] => none
      | x :: xs => some (s!"needed before {x}" ++ feeds xs)

/-- The fresh values of `ctx` consumed at more than one step that the context does not
identify (`pendingFresh`, the collisions the search takes before any other move), with the slots
of the steps.  At a leaf where no move is accepted these are the collisions the checker does not
accept there. -/
def pendingCollisions (registry : GRuleRegistry Sig) (pr : Printer Sig) (ctx : Ctx Sig) :
    List String :=
  (pendingFresh registry ctx).map fun (r, members) =>
    let slots := ((members.map (·.2.val)).eraseDups).mergeSort
    s!"Fr({pr.pat r}) at {String.intercalate ", " (slots.map (s!"#{·}"))}"

/-- The status of a goal, in a word or two. -/
def GoalStatus.render : GoalStatus Sig → String
  | .solved => "solved"
  | .trivial => "trivial"
  | .open _ => "open"
  | .blocked (.noSource ..) => "no source"
  | .blocked (.notAccepted _) => "its move is not accepted"
  | .blocked (.inexact ..) => "source case without a derivation"
  | .blocked (.openChain _) => "chain from a variable"

/-! ### The failing condition

A leaf that is not solved is reported with the first condition of the solved check it fails,
by name, and what fails there. -/

/-- A constraint, printed for a report. -/
def constraintText (pr : Printer Sig) : Constraint Sig → String
  | .formula φ => pr.formula φ
  | .factInState F s => s!"{pr.fact F} in the state at #{s.val}"
  | .premiseAt F s => s!"the premise {pr.fact F} at #{s.val}"
  | .frPremise n s => s!"the premise Fr({pr.pat n}) at #{s.val}"
  | .conclusionAt F s => s!"the conclusion {pr.fact F} at #{s.val}"
  | .ruleAt R s => s!"{R.name} at #{s.val}"
  | .termCondition c => toString c
  | .node s n => s!"the step {n.rule.name}({pr.pats (n.rule.rule.params.map n.σ)}) at #{s.val}"
  | .edge s k t l => s!"the edge from conclusion {k} at #{s.val} to premise {l} at #{t.val}"
  | .chain s k t l => s!"the chain from conclusion {k} at #{s.val} to premise {l} at #{t.val}"
  | .irreducible p => s!"{pr.pat p} is irreducible"
  | .irreducibleAC p => s!"{pr.pat p} is irreducible modulo AC"

/-- The slot of a constraint that is at one. -/
def constraintSlot? : Constraint Sig → Option TimeMetaId
  | .factInState _ s | .premiseAt _ s | .frPremise _ s | .conclusionAt _ s | .ruleAt _ s
  | .node s _ => some s
  | _ => none

/-- **What fails** at a leaf that is not solved: the condition, by name, and the constraint that
fails it.  `pr` prints a pattern after the leaf's definitions and `raw` as it stands (for an
equation, which the definitions would print as trivial). -/
def failureText (pr raw : Printer Sig) (ctx : Ctx Sig) (f : SolvedForm.Failure Sig) : String :=
  let ctx := readCtx ctx
  let detail := match f with
    | .equations (.equation l r) => s!"the equation {raw.pat l} = {raw.pat r} does not hold once \
        the leaf's definitions are substituted: {pr.pat l} ≠ {pr.pat r}"
    | .equations (.disequation l r) => s!"{raw.pat l} ≠ {raw.pat r} is false once the leaf's \
        definitions are substituted: both sides are {pr.pat l}"
    | .equations (.sort (.isFresh p)) => s!"{pr.pat p} is no fresh name, and the leaf sorts it \
        fresh"
    | .equations (.sort (.isConst p)) => s!"{pr.pat p} is no public name, and the leaf sorts it \
        public"
    | .equations (.reducible p) => s!"{pr.pat p} is not a normal form, and the leaf says it is \
        irreducible"
    | .graph (.twoRules R R' s t) => s!"#{s.val} and #{t.val} are one step, with the rules \
        {R.name} and {R'.name}"
    | .graph (.twoInstances R s t) => s!"#{s.val} and #{t.val} are one step, with two instances \
        of {R.name}"
    | .graph (.notBefore i j) =>
        s!"¬(#{i.val} < #{j.val}) is undecided: nothing orders the two time points"
    | .graph (.notOfStep c) =>
        match constraintSlot? c with
        | some s =>
            if hasRuleAt ctx s then s!"{constraintText pr c} is none of its step's instance's"
            else s!"{constraintText pr c}, which has no step"
        | none => constraintText pr c
    | .goal (.premise (.unsupplied F s (some l))) =>
        s!"no edge ends at the premise {pr.fact F} (position {l}) of the step at #{s.val}"
    | .goal (.premise (.unsupplied F s none)) => s!"no step supplies {pr.fact F} at #{s.val}"
    | .goal (.premise (.freshTwice n s t)) =>
        s!"the steps at #{s.val} and #{t.val} both take, or both generate, the fresh name \
          {pr.pat n}"
    | .goal (.action (.foreignAction A s)) => s!"{pr.act A} is observed at #{s.val}, whose step \
        does not log it"
    | .goal (.action (.actionWithoutStep A s)) => s!"{pr.act A} is observed at #{s.val}, which \
        has no step"
    | .goal (.action (.negatedLogged A s)) => s!"the leaf says {pr.act A} is not logged at \
        #{s.val}, whose step logs it or is not known"
    | .goal (.attacker (.unexplained F s)) => s!"nothing explains {pr.fact F}, needed at \
        #{s.val}: no step of the leaf concludes it, and no source case solved it"
    | .goal (.attacker (.inexact F s case)) => s!"{pr.fact F} at #{s.val} was solved by the \
        source case \"{case}\", which records no derivation"
    | .goal (.attacker (.openChainAt s k t l)) => s!"{constraintText pr (.chain s k t l)} is \
        open: it has not ended, it was not unfolded, and it starts at no message variable"
    | .goal (.formula (.unopened φ)) => s!"{pr.formula φ} is not opened"
    | .goal (.formula (.uninstantiated r)) => s!"a guarded universal has an instance the leaf \
        lacks ({(stepText pr ctx r).2})"
    | .goal (.formula (.unrecordedGuard φ)) => s!"{pr.formula φ} is guarded by `KU` or the \
        built-in `Fresh`: the steps the trace's construction adds log such actions, and the \
        leaf does not record them"
    | .normalForm (.unsplit r) => s!"a `KU` of an application of a transparent constructor, or \
        of a union, is not split ({(stepText pr ctx r).2})"
    | .normalForm (.unmerged r) => s!"one message is derived at two slots \
        ({(stepText pr ctx r).2})"
    | .normalForm (.unordered r) => s!"a `KD` and a `KU` of one message are not ordered \
        ({(stepText pr ctx r).2})"
    | .normalForm (.kdOfVariable t s) => s!"KD({pr.pat t}) at #{s.val} is of a message variable \
        nothing constrains, a name of the attacker's own"
    | .assembly why => s!"the trace's construction is blocked: {why}"
  s!"{f.condition}: {detail}"

/-- **Why the search is stuck** at a failure it has no move for, where that is a known gap. -/
def stuckReason (D : CriteriaData Sig) : SolvedForm.Failure Sig → Option String
  | .normalForm (.kdOfVariable ..) => some "a known gap: the leaf has the edges and the sendings \
      that record where the variable comes from, and orders no `KU` of it before the step that \
      concludes its `KD`"
  | .goal (.attacker (.openChainAt ..)) => some "a chain the search does not unfold: the checker \
      refuses the step"
  | .normalForm (.unmerged _) =>
      if D.kuUnique then none
      else some "the criteria do not merge two loggings of one `KU`, and the trace's \
        construction derives a message once: it builds no trace with two"
  | .assembly _ => some "the conditions on the leaf's constraints hold, and the construction \
      does not run: a case the conditions do not cover"
  | _ => none

/-- **The occurrence of `F` at `#s` shares its supplier**: `F` is a linear fact the step at `#s`
consumes, recorded loosely (not at an open premise position of a node, which the search solves
by an edge), some step of the leaf concludes it, and more steps consume it than conclude it
(counted as `unsuppliedOccurrences` counts them: after the definitions, between the classes of
the slots).  The search's move there (`producerAt`) adds a producer, and where no fresh name
identifies the steps that consume the fact, the context can identify the new producer with one
it has, and the occurrence is without a supplier again.  The search chases such an occurrence
again only in its last tier (`supplyMoves`), so a path that reaches such a leaf chases it until
its fuel runs out.  Tamarin identifies two such
consumers, through the one edge that leaves a linear conclusion, as the search does for the
premises of nodes (`solvePremise`, `edgeUnique`); for a fact recorded loosely no counting
argument closes the branch. -/
def sharedSupplier (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (F : GFactPattern Sig)
    (s : TimeMetaId) : Bool :=
  (openPosition? ctx F s).isNone &&
  let ctx := readCtx ctx
  F.isLinear && ctx.contains (.premiseAt F s) &&
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    let cls := slotClasses ctx
    let f := resolveFact defs n F
    let classes := fun (at_ : Constraint Sig → Option TimeMetaId) =>
      ((ctx.filterMap at_).map fun p => classRep cls p.val).eraseDups.length
    let producers := classes fun c => match c with
      | .conclusionAt G p => if resolveFact defs n G == f then some p else none
      | _ => none
    let consumers := classes fun c => match c with
      | .premiseAt G q => if resolveFact defs n G == f then some q else none
      | _ => none
    0 < producers && producers < consumers

/-- **Where a leaf is outside the scope the solved check is designed for**
(`Search.Scope`): a model with an equational builtin, or a rule that applies a destructor, or
without the attacker's rules the checker builds nodes of; criteria other than the four built-in
ones (pairing, fresh names, the merges, deconstruction before construction); a leaf that records
a step loosely, applies a destructor (a lemma's `fst(x)`, say), has a universal guarded by
`KU` or without a guard, or an existential without a guard the witness evaluator reads; a public
name of the leaf or of the rules with a prime, which no quoted name of Tamarin has and every name
the construction gives an open public variable has; a rule that logs a `KU` or a `K` together
with another action; a source case without a derivation.  Each is
a condition the scope asks of the model or of the seed that the leaf shows to fail.  Inside the
scope a solved leaf is meant to have a non-redundant trace, and a leaf that is neither solved nor
closed a move; outside it the check runs as it is, and a condition it does not test, which the
scope ensures, may be what the leaf fails. -/
def scopeNotes (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (unsolved : Option (SolvedForm.Failure Sig)) : List String :=
  let T := registry.theory
  let builtin := if T.constructorStructural && T.variants.isEmpty && T.groups.isEmpty then []
    else ["the model has an equational builtin"]
  let rules := if registry.constructorOnlyB && registry.sidesConstructorOnlyB then []
    else ["a rule of the model applies a destructor"]
  let attacker :=
    if registry.attackerRulesB && registry.inOnlyFromSendB && registry.frFromFreshB &&
        registry.kuConcludedB then []
    else ["the model's attacker rules are not those the checker builds steps of"]
  let alone := if registry.attackerActionsAloneB then []
    else ["a rule of the model logs a `KU` or a `K` together with another action"]
  let criteria :=
    if D.kuUnique && D.kdUnique && D.kdBeforeKu && D.freshNames && !D.transparent.isEmpty then []
    else if !D.kuUnique && !D.kdUnique && !D.kdBeforeKu && !D.freshNames
        && D.transparent.isEmpty then ["the search runs without redundancy criteria"]
    else ["the criteria are not the four built-in ones"]
  let steps := if ctx.noRuleB then [] else ["the leaf records a step loosely, not as a node"]
  let terms := if ctx.constructorOnlyB then [] else ["a pattern of the leaf applies a destructor"]
  let guards := if ctx.guardedUniversalsB then []
    else ["the leaf has a universal guarded by `KU` (or the built-in `Fresh`), or without a guard"]
  let exGuards := if ctx.guardedExistentialsB T then []
    else ["the leaf has an existential without a guard the witness evaluator reads"]
  let names := if ctx.unprimedNamesB && registry.unprimedNamesB then []
    else ["a public name of the leaf or of the model's rules has a prime, as the names the \
      construction gives the variables a leaf leaves open have"]
  let leaf := match unsolved with
    | some (.goal (.attacker (.inexact ..))) => ["a source case records no derivation"]
    | _ => []
  steps ++ terms ++ guards ++ exGuards ++ names ++ leaf ++ builtin ++ rules ++
    attacker ++ alone ++ criteria

/-- The line of a report on the scope, when the leaf is outside it. -/
def scopeLine (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (unsolved : Option (SolvedForm.Failure Sig)) : List String :=
  match scopeNotes registry D ctx unsolved with
  | [] => []
  | notes => [s!"outside the scope the solved check is designed for: \
      {String.intercalate "; " notes}"]

/-- The headline and the detail lines of a dead end at `ctx`, with the condition `unsolved` the
leaf fails and its goal table `goals`; `fuel` is the search's fuel bound and how to raise it,
when a whole search ran.  The
line that names the failing condition is the first detail, or, for a leaf the search is stuck
at, part of the headline. -/
def DeadEnd.lines (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (pr raw : Printer Sig)
    (ctx : Ctx Sig) (unsolved : Option (SolvedForm.Failure Sig))
    (goals : List (GoalKey Sig × GoalStatus Sig)) (fuel : Option (Nat × String))
    (d : DeadEnd Sig) : String × List String :=
  let trivial := goals.filterMap fun (g, st) => match st with
    | .trivial => some (g.render pr)
    | _ => none
  let trivialLine := if trivial.isEmpty then []
    else [s!"trivial goals left, as in Tamarin: {String.intercalate ", " trivial}"]
  let notSolved := match unsolved with
    | some f =>
        s!"the leaf is not solved: {failureText pr raw ctx f}" ::
          match f with
          | .goal (.premise (.unsupplied F s _)) =>
              if sharedSupplier registry ctx F s then
                ["more steps consume this linear fact than conclude it, and no fresh name \
identifies the steps that consume it: a `producerAt` adds a producer that the leaf can identify \
with one it has, and the occurrence is without a supplier again.  Tamarin identifies two such \
consumers, through the one edge that leaves a linear conclusion, which the leaf does not have \
for a fact it records loosely"]
              else []
          | _ => []
    | none => []
  match d with
  | .solved =>
      ("this leaf is solved: it passes the solved check, so the lemma is probably false (a \
candidate attack)", trivialLine ++ scopeLine registry D ctx none)
  | .unchecked =>
      let pending := pendingCollisions registry pr ctx
      ("nothing left to do on this branch: no goal the search tracks is open or blocked, so the \
lemma is probably false (a candidate attack)",
        trivialLine
        ++ (if pending.isEmpty then []
          else [s!"fresh values consumed at several steps the leaf does not identify (the \
checker does not accept their collision here): {String.intercalate "; " pending}"])
        ++ ["the solved check has no certificate for this leaf: a step tactic records no path, \
from which the instances of the leaf's steps and the source cases that solved its facts are \
read; `certify` checks the leaves of its own search"])
  | .unreplayed why =>
      (s!"the leaf's path does not replay, so the solved check has no certificate for it: {why}",
        [])
  | .undecided why =>
      (s!"undecided: the leaf passes every condition of the solved check before the assembly, and \
in the order of preference of its classes the trace's construction is blocked ({why}); the report \
tries the other orders only up to the first solved leaf", [])
  | .stuck =>
      let what := match unsolved with
        | some f => failureText pr raw ctx f
        | none => "the leaf is not solved"
      (s!"stuck: the leaf is not solved, and the search has no move for the condition it fails \
({what})",
        ((unsolved.bind (stuckReason D)).toList) ++ scopeLine registry D ctx unsolved)
  | .notProposed r =>
      (s!"the leaf is not solved, and the search does not propose the move the checker accepts \
for the condition it fails: {moveText pr raw ctx r}", notSolved)
  | .withheld g (.noSource F declined) =>
      let at_ := match g with
        | .premise _ s => s!" at #{s.val}"
        | _ => ""
      let consumer := match g with
        | .premise F s => (consumerText pr ctx F s).toList
        | _ => []
      let why := match declined with
        | [] => "no source refinement matches it"
        | ds => String.intercalate "; " ds
      let (what, refused) := if isAttackerFact F then
          ("the attacker fact", "an attacker fact no source abstracts is solved by the rules \
and by chains only as a premise of a node, and this one is a fact in a state")
        else ("the fact", "a fact whose schema is a last resort is chased only through that \
schema's refinement")
      (s!"no source for {what} {pr.fact F}{at_}",
        consumer ++
        [s!"{why}, and {refused}",
         "add a `SourceRefinement` for it and pass it via `using` (or extend the context so a \
refinement's guard fires)"] ++ notSolved)
  | .withheld g (.notAccepted r) =>
      (s!"the checker does not accept the search's move for {g.render pr}: \
{moveText pr pr ctx r}", notSolved)
  | .withheld g (.inexact source caseDesc) =>
      (s!"unverifiable: {g.render pr} was solved by the case \"{caseDesc}\" of {source}, which \
records no derivation", ["no trace can be built from this leaf, and it is no attack"])
  | .withheld g (.openChain x) =>
      (s!"{g.render pr} waits at the message variable ?{x.val}: a chain from a variable is \
unfolded once the variable has a value, as in Tamarin", notSolved)
  | .unexplored next free =>
      let move := match next with
        | some r => s!"; the search's next move there: {moveText pr pr ctx r}"
        | none => ""
      if free then
        (s!"not explored further: below an attacker move by the rules or a chain the search had \
found {rawLeafBound} open leaves, past which it explores a case by the steps that cost no fuel \
only{move}", ["continue by hand"] ++ notSolved)
      else
        (s!"not explored: below an attacker move by the rules or a chain the search leaves at most \
{rawLeafBound} open leaves, and had found as many{move}", ["continue by hand"] ++ notSolved)
  | .fuel next =>
      let bound := match fuel with
        | some (k, _) => s!"the fuel bound of {k} proof steps"
        | none => "its fuel"
      let move := match next with
        | some r => s!"; the search's next move there: {moveText pr pr ctx r}"
        | none => ""
      (s!"out of fuel: this path used up {bound}{move}",
        (match fuel with
        | some (_, raise) => [s!"raise it ({raise}) or continue by hand"]
        | none => []) ++ notSolved)

/-- The headline of the dead end of the leaf `ctx`, with the condition it fails and its goal
table `goals`. -/
def DeadEnd.headline (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (unsolved : Option (SolvedForm.Failure Sig)) (goals : List (GoalKey Sig × GoalStatus Sig))
    (d : DeadEnd Sig) : String :=
  let (pr, raw) := leafPrinters registry ctx
  (d.lines registry D pr raw ctx unsolved goals none).1

/-- The most other open leaves a report lists. -/
def maxOtherLeaves : Nat := 12

/-- **The verdicts of a report on the open leaves `leaves`**, in their order; `solved` says that
a leaf before them is solved.  The solved check's last condition, the assembly, searches the
orders of a leaf's classes until one places every class (`SolvedForm.scheduleBack`).  Where the
order of preference does not, that search can take hundreds of thousands of assemblies.  So the
check runs first with the assembly in the order of preference (`SolvedForm.leafFailure` without
backtracking):

* where this check passes the leaf, or fails it before the assembly, its verdict is the solved
  check's (`SolvedForm.firstFailure`);
* where it fails the leaf at the assembly, the leaf is solved, or fails the assembly with the same
  message.  The solved check decides (`leafDeadEnd`) as long as no leaf before it is solved;
  after a solved leaf, the leaf is `undecided`.

A report names the first leaf of the highest rank, and a solved leaf ranks highest
(`pickFailure`).  So the report names the same leaf, with the same report, as with the solved
check on every leaf; and every other leaf has the same headline, unless it is undecided. -/
def reportVerdicts (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) :
    Bool → List (OpenLeaf Sig) → List (Verdict Sig)
  | _, [] => []
  | solved, l :: ls =>
      let v := match SolvedForm.leafFailure registry refs D lemmas l (backtrack := false) with
        | .ok (some (.assembly why)) =>
            if solved then { deadEnd := .undecided why }
            else leafDeadEnd registry refs D lemmas true l
        | failure => leafVerdict registry refs D true l failure
      v :: reportVerdicts registry refs D lemmas (solved || v.deadEnd matches .solved) ls

/-- The failure to report among the open leaves of a search, with the lemmas `lemmas` seeded
into it: the first leaf whose dead end ranks highest, with the headlines of the others
(`DeadEnd.headline`), each leaf with its verdict in the report (`reportVerdicts`). -/
def pickFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (leaves : List (OpenLeaf Sig)) :
    Option (Failure Sig) :=
  let judged := (leaves.zip (reportVerdicts registry refs D lemmas false leaves)).zipIdx.map
    fun ((l, v), i) => (l, v, i)
  (firstBest (fun x => x.2.1.deadEnd.priority) judged).map fun (l, v, i) =>
    { deadEnd := v.deadEnd, unsolved := v.unsolved, leaf := l.ctx, memo := l.memo
      path := l.path, others := v.goals
      rest := (judged.filter (·.2.2 != i)).map fun (l', v', _) =>
        v'.deadEnd.headline registry D l'.ctx v'.unsolved v'.goals }

/-- What a case of a step added, in a few words: the rule instance it introduces, else the
facts a source case needs, else the formula it adds. -/
def caseSummary (pr : Printer Sig) (added : Ctx Sig) : String :=
  let added := readCtx added
  match added.findSome? (fun c => match c with
      | .ruleAt R s => some s!"{R.rule.name} at #{s.val}"
      | _ => none) with
  | some s => s
  | none =>
      let facts := added.filterMap fun c => match c with
        | .factInState F s => some s!"{pr.fact F} at #{s.val}"
        | _ => none
      if !facts.isEmpty then String.intercalate ", " facts
      else match added with
        | [.formula φ] => pr.formula φ
        | _ => ""

/-- The path from the root to `leaf`, one line per step: the step (as the tactic that selects
it, when there is one), and the case the path follows. -/
def renderPath (pr raw : Printer Sig) (path : List (PathStep Sig)) (leaf : Ctx Sig) :
    List String :=
  let childs := (path.drop 1).map (·.ctx) ++ [leaf]
  ((path.zip childs).zipIdx).map fun ((st, child), i) =>
    let summary := caseSummary pr (child.take (child.length - st.ctx.length))
    let case :=
      if st.cases ≤ 1 then (if summary.isEmpty then "" else s!" → {summary}")
      else s!" → case {st.case + 1} of {st.cases}{if summary.isEmpty then "" else s!": {summary}"}"
    s!"  {i + 1}. {moveText pr raw st.ctx st.move}{case}"

/-- A failure's report: its dead end, the path to its leaf, the leaf, the leaf's other open
goals, and the other leaves that fail.  `fuel` is the search's fuel bound and how to raise it,
when a whole search ran; `notes` are printed after the dead end's details (why the leaf gives
no trace, and the note of `certify_all_traces`, `noTraceNote`). -/
def Failure.render (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (f : Failure Sig)
    (fuel : Option (Nat × String) := none) (notes : List String := []) : String :=
  let (pr, raw) := leafPrinters registry f.leaf
  let (headline, details) :=
    f.deadEnd.lines registry D pr raw f.leaf f.unsolved f.others fuel
  let reported := match f.deadEnd with
    | .withheld g _ => some (g.render pr)
    | _ => none
  let others := f.others.filterMap fun (g, st) => match st with
    | .solved => none
    | .trivial => none
    | _ => if reported == some (g.render pr) then none else some s!"  {g.render pr}: {st.render}"
  let path := if f.path.isEmpty then []
    else s!"path from the goal ({plural f.path.length "step" "steps"}):"
      :: renderPath pr raw f.path f.leaf
  let rest := if f.rest.isEmpty then []
    else s!"{plural f.rest.length "other open leaf" "other open leaves"}, in the search's order:"
      :: (f.rest.take maxOtherLeaves).map ("  - " ++ ·)
      ++ (if f.rest.length ≤ maxOtherLeaves then []
        else [s!"  … and {f.rest.length - maxOtherLeaves} more"])
  let graph := ((renderText (buildGraphWith pr (displayCtx registry f.leaf))).splitOn "\n").filter
    (!·.isEmpty)
  String.intercalate "\n" <|
    headline :: details.map ("  " ++ ·) ++ notes ++ path
      ++ "leaf (~?n is fresh, $?n public; definitions substituted):" :: graph
      ++ (if others.isEmpty then [] else "other goals of this leaf that are not solved:" :: others)
      ++ rest

/-- The dead end of the leaf `ctx`, as the step tactics see it (no recorded path, a fresh
memo, the context's ceilings for its supply, no seeded lemma named), when no move is accepted
there. -/
def nodeFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Failure Sig :=
  let v := leafDeadEnd registry refs D [] false
    { next := Supply.ofCtx ctx, ctx, memo := {}, fuelOut := false }
  { deadEnd := v.deadEnd, unsolved := v.unsolved, leaf := ctx, memo := {}, path := []
    others := v.goals }

/-! ## What the tactics ask

The step tactics ask the search, compiled, for a step or an outline, and a failure comes back as
its report (`Failure.render`), rendered here, in compiled code: only the string leaves the
search.  What `certify` asks, a plan or else a trace built from an open leaf, is at the end
(`certifyData`). -/

/-- **The note of `certify_all_traces` on a solved leaf**, where the lemma is probably false, **or
one its search is stuck at**: that tactic proves a lemma over every trace and builds no trace,
and `certify` builds one, from a search over non-redundant traces, which the kernel checks.  The
note is static: it runs no search, so it says nothing of whether `certify` finds the trace. -/
def noTraceNote : String :=
  "note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a \
search over non-redundant traces, and has the kernel check it: run it on the negated goal \
(`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces \
(`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every \
trace."

/-- One node action of the greedy search, encoded. -/
inductive NodeStep where
  /-- The leaf closes at once, by this plan (`closingPlan?`), with explicit leaves. -/
  | closes (plan : LeafPlanData)
  /-- The first accepted move. -/
  | move (r : Checker.RedD)
  /-- No move is accepted; `report` says why (`nodeFailure`). -/
  | stuck (report : String)
  deriving Inhabited

/-- What bare `chase` does at `ctx`: what the greedy search does at its root, from the context's
ceilings — close the leaf if it closes at once, else take the first accepted move. -/
def nodeStep (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Except String NodeStep :=
  let next := Supply.ofCtx ctx
  match closingPlan? registry refs D next ctx with
  | some p =>
      match leafPlanData registry refs D ctx p with
      | .ok d => .ok (.closes d)
      | .error e => .error s!"the closing plan: {e}"
  | none =>
      match acceptedMoves registry refs D ctx {} next with
      | (r, _) :: _ =>
          match Checker.encRed registry r with
          | some d => .ok (.move d)
          | none => .error "the chosen move could not be encoded"
      | [] => .ok (.stuck ((nodeFailure registry refs D ctx).render registry D))

/-- Where the search stands at `ctx`, which the closing suffix does not close: the move it would
take next, or, when there is none, the dead end. -/
def nodeReport (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    String :=
  match acceptedMoves registry refs D ctx {} (Supply.ofCtx ctx) with
  | (r, _) :: _ =>
      let (pr, raw) := leafPrinters registry ctx
      s!"this leaf is no dead end: the search's next move here: {moveText pr raw ctx r}"
  | [] => (nodeFailure registry refs D ctx).render registry D

/-- The headline of the dead end at `ctx` when no move is accepted there, for the listings of
`steps?` and `visualize`. -/
def nodeDeadEnd? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option String :=
  match acceptedMoves registry refs D ctx {} (Supply.ofCtx ctx) with
  | _ :: _ => none
  | [] =>
      let f := nodeFailure registry refs D ctx
      some (f.deadEnd.headline registry D ctx f.unsolved f.others)

/-- `Outline`, encoded; a closed subtree is its plan with explicit leaves, and a stuck leaf
carries the headline of its dead end. -/
inductive OutlineD where
  | closed (plan : LeafPlanData)
  | stuck (why : String)
  | step (r : Checker.RedD) (cases : List OutlineD)
  deriving Inhabited

mutual
def encodeOutline (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) : Outline Sig → Option OutlineD
  | .closed ctx p => (leafPlanData registry refs D ctx p).toOption.map .closed
  | .stuck l =>
      let v := leafDeadEnd registry refs D [] false l
      some (.stuck (v.deadEnd.headline registry D l.ctx v.unsolved v.goals))
  | .step r cases => do
      let rd ← Checker.encRed registry r
      let cs ← encodeOutlineList registry refs D cases
      some (.step rd cs)
def encodeOutlineList (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) : List (Outline Sig) → Option (List OutlineD)
  | [] => some []
  | o :: os => do
      let d ← encodeOutline registry refs D o
      let ds ← encodeOutlineList registry refs D os
      some (d :: ds)
end

/-- `outline` from the empty memo, encoded: what `refute` replays. -/
def outlineData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Option OutlineD :=
  encodeOutline registry refs D (outline registry refs D fuel ctx {})

end Tamalean.Core.Refutation.Search

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## What `certify` asks

`certify` asks the search for a plan.  When the search fails and the goal says what a trace must
satisfy (`Wanted`: the lemma's negation, for an attack; an exists-trace lemma's formula, for its
witness), the open leaves are tried in the order of the ranks their goal tables give them
(`tableRank`): a trace is built from the leaf (`SolvedForm.build`), and checked, here by the
Boolean the kernel evaluates afterwards, compiled (`Wanted.accepts`).  The first trace on which it
is true is returned, encoded; the tactic rebuilds it as a literal term and has the kernel evaluate
the same Boolean.  When no leaf gives one, the failure's report says why the leaf it reports gives
none.  On a model and a seed of the scope of `Core/Search/Completeness.lean`, a leaf that gives an
attack makes `certifyData` return one (`certifyData_never_stuck`, there). -/

/-- A witness, encoded for transport out of the elaborator: the rule of each step, and the values
of its parameters. -/
abbrev WitnessD := List (Nat × List Checker.TermD)

/-- Encode a witness. -/
def encodeWitness (w : List (StepD Sig)) : Option WitnessD :=
  w.mapM fun st => (Checker.encTermList Sig st.vals).map (st.rule, ·)

/-- A realization, encoded like a witness: the values of the metavariables, and the time points
of the slots. -/
structure RealizationD where
  terms : List (Nat × Checker.TermD)
  times : List (Nat × Nat)
  providers : List ((Nat × Nat) × (Nat × Nat))
  deriving Inhabited

/-- Encode a realization. -/
def encodeRealization (r : Realization Sig) : Option RealizationD :=
  (r.terms.mapM fun p => (Checker.encTerm Sig p.2).map (p.1.val, ·)).map fun terms =>
    { terms, times := r.times.map fun p => (p.1.val, p.2), providers := r.providers }

/-- **A trace, one step a line**: each step's position, its rule, and its instance as Tamarin
writes a rule instance, `[premises] --[actions]-> [conclusions]`. -/
def renderTrace (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : List String :=
  let T := registry.theory
  w.zipIdx.map fun (st, k) =>
    let num := if k < 10 && w.length > 10 then s!" {k}" else toString k
    match registry.rules[st.rule]? with
    | some r =>
        let ρ := st.valuation
        let facts := fun (l : List (GFact Sig)) => String.intercalate ", " (l.map toString)
        let acts := String.intercalate ", " ((r.rule.actions.map (·.evalT T ρ)).map toString)
        s!"  {num}. {r.name}: [{facts (premisesOf T r ρ)}] --[{acts}]-> \
          [{facts (conclusionsOf T r ρ)}]"
    | none => s!"  {num}. (no rule {st.rule})"

/-- What a trace built from a leaf must be. -/
structure Wanted (Sig : GProtocolSignature) where
  /-- The formula it must satisfy: the lemma's negation, or an exists-trace lemma's formula. -/
  formula : TraceFormula Sig
  /-- It must pass the redundancy criteria (`Witness.nonRedundantB`): the statement is over the
  traces the built-in criteria keep, which that check decides entirely.  Over every trace, or
  over criteria it does not decide (normal deduction and normal construction for Diffie–Hellman
  and xor, commutative deconstruction, union elements for multiset, a model's own), this is
  `false`: the trace need only pass the witness check, and the tactic concludes over the
  non-redundant traces by the bridge, where it applies
  (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`). -/
  builtinCriteria : Bool
  /-- What it is called: an `attack`, or a `witness`. -/
  noun : String

/-- **What the kernel evaluates on a trace before `certify` reports it** (`want` an attack):
`Witness.check` against the formula and, when the statement is over the traces the built-in
criteria keep, `Witness.nonRedundantB` with the criteria's data `D`, which decides them, the
conjunction `certifyCurrentLeafCore` hands the kernel, as this expression; `Witness.check` alone
otherwise, over every trace or over criteria `Witness.nonRedundantB` does not decide. -/
def Wanted.accepts (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (want : Wanted Sig)
    (w : List (StepD Sig)) : Bool :=
  if want.builtinCriteria then check registry want.formula w && nonRedundantB registry D w
  else check registry want.formula w

/-- **The trace of a leaf**, built and checked: the witness `SolvedForm.build` gives, if the
Boolean the kernel evaluates on it afterwards is true (`Wanted.accepts`: the witness check, and
the criteria when the statement is over the traces the built-in criteria keep); or why the leaf
gives none: the
first constraint the construction cannot meet, or, where that Boolean is false, the step of the
trace that cannot fire, the part of the formula that fails, or the redundant step
(`diagnose`, `redundancy?`, which only word the message). -/
def leafTrace (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (l : OpenLeaf Sig) :
    Except String (List (StepD Sig)) :=
  match SolvedForm.build registry refs D l with
  | .error e => .error s!"no trace could be built from this leaf: {e}"
  | .ok w =>
      if want.accepts registry D w then .ok w
      else
        let why := diagnose registry want.formula w
        if !why.isEmpty then .error s!"the trace built from this leaf is no {want.noun}: {why}"
        else
          match if want.builtinCriteria then redundancy? registry D w else none with
          | some why => .error s!"the trace built from this leaf is redundant: {why}"
          | none => .error s!"the trace built from this leaf is no {want.noun}: the witness \
              check rejects it"

/-- The open leaves in the order in which a trace is built from them: by the rank their goal
tables give them (`tableRank`), highest first: no goal open or blocked, then a missing source, a
move the checker refuses, and the fuel last.  The solved check is not asked: a trace is tried from every leaf, and
the witness check decides.  Every leaf is among them: a rank is at most 5 (`tableRank_le`). -/
def leavesByPriority (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaves : List (OpenLeaf Sig)) : List (OpenLeaf Sig) :=
  let judged := leaves.map fun l => (l, tableRank registry refs D l)
  (List.range 6).reverse.flatMap fun p => (judged.filter (·.2 == p)).map (·.1)

/-- The trace of the first leaf that gives one (`leafTrace`), or why the first leaf gives
none. -/
def firstTrace (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) :
    List (OpenLeaf Sig) → Except String (List (StepD Sig))
  | [] => .error "the search left no open leaf"
  | l :: ls =>
      match leafTrace registry refs D want l with
      | .ok w => .ok w
      | .error e =>
          match firstTrace registry refs D want ls with
          | .ok w => .ok w
          | .error _ => .error e

/-! ## The search for a trace

An exists-trace lemma, and the negation of an all-traces lemma, need one trace, not a plan.
Tamarin stops its search for such a lemma at the first solved constraint system.  `hunt` does
the same: it takes the steps the plan search takes (`searchStep`), with the same fuel and the
same budget of open leaves, and at each leaf it reaches it builds a trace and asks the Boolean the
kernel evaluates (`leafTrace`).  It stops at the first leaf whose trace that Boolean accepts.  The
plan search instead explores every branch before it builds a trace from any leaf, and a search
whose first branches end in a trace still explores the others, which on `dh.spthy`'s `exec` takes
minutes. -/

/-- **What the search for a trace finds**: the trace of a leaf, or the open leaves it reached,
each with its path, none of which gives one (none at all where it closed every branch). -/
inductive Hunt (Sig : GProtocolSignature) where
  | found (w : List (StepD Sig))
  | leaves (ls : List (OpenLeaf Sig))

/-- The open leaf `l`'s trace, if the Boolean the kernel evaluates accepts it, and else the
leaf. -/
def huntLeaf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (l : OpenLeaf Sig) : Hunt Sig :=
  match leafTrace registry refs D want l with
  | .ok w => .found w
  | .error _ => .leaves [l]

mutual
/-- **The search for a trace** at a context with its supply, its path's bookkeeping and its path
from the root (`path`, the latest step first): the steps of `goGreedyBudget`, with its fuel and
its budget of open leaves, which stop at the first leaf whose trace the Boolean the kernel
evaluates accepts (`huntLeaf`).  Returns what is left of the budget. -/
def huntBudget (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (budget : Option Nat) (fuel : Nat)
    (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) (path : List (PathStep Sig)) :
    Hunt Sig × Option Nat :=
  match searchStep registry refs D next ctx memo with
  | .closes _ => (.leaves [], budget)
  | .stuck =>
      (huntLeaf registry refs D want { next, ctx, memo, fuelOut := false, path := path.reverse },
        budget.map (· - 1))
  | .move r cases =>
      match h : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          (huntLeaf registry refs D want
              { next, ctx, memo, fuelOut := true, path := path.reverse,
                unexplored := budget == some 0 },
            budget.map (· - 1))
      | some fuel' =>
          let inner := if budget.isNone && rawMove registry refs D ctx next r then some rawLeafBound
            else budget
          let res := huntCases registry refs D want inner fuel'
            (Memo.step registry refs D ctx memo r next)
            (SolvedForm.caseExplanations registry refs next ctx r) next ctx r cases.length path 0
            cases
          (res.1, if budget.isNone then none else res.2)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt h _ _ _ _

/-- The search for a trace through the cases of the move `r` at `ctx`, whose supply is `next`
and which has `n` cases, from the `k`-th, in turn, under the budget of `huntBudget`, as
`goGreedyCases` explores them, each with the explanation it adds to the certificate, the head
of `anns`.  It stops at the first case in which it finds a trace. -/
def huntCases (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (budget : Option Nat) (fuel : Nat)
    (memo : Memo Sig) (anns : List (Option (SolvedForm.Explanation Sig))) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) (path : List (PathStep Sig)) (k : Nat) :
    List (Supply × Ctx Sig) → Hunt Sig × Option Nat
  | [] => (.leaves [], budget)
  | c :: cs =>
      let res := huntBudget registry refs D want budget (caseFuel budget fuel) c.1 c.2
        (memo.withCase anns.head?.join) (⟨next, ctx, r, k, n⟩ :: path)
      match res.1 with
      | .found w => (.found w, res.2)
      | .leaves ls =>
          let rest := huntCases registry refs D want res.2 fuel memo anns.tail next ctx r n path
            (k + 1) cs
          match rest.1 with
          | .found w => (.found w, rest.2)
          | .leaves ls' => (.leaves (ls ++ ls'), rest.2)
termination_by cs => (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  · exact caseFuel_lex budget fuel _ _
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The search for a trace from a goal's context** (`huntBudget`), from the empty memo and the
context's ceilings, as `synthPlanE` starts. -/
def hunt (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (fuel : Nat) (ctx : Ctx Sig) : Hunt Sig :=
  (huntBudget registry refs D want none fuel (Supply.ofCtx ctx) ctx {} []).1

/-- What the search answers `certify`, encoded. -/
inductive CertifyD where
  /-- A plan with explicit, hinted leaves, for `checkLeafPlan` (`leafPlanData`). -/
  | plan (d : LeafPlanData)
  /-- The search failed, and on this trace, built from one of its open leaves, the Boolean the
  kernel evaluates is true (`Wanted.accepts`); `text` is the trace, a step a line. -/
  | trace (w : WitnessD) (text : String)
  /-- The search failed, with this report, and no trace was asked for or none was found. -/
  | failure (report : String)
  deriving Inhabited

/-- **`synthPlanE` over the traces the criteria keep, for `certify`**: its plan, with an explicit
leaf for every case and the leaves hinted (`leafPlanData`), encoded; or, when it fails and `want` says what a trace must be, the trace of
the first open leaf that gives one (`firstTrace`); or the report of its failure (`pickFailure`),
which says after its dead end's details why the reported leaf gives no trace.  `raise` says how
to run the search again with more fuel.  `lemmas` are the lemmas the tactic seeded into `ctx`, which the solved check exempts
(`ReusableLemma.seededFormulas`).  `probablyFalse` is what a report adds when the leaf it reports
is solved, so that the lemma is probably false, or one the search is stuck at: the note of a
tactic that builds no trace (`noTraceNote`). -/
def certifyData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Wanted Sig)) (probablyFalse : List String) : CertifyD :=
  match synthPlanE registry refs D fuel ctx with
  | .ok plan =>
      match leafPlanData registry refs D ctx plan with
      | .ok d => .plan d
      | .error e => .failure s!"the synthesized plan: {e}"
  | .error leaves =>
      let extraction := want.map fun want =>
        (want, firstTrace registry refs D want (leavesByPriority registry refs D leaves))
      match extraction with
      | some (_, .ok w) =>
          match encodeWitness w with
          | some d => .trace d (String.intercalate "\n" (renderTrace registry w))
          | none => .failure "the trace built from a leaf could not be encoded"
      | _ =>
          let others := if leaves.length ≤ 1 then ""
            else s!" (and none of the other {plural (leaves.length - 1) "open leaf" "open leaves"} \
              gives one)"
          let extra := match extraction with
            | some (want, .error e) => [s!"{want.noun} extraction: {e}{others}"]
            | _ => []
          match pickFailure registry refs D (ReusableLemma.seededFormulas lemmas ctx) leaves with
          | some f =>
              let solved := match f.deadEnd with
                | .solved | .stuck => probablyFalse
                | _ => []
              .failure (f.render registry D (some (fuel, raise)) (extra ++ solved))
          | none => .failure "the search failed without an open leaf"

/-- **What the search answers `certify` on a goal a trace proves**: the trace of the first leaf
of the search for a trace that gives one (`hunt`), taken where the Boolean the kernel evaluates
accepts it (`Wanted.accepts`, as `leafTrace` asked); and else what the plan search answers
(`certifyData`): its plan, the trace of a leaf in the order of the goal tables, or the report of
its failure.  Where no leaf gives a trace, the plan search explores the same branches again: the
report is the one the plan search gives. -/
def witnessData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Wanted Sig) (probablyFalse : List String) : CertifyD :=
  -- a thunk: the plan search runs only where the search for a trace gives no trace
  let planSearch := fun (_ : Unit) =>
    certifyData registry refs D lemmas fuel ctx raise (some want) probablyFalse
  match hunt registry refs D want fuel ctx with
  | .found w =>
      if want.accepts registry D w then
        match encodeWitness w with
        | some d => .trace d (String.intercalate "\n" (renderTrace registry w))
        | none => planSearch ()
      else planSearch ()
  | .leaves _ => planSearch ()

end Tamalean.Core.Refutation.Search
