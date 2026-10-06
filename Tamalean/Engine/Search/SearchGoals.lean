import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Engine.Search.RefutationGraph
import Tamalean.Engine.Search.SolvedForm

/-!
# Why a search fails: the goal table and its dead ends

The search never backtracks: at every node it commits to the first accepted move, and only the
checker's case splits branch (`RefutationSearch`).  So when it fails, some branch ends in a
leaf it could not close, and what matters is *why*.  Like Tamarin, which classifies a stuck
constraint system by its open goals (`openGoals`, `Theory/Constraint/Solver/Goals.hs`), this
module reads the goals of a leaf off its context and its path's bookkeeping, and names the
leaf's dead end:

* **a missing source** — an attacker fact no source refinement abstracts in this context, which
  the search may not chase through raw sources (`KD` would regress without chain goals), or a
  fact whose last-resort schema declines it: the fact, resolved, who consumes it, and which
  refinement declined;
* **a bound** — a goal the search's loop backstops withhold (`chaseBound`, `protoChaseBound`,
  `lastResortBound`, `reuseChainBound`);
* **the fuel** — the path used up its proof steps, with the move the search would take next;
* **nothing left to do** — no goal the search tracks is open or blocked: the lemma is probably
  false, and the branch a candidate attack.  The table checks nothing of that: `certify` builds
  a trace from the leaf and has the kernel check it (`SolvedForm.lean`), and says why when the
  leaf gives none.

**One source of truth.**  The goal table (`openGoals`) is not a second implementation of the
search: it runs the move generators' own gates (`premiseGate`, `lastResortGate`, `originMove?`,
`formulaMove?`, `notSent`, `saturationMove?`) and records what they decide instead of dropping
the goals they withhold.  A goal is `open` when a generator proposes a move for it that the
checker accepts, `blocked` when a gate withholds it (or the checker refuses the move), `solved`
when the gates say the path is done with it, and `trivial` when it is one of Tamarin's trivial
goals: `KU` of a message variable nothing constrains, or of a public name.  "Solved" is the
search's notion, not a check of the leaf: an action is solved when its slot has a rule, a
reachable fact when its pattern was chased on the path (the search does not chase it again; the
table has one entry per fact pattern, at its frontmost occurrence, as the search's `dedupFirst`
does, not one per occurrence), a formula when it was opened.

**What the table leaves out.**  Some constraints are no goal of the table, so "nothing left to
do" says nothing about them:
* collisions of fresh values (Tamarin's `DG4` and `DG3`): the search takes them before any other
  move (`collisionMoves`), and they merge steps rather than solve anything; a report lists those
  still pending at its leaf, which are the ones the checker did not accept there;
* the moves for a leaf that is not yet a trace (`completionMoves`): an equation solved on its
  substituted sides, an action observed at a step that is none of its instance's, a negated
  ordering left open, an occurrence of a fact that no step supplies.  The search takes them
  where it has no other move, so a leaf of a report is one where none of them is accepted
  either;
* the moves `consumes` (an observed action's rule premise, put in the state) and `rewriteFact`
  (a reachable fact rewritten along an equation): they work on goals the table has (actions,
  facts), and have no key of their own.  At a leaf with no accepted move they are not accepted
  either.

**What a leaf of a report is not.**  The search closes a branch as soon as the checker's
closer does (`leafCloses`), so no report shows a leaf with a contradiction the closer
recognizes.  Among those: a cycle among its orderings through its slot equalities
(`cyclicOrder`), a negated equality of two slots it identifies (`slotEqClash`), a slot between
two that no step lies between (`adjacentClash`), and an equation of a metavariable with a term
that has it strictly inside, below symbols the theory cannot remove (`occursClash`).  A leaf
with "nothing left to do" can still be contradictory in a way no closer recognizes and no move
leads away from: two instances of one rule at one step that differ in a parameter of two
premises no clash tells apart, say (`instanceEq` equates neither).  Such a leaf gives no trace
that the witness check accepts, and the report says so.

When several leaves fail, the report names the most telling: a leaf with nothing left to do
first, then a missing source, (an over-approximating source case, a chain from a variable: kinds
still to come), a bound, and the fuel last.  Everything here is untrusted and display only: it
decides no move, so the search's choices, and the plans it emits, are what they were.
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
  /-- A `KU t` to log (`ku`) or an `In t` to send, which a guard match needs. -/
  | log (ku : Bool) (t : Sig.GTermPattern) (slot : TimeMetaId)

/-- What keeps the search from a goal. -/
inductive Blocked (Sig : GProtocolSignature) where
  /-- No source covers the fact `F` in this context: an attacker fact no source refinement
  abstracts, or a fact whose last-resort schema declines it; `declined` names the refinement
  that matches it and declines. -/
  | noSource (F : GFactPattern Sig) (declined : List String)
  /-- A loop backstop: `count` against the bound `which`. -/
  | bound (which : SearchBound) (count : Nat)
  /-- The checker refuses the move the search proposes. -/
  | notAccepted (r : Reduction Sig)
  /-- An over-approximating source case (the dead end may be spurious).  Nothing produces it
  yet: it waits for source cases that say whether they are exact. -/
  | inexact (source caseDesc : String)
  /-- A deconstruction chain from a message variable.  Nothing produces it yet: it waits for
  chain goals. -/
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

/-- Why a leaf is a dead end. -/
inductive DeadEnd (Sig : GProtocolSignature) where
  /-- The goal `g` is blocked by `why`. -/
  | stuck (g : GoalKey Sig) (why : Blocked Sig)
  /-- The fuel ran out; `next` is the move the search would take. -/
  | fuel (next : Option (Reduction Sig))
  /-- Nothing left to do: no goal of the table is open or blocked (a candidate attack). -/
  | solved

/-- Ranking of what blocks a goal: a missing source first, then (kinds still to come) an
over-approximating source case and a chain from a variable, then the bounds. -/
def Blocked.priority : Blocked Sig → Nat
  | .noSource .. => 4
  | .inexact .. => 3
  | .openChain .. => 2
  | .bound .. | .notAccepted .. => 1

/-- Ranking of dead ends: nothing left to do > a missing source > an over-approximating source
case > a chain from a variable > a bound > the fuel. -/
def DeadEnd.priority : DeadEnd Sig → Nat
  | .solved => 5
  | .stuck _ b => b.priority
  | .fuel _ => 0

/-- The first element of `xs` whose rank is highest. -/
def firstBest (rank : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
      match firstBest rank xs with
      | some y => if rank y ≤ rank x then some x else some y
      | none => some x

/-! ## The goal table -/

/-- The status of a goal the move `r` works on: `open` when the checker accepts it with progress
(as `acceptedMoves` does), `solved` when it accepts it and it adds nothing the context does not
hold, `blocked` when it refuses it. -/
def moveStatus (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (r : Reduction Sig) : GoalStatus Sig :=
  match checkReductionPruned registry refs ctx r with
  | none => .blocked (.notAccepted r)
  | some [] => .open [r]
  | some ctxs => if progresses ctx ctxs then .open [r] else .solved

/-- The source refinement that matches the attacker fact `F` first (the one `resolveSources`
takes) and gives it no finite source cases in `ctx`, described. -/
def declinedBy (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (F : GFactPattern Sig) : List String :=
  match refs.zipIdx.find? (fun (r, _) => (matchFactPat r.pattern F []).isSome) with
  | none => []
  | some (r, i) =>
      let why := match (registry.resolveSources refs F).refined with
        | some rs => if (rs.alternatives ctx).isSome then none else some "declines this context"
        | none => some "has no refinement"
      why.toList.map fun why =>
        s!"the source refinement for {r.pattern} (#{i + 1} of the {refs.length} in use) \
matches it but {why}"

/-- The goal table of `ctx`, whose path's bookkeeping is `memo`: its formulas, its observed
actions, its reachable facts, the pending instance of a guarded universal, and the equations a
move solves, each with its status as the move generators' gates decide it. -/
def openGoals (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (GoalKey Sig × GoalStatus Sig) :=
  let status := moveStatus registry refs ctx
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  -- Tamarin's trivial `KU` goals: a message variable nothing constrains, or a public name
  let trivialKU := fun (t : Sig.GTermPattern) => unconstrainedMeta defs n fresh t ||
    match resolveN defs n t with
    | .concrete (.const _) => true
    | _ => false
  let formulas := (formulaList ctx).eraseDups.filterMap fun φ =>
    (formulaMove? ctx memo φ).map fun m => match m with
      | none => (GoalKey.formula φ, GoalStatus.solved)
      | some r => (.formula φ, status r)
  let obs := observedList ctx
  let newest := dedupFirst obs
  let actions := obs.eraseDups.map fun (A, s) =>
    let r := if newest.contains (A, s) then Reduction.actionOrigin A else .actionOriginAt A s
    (GoalKey.action A s, match originMove? (kuSettled registry D ctx) ctx memo A s r
        (kdForbidden D) with
      | none => GoalStatus.solved
      | some m =>
          -- `kuDiscipline` drops an origin on `KU` of an unconstrained variable or a public name
          if (kuOriginOf m).any fun p => unconstrainedMeta defs n fresh p || publicName defs n p
          then .trivial
          else if !notSent ctx memo m then .solved
          else status m)
  let worth := lastResortWorth registry ctx
  let premises := (openPremises registry ctx).map fun (F, s) =>
    let gate := match premiseGate registry refs D ctx memo F with
      | .lastResort => lastResortGate registry refs D ctx memo worth F
      | g => g
    (GoalKey.premise F s,
      if !notSent ctx memo (.producer F) then GoalStatus.solved else
      match gate with
      -- (`lastResortGate` never answers `.lastResort`: a last-resort fact it lets through is
      -- proposed, as a fact `premiseGate` lets through)
      | .chase | .lastResort => status (.producer F)
      | .chased => .solved
      -- split into its components' `KU` (`eagerSplitMoves`), as Tamarin's `insertAction` does
      | .split => .solved
      | .bound which count => .blocked (.bound which count)
      | .trivial => .trivial
      | .noSource =>
          match F with
          | .KU t => if trivialKU t then .trivial
              else .blocked (.noSource F (declinedBy registry refs ctx F))
          | _ => .blocked (.noSource F (declinedBy registry refs ctx F)))
  let satKey := fun (r : Reduction Sig) => match r with
    | .instantiate φ σ ρ => GoalKey.inst φ σ ρ
    | .kuLog t s => .log true t s
    | .inLog t s => .log false t s
    | _ => .formula .tt
  let saturation := match saturationMove? registry ctx memo with
    | some r => [(satKey r, status r)]
    | none =>
        match saturationMove? registry ctx memo (chainBound := false) with
        | some r => [(satKey r, GoalStatus.blocked (.bound .reuseChain memo.chainCount))]
        | none => []
  let equations := (equationMoves registry ctx ++ splitAtomsMoves registry ctx
      ++ splitEqMoves registry ctx).filterMap fun r =>
    let key : Option (GoalKey Sig) := match r with
      | .splitAtoms l r => some (.equation l r)
      | .splitEq a b => some (.equation (.metaVar a) (.metaVar b))
      | .decomposeTermEq l r => some (.equation l r)
      | .rewriteObserved _ src dst => some (.equation src dst)
      | _ => none
    key.map (·, status r)
  formulas ++ actions ++ premises ++ saturation ++ equations

/-- The dead end of a leaf with the goal table `goals` and no accepted move: its most telling
blocked goal, else nothing left to do.  (An `open` goal cannot occur there, as the table runs the
search's own generators; it would be reported as a move the search did not take.) -/
def DeadEnd.ofGoals (goals : List (GoalKey Sig × GoalStatus Sig)) : DeadEnd Sig :=
  let blocked := goals.filterMap fun (g, st) => match st with
    | .blocked b => some (g, b)
    | .open (r :: _) => some (g, .notAccepted r)
    | _ => none
  match firstBest (·.2.priority) blocked with
  | some (g, b) => .stuck g b
  | none => .solved

/-- The dead end of an open leaf, with its goal table: out of fuel with the next move when the
fuel ran out where a move is accepted, else as its goal table says. -/
def leafDeadEnd (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) :
    DeadEnd Sig × List (GoalKey Sig × GoalStatus Sig) :=
  let next := if l.fuelOut then (acceptedMoves registry refs D l.ctx l.memo).head? else none
  match next with
  | some (r, _) => (.fuel (some r), [])
  | none =>
      let goals := openGoals registry refs D l.ctx l.memo
      (DeadEnd.ofGoals goals, goals)

/-! ## Failures -/

/-- A failed search, reported at one of its leaves: the leaf's dead end, the leaf and its
path's bookkeeping, the path of moves from the root, the leaf's goal table, and the headlines of
the dead ends of the other leaves that fail, in the search's order. -/
structure Failure (Sig : GProtocolSignature) where
  deadEnd : DeadEnd Sig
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
  | .concrete t => t.toString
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
    | .conclusionEq .. | .instanceEq .. =>
        stepText raw ctx r
    | _ => stepText pr ctx r
  if t.isEmpty then d else s!"`{t}` — {d}"

/-- The leaf as a report draws it: without the equations that define a metavariable (the
printer substitutes them) and without the sort conditions on metavariables (it marks them). -/
def displayCtx (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Ctx Sig :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  ctx.filter fun c => match c with
    | .formula (.atom true (.mEq a b)) => resolveN defs n a != resolveN defs n b
    | .termCondition (.isFresh p) | .termCondition (.isConst p) =>
        match resolveN defs n p with
        | .metaVar _ | .concrete _ => false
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
  | .log true t s => s!"logging KU({pr.pat t}) at #{s.val}"
  | .log false t s => s!"sending In({pr.pat t}) at #{s.val}"

/-- The rule instance at `slot`, if the context has one. -/
def ruleAtSlot (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  ctx.findSome? fun c => match c with
    | .ruleAt R q => if q == slot then some R else none
    | _ => none

/-- The rule instances the step at `slot` feeds, following a happens-before edge to a slot with
a rule while the steps are the attacker's, at most `fuel` edges. -/
def feedsFrom (ctx : Ctx Sig) : Nat → TimeMetaId → List String
  | 0, _ => []
  | fuel + 1, slot =>
      let next := ctx.findSome? fun c => match c with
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

/-- The value of a bound. -/
def SearchBound.value : SearchBound → Nat
  | .chase => chaseBound
  | .protoChase => protoChaseBound
  | .lastResort => lastResortBound
  | .reuseChain => reuseChainBound

/-- The headline of a bound that withholds the goal `g` when `count` things of the kind it
bounds were done on the path. -/
def boundText (g : String) : SearchBound → Nat → String
  | .lastResort, count =>
      s!"the last-resort bound withholds {g}: this path already chased \
{plural count "fact" "facts"} through a last-resort source (lastResortBound = {lastResortBound})"
  | .reuseChain, count =>
      s!"the lemma-chaining bound withholds {g}: this path already took \
{plural count "instance" "instances"} matched on what earlier instances added \
(reuseChainBound = {reuseChainBound})"
  | b, count =>
      s!"the chase bound withholds {g}: facts of its shape were chased \
{plural count "time" "times"} on this path already ({b.name} = {b.value})"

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
  | .blocked (.bound which _) => s!"{which.name} reached"
  | .blocked (.notAccepted _) => "its move is not accepted"
  | .blocked (.inexact ..) => "over-approximating source case"
  | .blocked (.openChain _) => "chain from a variable"

/-- The headline and the detail lines of a dead end at `ctx`, with the leaf's goal table
`goals`; `fuel` is the search's fuel bound and how to raise it, when a whole search ran. -/
def DeadEnd.lines (registry : GRuleRegistry Sig) (pr : Printer Sig) (ctx : Ctx Sig)
    (goals : List (GoalKey Sig × GoalStatus Sig)) (fuel : Option (Nat × String)) :
    DeadEnd Sig → String × List String
  | .solved =>
      let trivial := goals.filterMap fun (g, st) => match st with
        | .trivial => some (g.render pr)
        | _ => none
      let pending := pendingCollisions registry pr ctx
      ("nothing left to do on this branch: no goal the search tracks is open or blocked, so the \
lemma is probably false (a candidate attack)",
        (if trivial.isEmpty then []
          else [s!"trivial goals left, as in Tamarin: {String.intercalate ", " trivial}"])
        ++ (if pending.isEmpty then []
          else [s!"fresh values consumed at several steps the leaf does not identify (the \
checker does not accept their collision here): {String.intercalate "; " pending}"]))
  | .stuck g (.noSource F declined) =>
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
          ("the attacker fact", "raw sources are refused for attacker facts (KD regresses \
without chain goals)")
        else ("the fact", "a fact whose schema is a last resort is chased only through that \
schema's refinement")
      (s!"no source for {what} {pr.fact F}{at_}",
        consumer ++
        [s!"{why}, and {refused}",
         "add a `SourceRefinement` for it and pass it via `using` (or extend the context so a \
refinement's guard fires)"])
  | .stuck g (.bound which count) =>
      (boundText (g.render pr) which count,
        match g with
        | .premise F s => (consumerText pr ctx F s).toList
        | _ => [])
  | .stuck g (.notAccepted r) =>
      (s!"the checker does not accept the search's move for {g.render pr}: \
{moveText pr pr ctx r}", [])
  | .stuck g (.inexact source caseDesc) =>
      (s!"stuck at an over-approximating source case of {g.render pr} ({source}: {caseDesc}); \
the dead end may be spurious", [])
  | .stuck g (.openChain x) =>
      (s!"stuck at a deconstruction chain from the message variable ?{x.val} at \
{g.render pr}", [])
  | .fuel next =>
      let bound := match fuel with
        | some (k, _) => s!"the fuel bound of {k} proof steps"
        | none => "its fuel"
      let move := match next with
        | some r => s!"; the search's next move there: {moveText pr pr ctx r}"
        | none => ""
      (s!"out of fuel: this path used up {bound}{move}",
        match fuel with
        | some (_, raise) => [s!"raise it ({raise}) or continue by hand"]
        | none => [])

/-- The headline of the dead end of the leaf `ctx`, with its goal table `goals`. -/
def DeadEnd.headline (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (goals : List (GoalKey Sig × GoalStatus Sig)) (d : DeadEnd Sig) : String :=
  (d.lines registry (leafPrinter registry ctx) ctx goals none).1

/-- The most other open leaves a report lists. -/
def maxOtherLeaves : Nat := 12

/-- The failure to report among the open leaves of a search: the first leaf whose dead end
ranks highest, with the headlines of the others (`DeadEnd.headline`). -/
def pickFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaves : List (OpenLeaf Sig)) : Option (Failure Sig) :=
  let judged := leaves.zipIdx.map fun (l, i) => (l, leafDeadEnd registry refs D l, i)
  (firstBest (fun x => x.2.1.1.priority) judged).map fun (l, (d, goals), i) =>
    { deadEnd := d, leaf := l.ctx, memo := l.memo, path := l.path, others := goals
      rest := (judged.filter (·.2.2 != i)).map fun (l', (d', goals'), _) =>
        d'.headline registry l'.ctx goals' }

/-- What a case of a step added, in a few words: the rule instance it introduces, else the
facts a source case needs, else the formula it adds. -/
def caseSummary (pr : Printer Sig) (added : Ctx Sig) : String :=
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
def Failure.render (registry : GRuleRegistry Sig) (f : Failure Sig)
    (fuel : Option (Nat × String) := none) (notes : List String := []) : String :=
  let (pr, raw) := leafPrinters registry f.leaf
  let (headline, details) := f.deadEnd.lines registry pr f.leaf f.others fuel
  let reported := match f.deadEnd with
    | .stuck g _ => some (g.render pr)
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

/-- The dead end of the leaf `ctx`, as the step tactics see it (an empty path, a fresh memo),
when no move is accepted there. -/
def nodeFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Failure Sig :=
  let goals := openGoals registry refs D ctx {}
  { deadEnd := DeadEnd.ofGoals goals, leaf := ctx, memo := {}, path := [], others := goals }

/-! ## What the tactics ask

The step tactics ask the search, compiled, for a step or an outline, and a failure comes back as
its report (`Failure.render`), rendered here, in compiled code: only the string leaves the
search.  What `certify` asks, a plan or else a trace built from an open leaf, is at the end
(`certifyData`). -/

/-- **The note of `certify_all_traces` on a leaf with nothing left to do**, where the lemma is
probably false: that tactic proves a lemma over every trace and builds no trace, and `certify`
builds one, from a search over non-redundant traces, which the kernel checks.  The note is
static: it runs no search, so it says nothing of whether `certify` finds the trace. -/
def noTraceNote : String :=
  "note: `certify_all_traces` only proves, and builds no trace.  `certify` builds one, from a \
search over non-redundant traces, and has the kernel check it: run it on the negated goal \
(`¬ ModuloTheory.Holds registry φ`), or on the lemma stated over non-redundant traces \
(`ModuloTheory.HoldsNonRedundant registry φ`), where it may hold although it fails over every \
trace."

/-- One node action of the greedy search, encoded. -/
inductive NodeStep where
  /-- The leaf closes at once, by this plan (`closingPlan?`). -/
  | closes (plan : Checker.PlanD)
  /-- The first accepted move. -/
  | move (r : Checker.RedD)
  /-- No move is accepted; `report` says why (`nodeFailure`). -/
  | stuck (report : String)
  deriving Inhabited

/-- What bare `chase` does at `ctx`: what the greedy search does at its root — close the leaf if
it closes at once, else take the first accepted move. -/
def nodeStep (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Except String NodeStep :=
  match closingPlan? registry refs ctx with
  | some p =>
      match Checker.encodePlan registry p with
      | some d => .ok (.closes d)
      | none => .error "the closing plan could not be encoded"
  | none =>
      match acceptedMoves registry refs D ctx {} with
      | (r, _) :: _ =>
          match Checker.encRed registry r with
          | some d => .ok (.move d)
          | none => .error "the chosen move could not be encoded"
      | [] => .ok (.stuck ((nodeFailure registry refs D ctx).render registry))

/-- Where the search stands at `ctx`, which the closing suffix does not close: the move it would
take next, or, when there is none, the dead end. -/
def nodeReport (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    String :=
  match acceptedMoves registry refs D ctx {} with
  | (r, _) :: _ =>
      let (pr, raw) := leafPrinters registry ctx
      s!"this leaf is no dead end: the search's next move here: {moveText pr raw ctx r}"
  | [] => (nodeFailure registry refs D ctx).render registry

/-- The headline of the dead end at `ctx` when no move is accepted there, for the listings of
`steps?` and `visualize`. -/
def nodeDeadEnd? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option String :=
  match acceptedMoves registry refs D ctx {} with
  | _ :: _ => none
  | [] =>
      let f := nodeFailure registry refs D ctx
      some (f.deadEnd.headline registry ctx f.others)

/-- `Outline`, encoded; a stuck leaf carries the headline of its dead end. -/
inductive OutlineD where
  | closed (plan : Checker.PlanD)
  | stuck (why : String)
  | step (r : Checker.RedD) (cases : List OutlineD)
  deriving Inhabited

mutual
def encodeOutline (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) : Outline Sig → Option OutlineD
  | .closed p => (Checker.encodePlan registry p).map .closed
  | .stuck l =>
      let (d, goals) := leafDeadEnd registry refs D l
      some (.stuck (d.headline registry l.ctx goals))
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
witness), the open leaves are tried in the order of their dead ends' ranks (`DeadEnd.priority`,
the order in which a failure is reported): a trace is built from the leaf (`SolvedForm.build`),
and checked, here by the compiled witness check.  The first trace that passes is returned,
encoded; the tactic rebuilds it as a literal term and has the kernel run the same check.  When no
leaf gives one, the failure's report says why the leaf it reports gives none. -/

/-- A witness, encoded for transport out of the elaborator: the rule of each step, and the values
of its parameters. -/
abbrev WitnessD := List (Nat × List Checker.TermD)

/-- Encode a witness. -/
def encodeWitness (w : List (StepD Sig)) : Option WitnessD :=
  w.mapM fun st => (Checker.encTermList Sig st.vals).map (st.rule, ·)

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
  /-- It must pass the redundancy criteria (`Witness.nonRedundantB`): the statement is over
  non-redundant traces. -/
  nonRedundant : Bool
  /-- What it is called: an `attack`, or a `witness`. -/
  noun : String

/-- **The trace of a leaf**, built and checked: the witness `SolvedForm.build` gives, if the
compiled witness check passes it (and the criteria, when the statement is over non-redundant
traces); or why the leaf gives none: the first constraint the construction cannot meet, the step
of the trace that cannot fire, the part of the formula that fails, or the redundant step. -/
def leafTrace (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (l : OpenLeaf Sig) :
    Except String (List (StepD Sig)) :=
  match SolvedForm.build registry refs D l with
  | .error e => .error s!"no trace could be built from this leaf: {e}"
  | .ok w =>
      let why := diagnose registry want.formula w
      if !why.isEmpty then .error s!"the trace built from this leaf is no {want.noun}: {why}"
      else
        match if want.nonRedundant then redundancy? registry D w else none with
        | some why => .error s!"the trace built from this leaf is redundant: {why}"
        | none => .ok w

/-- The open leaves in the order of their dead ends' ranks, highest first: nothing left to do,
then a missing source, a bound, and the fuel last. -/
def leavesByPriority (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaves : List (OpenLeaf Sig)) : List (OpenLeaf Sig) :=
  let judged := leaves.map fun l => (l, (leafDeadEnd registry refs D l).1.priority)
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

/-- What the search answers `certify`, encoded. -/
inductive CertifyD where
  /-- A plan. -/
  | plan (d : Checker.PlanD)
  /-- The search failed, and this trace, built from one of its open leaves, passes the compiled
  witness check; `text` is the trace, a step a line. -/
  | trace (w : WitnessD) (text : String)
  /-- The search failed, with this report, and no trace was asked for or none was found. -/
  | failure (report : String)
  deriving Inhabited

/-- **`synthPlanE` over the traces the criteria keep, for `certify`**: its plan, encoded; or,
when it fails and `want` says what a trace must be, the trace of the first open leaf that gives
one (`firstTrace`); or the report of its failure (`pickFailure`), which says after its dead end's
details why the reported leaf gives no trace.  `raise` says how to run the search again with more
fuel.  `probablyFalse` is what a report adds when the leaf it reports has nothing left to do, so
that the lemma is probably false: the note of a tactic that builds no trace (`noTraceNote`). -/
def certifyData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Wanted Sig)) (probablyFalse : List String) : CertifyD :=
  match synthPlanE registry refs D fuel ctx with
  | .ok plan =>
      match Checker.encodePlan registry plan with
      | some d => .plan d
      | none => .failure "the synthesized plan could not be encoded"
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
          match pickFailure registry refs D leaves with
          | some f =>
              let solved := match f.deadEnd with
                | .solved => probablyFalse
                | _ => []
              .failure (f.render registry (some (fuel, raise)) (extra ++ solved))
          | none => .failure "the search failed without an open leaf"

end Tamalean.Core.Refutation.Search
