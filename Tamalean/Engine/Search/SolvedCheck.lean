import Tamalean.Engine.Search.Goals

/-!
# The solved check: when an open leaf describes a trace

A search that fails ends in leaves it could not close, and a trace is built from a leaf
(`SolvedForm.lean`).  This module says when a leaf is **solved**: when it describes a
non-redundant trace that the construction builds.  `firstFailure` tests the conditions below on
a leaf's context and its certificate, in order, and returns the first that fails, as data
(`Failure`); `solvedB` says that none does.  Both are total and structural, and decide nothing
about the search: the dead-end reports are built on them (`SearchGoals.lean`), and so are two
theorems, that a solved leaf yields an attack, and that a leaf that is neither solved nor closed
has a move the search takes, stated in `Tamalean/Core/Search/Completeness.lean`, each proved
from hypotheses, one for each gap that remains.  The trace from an open leaf (`build`) is defined
here too, after the check: its construction backtracks over the orders of the classes only on a
leaf that passes the conditions before the assembly (`readyForAssembly`).  Nothing is proved here
but what `build` keeps of the construction's invariant (`sound_of_build`), and that a solved leaf
passes those conditions (`readyForAssembly_of_firstFailure`).

**The leaves the check is for.**  The check is asked of a leaf reached from a seed by
reductions the checker accepts (`Search.Reached`: the search's, a plan's, a step tactic's), that
no closer of the checker closes (`leafCloses`, `patternCloses`, which every caller tests first:
the search and the step tactics), on a model and a seed of the scope the theorems are stated for
(`Search.Scope`), with the certificate its path replays into (`leafFailure`; a step tactic's leaf
has the empty path, and its steps' instances are its nodes').  It does not test what those
give: a negated equality of two slots of one class, orderings with a cycle, a refuted negated
ordering, a slot between two that no step lies between, a step that takes one fresh name twice,
a `coerce` of a transparent application, a `KD` of a term without a fresh name (each a closer,
or a forbidden pattern of the criteria); that every step has an instance of a rule of the
registry, logs no action the leaf does not observe, and that every universal is guarded (the
invariant of reached leaves, `Search.Invariant`).  Outside the scope a report names what the leaf is outside of
(`Search.scopeNotes`).

Tamarin calls a constraint system solved when no constraint-reduction rule applies to it and it
has no open goal (`openGoals`, `Theory/Constraint/Solver/Goals.hs`; the contradictions of
`Contradictions.hs` aside).  A context here keeps its equations and its slot equalities instead
of substituting them, has an edge into some premises only (those a reduction solved by their
position), and does not name the source case that solved a fact.
So the conditions read the context **after its definitions** (`ctxDefs`, `resolveN`) and
**between the classes of its slots** (`slotClasses`), and take the instances and the source
cases from the leaf's **certificate** (`SolvedForm.Certificate`), which they validate against the
context: a wrong certificate fails a condition.

**Nodes.**  The conditions read a context through its expansion (`readCtx`, `Ctx.expand`), as the
search does: a step a node records (`Constraint.node`) is read as a step recorded loosely, its
rule, side conditions, actions, premises and conclusions, and its instance is the node's
(`Certificate.withNodes`).

**The leaf as it is.**  Two steps a leaf identifies are one step of a trace, and Tamarin equates
their rule instances (`solveRuleEqs`); the search equates two nodes of one step parameter by
parameter (`Reduction.nodeEq`).  The conditions read the leaf as it is: two instances of one
class are one where their parameters are `equated` (`Search.equated`: one term after the
definitions, or equal modulo the theory then), and a leaf whose instances are not is not
solved.  The construction adds the equations between the instances of one step that are not
`equated` to what it reads (`instanceEquations`), so none on a leaf that passes the condition
on classes and instances, and takes two steps whose values have one normal form for one step
(`sameStep`): two instances `equated` modulo the theory are one step of its trace too.

**The conditions**, in the order they are tested (each later one assumes the earlier ones), with
Tamarin's counterpart:

1. **Equations and sorts.**  An equation of the context has equal sides after its definitions,
   and a negated one different sides (`Search.equated`); a sort condition is met by what its
   term resolves to; and the instance of an irreducible pattern (`Constraint.irreducible`),
   under the values its variables resolve to, is a normal form.  Tamarin: the equation store is
   solved (`S_≈`), no negated equation is false (`S_{¬,≈}`), and unification is sorted.
2. **Classes and instances.**  The steps of a class have one rule, and one instance of it,
   parameter by parameter `equated`.  Tamarin: time-point equalities are substituted (`S_≐`),
   and a node has one rule instance (`U_lbl`: `solveRuleEqs`).
3. **The layout.**  Every negated ordering is decided, by its slots being one class or by the
   context's orderings (`before`).  Tamarin: `S_{¬,⋖}`.
4. **The steps' instances.**  Every premise, conclusion and state fact the context records at a
   step is one of an instance's of its class, after the definitions, and a conclusion at a slot
   without a step is one that a source case's derivation makes there (`concludedOnTheWay`); and
   the instance meets its rule's side conditions.  Tamarin: a node is a rule instance.
5. **Supplies.**  Every premise of a node but a `KU` and a `KD` (a protocol fact, linear or
   persistent, an output, a received message or a fresh name) has an edge into it, and every
   occurrence of a protocol fact or an output at a slot without a node (a source case's
   ingredient) has a step that concludes it (`Search.unsuppliedOccurrences`: by counting, a
   linear fact needs as many steps that conclude it as steps that consume it); and a fresh name
   is taken by the steps of one class only, and generated by one.  Tamarin: a premise goal is
   solved by an edge (`DG2_2`), a linear conclusion has one outgoing edge (`DG2` and `DG3`,
   `enforceEdgeUniqueness`), and a fresh name one `Fresh` node (`DG4`, `enforceNodeUniqueness`).
   A `KU` premise is a `KU` action before the step (`DG2_{2,u}`), and a `KD` premise is read with
   the attacker facts (7).  Where a fact is at a slot without a node, this is weaker than
   Tamarin's: the construction's layout finds the matching, and is blocked where there is
   none.
6. **Observed actions.**  An action observed at a step is one an instance of its class logs,
   its arguments equal as the search reads a step's own actions (`Search.sameActionIn`); at a
   slot without a step it is a `KU`, which a step of the attacker's derivation logs, and the only
   action there.  (A `K` is the sending step's: the search takes its origin, which adds the node
   of `isend`.)  A negated action
   is not one its slot's step logs.  Tamarin: `S_@`, `S_{¬,@}`.
7. **Attacker facts.**  Every `KU` and `KD` the leaf needs (in a state, as a premise of a step,
   logged at a slot without a step, or for an `In` premise no step concludes) is concluded by a
   step of the leaf, or solved by a source case of the certificate that records a derivation,
   or concluded on the way by one (a step it records, `FactSourceCase.concluded`), or, for
   `KU`, trivial: a public name, a message variable that nothing constrains, or an
   application of a head the criteria split (a transparent constructor, a union) whose
   arguments' `KU` stand so; a `KD` premise of a step into which the leaf has an edge or a chain
   is explained by it.  Every chain between two positions (`Constraint.chain`) has ended (the
   edge from its start to its end), was unfolded (an edge from its start into a step, and the
   chain from that step), or starts at a message variable after the definitions, which it waits
   at; otherwise it is open (`openChainAt`).  Tamarin: no open `KU` goal (`openGoals`, which
   leaves out the first two, and a pair, whose components' `KU` it inserts) and no open chain
   (a chain from a message variable is none).  An application of another constructor is a goal,
   which a step of its construction rule, or a `coerce` with a chain, solves, as in Tamarin.  A
   fact solved only by a case without a derivation is `inexact`: the leaf is unverifiable there.
8. **Formulas.**  A conjunction has both parts in the context, a disjunction one, an
   existential an instance; and no guarded universal has a new instance at a match of its guards
   (`Search.saturationMove?`, from an empty path).  The seeded lemmas are exempt: they hold on
   every valid trace, so the check neither opens nor instantiates them.  It still reads them, as
   the search does, as formulas of the leaf: an instance that says only what a seeded lemma says
   is not new.  Tamarin: `S_∧`, `S_∨`, `S_∃`, `S_∀`; Tamarin saturates its reuse lemmas
   too, which a model does not need.  A universal guarded by `KU`, or by the built-in `Fresh`,
   is not decided: the steps the construction adds log these actions, and the leaf does not
   record them.  Such a leaf fails here.
9. **Pairing.**  Every `KU` of an application of a transparent constructor is logged and split
   (`Search.eagerSplitMoves`).  Tamarin: `N2` (`insertAction`).  For criteria with union
   elements, the same moves split every logged `KU` of a union on its elements, as Tamarin's
   `insertAction` does; the criterion itself, that the elements of a union are known before it,
   is not tested here.
10. **Merges.**  No two slots log one `KU`, or conclude one `KD`, that the context does not
    identify (`Search.mergeMoves`, `Search.mergeLogMoves`).  Tamarin: `N5`.  Two slots without a
    step that log one `KU` fail it whatever the criteria: the construction derives a message
    once.
11. **Deconstruction before construction.**  Every `KD` of a term is ordered before every
    logging of its `KU`, which is a `coerce` (`Search.kdBeforeKuMoves`), and the `KU` of a
    message whose `KD` a step concludes is logged for that (`Search.orderLogMoves`); and no `KD`
    of a message variable that nothing constrains: such a variable is a name of the attacker's
    own, whose `KU` comes first.  Tamarin: `N6`, and the forbidden chain from a message variable
    (`hasForbiddenChain`).
12. **The assembly.**  The construction runs (`SolvedForm.constructPlaced`): the layout ends,
    every step fires, every derivation the source cases record exists at the leaf's instance,
    and every class of the slots at which the leaf places something gets a time point that
    places it (`SolvedForm.Group.placedB`).  Tamarin has no counterpart: its solved systems
    contain every node.

The three conditions of the criteria are tested for the criteria the data `D` names; with the
data of no criteria (`certify_all_traces`) only the last sentence of the one on merges is left
of them.  The criterion of fresh names has no condition left: its forbidden pattern closes the
leaf.

**The failures, grouped** (`Failure`): by what answers them, not by the condition that finds
them.  Equations and sorts (`EquationFailure`), where the theories with equations add their
kinds; the constraint graph, the classes of slots, the steps' instances and the layout
(`GraphFailure`); the goals, premises, actions, attacker facts and formulas (`GoalFailure`); the
normal forms the redundancy criteria ask for (`NormalFormFailure`); and the assembly.

**The goals.**  Most conditions read the leaf's open goals (`openGoals`, `Goals.lean`), the reader
that the search is to share: the conditions on the classes and the layout, the supplies, the
observed actions, the attacker facts, the formulas and the three conditions of the criteria.
Each of them reports the first goal of its kind as a failure (`Goal.failure`).  The check reads
the other conditions itself: the equations and the sorts, the steps' instances, and the
assembly.  A leaf that passes the check has no open goal (`openGoals_eq_nil`, in
`Tamalean/Core/Search/GoalReader.lean`).

**Where the check is stricter than the construction.**  The construction also builds a trace
from a leaf the check rejects: it inserts a step for a `Fresh` action at a slot without one, and
it derives a `KU` of a term without a fresh name from public names whatever the leaf records for
it.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## Failures -/

/-- **Equations and sorts**: what the store of equations and sort conditions does not meet.  The
theories with equations add their kinds here. -/
inductive EquationFailure (Sig : GProtocolSignature) where
  /-- The equation `l = r` has different sides after the definitions. -/
  | equation (l r : Sig.GTermPattern)
  /-- The negated equation `l ≠ r` has equal sides after the definitions. -/
  | disequation (l r : Sig.GTermPattern)
  /-- What the term of the sort condition `c` resolves to is not of its sort: a condition of
  the context, or a side condition of a step's instance. -/
  | sort (c : GTermCondition Sig.toGTermSignature)
  /-- The instance of the irreducible pattern `p` is not a normal form, under the values its
  variables resolve to, normalized, with a name of its own for each variable the definitions
  leave open. -/
  | reducible (p : Sig.GTermPattern)

/-- **The constraint graph**: the classes of slots, the steps' instances, the layout. -/
inductive GraphFailure (Sig : GProtocolSignature) where
  /-- `#s` and `#t` are one step, with the rules `R` and `R'`. -/
  | twoRules (R R' : GLawfulProtocolRule Sig) (s t : TimeMetaId)
  /-- `#s` and `#t` are one step, with two instances of `R` whose parameters are not all
  `equated`. -/
  | twoInstances (R : GLawfulProtocolRule Sig) (s t : TimeMetaId)
  /-- The constraint `c` is at a step none of whose class's instances has it (a premise, a
  conclusion or a state fact), or at a slot without a step (a premise or a conclusion). -/
  | notOfStep (c : Constraint Sig)
  /-- The negated ordering `¬(#i < #j)` is undecided: the slots are two classes, and the
  context orders neither before the other. -/
  | notBefore (i j : TimeMetaId)

/-- **A premise** without its supplier. -/
inductive PremiseFailure (Sig : GProtocolSignature) where
  /-- No step supplies the occurrence of `F` at `#s`: for a premise position `l` of a node there
  (`position = some l`), no edge ends at it; for a fact at a slot without a node (`none`), no step
  concludes it that the orderings let come before it. -/
  | unsupplied (F : GFactPattern Sig) (s : TimeMetaId) (position : Option Nat)
  /-- The fresh name `n` is taken, or generated, at `#s` and at `#t`, steps of two classes. -/
  | freshTwice (n : Sig.GTermPattern) (s t : TimeMetaId)

/-- **An observed action** that the steps do not account for. -/
inductive ActionFailure (Sig : GProtocolSignature) where
  /-- `A` is observed at `#s`, whose step does not log it. -/
  | foreignAction (A : GActionPattern Sig) (s : TimeMetaId)
  /-- `A` is observed at `#s`, a slot without a step, and is no `KU`. -/
  | actionWithoutStep (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The context negates `A` at `#s`, whose step logs it, or which has no step whose label the
  leaf fixes. -/
  | negatedLogged (A : GActionPattern Sig) (s : TimeMetaId)

/-- **An attacker fact** that nothing explains, or a chain that is open. -/
inductive AttackerFailure (Sig : GProtocolSignature) where
  /-- Nothing explains `F`, needed at `#s`. -/
  | unexplained (F : GFactPattern Sig) (s : TimeMetaId)
  /-- `F`, needed at `#s`, is solved only by the source case `case`, which records no
  derivation. -/
  | inexact (F : GFactPattern Sig) (s : TimeMetaId) (case : String)
  /-- The context has the chain from conclusion `k` of `#s` to premise `l` of `#t`, which has
  not ended, was not unfolded, and starts at no message variable. -/
  | openChainAt (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)

/-- **A formula** not opened or not saturated. -/
inductive FormulaFailure (Sig : GProtocolSignature) where
  /-- `φ` is a conjunction, a disjunction or an existential that is not opened, or `⊥`. -/
  | unopened (φ : NNFFormula Sig)
  /-- A guarded universal has a new instance: the saturation move `r` is pending. -/
  | uninstantiated (r : Reduction Sig)
  /-- The universal `φ` is guarded by `KU` or by the built-in `Fresh`, which steps the leaf does
  not record log. -/
  | unrecordedGuard (φ : NNFFormula Sig)

/-- **A goal** of the leaf that is open: a premise, an action, an attacker fact, a formula. -/
inductive GoalFailure (Sig : GProtocolSignature) where
  | premise (f : PremiseFailure Sig)
  | action (f : ActionFailure Sig)
  | attacker (f : AttackerFailure Sig)
  | formula (f : FormulaFailure Sig)

/-- **A normal form the redundancy criteria ask for**, by criterion: pairing (`unsplit`), the
merges (`unmerged`), deconstruction before construction (`unordered`, `kdOfVariable`).  A later
criterion adds its own; fresh names has none left, its forbidden pattern closes the leaf. -/
inductive NormalFormFailure (Sig : GProtocolSignature) where
  /-- A `KU` of an application of a transparent constructor, or of a union the criteria split,
  is not logged, or not split: the move `r` is pending. -/
  | unsplit (r : Reduction Sig)
  /-- Two slots log one `KU`, or conclude one `KD`: the move `r` is pending. -/
  | unmerged (r : Reduction Sig)
  /-- A `KD` and a logged `KU` of one term are not ordered, or the `KU` of a term whose `KD` a
  step concludes is not logged: the move `r` is pending. -/
  | unordered (r : Reduction Sig)
  /-- `KD t` is at `#s`, for a message variable `t` that nothing constrains: a name of the
  attacker's own. -/
  | kdOfVariable (t : Sig.GTermPattern) (s : TimeMetaId)

/-- **Why a leaf is not solved**, grouped by what answers it: one constructor for each way a
condition of the solved check fails, with what a report names. -/
inductive Failure (Sig : GProtocolSignature) where
  /-- Equations and sorts. -/
  | equations (f : EquationFailure Sig)
  /-- The constraint graph. -/
  | graph (f : GraphFailure Sig)
  /-- An open goal. -/
  | goal (f : GoalFailure Sig)
  /-- A normal form of the redundancy criteria. -/
  | normalForm (f : NormalFormFailure Sig)
  /-- The construction does not run (`why`). -/
  | assembly (why : String)

/-- The condition of the solved check a failure is of, by name, as a report prints it. -/
def Failure.condition : Failure Sig → String
  | .equations _ => "equations and sorts"
  | .graph (.twoRules ..) | .graph (.twoInstances ..) => "classes and instances"
  | .graph (.notBefore ..) => "the layout"
  | .graph (.notOfStep _) => "the steps' instances"
  | .goal (.premise _) => "supplies"
  | .goal (.action _) => "observed actions"
  | .goal (.attacker _) => "attacker facts"
  | .goal (.formula _) => "formulas"
  | .normalForm (.unsplit _) => "pairing"
  | .normalForm (.unmerged _) => "merges"
  | .normalForm (.unordered _) | .normalForm (.kdOfVariable ..) =>
      "deconstruction before construction"
  | .assembly _ => "the assembly"

/-! ## Combining the conditions -/

/-- The first of the tests that fails. -/
def firstOf {α : Type} : List (Unit → Option α) → Option α
  | [] => none
  | t :: ts =>
      match t () with
      | some a => some a
      | none => firstOf ts

/-! ## Equations and sorts -/

/-- What the term of a sort condition resolves to is of its sort: a fresh name, or a variable
the leaf does not sort public, for `isFresh`; a public name, or a variable the leaf sorts
public, for `isConst`.  (The valuation gives a variable a public name when the leaf sorts it
public, and a fresh name otherwise.) -/
def sortMet (v : View Sig) : GTermCondition Sig.toGTermSignature → Bool
  | .isFresh p => match v.res p with
    | .metaVar m => !v.pub.contains m.val
    | .fresh _ => true
    | _ => false
  | .isConst p => match v.res p with
    | .metaVar m => v.pub.contains m.val
    | .const _ => true
    | _ => false

/-- **Equations and sorts.**  Tamarin: a solved equation store, no false negated equation, and
sorted unification. -/
def equationFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  let n := v.defs.length + 1
  (ctx.findSome? fun c => match c with
    | .formula (.atom true (.mEq l r)) =>
        if equated registry v.defs n l r then none else some (EquationFailure.equation l r)
    | .formula (.atom false (.mEq l r)) =>
        if equated registry v.defs n l r then some (.disequation l r) else none
    | .termCondition cond => if sortMet v cond then none else some (.sort cond)
    -- the instance of the pattern under the leaf's valuation, its values normalized first, as
    -- the constraint reads it: a variable has the value its definition resolves to, and one the
    -- definitions leave open a name of its own (encoded here as a fresh name)
    | .irreducible p =>
        let off := (p.metas.map fun m => (v.res (.metaVar m)).freshCeil).foldl max p.freshCeil
        let nv : Sig.TermValuation := fun m =>
          registry.theory.normTerm ((v.res (.metaVar m)).encodeMetas off)
        if registry.theory.normTerm (p.eval nv) == p.eval nv then none else some (.reducible p)
    -- the condition up to the arrangement of AC factors, on the same instance: its normal form
    -- is its canonical arrangement
    | .irreducibleAC p =>
        let off := (p.metas.map fun m => (v.res (.metaVar m)).freshCeil).foldl max p.freshCeil
        let nv : Sig.TermValuation := fun m =>
          registry.theory.normTerm ((v.res (.metaVar m)).encodeMetas off)
        if registry.theory.normTerm (p.eval nv) == registry.theory.acCanon (p.eval nv) then none
        else some (.reducible p)
    | _ => none).map .equations

/-! ## The goals

The conditions on the constraint graph (but the steps' instances), the supplies, the observed
actions, the attacker facts, the formulas and the normal forms of the criteria read the leaf's
open goals (`openGoals`, `Goals.lean`): each condition reports the first goal of its kind, as a
failure. -/

/-- **The failure that a goal is**: the failure of the condition that the goal's kind belongs to,
without the reader's keys: the premise position of an occurrence that no step supplies, and where
the leaf needs an attacker fact (`Need`). -/
def Goal.failure : Goal Sig → Failure Sig
  | .twoRules R R' s t => .graph (.twoRules R R' s t)
  | .twoInstances R s t => .graph (.twoInstances R s t)
  | .notBefore i j => .graph (.notBefore i j)
  | .unsupplied F s l => .goal (.premise (.unsupplied F s l))
  | .freshTwice n s t => .goal (.premise (.freshTwice n s t))
  | .foreignAction A s => .goal (.action (.foreignAction A s))
  | .actionWithoutStep A s => .goal (.action (.actionWithoutStep A s))
  | .negatedLogged A s => .goal (.action (.negatedLogged A s))
  | .unexplained F s _ => .goal (.attacker (.unexplained F s))
  | .inexact F s case _ => .goal (.attacker (.inexact F s case))
  | .openChain s k t l => .goal (.attacker (.openChainAt s k t l))
  | .unopened φ => .goal (.formula (.unopened φ))
  | .uninstantiated r => .goal (.formula (.uninstantiated r))
  | .unrecordedGuard φ => .goal (.formula (.unrecordedGuard φ))
  | .unsplit r => .normalForm (.unsplit r)
  | .unmerged r => .normalForm (.unmerged r)
  | .unordered r => .normalForm (.unordered r)
  | .kdOfVariable t s => .normalForm (.kdOfVariable t s)

/-! ## Classes and instances -/

/-- **Classes and instances.**  Tamarin: a node has one rule instance.  The first pair of steps of
one class that are not one rule instance (`classGoals`). -/
def classFailure (registry : GRuleRegistry Sig) (v : View Sig) : Option (Failure Sig) :=
  (classGoals registry v).head?.map Goal.failure

/-! ## The layout -/

/-- **The layout**: every negated ordering is decided, by its slots being one class or by the
context's orderings (`layoutGoals`).  One the context refutes is closed (`orderClash`).  Tamarin:
`S_{¬,⋖}`. -/
def layoutFailure (v : View Sig) (ctx : Ctx Sig) : Option (Failure Sig) :=
  (layoutGoals v ctx).head?.map Goal.failure

/-! ## The steps' instances -/

/-- **The steps' instances.**  Tamarin: a node is a rule instance.  A conclusion at a slot
without a step is one a source case's derivation makes there (`concludedOnTheWay`). -/
def instanceFailure (v : View Sig) (ctx : Ctx Sig) (cert : Certificate Sig) :
    Option (Failure Sig) :=
  (ctx.findSome? fun c =>
    -- a premise or a conclusion is one of an instance's of the slot's class: the instances of a
    -- class are one up to the theory, and each node records its own
    let ofStep := fun (s : TimeMetaId)
        (has : GLawfulProtocolRule Sig → Node Sig → Bool) =>
      if (v.stepsAt s).any fun (R, n) => has R n then none
      else some (Failure.graph (.notOfStep c))
    match c with
    | .premiseAt F s => ofStep s fun R n => (v.premises R n).contains (v.resFact F)
    | .frPremise t s => ofStep s fun R n => (v.premises R n).contains (v.resFact (.Fr t))
    | .conclusionAt F s =>
        if (v.stepAt s).isNone && concludedOnTheWay v ctx cert (v.resFact F) (some s) then none
        else ofStep s fun R n => (v.conclusions R n).contains (v.resFact F)
    | .factInState F s =>
        match v.stepAt s with
        | some _ => ofStep s fun R n => (v.premises R n).contains (v.resFact F)
        | none => none
    | _ => none).orElse fun _ =>
  -- the instance meets its rule's side conditions, whatever the context records of them
  v.distinctSteps.findSome? fun (_, R, n) =>
    R.rule.sideConditions.findSome? fun c =>
      let c' := c.subst n.inst
      if sortMet v c' then none else some (.equations (.sort c'))

/-! ## Supplies -/

/-- **Supplies.**  Tamarin: every premise has an incoming edge, a linear conclusion one
outgoing edge, and a fresh name one `Fresh` node.  The premise positions of the nodes of `raw`
(the context, of which `ctx` is read through its expansion) are read off it with its edges
(`supplyGoals`).  A step that takes one fresh name at two of its premises is closed
(`freshTwiceClash`). -/
def supplyFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx raw : Ctx Sig) :
    Option (Failure Sig) :=
  (supplyGoals registry v ctx raw).head?.map Goal.failure

/-! ## Observed actions -/

/-- **Observed actions.**  Tamarin: `S_@`, `S_{¬,@}`.  An action observed at a step is one that
an instance of its class logs (`logsAction`): the instances of a class are one up to the theory,
and the search reads an action as its step's modulo the theory too (`actionGoals`). -/
def actionFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  (actionGoals registry v ctx).head?.map Goal.failure

/-! ## Attacker facts -/

/-- **Attacker facts.**  Tamarin: no open `KU` goal, and no open chain.  A `KD` premise of a step
into which the leaf has an edge or a chain is explained by it; the chain condition is the
chain's own (`attackerGoals`). -/
def explainedFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (cert : Certificate Sig) : Option (Failure Sig) :=
  (attackerGoals registry D v ctx cert).head?.map Goal.failure

/-! ## Formulas -/

/-- The universal `φ` is a statement that no step lies between two slots (`Constraint.adjacent`),
which the layout reads. -/
def isAdjacency (φ : NNFFormula Sig) : Bool :=
  !(adjEdges [Constraint.formula φ]).isEmpty

/-- **Formulas.**  Tamarin: `S_∧`, `S_∨`, `S_∃`, `S_∀`.  The seeded lemmas `lemmas` are
exempt: not opened and not instantiated, but formulas of the leaf (`formulaGoals`).  `next` is
the supply of the context, for the instance the search would take next. -/
def formulaFailure (registry : GRuleRegistry Sig) (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) : Option (Failure Sig) :=
  (formulaGoals registry lemmas ctx next).head?.map Goal.failure

/-! ## The redundancy criteria -/

/-- **Pairing.**  Tamarin: `N2`.  And the split of a union, for criteria with union elements
(`insertAction`, `pairingGoals`). -/
def pairingFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Resolved Sig) : Option (Failure Sig) :=
  (pairingGoals registry D ctx r).head?.map Goal.failure

/-- **Merges.**  Tamarin: `N5`.  The moves the criteria's merges leave pending
(`mergeMoves`, `mergeLogMoves`); and, whatever the criteria, two classes of slots without a step
that log one `KU`: the construction derives a message once, so it has one step for the two
(`mergeGoals`). -/
def mergeFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  (mergeGoals registry D v ctx r).head?.map Goal.failure

/-- **Deconstruction before construction.**  Tamarin: `N6`, and the forbidden chain from a
message variable.  The moves the ordering leaves pending (`kdBeforeKuMoves`, `orderLogMoves`);
and a `KD` of a message variable that nothing sorts (`orderGoals`). -/
def orderFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  (orderGoals registry D v ctx r).head?.map Goal.failure

/-! ## The check -/

/-- **The first condition of the solved check that the context `ctx` fails**, with its
certificate `cert`, the criteria's data `D` and the seeded lemmas `lemmas` (as the context has
them); `none` when it is solved.  The conditions are tested in the order of the module's
description, on the context as it is, read through its expansion (`readCtx`), with the instances
its nodes give (`Certificate.withNodes`).  `next` is the supply of `ctx`: a leaf's as the search
carried it (`leafFailure`), the ceilings of a context by itself.

`backtrack` is the assembly's (`constructPlaced`).  With it, the layout searches the orders of
the classes until one places every class; without it, the layout keeps the order of preference,
which is cheap where the search is not.  The search finds an order that places every class, or
falls back to the order of preference (`constructReadWith`).  So the two checks differ at the
assembly only: where the check without backtracking passes, the check with it passes too; where
it fails at the assembly, the check with it passes, or fails the assembly with the same message.
A failure report runs the check without backtracking first (`Search.reportVerdicts`). -/
def firstFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) (backtrack : Bool := true) : Option (Failure Sig) :=
  -- a node's instance is the certificate's, and every other fact of it is read off the
  -- context's expansion
  let cert₀ := cert
  let cert := cert.withNodes ctx
  let raw := ctx
  let ctx := readCtx ctx
  let v := View.of registry ctx cert
  firstOf
    [fun _ => equationFailure registry v ctx,
     fun _ => classFailure registry v,
     fun _ => layoutFailure v ctx,
     fun _ => instanceFailure v ctx cert,
     fun _ => supplyFailure registry v ctx raw,
     fun _ => actionFailure registry v ctx,
     fun _ => explainedFailure registry D v ctx cert,
     fun _ => formulaFailure registry lemmas ctx next,
     fun _ =>
       let r := Resolved.of registry ctx
       firstOf
         [fun _ => pairingFailure registry D ctx r,
          fun _ => mergeFailure registry D v ctx r,
          fun _ => orderFailure registry D v ctx r],
     fun _ => match constructPlaced registry D raw cert₀ backtrack with
       | .ok _ => none
       | .error why => some (.assembly why)]

/-- **The context is solved**: it fails no condition of the solved check. -/
def solvedB (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : Bool :=
  (firstFailure registry D lemmas ctx cert next).isNone

/-- **The first condition an open leaf fails**, with the certificate recovered from its path
(`certificate`); an error when its path does not replay, so that there is no certificate to
check it with.  A step tactic's leaf has the empty path, whose certificate is empty: the
instances of its steps are its nodes'.  Without `backtrack`, the assembly keeps the order of
preference of the classes (`firstFailure`). -/
def leafFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (l : OpenLeaf Sig)
    (backtrack : Bool := true) : Except String (Option (Failure Sig)) :=
  (certificate registry refs l).map fun cert =>
    firstFailure registry D lemmas l.ctx cert l.next backtrack

/-! ## The trace from an open leaf

The construction backtracks over the orders of the classes where the solved check asks it to place
every class (`constructPlaced`, the last condition).  From any other leaf, a trace is a guess
that the witness check judges, and an order that leaves a class without a time point is as good as
another: there `build` keeps the order of preference, so that a leaf far from solved does not
cost a search over every order. -/

/-- `firstOf` finds no failure in a list exactly where its first test finds none and `firstOf`
finds none in the rest. -/
theorem firstOf_cons_eq_none_iff {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)} :
    firstOf (t :: ts) = none ↔ t () = none ∧ firstOf ts = none := by
  simp only [firstOf]
  cases t () <;> simp

/-- **The context passes every condition of the solved check but the formulas and the
assembly**, with the certificate `cert`, as `firstFailure` tests them.  The construction of a
trace from a leaf (`build`) backtracks over the orders of the classes only there. -/
def readyForAssembly (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) : Bool :=
  let cert := cert.withNodes ctx
  let raw := ctx
  let ctx := readCtx ctx
  let v := View.of registry ctx cert
  (firstOf
    [fun _ => equationFailure registry v ctx,
     fun _ => classFailure registry v,
     fun _ => layoutFailure v ctx,
     fun _ => instanceFailure v ctx cert,
     fun _ => supplyFailure registry v ctx raw,
     fun _ => actionFailure registry v ctx,
     fun _ => explainedFailure registry D v ctx cert,
     fun _ =>
       let r := Resolved.of registry ctx
       firstOf
         [fun _ => pairingFailure registry D ctx r,
          fun _ => mergeFailure registry D v ctx r,
          fun _ => orderFailure registry D v ctx r]]).isNone

/-- **A solved context passes the conditions before the assembly.** -/
theorem readyForAssembly_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    (h : firstFailure registry D lemmas ctx cert next = none) :
    readyForAssembly registry D ctx cert = true := by
  unfold firstFailure at h
  unfold readyForAssembly
  simp only [firstOf_cons_eq_none_iff] at h
  simp only [Option.isNone_iff_eq_none, firstOf_cons_eq_none_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, rfl⟩

/-- **A trace from an open leaf**: the witness the construction gives for its context, with the
certificate recovered from its path (`buildFrom`), or the first constraint of the leaf it cannot
meet.  The construction backtracks over the orders of the classes where the leaf passes the
solved check's conditions before the assembly (`readyForAssembly`), so that on a solved leaf the
trace is the one the check's last condition builds; elsewhere it keeps the order of preference.
Untrusted: the witness check decides whether the trace is one, and whether it violates the
lemma. -/
def build (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaf : OpenLeaf Sig) : Except String (List (StepD Sig)) := do
  let cert ← certificate registry refs leaf
  buildFrom registry D leaf.ctx cert (readyForAssembly registry D leaf.ctx cert)

/-- **A trace from an open leaf, with how it realizes the leaf** (`buildRealizedFrom`), with
backtracking where `build` backtracks.  Untrusted, like the trace: `Witness.realizesB` decides
whether the trace realizes the leaf's context under the realization. -/
def buildRealized (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaf : OpenLeaf Sig) :
    Except String (List (StepD Sig) × Realization Sig) := do
  let cert ← certificate registry refs leaf
  buildRealizedFrom registry D leaf.ctx cert (readyForAssembly registry D leaf.ctx cert)

section Built

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}

/-- **A trace from an open leaf is the trace of a construction that keeps the invariant**: it
replays, generates each fresh name once, and meets the built-in criteria. -/
theorem sound_of_build {refs : List (SourceRefinement registry)} {l : OpenLeaf Sig}
    {w : List (StepD Sig)} (h : build registry refs D l = .ok w) :
    ∃ (gs : List (Group Sig)) (s : Built Sig), s.Sound registry D gs ∧ w = s.steps.reverse := by
  unfold build at h
  cases hc : certificate registry refs l with
  | error e => simp [hc, bind, Except.bind] at h
  | ok cert =>
      simp only [hc, bind, Except.bind] at h
      exact sound_of_buildFrom h

/-- A trace from an open leaf, with how it realizes the leaf, is the trace of a construction that
keeps the invariant. -/
theorem sound_of_buildRealized {refs : List (SourceRefinement registry)} {l : OpenLeaf Sig}
    {w : List (StepD Sig)} {rz : Realization Sig}
    (h : buildRealized registry refs D l = .ok (w, rz)) :
    ∃ (gs : List (Group Sig)) (s : Built Sig), s.Sound registry D gs ∧ w = s.steps.reverse := by
  unfold buildRealized at h
  cases hc : certificate registry refs l with
  | error e => simp [hc, bind, Except.bind] at h
  | ok cert =>
      simp only [hc, bind, Except.bind] at h
      exact sound_of_buildRealizedFrom h

/-- **A trace from an open leaf meets the built-in criteria**, as `D` has them, whatever the
leaf: the construction keeps them by design. -/
theorem nonRedundantB_of_build {refs : List (SourceRefinement registry)} {l : OpenLeaf Sig}
    {w : List (StepD Sig)} (h : build registry refs D l = .ok w) :
    nonRedundantB registry D w = true := by
  obtain ⟨_, s, hs, rfl⟩ := sound_of_build h
  exact hs.nonRedundantB

/-- A trace from an open leaf, with how it realizes the leaf, meets the built-in criteria. -/
theorem nonRedundantB_of_buildRealized {refs : List (SourceRefinement registry)}
    {l : OpenLeaf Sig} {w : List (StepD Sig)} {rz : Realization Sig}
    (h : buildRealized registry refs D l = .ok (w, rz)) :
    nonRedundantB registry D w = true := by
  obtain ⟨_, s, hs, rfl⟩ := sound_of_buildRealized h
  exact hs.nonRedundantB

end Built

end Tamalean.Core.Refutation.SolvedForm
