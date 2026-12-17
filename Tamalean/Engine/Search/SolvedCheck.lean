module

public import Tamalean.Engine.Search.Layout
public import Tamalean.Engine.Search.WitnessDiagnosis

/-!
# The solved check: when an open leaf describes a trace

A search that fails ends in leaves it could not close, and a trace is read off a leaf
(`Layout.lean`).  This module says when a leaf is **solved**: when it describes a non-redundant
trace that the construction builds.  `firstFailure` tests the conditions below on a leaf's
context and its certificate, in order, and returns the first that fails, as data (`Failure`);
`solvedB` says that none does.  Both are total and structural, and decide nothing about the
search: the dead-end reports are built on them (`SearchGoals.lean`), and so are two theorems, that
a solved leaf yields an attack, and that a leaf that is neither solved nor closed has a move the
search takes, stated in `Tamalean/Metatheory/Search/Completeness.lean`, each proved from hypotheses,
one for each gap that remains.  The trace from an open leaf (`build`) is defined here too, after
the check: the trace read off its graph.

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
`Contradictions.hs` aside).  The conditions are Tamarin's.  A context here keeps its equations and
its slot equalities instead of substituting them, so the conditions read the context **after its
definitions** (`ctxDefs`, `resolveN`) and **between the classes of its slots**
(`slotClasses`), and take the instances from the leaf's **certificate**
(`SolvedForm.Certificate`), its nodes'.

**Nodes.**  The conditions read a context as the search does: a step a node records
(`Constraint.node`) is read off the node, its rule, premises and conclusions, its side conditions
and actions next to it in the expansion (`readCtx`, `Ctx.expand`), and its instance is the node's
(`Certificate.withNodes`).

**The leaf as it is.**  Two steps a leaf identifies are one step of a trace, and Tamarin equates
their rule instances (`solveRuleEqs`); the search equates two nodes of one step parameter by
parameter (`Reduction.nodeEq`).  The conditions read the leaf as it is: two instances of one
class are one where their parameters are `equated` (`Search.equated`: one term after the
definitions, or equal modulo the theory then), and a leaf whose instances are not is not
solved.  The trace read off a leaf has one step for each class of slots, the step of the
class's first node (`SolvedForm.classStep`): on a leaf that passes the condition on classes and
instances, the class's other instances are `equated` to it, modulo the theory too.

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
4. **The steps' instances.**  The instance of every step meets its rule's side conditions.
   Tamarin: a node is a rule instance, whose premises and conclusions are read off it.
5. **Supplies.**  Every premise of a node but a `KU` and a `KD` (a protocol fact, linear or
   persistent, an output, a received message or a fresh name) has an edge into it
   (`Search.unsuppliedOccurrences`); no two edges go into one premise from two conclusions, nor
   out of one linear conclusion into two premises, where the leaf does not identify them
   (`Search.edgeUniqueMoves`); and a fresh name is taken by the steps of one class only, and
   generated by one.  Tamarin: a premise goal is solved by an edge (`DG2_2`), a premise has one
   incoming edge and a linear conclusion one outgoing edge (`DG2_1`, `DG3`,
   `enforceEdgeUniqueness`), and a fresh name one `Fresh` node (`DG4`,
   `enforceNodeUniqueness`).  A `KU` premise is a `KU` action before the step (`DG2_{2,u}`), and
   a `KD` premise is read with the attacker facts (7).
6. **Observed actions.**  An action observed at a step is one an instance of its class logs,
   its arguments equal as the search reads a step's own actions (`Search.sameActionIn`); at a
   slot without a step it is a `KU`, which a step of the attacker's derivation logs, and the only
   action there.  (A `K` is the sending step's: the search takes its origin, which adds the node
   of `isend`.)  A negated action is not one its slot's step logs, nor one the class observes.
   At a class with neither a step nor an observed action it holds: the construction gives the
   class a dummy `fr` of a name of its own (`dummyStep`).  Tamarin: `S_@`, `S_{¬,@}`, and a
   solved system has no goal there.
7. **Attacker facts.**  Every `KU` and `KD` the leaf needs (in a state, as a premise of a step,
   logged at a slot without a step, or for an `In` premise no step concludes) is concluded by a
   step of the leaf, or, for `KU`, trivial: a public name, a message variable that nothing constrains, or an
   application of a head the criteria split (a transparent constructor, a union) whose
   arguments' `KU` stand so; but a `KD` premise of a step has an edge or a chain into it, which
   orders its provider before it (Tamarin: a `KD` premise is solved by a chain).  Every chain between two positions (`Constraint.chain`) has ended (the
   edge from its start to its end) or was unfolded (an edge from its start into a step, and the
   chain from that step); otherwise it is open (`openChainAt`), but for a chain that starts at a
   message variable after the definitions where the criteria order deconstruction before
   construction, whose start the last condition reports (11).  Tamarin: no open `KU` goal
   (`openGoals`, which leaves out the first two, and a pair, whose components' `KU` it inserts)
   and no open chain.  An application of another constructor is a goal,
   which a step of its construction rule, or a `coerce` with a chain, solves, as in Tamarin.
8. **Formulas.**  A conjunction has both parts in the context, a disjunction one, an
   existential an instance; and no guarded universal has a new instance at a match of its guards
   (`Search.saturationMove?`, from an empty path).  The seeded lemmas are exempt: they hold on
   every valid trace, so the check neither opens nor instantiates them.  It still reads them, as
   the search does, as formulas of the leaf: an instance that says only what a seeded lemma says
   is not new.  Tamarin: `S_∧`, `S_∨`, `S_∃`, `S_∀`; Tamarin saturates its reuse lemmas
   too, which a model does not need.  A universal guarded by `KU` is saturated as any other, as
   Tamarin matches a guard against every action of a system (`impliedFormulas`,
   `Theory/Constraint/System.hs`): the trace read off the leaf logs a `KU` only where the leaf
   observes it.  A universal guarded by the built-in `Fresh` is not decided: the `fr` steps the
   construction adds in front of the leaf's steps log `Fresh` actions the leaf does not record.
   Such a leaf fails here.
9. **Pairing.**  Every `KU` of an application of a transparent constructor is logged and split
   (`Search.eagerSplitMoves`).  Tamarin: `N2` (`insertAction`).  For criteria with union
   elements, the same moves split every logged `KU` of a union on its elements, as Tamarin's
   `insertAction` does; the criterion itself, that the elements of a union are known before it,
   is not tested here.
10. **Merges.**  No two slots log one `KU`, or conclude one `KD`, that the context does not
    identify (`Search.mergeMoves`).  Tamarin: `N5`.  Two slots without a
    step that log one `KU` fail it whatever the criteria: the trace read off the leaf would
    derive the message at each, a name of the attacker's own by two `gen_fresh` of its one
    `Fr`.
11. **Deconstruction before construction.**  Every `KD` of a term is ordered before every
    logging of its `KU`, which is a `coerce` (`Search.kdBeforeKuMoves`); and no `KD` of a
    message variable that nothing constrains, in a state, as a node's conclusion, or at the
    start of a chain, read there by position: such a variable is a name of the attacker's own,
    whose `KU` comes first.  Tamarin: `N6`, and the forbidden chain from a message variable
    (`hasForbiddenChain`): a solved system has no chain that starts at a message variable.
12. **The trace.**  The trace read off the leaf's graph (`laidTrace`) replays, generates each
    fresh name once, meets the criteria `D` names (`Witness.nonRedundantB`), and keeps the
    leaf's statements that no step lies between two slots, at the positions of their classes.
    Tamarin has no counterpart: a solved system describes a trace by construction (Meier's
    thesis, Theorem 5; Schmidt's, Theorem 3.36).  The condition is decided on the trace, with the
    deciders of the witness check, until the proofs of the first three replace it.

The three conditions of the criteria are tested for the criteria the data `D` names; with the
data of no criteria (`certify_all_traces`) only the last sentence of the one on merges is left
of them.  The criterion of fresh names has no condition left: its forbidden pattern closes the
leaf.

**The failures, grouped** (`Failure`): by what answers them, not by the condition that finds
them.  Equations and sorts (`EquationFailure`), where the theories with equations add their
kinds; the constraint graph, the classes of slots, the steps' instances and the layout
(`GraphFailure`); the goals, premises, actions, attacker facts and formulas (`GoalFailure`); the
normal forms the redundancy criteria ask for (`NormalFormFailure`); and the trace.

**The goals.**  Most conditions read the leaf's open goals (`openGoals`, `Goals.lean`), the reader
that the search is to share: the conditions on the classes and the layout, the supplies, the
observed actions, the attacker facts, the formulas and the three conditions of the criteria.
Each of them reports the first goal of its kind as a failure (`Goal.failure`).  The check reads
the other conditions itself: the equations and the sorts, the steps' instances, and the
trace.  A leaf that passes the check has no open goal (`openGoals_eq_nil`, in
`Tamalean/Metatheory/Search/GoalReader.lean`).

**Where the check is stricter than the construction.**  The construction reads a trace off
any leaf, solved or not: a step tactic's leaf, or a leaf the search ran out of fuel at, can give
a trace the witness check accepts.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Search Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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
  /-- The negated ordering `¬(#i < #j)` is undecided: the slots are two classes, and the
  context orders neither before the other. -/
  | notBefore (i j : TimeMetaId)

/-- **A premise** without its supplier, or with two. -/
inductive PremiseFailure (Sig : GProtocolSignature) where
  /-- No edge ends at the premise `F` at `position` of the node at `#s`. -/
  | unsupplied (F : GFactPattern Sig) (s : TimeMetaId) (position : Nat)
  /-- The edges `e₁` and `e₂` are one by edge uniqueness, and the leaf does not identify them. -/
  | sharedEdge (e₁ e₂ : EdgePos)
  /-- The fresh name `n` is taken, or generated, at `#s` and at `#t`, steps of two classes. -/
  | freshTwice (n : Sig.GTermPattern) (s t : TimeMetaId)

/-- **An observed action** that the steps do not account for. -/
inductive ActionFailure (Sig : GProtocolSignature) where
  /-- `A` is observed at `#s`, whose step does not log it. -/
  | foreignAction (A : GActionPattern Sig) (s : TimeMetaId)
  /-- `A` is observed at `#s`, a slot without a step, and is no `KU`. -/
  | actionWithoutStep (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The context negates `A` at `#s`, whose step logs it, or whose class observes it. -/
  | negatedLogged (A : GActionPattern Sig) (s : TimeMetaId)

/-- **An attacker fact** that nothing explains, or a chain that is open. -/
inductive AttackerFailure (Sig : GProtocolSignature) where
  /-- Nothing explains `F`, needed at `#s`. -/
  | unexplained (F : GFactPattern Sig) (s : TimeMetaId)
  /-- The context has the chain from conclusion `k` of `#s` to premise `l` of `#t`, which has
  not ended and was not unfolded (`chainSettled`). -/
  | openChainAt (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)

/-- **A formula** not opened or not saturated. -/
inductive FormulaFailure (Sig : GProtocolSignature) where
  /-- `φ` is a conjunction, a disjunction or an existential that is not opened, or `⊥`. -/
  | unopened (φ : NNFFormula Sig)
  /-- A guarded universal has a new instance: the saturation move `r` is pending. -/
  | uninstantiated (r : Reduction Sig)
  /-- The universal `φ` is guarded by the built-in `Fresh`, which steps the leaf does not record
  log. -/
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
  attacker's own.  In a state, as a node's conclusion, or at the start of a chain. -/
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
  /-- The trace read off the leaf's graph is no trace the criteria keep, or puts a step between
  two slots the leaf says are adjacent (`why`). -/
  | trace (why : String)

/-- The condition of the solved check a failure is of, by name, as a report prints it. -/
def Failure.condition : Failure Sig → String
  | .equations _ => "equations and sorts"
  | .graph (.twoRules ..) | .graph (.twoInstances ..) => "classes and instances"
  | .graph (.notBefore ..) => "the layout"
  | .goal (.premise _) => "supplies"
  | .goal (.action _) => "observed actions"
  | .goal (.attacker _) => "attacker facts"
  | .goal (.formula _) => "formulas"
  | .normalForm (.unsplit _) => "pairing"
  | .normalForm (.unmerged _) => "merges"
  | .normalForm (.unordered _) | .normalForm (.kdOfVariable ..) =>
      "deconstruction before construction"
  | .trace _ => "the trace"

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
def equationFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (ctx : Ctx Sig) :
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
  | .sharedEdge e₁ e₂ => .goal (.premise (.sharedEdge e₁ e₂))
  | .freshTwice n s t => .goal (.premise (.freshTwice n s t))
  | .foreignAction A s => .goal (.action (.foreignAction A s))
  | .actionWithoutStep A s => .goal (.action (.actionWithoutStep A s))
  | .negatedLogged A s => .goal (.action (.negatedLogged A s))
  | .unexplained F s _ => .goal (.attacker (.unexplained F s))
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
def classFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) : Option (Failure Sig) :=
  (classGoals registry v).head?.map Goal.failure

/-! ## The layout -/

/-- **The layout**: every negated ordering is decided, by its slots being one class or by the
context's orderings (`layoutGoals`).  One the context refutes is closed (`orderClash`).  Tamarin:
`S_{¬,⋖}`. -/
def layoutFailure (v : View Sig) (ctx : Ctx Sig) : Option (Failure Sig) :=
  (layoutGoals v ctx).head?.map Goal.failure

/-! ## The steps' instances -/

/-- **The steps' instances**: the instance meets its rule's side conditions, whatever the context
records of them.  Tamarin: a node is a rule instance. -/
def instanceFailure (v : View Sig) : Option (Failure Sig) :=
  v.distinctSteps.findSome? fun (_, R, n) =>
    R.rule.sideConditions.findSome? fun c =>
      let c' := c.subst n.inst
      if sortMet v c' then none else some (.equations (.sort c'))

/-! ## Supplies -/

/-- **Supplies.**  Tamarin: every premise has an incoming edge, one only, a linear conclusion one
outgoing edge, and a fresh name one `Fresh` node.  The premise positions of the nodes of `raw`
(the context with its nodes) are read off it with its edges (`supplyGoals`).  A step that takes
one fresh name at two of its premises is closed (`freshTwiceClash`). -/
def supplyFailure (v : View Sig) (raw : Ctx Sig) : Option (Failure Sig) :=
  (supplyGoals v raw).head?.map Goal.failure

/-! ## Observed actions -/

/-- **Observed actions.**  Tamarin: `S_@`, `S_{¬,@}`.  An action observed at a step is one that
an instance of its class logs (`logsAction`): the instances of a class are one up to the theory,
and the search reads an action as its step's modulo the theory too (`actionGoals`). -/
def actionFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  (actionGoals registry v ctx).head?.map Goal.failure

/-! ## Attacker facts -/

/-- **Attacker facts.**  Tamarin: no open `KU` goal, and no open chain.  A `KD` premise of a step
is explained only by an edge or a chain into it; the chain condition is the chain's own
(`attackerGoals`). -/
def explainedFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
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
def formulaFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) : Option (Failure Sig) :=
  (formulaGoals registry lemmas ctx next).head?.map Goal.failure

/-! ## The redundancy criteria -/

/-- **Pairing.**  Tamarin: `N2`.  And the split of a union, for criteria with union elements
(`insertAction`, `pairingGoals`). -/
def pairingFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Resolved Sig) : Option (Failure Sig) :=
  (pairingGoals registry D ctx r).head?.map Goal.failure

/-- **Merges.**  Tamarin: `N5`.  The moves the criteria's merges leave pending
(`mergeMoves`); and, whatever the criteria, two classes of slots without a step
that log one `KU` (`mergeGoals`): the trace read off the leaf would derive the message at each,
a name of the attacker's own by two `gen_fresh` of its one `Fr`.  It is given the context
itself, whose nodes the merges of `KD` read. -/
def mergeFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  (mergeGoals registry D v ctx r).head?.map Goal.failure

/-- **Deconstruction before construction.**  Tamarin: `N6`, and the forbidden chain from a
message variable.  The moves the ordering leaves pending (`kdBeforeKuMoves`);
and a `KD` of a message variable that nothing sorts (`orderGoals`).  It is given the context
itself. -/
def orderFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  (orderGoals registry D v ctx r).head?.map Goal.failure

/-! ## The trace -/

/-- **The trace read off the leaf's graph** (`laidTrace`, with the certificate `cert`): the first
of its tests that it fails, in words: it replays, generates each fresh name once, meets the
criteria `D` names (`Witness.nonRedundantB`), and keeps the leaf's statements that no step lies
between two slots (`adjEdges`), at the positions the realization gives their slots
(`laidRealization`).  The words are untrusted (`diagnoseReplay`, `diagnoseFresh`,
`redundancy?`); what fails is decided. -/
def traceFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) : Option (Failure Sig) :=
  let w := laidTrace registry ctx cert
  let rz := laidRealization registry ctx cert
  if (replayD registry w).isNone then
    some (.trace ((diagnoseReplay registry ⟨[], []⟩ 0 w).getD "a step cannot fire"))
  else if !freshUniqueB (labelsD registry w) then
    some (.trace ((diagnoseFresh (labelsD registry w)).getD "a fresh name is generated twice"))
  else if !nonRedundantB registry D w then
    some (.trace ((redundancy? registry D w).getD "the criteria do not keep it"))
  else
    ((adjEdges (readCtx ctx)).find? fun e => !decide (rz.iv e.2 ≤ rz.iv e.1 + 1)).map fun e =>
      .trace s!"a step lies between #{e.1.val} and #{e.2.val}, which the leaf says are adjacent"

/-! ## The check -/

/-- **The first condition of the solved check that the context `ctx` fails**, with its
certificate `cert`, the criteria's data `D` and the seeded lemmas `lemmas` (as the context has
them); `none` when it is solved.  The conditions are tested in the order of the module's
description, on the context as it is, read through its expansion (`readCtx`), with the instances
its nodes give (`Certificate.withNodes`).  `next` is the supply of `ctx`: a leaf's as the search
carried it (`leafFailure`), the ceilings of a context by itself. -/
def firstFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Failure Sig) :=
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
     fun _ => instanceFailure v,
     fun _ => supplyFailure v raw,
     fun _ => actionFailure registry v ctx,
     fun _ => explainedFailure registry D v raw cert,
     fun _ => formulaFailure registry lemmas ctx next,
     fun _ =>
       let r := Resolved.of registry ctx
       firstOf
         [fun _ => pairingFailure registry D ctx r,
          fun _ => mergeFailure registry D v raw r,
          fun _ => orderFailure registry D v raw r],
     fun _ => traceFailure registry D raw cert₀]

/-- **The context is solved**: it fails no condition of the solved check. -/
def solvedB (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : Bool :=
  (firstFailure registry D lemmas ctx cert next).isNone

/-- **The first condition an open leaf fails**, with the certificate recovered from its path
(`certificate`); an error when its path does not replay, so that there is no certificate to
check it with.  A step tactic's leaf has the empty path, whose certificate is empty: the
instances of its steps are its nodes'. -/
def leafFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (l : OpenLeaf Sig) :
    Except String (Option (Failure Sig)) :=
  (certificate registry l).map fun cert =>
    firstFailure registry D lemmas l.ctx cert l.next

/-! ## The trace from an open leaf -/

/-- **A trace from an open leaf**: the trace read off its graph (`laidTrace`), with the
certificate recovered from its path.  Untrusted: the witness check decides whether the trace is
one, and whether it violates the lemma. -/
def build (registry : GRuleRegistry Sig) [RegistryCarrier registry] (leaf : OpenLeaf Sig) :
    Except String (List (StepD Sig)) := do
  let cert ← certificate registry leaf
  pure (laidTrace registry leaf.ctx cert)

/-- **A trace from an open leaf, with how it realizes the leaf** (`laidRealization`).  Untrusted,
like the trace: `Witness.realizesB` decides whether the trace realizes the leaf's context under
the realization. -/
def buildRealized (registry : GRuleRegistry Sig) [RegistryCarrier registry] (leaf : OpenLeaf Sig) :
    Except String (List (StepD Sig) × Realization Sig) := do
  let cert ← certificate registry leaf
  pure (laidTrace registry leaf.ctx cert, laidRealization registry leaf.ctx cert)

end Tamalean.Engine.Refutation.SolvedForm
