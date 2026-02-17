import TamaleanMinimal.BackwardSolverBase

/-!
# Backward Solver State Types

This file defines the core types and data structures for the backward search.
These types are protocol-independent and shared between the search algorithm
(`BackwardSolver.lean`) and the soundness framework (`BackwardSolverProofs.lean`).

## Structure

1. **Symbolic Facts** — `BuiltInSymFact`, `BuiltInSymAction`, `SymTamarinFact` with
   substitution application and display
2. **Backward Search Goals** — `BackwardGoal`, unification, `findUnifyingResolvedGoal`
3. **Contradictions and Proof Trees** — `Contradiction`, `BackwardProofTree`,
   `BackwardSearchResult`
4. **Source Results** — `SourceResult` for rule application results
5. **Proof Graph** — Tamarin-style constraint system visualization with `ProofGraph`
6. **Protocol Configuration** — `ProtocolBackwardConfig` interface for protocol-specific sources
7. **Search State** — `BackwardState`, `normalizeGoal`, `PathSearchResult`
-/

-- ============================================================================
-- Symbolic Facts (Built-in + Protocol Extension)
-- ============================================================================

/-- Built-in Tamarin facts used by the Dolev-Yao attacker model -/
inductive BuiltInSymFact where
  | In : SymTerm → BuiltInSymFact   -- Network input
  | Out : SymTerm → BuiltInSymFact  -- Network output
  | Fr : SymTerm → BuiltInSymFact   -- Fresh value
  | KD : SymTerm → BuiltInSymFact   -- Attacker "knows down" (derivation)
  | KU : SymTerm → SymTerm → BuiltInSymFact  -- Attacker "knows up" (usage)
  deriving DecidableEq, Repr, BEq

/-- Built-in action facts used by the Dolev-Yao attacker model -/
inductive BuiltInSymAction where
  | Fresh : SymTerm → BuiltInSymAction  -- Fresh value created
  | K : SymTerm → BuiltInSymAction      -- Attacker knows term
  | KU : SymTerm → BuiltInSymAction     -- Attacker can use term
  deriving DecidableEq, Repr, BEq

-- ============================================================================
-- Generic Symbolic Facts (to be extended by protocols)
-- ============================================================================

/-- Symbolic Tamarin facts. Protocols extend this with their specific facts. -/
inductive SymTamarinFact where
  | In : SymTerm → SymTamarinFact
  | Out : SymTerm → SymTamarinFact
  | Fr : SymTerm → SymTamarinFact
  | KD : SymTerm → SymTamarinFact
  | KU : SymTerm → SymTamarinFact
  -- Protocol-specific facts with human-readable name
  | Ext : String → List SymTerm → SymTamarinFact
  deriving DecidableEq, Repr, BEq

-- Note: SymActionFact is defined in BackwardSolverBase.lean to allow
-- its use in the ConstraintSystem for action tracking and forbidden clauses.

-- ============================================================================
-- Apply substitution to symbolic facts
-- ============================================================================

def SymTamarinFact.applySubst (σ : Substitution) : SymTamarinFact → SymTamarinFact
  | .In t => .In (t.applySubst σ)
  | .Out t => .Out (t.applySubst σ)
  | .Fr t => .Fr (t.applySubst σ)
  | .KD t => .KD (t.applySubst σ)
  | .KU t => .KU (t.applySubst σ)
  | .Ext n ts => .Ext n (ts.map (·.applySubst σ))

-- Note: SymActionFact.applySubst is defined in BackwardSolverBase.lean

-- ============================================================================
-- Display for symbolic facts
-- ============================================================================

def SymTamarinFact.toString : SymTamarinFact → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .Ext n ts => s!"Ext({n}, {ts})"

instance : ToString SymTamarinFact := ⟨SymTamarinFact.toString⟩

-- Note: SymActionFact.toString and ToString instance are in BackwardSolverBase.lean

-- ============================================================================
-- Backward Search Goals and Structures
-- ============================================================================

inductive BackwardGoal where
  | actionSource : SymActionFact → BackwardGoal
  | factSource : SymTamarinFact → BackwardGoal
  deriving DecidableEq, Repr, BEq

def BackwardGoal.toString : BackwardGoal → String
  | .actionSource a => s!"actionSource({a})"
  | .factSource f => s!"factSource({f})"

instance : ToString BackwardGoal := ⟨BackwardGoal.toString⟩

def BackwardGoal.applySubst (σ : Substitution) : BackwardGoal → BackwardGoal
  | .actionSource a => .actionSource (a.applySubst σ)
  | .factSource f => .factSource (f.applySubst σ)

/-- Try to unify two SymTamarinFacts, returning extended substitution on success -/
def SymTamarinFact.unify (f1 f2 : SymTamarinFact) (σ : Substitution) : Option Substitution :=
  match f1, f2 with
  | .In t1, .In t2 => symUnify t1 t2 σ
  | .Out t1, .Out t2 => symUnify t1 t2 σ
  | .Fr t1, .Fr t2 => symUnify t1 t2 σ
  | .KD t1, .KD t2 => symUnify t1 t2 σ
  | .KU t1, .KU t2 => symUnify t1 t2 σ
  | .Ext n1 ts1, .Ext n2 ts2 =>
    if n1 == n2 && ts1.length == ts2.length then
      (ts1.zip ts2).foldlM (fun σ' (t1, t2) => symUnify t1 t2 σ') σ
    else none
  | _, _ => none

/-- Try to unify two BackwardGoals, returning extended substitution on success -/
def BackwardGoal.unify (g1 g2 : BackwardGoal) (σ : Substitution) : Option Substitution :=
  match g1, g2 with
  | .factSource f1, .factSource f2 => f1.unify f2 σ
  | .actionSource a1, .actionSource a2 => a1.unify a2 σ
  | _, _ => none

/-- Try to find a resolved goal that unifies with the given goal.
    Returns the extended substitution if found. -/
def findUnifyingResolvedGoal (goal : BackwardGoal) (resolvedGoals : List BackwardGoal)
    (σ : Substitution) : Option Substitution :=
  resolvedGoals.findSome? fun resolved => goal.unify resolved σ

inductive Contradiction where
  | noSource : BackwardGoal → Contradiction
  | forbiddenClauseSatisfied : ForbiddenClause → Contradiction  -- Attack scenario contradicted
  | constraintConflict : Contradiction
  /-- Fr linearity violation: the same fresh value claimed at two different depths.
      Contains the term for display. -/
  | frLinearityViolation : SymTerm → Contradiction
  /-- Fr linearity violation with full provenance for proof term generation.
      Contains: term, original claim depth, conflict depth.
      Used to generate Fresh_same_term_contradiction proofs. -/
  | frLinearityViolationFull : (term : SymTerm) → (originalDepth : Nat) → (conflictDepth : Nat) → (ruleName : String) → Contradiction
  /-- Fresh-vs-const conflict: a term was claimed as Fr (fresh) but a rule requires it to be const.
      Contains: term, original Fr claim info.
      This is a constraint conflict: fresh terms cannot be public constants. -/
  | freshConstConflict : (term : SymTerm) → (frClaimDepth : Nat) → (frClaimRule : String) → Contradiction
  | cycle : BackwardGoal → Contradiction
  | fuelExhausted : BackwardGoal → Contradiction  -- Search incomplete (need more fuel)
  | openBranch : BackwardGoal → Contradiction     -- Branch still open (partial tree)
  deriving Repr

def Contradiction.toString : Contradiction → String
  | .noSource g => s!"noSource({g})"
  | .forbiddenClauseSatisfied fc => s!"forbiddenClauseSatisfied({fc.name})"
  | .constraintConflict => "constraintConflict"
  | .frLinearityViolation t => s!"frLinearityViolation({t})"
  | .frLinearityViolationFull term origDepth conflictDepth ruleName =>
    s!"frLinearityViolation({term}, claimed@{origDepth} by {ruleName}, conflict@{conflictDepth})"
  | .freshConstConflict term frDepth frRule =>
    s!"freshConstConflict({term}, fresh from #{frDepth} {frRule}, but pub requires const)"
  | .cycle g => s!"cycle({g})"
  | .fuelExhausted g => s!"FUEL_EXHAUSTED({g})"
  | .openBranch g => s!"OPEN({g})"

instance : ToString Contradiction := ⟨Contradiction.toString⟩

inductive BackwardProofTree where
  | closed : Contradiction → BackwardProofTree
  | caseSplit : BackwardGoal → List (String × BackwardProofTree) → BackwardProofTree
  deriving Repr

/-- A proof tree indexed by the proposition it proves.
    At closed leaves, the proposition is proved directly.
    At case splits, the proposition is decomposed into sub-propositions
    via an exhaustiveness proof. -/
inductive BackwardProofTreeProp : Prop → Type where
  /-- Closed leaf: directly carries proof of P -/
  | closed : P → BackwardProofTreeProp P
  /-- Case split: each branch proves a sub-proposition Qs i,
      and exhaustiveness shows that all branches together imply P -/
  | caseSplit :
      {n : Nat} →
      {Qs : Fin n → Prop} →
      (branches : (i : Fin n) → BackwardProofTreeProp (Qs i)) →
      (hExhaustive : (∀ i, Qs i) → P) →
      BackwardProofTreeProp P

/-- Extract the proof from a BackwardProofTreeProp. Trivial by induction. -/
def BackwardProofTreeProp.proof : BackwardProofTreeProp P → P
  | .closed h => h
  | .caseSplit branches hExhaustive => hExhaustive (fun i => (branches i).proof)

/-- Result of backward search including both the proof tree and the final proof graph -/
structure BackwardSearchResult where
  tree : BackwardProofTree
  /-- The proof graph showing the constraint system state at the end of this branch -/
  proofGraph : ProofGraph

structure SourceResult where
  name : String
  emittedActions : List SymActionFact
  newGoals : List BackwardGoal
  cs : ConstraintSystem
  /-- If set, applying this source would cause an Fr linearity violation.
      The source is still enumerated to give the user the choice, but when
      applied, a frLinearityViolation contradiction is derived. -/
  frConflict : Option FrConflictInfo := none

-- ============================================================================
-- Proof Graph (Tamarin-style constraint system visualization)
-- ============================================================================

/-- A unique identifier for proof graph nodes -/
abbrev NodeId := Nat

/-- A node in the proof graph representing either a fact or a rule application -/
inductive ProofGraphNode where
  /-- A fact node (premise or conclusion of a rule) -/
  | fact : NodeId → SymTamarinFact → ProofGraphNode
  /-- A rule application node showing: ruleName, premises consumed, actions emitted, conclusions produced -/
  | rule : NodeId → String → List SymTamarinFact → List SymActionFact → List SymTamarinFact → ProofGraphNode
  deriving Repr

def ProofGraphNode.id : ProofGraphNode → NodeId
  | .fact n _ => n
  | .rule n _ _ _ _ => n

/-- An edge in the proof graph -/
structure ProofGraphEdge where
  from_node : NodeId
  to_node : NodeId
  label : String := ""
  deriving Repr

/-- The proof graph tracks the constraint system state:
    - Which facts exist (as nodes)
    - Which rules were applied (as nodes)
    - Dependencies between facts and rules (as edges) -/
structure ProofGraph where
  nodes : List ProofGraphNode := []
  edges : List ProofGraphEdge := []
  nextNodeId : NodeId := 0
  /-- Map from goals to their node IDs (for connecting rule outputs to goals) -/
  goalToNode : List (BackwardGoal × NodeId) := []

/-- Add a fact node to the graph -/
def ProofGraph.addFactNode (g : ProofGraph) (f : SymTamarinFact) : ProofGraph × NodeId :=
  let nodeId := g.nextNodeId
  let node := ProofGraphNode.fact nodeId f
  ({ g with nodes := g.nodes ++ [node], nextNodeId := nodeId + 1 }, nodeId)

/-- Add a rule application node to the graph -/
def ProofGraph.addRuleNode (g : ProofGraph) (ruleName : String)
    (premises : List SymTamarinFact) (actions : List SymActionFact)
    (conclusions : List SymTamarinFact) : ProofGraph × NodeId :=
  let nodeId := g.nextNodeId
  let node := ProofGraphNode.rule nodeId ruleName premises actions conclusions
  ({ g with nodes := g.nodes ++ [node], nextNodeId := nodeId + 1 }, nodeId)

/-- Add an edge to the graph -/
def ProofGraph.addEdge (g : ProofGraph) (from_node to_node : NodeId) (label : String := "") : ProofGraph :=
  { g with edges := g.edges ++ [⟨from_node, to_node, label⟩] }

/-- Register a goal with its node ID -/
def ProofGraph.registerGoal (g : ProofGraph) (goal : BackwardGoal) (nodeId : NodeId) : ProofGraph :=
  { g with goalToNode := (goal, nodeId) :: g.goalToNode }

/-- Find the node ID for a goal -/
def ProofGraph.findGoalNode (g : ProofGraph) (goal : BackwardGoal) : Option NodeId :=
  g.goalToNode.find? (fun (g', _) => g' == goal) |>.map (·.2)

-- ============================================================================
-- Protocol Configuration Interface
-- ============================================================================

/-- Interface for protocol-specific backward search configuration.

    To instantiate for a new protocol:
    1. Define protocol-specific symbolic fact/action types (or use Ext constructors)
    2. Implement `protocolFactSources` for protocol rule conclusions
    3. Implement `protocolActionSources` for protocol rule action labels

    The built-in attacker sources (pub, gen_fresh, coerce, isend, etc.) are
    handled automatically by the core search algorithm.

    Note: The contradiction/witness check is property-specific (not protocol-specific)
    and is provided when setting up the backward search via BackwardState. -/
structure ProtocolBackwardConfig where
  /-- Enumerate sources for protocol-specific facts.
      Return empty list for built-in facts (In, Out, Fr, KD, KU) -
      those are handled by built-in sources.

      For each protocol rule that produces a fact F in its conclusion,
      add a source that:
      - Unifies the goal with F
      - Emits the rule's action label
      - Creates new goals for the rule's premises -/
  protocolFactSources : SymTamarinFact → ConstraintSystem → List SourceResult

  /-- Enumerate sources for protocol-specific actions.
      Return empty list for built-in actions (Fresh, K, KU) -
      those are handled by built-in sources.

      For each protocol rule that emits action A in its label,
      add a source that:
      - Unifies the goal action with A
      - Emits all actions from the rule's label
      - Creates new goals for the rule's premises -/
  protocolActionSources : SymActionFact → ConstraintSystem → List SourceResult

-- ============================================================================
-- Backward Search State
-- ============================================================================

/-- State for backward search.

    Forbidden clauses (from the negated lemma) are stored in the ConstraintSystem.
    When all actions in a forbidden clause appear on the trace, the attack scenario
    is contradicted (the existential in the lemma is witnessed). -/
structure BackwardState where
  goals : List BackwardGoal
  cs : ConstraintSystem  -- Contains traceActions and forbiddenClauses
  resolvedGoals : List BackwardGoal
  depth : Nat
  /-- Proof graph tracking the constraint system state (facts, rules, dependencies) -/
  proofGraph : ProofGraph := {}

def normalizeGoal (g : BackwardGoal) (σ : Substitution) : BackwardGoal :=
  g.applySubst σ

-- ============================================================================
-- Path Search Types
-- ============================================================================

/-- Result of following a path through the search space.
    This is much more efficient than building the full tree. -/
structure PathSearchResult where
  /-- The current goal at this position -/
  currentGoal : Option BackwardGoal := none
  /-- Available rule choices at the current position -/
  availableRules : List String := []
  /-- The source results for each available rule (for building visualization) -/
  sourceResults : List (String × SourceResult) := []
  /-- Contradiction if we've reached a closed branch -/
  contradiction : Option Contradiction := none
  /-- The constraint system state at this position -/
  cs : ConstraintSystem := {}
  /-- Rule applications along the path taken -/
  pathApps : List (String × BackwardGoal × SourceResult) := []
  /-- The full backward state at this position (for incremental updates) -/
  finalState : Option BackwardState := none
  /-- The path that was followed to reach this state -/
  followedPath : List String := []
  deriving Nonempty
