import TamaleanMinimal.BackwardSolverGeneric

/-!
# Backward Solver Core

This file contains the protocol-independent parts of the backward search:
- Generic symbolic fact and action types (with built-in + extensible constructors)
- Built-in source enumeration (attacker rules)
- The generic backward search algorithm
- Interface for protocol-specific configuration

To instantiate for a new protocol, implement `ProtocolBackwardConfig`.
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

-- Note: SymActionFact is defined in BackwardSolverGeneric.lean to allow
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

-- Note: SymActionFact.applySubst is defined in BackwardSolverGeneric.lean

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

-- Note: SymActionFact.toString and ToString instance are in BackwardSolverGeneric.lean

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
  | frLinearityViolation : SymTerm → Contradiction
  | cycle : BackwardGoal → Contradiction
  | fuelExhausted : BackwardGoal → Contradiction  -- Search incomplete (need more fuel)
  | openBranch : BackwardGoal → Contradiction     -- Branch still open (partial tree)
  deriving Repr

def Contradiction.toString : Contradiction → String
  | .noSource g => s!"noSource({g})"
  | .forbiddenClauseSatisfied fc => s!"forbiddenClauseSatisfied({fc.name})"
  | .constraintConflict => "constraintConflict"
  | .frLinearityViolation t => s!"frLinearityViolation({t})"
  | .cycle g => s!"cycle({g})"
  | .fuelExhausted g => s!"FUEL_EXHAUSTED({g})"
  | .openBranch g => s!"OPEN({g})"

instance : ToString Contradiction := ⟨Contradiction.toString⟩

inductive BackwardProofTree where
  | closed : Contradiction → BackwardProofTree
  | caseSplit : BackwardGoal → List (String × BackwardProofTree) → BackwardProofTree
  deriving Repr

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
-- Built-in Attacker Sources (Protocol-Independent)
-- ============================================================================

/-- Extract the metavar ID from a SymTerm, if it is a metavar -/
def getMetaVarId : SymTerm → Option MetaVarId
  | .metaVar m => some m
  | _ => none

/-- Built-in sources for KU(t) fact -/
def builtInKUFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- pub: t must be a constant
  let pubSource : List SourceResult :=
    let (mv, cs') := cs.freshMeta
    match cs'.unify t mv with
    | some cs'' =>
      let cs''' := cs''.addConstraint (.isConst ((getMetaVarId mv).get!))
      if cs'''.constraintsOk then
        [⟨"pub", [.KU t], [], cs'''⟩]
      else []
    | none => []
  -- gen_fresh: t must be fresh and not a protocol nonce
  let genFreshSource : List SourceResult :=
    if cs.isProtocolNonce t then []
    else match cs.claimFr t with
    | some cs' =>
      let (mv, cs'') := cs'.freshMeta
      match cs''.unify t mv with
      | some cs''' =>
        let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
        if cs''''.constraintsOk then
          [⟨"gen_fresh", [.KU t], [], cs''''⟩]
        else []
      | none => []
    | none => []
  -- coerce→irecv: Out(t) → KD(t) → KU(t) (shortcut for efficiency)
  -- Protocol-specific extraction sources should be added via protocolFactSources
  let coerceSource : List SourceResult :=
    [⟨"coerce→irecv", [.KU t], [.factSource (.Out t)], cs⟩]
  -- ku_pair: if t = Pair(x,y)
  let kuPairSource : List SourceResult := match t with
    | .pair x y => [⟨"ku_pair", [], [.factSource (.KU x), .factSource (.KU y)], cs⟩]
    | _ => []
  -- ku_senc: if t = SEnc(m,k)
  let kuSencSource : List SourceResult := match t with
    | .senc m k => [⟨"ku_senc", [], [.factSource (.KU m), .factSource (.KU k)], cs⟩]
    | _ => []
  -- ku_hash: if t = Hash(x)
  let kuHashSource : List SourceResult := match t with
    | .hash x => [⟨"ku_hash", [], [.factSource (.KU x)], cs⟩]
    | _ => []
  pubSource ++ genFreshSource ++ coerceSource ++ kuPairSource ++ kuSencSource ++ kuHashSource

/-- Built-in sources for KD(t) fact -/
def builtInKDFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- irecv: Out(t) → KD(t)
  -- Note: KD decomposition (kd_fst, kd_snd, kd_sdec) should be added as protocol-specific
  -- extraction sources to avoid exponential branching on irrelevant terms.
  [⟨"irecv", [], [.factSource (.Out t)], cs⟩]

/-- Built-in sources for In(t) fact -/
def builtInInFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  [⟨"isend", [.K t], [.factSource (.KU t)], cs⟩]

/-- Built-in sources for Fr(t) fact -/
def builtInFrFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  match cs.claimFr t with
  | some cs' =>
    let (mv, cs'') := cs'.freshMeta
    match cs''.unify t mv with
    | some cs''' =>
      let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
      if cs''''.constraintsOk then
        [⟨"fr", [.Fresh t], [], cs''''⟩]
      else []
    | none => [⟨"fr", [.Fresh t], [], cs'⟩]
  | none => []

/-- Built-in sources for KU(t) action -/
def builtInKUActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- coerce: KD(t) → KU(t)
  let coerceSource := [⟨"coerce", [.KU t], [.factSource (.KD t)], cs⟩]
  -- pub: t must be const
  let (mv, cs1) := cs.freshMeta
  let pubSource := match cs1.unify t mv with
    | some cs' =>
      let cs'' := cs'.addConstraint (.isConst ((getMetaVarId mv).get!))
      if cs''.constraintsOk then
        [⟨"pub", [.KU t], [], cs''⟩]
      else []
    | none => []
  -- gen_fresh: t must be fresh and not protocol nonce
  let genFreshSource :=
    if cs.isProtocolNonce t then []
    else match cs.claimFr t with
    | some cs' =>
      let (mv, cs'') := cs'.freshMeta
      match cs''.unify t mv with
      | some cs''' =>
        let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
        if cs''''.constraintsOk then
          [⟨"gen_fresh", [.KU t], [], cs''''⟩]
        else []
      | none => []
    | none => []
  coerceSource ++ pubSource ++ genFreshSource

/-- Built-in sources for K(t) action -/
def builtInKActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  [⟨"isend", [.K t], [.factSource (.KU t)], cs⟩]

/-- Enumerate built-in fact sources -/
def builtInFactSources (f : SymTamarinFact) (cs : ConstraintSystem) : List SourceResult :=
  match f with
  | .KU t => builtInKUFactSources t cs
  | .KD t => builtInKDFactSources t cs
  | .In t => builtInInFactSources t cs
  | .Fr t => builtInFrFactSources t cs
  | .Out _ => []  -- Protocol-specific
  | .Ext _ _ => []  -- Protocol-specific

/-- Enumerate built-in action sources -/
def builtInActionSources (a : SymActionFact) (cs : ConstraintSystem) : List SourceResult :=
  match a with
  | .KU t => builtInKUActionSources t cs
  | .K t => builtInKActionSources t cs
  | .Fresh _ => []  -- Handled via Fr fact
  | .Ext _ _ => []  -- Protocol-specific

-- ============================================================================
-- Combined Source Enumeration
-- ============================================================================

def enumerateFactSources (config : ProtocolBackwardConfig) (f : SymTamarinFact) (cs : ConstraintSystem) : List SourceResult :=
  builtInFactSources f cs ++ config.protocolFactSources f cs

def enumerateActionSources (config : ProtocolBackwardConfig) (a : SymActionFact) (cs : ConstraintSystem) : List SourceResult :=
  builtInActionSources a cs ++ config.protocolActionSources a cs

def enumerateSources (config : ProtocolBackwardConfig) (goal : BackwardGoal) (cs : ConstraintSystem) : List SourceResult :=
  match goal with
  | .factSource f => enumerateFactSources config (f.applySubst cs.subst) cs
  | .actionSource a => enumerateActionSources config (a.applySubst cs.subst) cs

-- ============================================================================
-- Backward Search Algorithm (Protocol-Independent)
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

/-- The generic backward search algorithm.
    Takes a protocol configuration and searches for contradictions.

    Contradictions are detected via the constraint system:
    - Term constraint violations (fresh vs const, etc.)
    - Forbidden clauses satisfied (attack scenario contradicted)

    If `showPartial` is true, returns partial trees showing open branches when
    fuel runs out. If false, returns none for incomplete searches. -/
def backwardSearch (config : ProtocolBackwardConfig) (state : BackwardState) (fuel : Nat)
    (showPartial : Bool := false) : Option BackwardProofTree :=
  match fuel with
  | 0 =>
    if showPartial then
      match state.goals with
      | [] => none
      | goal :: _ => some (BackwardProofTree.closed (.fuelExhausted (normalizeGoal goal state.cs.subst)))
    else none
  | fuel + 1 =>
    if state.depth > 50 then
      if showPartial then
        match state.goals with
        | [] => none
        | goal :: _ => some (BackwardProofTree.closed (.fuelExhausted (normalizeGoal goal state.cs.subst)))
      else none
    -- Check term constraints first
    else if !state.cs.termConstraintsOk then
      some (BackwardProofTree.closed .constraintConflict)
    -- Check if any forbidden clause is satisfied (attack contradicted)
    else match state.cs.checkForbidden with
    | some fc => some (BackwardProofTree.closed (.forbiddenClauseSatisfied fc))
    | none =>
      match state.goals with
      | [] => none
      | goal :: rest =>
        let normGoal := normalizeGoal goal state.cs.subst
        if state.resolvedGoals.any (fun g => normalizeGoal g state.cs.subst == normGoal) then
          some (.closed (.cycle normGoal))
        -- Check for Fr linearity violation: if the goal is Fr(t) and t is already claimed
        else match goal with
        | .factSource (.Fr t) =>
          match state.cs.checkFrConflict t with
          | some conflictTerm => some (.closed (.frLinearityViolation conflictTerm))
          | none =>
            -- No conflict, proceed with normal source enumeration
            let sources := enumerateSources config goal state.cs
            if sources.isEmpty then
              some (.closed (.noSource normGoal))
            else
              let results : List (String × Option BackwardProofTree) := sources.map fun src =>
                let csWithActions := src.cs.addActions src.emittedActions
                if !csWithActions.termConstraintsOk then
                  (src.name, some (BackwardProofTree.closed .constraintConflict))
                else match csWithActions.checkForbidden with
                | some fc =>
                  (src.name, some (BackwardProofTree.closed (.forbiddenClauseSatisfied fc)))
                | none =>
                  let allGoals := src.newGoals ++ rest
                  let (actionGoals, factGoals) := allGoals.partition fun g =>
                    match g with
                    | BackwardGoal.actionSource _ => true
                    | BackwardGoal.factSource _ => false
                  let prioritizedGoals := factGoals ++ actionGoals
                  let newState : BackwardState := {
                    goals := prioritizedGoals
                    cs := csWithActions
                    resolvedGoals := normGoal :: state.resolvedGoals
                    depth := state.depth + 1
                  }
                  (src.name, backwardSearch config newState fuel showPartial)
              if results.all (·.2.isSome) then
                some (BackwardProofTree.caseSplit normGoal (results.filterMap fun (n, t) => t.map (n, ·)))
              else if showPartial then
                let filledResults := results.map fun (name, optTree) =>
                  match optTree with
                  | some tree => (name, tree)
                  | none => (name, BackwardProofTree.closed (.openBranch normGoal))
                some (BackwardProofTree.caseSplit normGoal filledResults)
              else none
        | _ =>
          let sources := enumerateSources config goal state.cs
          if sources.isEmpty then
            some (.closed (.noSource normGoal))
          else
            let results : List (String × Option BackwardProofTree) := sources.map fun src =>
              -- Add emitted actions to the constraint system
              let csWithActions := src.cs.addActions src.emittedActions
              -- Check if this leads to a contradiction immediately
              if !csWithActions.termConstraintsOk then
                (src.name, some (BackwardProofTree.closed .constraintConflict))
              else match csWithActions.checkForbidden with
              | some fc =>
                (src.name, some (BackwardProofTree.closed (.forbiddenClauseSatisfied fc)))
              | none =>
                let allGoals := src.newGoals ++ rest
                let (actionGoals, factGoals) := allGoals.partition fun g =>
                  match g with
                  | BackwardGoal.actionSource _ => true
                  | BackwardGoal.factSource _ => false
                -- Prioritize fact goals over action goals to learn constraints earlier
                let prioritizedGoals := factGoals ++ actionGoals
                let newState : BackwardState := {
                  goals := prioritizedGoals
                  cs := csWithActions
                  resolvedGoals := normGoal :: state.resolvedGoals
                  depth := state.depth + 1
                }
                (src.name, backwardSearch config newState fuel showPartial)
            -- If all branches completed, return the tree
            if results.all (·.2.isSome) then
              some (BackwardProofTree.caseSplit normGoal (results.filterMap fun (n, t) => t.map (n, ·)))
            -- If showing partial trees, fill in open branches
            else if showPartial then
              let filledResults := results.map fun (name, optTree) =>
                match optTree with
                | some tree => (name, tree)
                | none => (name, BackwardProofTree.closed (.openBranch normGoal))
              some (BackwardProofTree.caseSplit normGoal filledResults)
            else none

-- ============================================================================
-- Lazy Path-Following Search (for interactive exploration)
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

/-- Follow a specific path through the search space without exploring all branches.
    This is O(path_length × num_sources) instead of O(branching_factor^depth).

    path: List of rule names to follow (e.g., ["b2Send", "r1Receive"])
    Returns the search state at the end of the path. -/
partial def followPath (config : ProtocolBackwardConfig) (state : BackwardState) (path : List String)
    (maxDepth : Nat := 100) : PathSearchResult :=
  go state path [] [] maxDepth
where
  go (st : BackwardState) (remainingPath : List String) (donePath : List String)
      (accApps : List (String × BackwardGoal × SourceResult)) (fuel : Nat) : PathSearchResult :=
    if fuel == 0 then
      { currentGoal := st.goals.head?
        availableRules := []
        sourceResults := []
        contradiction := some (.fuelExhausted (st.goals.head?.getD (.factSource (.Fr (.metaVar 0)))))
        cs := st.cs
        pathApps := accApps
        finalState := some st
        followedPath := donePath }
    else if st.depth > 50 then
      { currentGoal := st.goals.head?
        availableRules := []
        sourceResults := []
        contradiction := some (.fuelExhausted (st.goals.head?.getD (.factSource (.Fr (.metaVar 0)))))
        cs := st.cs
        pathApps := accApps
        finalState := some st
        followedPath := donePath }
    else if !st.cs.termConstraintsOk then
      { currentGoal := st.goals.head?
        availableRules := []
        sourceResults := []
        contradiction := some .constraintConflict
        cs := st.cs
        pathApps := accApps
        finalState := some st
        followedPath := donePath }
    else match st.cs.checkForbidden with
    | some fc =>
      { currentGoal := st.goals.head?
        availableRules := []
        sourceResults := []
        contradiction := some (.forbiddenClauseSatisfied fc)
        cs := st.cs
        pathApps := accApps
        finalState := some st
        followedPath := donePath }
    | none =>
      match st.goals with
      | [] =>
        { currentGoal := none
          availableRules := []
          sourceResults := []
          contradiction := none
          cs := st.cs
          pathApps := accApps
          finalState := some st
          followedPath := donePath }
      | goal :: rest =>
        let normGoal := normalizeGoal goal st.cs.subst
        -- Check if this goal can be satisfied by a previously resolved goal.
        -- If a resolved goal unifies with this one, the fact is already available.
        -- This is NOT a cycle - it's just constraint sharing (same fact used multiple times).
        -- The fresh value in the fact (e.g., ?6 in Psk(?20, ?22, ?6)) uniquely identifies it.
        -- We need to actually perform the unification to propagate constraints.
        let unifyResult := st.resolvedGoals.findSome? fun resolved =>
          let normResolved := normalizeGoal resolved st.cs.subst
          normGoal.unify normResolved st.cs.subst
        match unifyResult with
        | some newSubst =>
          -- Goal is satisfied by a previously resolved goal via unification
          -- Update the substitution with the unification result
          let newCS := { st.cs with subst := newSubst }
          let newState : BackwardState := {
            goals := rest
            cs := newCS
            resolvedGoals := normGoal :: st.resolvedGoals
            depth := st.depth + 1
          }
          go newState remainingPath donePath accApps (fuel - 1)
        | none =>
          let sources := enumerateSources config goal st.cs
          if sources.isEmpty then
            { currentGoal := some normGoal
              availableRules := []
              sourceResults := []
              contradiction := some (.noSource normGoal)
              cs := st.cs
              pathApps := accApps
              finalState := some st
              followedPath := donePath }
          else
            -- Build list of (name, sourceResult) pairs
            let sourceList := sources.map fun src => (src.name, src)
            let availableNames := sourceList.map (·.1)
            -- Check if we should continue down the path
            match remainingPath.head? with
            | none =>
              -- Path exhausted - return current position with available choices
              { currentGoal := some normGoal
                availableRules := availableNames
                sourceResults := sourceList
                contradiction := none
                cs := st.cs
                pathApps := accApps
                finalState := some st
                followedPath := donePath }
            | some nextRuleName =>
              -- Find the source matching the requested rule name
              match sourceList.find? (·.1 == nextRuleName) with
              | none =>
                -- Rule not found - return current position
                { currentGoal := some normGoal
                  availableRules := availableNames
                  sourceResults := sourceList
                  contradiction := none
                  cs := st.cs
                  pathApps := accApps
                  finalState := some st
                  followedPath := donePath }
              | some (ruleName, src) =>
                let csWithActions := src.cs.addActions src.emittedActions
                let newDonePath := donePath ++ [ruleName]
                -- Check for immediate contradiction
                if !csWithActions.termConstraintsOk then
                  { currentGoal := some normGoal
                    availableRules := availableNames
                    sourceResults := sourceList
                    contradiction := some .constraintConflict
                    cs := csWithActions
                    pathApps := accApps ++ [(ruleName, normGoal, src)]
                    finalState := none  -- Can't continue from contradiction
                    followedPath := newDonePath }
                else match csWithActions.checkForbidden with
                | some fc =>
                  { currentGoal := some normGoal
                    availableRules := []
                    sourceResults := []
                    contradiction := some (.forbiddenClauseSatisfied fc)
                    cs := csWithActions
                    pathApps := accApps ++ [(ruleName, normGoal, src)]
                    finalState := none  -- Can't continue from contradiction
                    followedPath := newDonePath }
                | none =>
                  let allGoals := src.newGoals ++ rest
                  let (actionGoals, factGoals) := allGoals.partition fun g =>
                    match g with
                    | BackwardGoal.actionSource _ => true
                    | BackwardGoal.factSource _ => false
                  let prioritizedGoals := factGoals ++ actionGoals
                  let newState : BackwardState := {
                    goals := prioritizedGoals
                    cs := csWithActions
                    resolvedGoals := normGoal :: st.resolvedGoals
                    depth := st.depth + 1
                  }
                  go newState remainingPath.tail newDonePath (accApps ++ [(ruleName, normGoal, src)]) (fuel - 1)

/-- Continue from a previous PathSearchResult, applying additional path steps.
    This is O(additional_path_length) when starting from a cached result. -/
partial def followPathFrom (config : ProtocolBackwardConfig) (prev : PathSearchResult)
    (additionalPath : List String) (maxDepth : Nat := 100) : PathSearchResult :=
  match prev.finalState with
  | none => prev  -- Can't continue from a terminal state
  | some st =>
    -- Continue from the cached state
    let result := followPath config st additionalPath maxDepth
    -- Merge the path apps and update the followed path
    { result with
      pathApps := prev.pathApps ++ result.pathApps
      followedPath := prev.followedPath ++ result.followedPath }

-- ============================================================================
-- Debug utilities
-- ============================================================================

partial def printProofTree (tree : BackwardProofTree) (indent : Nat := 0) : IO Unit := do
  let pad := String.ofList (List.replicate (indent * 2) ' ')
  match tree with
  | .closed c => IO.println s!"{pad}✗ {c}"
  | .caseSplit goal branches => do
    IO.println s!"{pad}? {goal}"
    for (name, subtree) in branches do
      IO.println s!"{pad}  ├─ {name}:"
      printProofTree subtree (indent + 2)

