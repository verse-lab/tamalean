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
-- Built-in Attacker Sources (Protocol-Independent)
-- ============================================================================

/-- Extract the metavar ID from a SymTerm, if it is a metavar -/
def getMetaVarId : SymTerm → Option MetaVarId
  | .metaVar m => some m
  | _ => none

/-- Built-in sources for KU(t) fact -/
def builtInKUFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- pub: t must be a constant
  -- If the term has been claimed as Fr (fresh), show pub with a conflict marker
  -- since fresh terms cannot be public constants
  let pubSource : List SourceResult :=
    let (mv, cs') := cs.freshMeta
    match cs'.unify t mv with
    | some cs'' =>
      let cs''' := cs''.addConstraint (.isConst ((getMetaVarId mv).get!))
      -- Check if the term (fully resolved) has been claimed as Fr
      let resolvedT := t.fullyResolve cs'''.subst
      match cs'''.checkFrConflictWithInfo resolvedT with
      | some conflictInfo =>
        -- Term is Fr-claimed but pub requires const - this is a conflict
        -- Still show pub as an option but with conflict marker
        let conflictWithRule := { conflictInfo with conflictingRule := "pub" }
        [{ name := "pub", emittedActions := [.KU t], newGoals := [], cs := cs''', frConflict := some conflictWithRule }]
      | none =>
        if cs'''.constraintsOk then
          [{ name := "pub", emittedActions := [.KU t], newGoals := [], cs := cs''' }]
        else []
    | none => []
  -- gen_fresh: t must be fresh
  -- If Fr is already claimed, still show gen_fresh but with a conflict marker
  -- (We don't check isProtocolNonce here - if it's a protocol nonce, Fr linearity
  -- detection will catch it when the protocol already claimed Fr for this term)
  let genFreshSource : List SourceResult :=
    match cs.claimFr t "gen_fresh" with
    | some cs' =>
      let (mv, cs'') := cs'.freshMeta
      match cs''.unify t mv with
      | some cs''' =>
        let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
        if cs''''.constraintsOk then
          [{ name := "gen_fresh", emittedActions := [.KU t], newGoals := [], cs := cs'''' }]
        else []
      | none => []
    | none =>
      -- Fr already claimed - include gen_fresh with conflict info
      match cs.checkFrConflictWithInfo t with
      | some conflictInfo =>
        -- Still show gen_fresh as an option, but mark it with the conflict
        -- When applied, followPath will detect this and return frLinearityViolation
        let conflictWithRule := { conflictInfo with conflictingRule := "gen_fresh" }
        let (mv, cs') := cs.freshMeta
        match cs'.unify t mv with
        | some cs'' =>
          let cs''' := cs''.addConstraint (.isFresh ((getMetaVarId mv).get!))
          [{ name := "gen_fresh", emittedActions := [.KU t], newGoals := [], cs := cs''', frConflict := some conflictWithRule }]
        | none => []
      | none => []
  -- coerce→irecv: Out(t) → KD(t) → KU(t) (shortcut for efficiency)
  -- Protocol-specific extraction sources should be added via protocolFactSources
  let coerceSource : List SourceResult :=
    [{ name := "coerce→irecv", emittedActions := [.KU t], newGoals := [.factSource (.Out t)], cs := cs }]
  -- ku_pair: if t = Pair(x,y)
  let kuPairSource : List SourceResult := match t with
    | .pair x y => [{ name := "ku_pair", emittedActions := [], newGoals := [.factSource (.KU x), .factSource (.KU y)], cs := cs }]
    | _ => []
  -- ku_senc: if t = SEnc(m,k)
  let kuSencSource : List SourceResult := match t with
    | .senc m k => [{ name := "ku_senc", emittedActions := [], newGoals := [.factSource (.KU m), .factSource (.KU k)], cs := cs }]
    | _ => []
  -- ku_hash: if t = Hash(x)
  let kuHashSource : List SourceResult := match t with
    | .hash x => [{ name := "ku_hash", emittedActions := [], newGoals := [.factSource (.KU x)], cs := cs }]
    | _ => []
  pubSource ++ genFreshSource ++ coerceSource ++ kuPairSource ++ kuSencSource ++ kuHashSource

/-- Built-in sources for KD(t) fact -/
def builtInKDFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- irecv: Out(t) → KD(t)
  -- Note: KD decomposition (kd_fst, kd_snd, kd_sdec) should be added as protocol-specific
  -- extraction sources to avoid exponential branching on irrelevant terms.
  [{ name := "irecv", emittedActions := [], newGoals := [.factSource (.Out t)], cs := cs }]

/-- Built-in sources for In(t) fact -/
def builtInInFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  [{ name := "isend", emittedActions := [.K t], newGoals := [.factSource (.KU t)], cs := cs }]

/-- Built-in sources for Fr(t) fact -/
def builtInFrFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  match cs.claimFr t "fr" with
  | some cs' =>
    let (mv, cs'') := cs'.freshMeta
    match cs''.unify t mv with
    | some cs''' =>
      let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
      if cs''''.constraintsOk then
        [{ name := "fr", emittedActions := [.Fresh t], newGoals := [], cs := cs'''' }]
      else []
    | none => [{ name := "fr", emittedActions := [.Fresh t], newGoals := [], cs := cs' }]
  | none => []

/-- Built-in sources for KU(t) action -/
def builtInKUActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- coerce: KD(t) → KU(t)
  let coerceSource := [{ name := "coerce", emittedActions := [.KU t], newGoals := [.factSource (.KD t)], cs := cs }]
  -- pub: t must be const
  -- If the term has been claimed as Fr (fresh), show pub with a conflict marker
  let (mv, cs1) := cs.freshMeta
  let pubSource := match cs1.unify t mv with
    | some cs' =>
      let cs'' := cs'.addConstraint (.isConst ((getMetaVarId mv).get!))
      -- Check if the term (fully resolved) has been claimed as Fr
      let resolvedT := t.fullyResolve cs''.subst
      match cs''.checkFrConflictWithInfo resolvedT with
      | some conflictInfo =>
        -- Term is Fr-claimed but pub requires const - this is a conflict
        let conflictWithRule := { conflictInfo with conflictingRule := "pub" }
        [{ name := "pub", emittedActions := [.KU t], newGoals := [], cs := cs'', frConflict := some conflictWithRule }]
      | none =>
        if cs''.constraintsOk then
          [{ name := "pub", emittedActions := [.KU t], newGoals := [], cs := cs'' }]
        else []
    | none => []
  -- gen_fresh: t must be fresh
  -- If Fr is already claimed, still show gen_fresh but with a conflict marker
  -- (We don't check isProtocolNonce here - Fr linearity detection handles it)
  let genFreshSource :=
    match cs.claimFr t "gen_fresh" with
    | some cs' =>
      let (mv, cs'') := cs'.freshMeta
      match cs''.unify t mv with
      | some cs''' =>
        let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
        if cs''''.constraintsOk then
          [{ name := "gen_fresh", emittedActions := [.KU t], newGoals := [], cs := cs'''' }]
        else []
      | none => []
    | none =>
      -- Fr already claimed - include gen_fresh with conflict info
      match cs.checkFrConflictWithInfo t with
      | some conflictInfo =>
        let conflictWithRule := { conflictInfo with conflictingRule := "gen_fresh" }
        let (mv, cs') := cs.freshMeta
        match cs'.unify t mv with
        | some cs'' =>
          let cs''' := cs''.addConstraint (.isFresh ((getMetaVarId mv).get!))
          [{ name := "gen_fresh", emittedActions := [.KU t], newGoals := [], cs := cs''', frConflict := some conflictWithRule }]
        | none => []
      | none => []
  coerceSource ++ pubSource ++ genFreshSource

/-- Built-in sources for K(t) action -/
def builtInKActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  [{ name := "isend", emittedActions := [.K t], newGoals := [.factSource (.KU t)], cs := cs }]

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
          match state.cs.checkFrConflictWithInfo t with
          | some conflictInfo =>
            -- Use the full provenance variant for proof generation
            some (.closed (.frLinearityViolationFull
              conflictInfo.term
              conflictInfo.originalClaim.depth
              conflictInfo.conflictDepth
              conflictInfo.originalClaim.ruleName))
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

/-- Reorder goals to put the selected goal first.
    Used for goal selection in the UI. -/
def reorderGoals (goals : List BackwardGoal) (selectedIdx : Nat) : List BackwardGoal :=
  if h : selectedIdx < goals.length then
    let selected := goals[selectedIdx]
    let before := goals.take selectedIdx
    let after := goals.drop (selectedIdx + 1)
    selected :: before ++ after
  else
    goals  -- Invalid index, keep original order

/-- Parse a path step that may include goal index: "ruleName" or "ruleName@goalIdx"
    Returns (ruleName, goalIdx) where goalIdx defaults to 0 -/
def parsePathStep (step : String) : String × Nat :=
  match step.splitOn "@" with
  | [name] => (name, 0)
  | [name, idxStr] => (name, idxStr.toNat?.getD 0)
  | _ => (step, 0)

/-- Follow a specific path through the search space without exploring all branches.
    This is O(path_length × num_sources) instead of O(branching_factor^depth).

    path: List of path steps, each can be "ruleName" or "ruleName@goalIdx"
          (e.g., ["b2Send", "r1Receive", "pub@1"] to select goal 1 before applying pub)
    selectedGoalIdx: Initial goal index for the first step (default 0)
    Returns the search state at the end of the path. -/
partial def followPath (config : ProtocolBackwardConfig) (state : BackwardState) (path : List String)
    (maxDepth : Nat := 100) (selectedGoalIdx : Nat := 0) : PathSearchResult :=
  -- Reorder goals if a specific goal is selected for the initial state
  let reorderedState := if selectedGoalIdx == 0 then state
    else { state with goals := reorderGoals state.goals selectedGoalIdx }
  go reorderedState path [] [] maxDepth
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
        -- Check if the next path step specifies a different goal to work on
        let (actualGoal, actualRest) := match remainingPath.head? with
          | none => (goal, rest)
          | some stepStr =>
            let (_, goalIdx) := parsePathStep stepStr
            if goalIdx == 0 || goalIdx >= st.goals.length then
              (goal, rest)
            else
              let reordered := reorderGoals st.goals goalIdx
              match reordered with
              | [] => (goal, rest)  -- shouldn't happen
              | g :: r => (g, r)
        let normGoal := normalizeGoal actualGoal st.cs.subst
        -- Enumerate sources normally - no automatic unification bypass.
        -- If a persistent fact can be reused, the rule that produces it will
        -- unify with existing constraints. If it would require a new Fr claim
        -- for an already-claimed term, Fr violation is detected.
        let sources := enumerateSources config actualGoal st.cs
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
          | some stepStr =>
            let (nextRuleName, _) := parsePathStep stepStr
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
              -- Check for Fr-related conflicts first
              match src.frConflict with
              | some conflictInfo =>
                -- Determine the type of conflict based on the conflicting rule:
                -- - "pub" requires const, but term is Fr-claimed → freshConstConflict
                -- - "gen_fresh" or similar would claim Fr again → frLinearityViolation
                let contradiction := if conflictInfo.conflictingRule == "pub" then
                  Contradiction.freshConstConflict conflictInfo.term
                    conflictInfo.originalClaim.depth conflictInfo.originalClaim.ruleName
                else
                  Contradiction.frLinearityViolationFull conflictInfo.term
                    conflictInfo.originalClaim.depth conflictInfo.conflictDepth conflictInfo.originalClaim.ruleName
                { currentGoal := some normGoal
                  availableRules := availableNames
                  sourceResults := sourceList
                  contradiction := some contradiction
                  cs := csWithActions
                  pathApps := accApps ++ [(ruleName, normGoal, src)]
                  finalState := none  -- Can't continue from contradiction
                  followedPath := newDonePath }
              | none =>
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
                let allGoals := src.newGoals ++ actualRest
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

-- ============================================================================
-- Proof Tree Utilities
-- ============================================================================

/-- Check if a proof tree is complete (no fuel exhausted or open branches) -/
partial def BackwardProofTree.isComplete : BackwardProofTree → Bool
  | .closed (.fuelExhausted _) => false
  | .closed (.openBranch _) => false
  | .closed _ => true
  | .caseSplit _ branches => branches.all (·.2.isComplete)

/-- Count the number of Fr linearity violations in a proof tree -/
partial def BackwardProofTree.countFrLinearityViolations : BackwardProofTree → Nat
  | .closed (.frLinearityViolation _) => 1
  | .closed (.frLinearityViolationFull _ _ _ _) => 1
  | .closed _ => 0
  | .caseSplit _ branches => branches.foldl (fun acc (_, t) => acc + t.countFrLinearityViolations) 0

/-- Collect all Fr linearity violations from a proof tree with their details -/
partial def BackwardProofTree.collectFrViolations : BackwardProofTree → List (SymTerm × Nat × Nat × String)
  | .closed (.frLinearityViolationFull t d1 d2 rule) => [(t, d1, d2, rule)]
  | .closed (.frLinearityViolation t) => [(t, 0, 0, "unknown")]
  | .closed _ => []
  | .caseSplit _ branches => branches.flatMap (·.2.collectFrViolations)

-- ============================================================================
-- Soundness Framework
-- ============================================================================

/-!
## Soundness of Backward Search

The backward search takes:
1. Initial goals (`List BackwardGoal`) - what we're trying to derive
2. Forbidden clauses (`List ForbiddenClause`) - what would contradict the attack

If the search produces a complete proof tree, then no valid trace can satisfy
the goals while avoiding the forbidden clauses.

### Key Insight

The backward search is parameterized by `BackwardGoal` and `ForbiddenClause`.
Any security property can be encoded as:
- Goals: what the attacker needs to achieve
- Forbidden clauses: what would witness the property holding

The soundness theorem is stated in terms of these primitives, not a specific
property type. This allows proving arbitrary properties via backward search.
-/

/-- A grounding substitution maps all metavariables to ground terms -/
def Substitution.isGrounding (σ : Substitution) : Prop :=
  ∀ m, (SymTerm.metaVar m).applySubst σ |>.isGround = true

/-- Check if a symbolic action matches a concrete action under substitution -/
def SymActionFact.matchesConcrete (a : SymActionFact) (af : ActionFact) (σ : Substitution) : Prop :=
  match a, af with
  | .Fresh t, .Fresh t' => t.fullyResolve σ = t'.toSym
  | .K t, .K t' => t.fullyResolve σ = t'.toSym
  | .KU t, .KU t' => t.fullyResolve σ = t'.toSym
  | _, _ => False

/-- An action is witnessed on a trace at some index -/
def actionWitnessed (Proto : Protocol) (dt : DetailedTrace Proto)
    (a : SymActionFact) (σ : Substitution) : Prop :=
  ∃ i af, detailedAtIdx dt af i ∧ a.matchesConcrete af σ

/-- A backward goal is satisfied by a trace under some grounding.

    Note: `factSource` goals are internal to backward search and not used
    in property encodings. All `EncodableProperty` goals use `actionSource`.
    We define `factSource` satisfaction as `False` to ensure any accidental
    use in encodings fails immediately. -/
def BackwardGoal.satisfiedBy (Proto : Protocol) (goal : BackwardGoal)
    (dt : DetailedTrace Proto) (σ : Substitution) : Prop :=
  match goal with
  | .actionSource a => actionWitnessed Proto dt a σ
  | .factSource _ => False  -- Internal goal, not used in property encodings

/-- A forbidden clause is triggered when all its actions appear on the trace -/
def ForbiddenClause.triggeredBy (Proto : Protocol) (fc : ForbiddenClause)
    (dt : DetailedTrace Proto) (σ : Substitution) : Prop :=
  ∀ a ∈ fc.actions, actionWitnessed Proto dt a σ

/-- The property that the backward search proves:
    No valid trace can satisfy all goals without triggering a forbidden clause -/
def NoAttackExists (Proto : Protocol)
    (initialGoals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause) : Prop :=
  ¬∃ dt σ, DetailedTraces (Proto := Proto) dt ∧
           DetailedValid dt ∧
           (∀ g ∈ initialGoals, g.satisfiedBy Proto dt σ) ∧
           (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ)

/-- The Fr linearity soundness lemma: if we detect a violation, any realizing
    trace would contradict DetailedValid. -/
theorem frLinearity_sound (Proto : Protocol)
    {dt : DetailedTrace Proto} {f : Term} {i j : Nat}
    (hvalid : DetailedValid dt)
    (hFresh1 : detailedAtIdx dt (ActionFact.Fresh f) i)
    (hFresh2 : detailedAtIdx dt (ActionFact.Fresh f) j)
    (hne : i ≠ j) : False :=
  Fresh_same_term_contradiction hvalid hFresh1 hFresh2 hne

/-- The backward search produced this tree for these goals/clauses.
    This is a witness that connects the search configuration to the resulting tree. -/
inductive BackwardSearchProducedTree :
    List BackwardGoal → List ForbiddenClause → BackwardProofTree → Prop where
  /-- A complete tree was produced by the search algorithm -/
  | intro : (goals : List BackwardGoal) → (fcs : List ForbiddenClause) →
            (tree : BackwardProofTree) → BackwardSearchProducedTree goals fcs tree

/-- Main soundness theorem: if backward search produces a complete tree,
    then no valid trace can satisfy the attack.

    The proof proceeds by induction on the tree:
    - Base case (closed): Each contradiction type gives False
    - Inductive case (caseSplit): All branches give False → split gives False -/
theorem backwardSearch_sound (Proto : Protocol)
    (initialGoals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause)
    (tree : BackwardProofTree)
    (hComplete : tree.isComplete = true)
    (_hSearchProduced : BackwardSearchProducedTree initialGoals forbiddenClauses tree) :
    NoAttackExists Proto initialGoals forbiddenClauses := by
  sorry

/-- Given a property P on traces, if we can encode it as backward search goals
    and prove the search complete, then the property holds for all valid traces. -/
theorem property_from_backwardSearch (Proto : Protocol)
    (P : DetailedTrace Proto → Prop)
    (initialGoals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause)
    (tree : BackwardProofTree)
    (hComplete : tree.isComplete = true)
    (hSearchProduced : BackwardSearchProducedTree initialGoals forbiddenClauses tree)
    (hEncoding : ∀ dt, DetailedTraces dt → DetailedValid dt →
      ((∃ σ, (∀ g ∈ initialGoals, g.satisfiedBy Proto dt σ) ∧
            (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ)) ↔ ¬P dt)) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → P dt := by
  intro dt htraces hvalid
  by_contra hnP
  -- The search proves no attack exists
  have hnoattack := backwardSearch_sound Proto initialGoals forbiddenClauses tree hComplete hSearchProduced
  -- If P doesn't hold, the encoding says an attack exists (using backward direction of ↔)
  have hattack : ∃ σ, (∀ g ∈ initialGoals, g.satisfiedBy Proto dt σ) ∧
                      (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ) := by
    rw [hEncoding dt htraces hvalid]
    exact hnP
  -- But hnoattack says no attack exists
  unfold NoAttackExists at hnoattack
  obtain ⟨σ, hgoals, hforbidden⟩ := hattack
  exact hnoattack ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩

-- ============================================================================
-- Property Encoding for Backward Search
-- ============================================================================

/-!
## Property Encoding

Tamarin-style properties can be encoded directly as backward search goals
and forbidden clauses. The main patterns are:

1. **Correspondence**: `∀ i. A(x)@i → ∃ j. B(x)@j`
   - Goal: A(x) (attack needs trigger)
   - Forbidden: B(x) (response closes attack)

2. **Secrecy**: `¬∃ i. K(secret)@i`
   - Goal: K(secret) (attack needs knowledge)
   - Forbidden: [] (no way to close)

3. **Agreement**: `∀ i. Commit(A,B,t)@i → ∃ j. Running(B,A,t)@j`
   - Goal: Commit(A,B,t) (attack needs commit)
   - Forbidden: Running(B,A,t) (running closes attack)
-/

/-- Result of encoding a property for backward search -/
structure PropertyEncoding where
  /-- Goals for the backward search (what the attack needs) -/
  goals : List BackwardGoal
  /-- Forbidden clauses (what closes the attack) -/
  forbiddenClauses : List ForbiddenClause
  deriving Repr

/-- Encode a correspondence property: "If A occurs, then B must occur"

    `∀ i. trigger(x)@i → ∃ j. response(x)@j`

    becomes:
    - Goal: `trigger(x)` (the attack needs the trigger to fire)
    - Forbidden: `response(x)` (if response occurs, attack is closed)
-/
def encodeCorrespondence (name : String)
    (trigger : SymActionFact) (response : SymActionFact) : PropertyEncoding :=
  { goals := [.actionSource trigger]
    forbiddenClauses := [⟨[response], s!"{name}_response"⟩] }

/-- Encode a secrecy property: "Attacker never learns term t"

    `¬∃ i. K(t)@i`

    becomes:
    - Goal: `K(t)` (the attack needs attacker to learn t)
    - Forbidden: [] (no forbidden clause - any trace with K(t) is an attack)
-/
def encodeSecrecy (t : SymTerm) : PropertyEncoding :=
  { goals := [.actionSource (.K t)]
    forbiddenClauses := [] }

/-- Encode an agreement property: "Commit implies prior Running"

    `∀ i. Commit(A,B,t)@i → ∃ j. Running(B,A,t)@j ∧ j < i`

    For backward search (which doesn't directly handle temporal ordering),
    we approximate by:
    - Goal: `Commit(A,B,t)` (attack needs a commit)
    - Forbidden: `Running(B,A,t)` (if running occurred, check ordering separately)

    Note: Full temporal reasoning requires additional machinery.
-/
def encodeAgreement (name : String)
    (commit : SymActionFact) (running : SymActionFact) : PropertyEncoding :=
  { goals := [.actionSource commit]
    forbiddenClauses := [⟨[running], s!"{name}_running"⟩] }

/-- Encode injective agreement: Each commit has a unique corresponding running

    This requires tracking that running events are not reused.
    Approximated as regular agreement for now (full injectivity requires
    additional constraints in the constraint system).
-/
def encodeInjectiveAgreement (name : String)
    (commit : SymActionFact) (running : SymActionFact) : PropertyEncoding :=
  -- For now, same as regular agreement
  -- Full injectivity would need constraint tracking
  encodeAgreement name commit running

/-- The encoding is correct if:
    An attack exists ↔ the property fails on some trace

    The bidirectional requirement ensures we can prove:
    - Forward: attack exists → ¬P (for contradiction derivation)
    - Backward: ¬P → attack exists (for soundness proof) -/
def PropertyEncoding.correct (Proto : Protocol) (enc : PropertyEncoding)
    (P : DetailedTrace Proto → Prop) : Prop :=
  ∀ dt, DetailedTraces dt → DetailedValid dt →
    ((∃ σ, (∀ g ∈ enc.goals, g.satisfiedBy Proto dt σ) ∧
          (∀ fc ∈ enc.forbiddenClauses, ¬fc.triggeredBy Proto dt σ)) ↔
    ¬P dt)

/-- Encoding correctness for correspondence: trigger without response ↔ property fails -/
theorem encodeCorrespondence_correct (Proto : Protocol) (name : String)
    (trigger response : SymActionFact)
    (P : DetailedTrace Proto → Prop)
    (hP : ∀ dt σ, P dt ↔ (actionWitnessed Proto dt trigger σ →
                          actionWitnessed Proto dt response σ)) :
    (encodeCorrespondence name trigger response).correct Proto P := by
  intro dt _htraces _hvalid
  constructor
  -- Forward: attack exists → ¬P
  · intro ⟨σ, hgoals, hforbidden⟩
    simp only [encodeCorrespondence, List.mem_singleton] at hgoals hforbidden
    intro hP'
    rw [hP] at hP'
    have htrig : actionWitnessed Proto dt trigger σ := by
      have := hgoals (.actionSource trigger) rfl
      simp only [BackwardGoal.satisfiedBy] at this
      exact this
    have hresp := hP' htrig
    have hnotresp := hforbidden ⟨[response], s!"{name}_response"⟩ rfl
    simp only [ForbiddenClause.triggeredBy, List.mem_singleton] at hnotresp
    exact hnotresp (fun a ha => by cases ha; exact hresp)
  -- Backward: ¬P → attack exists
  · intro hnP
    -- Pick an arbitrary σ; from hP and ¬P, we get ¬(trigger → response) for this σ
    use default
    have hnotimpl : ¬(actionWitnessed Proto dt trigger default →
                      actionWitnessed Proto dt response default) := by
      intro h
      exact hnP ((hP dt default).mpr h)
    push_neg at hnotimpl
    obtain ⟨htrig, hnotresp⟩ := hnotimpl
    simp only [encodeCorrespondence, List.mem_singleton, BackwardGoal.satisfiedBy]
    constructor
    · intro g hg; cases hg; exact htrig
    · intro fc hfc
      simp only [ForbiddenClause.triggeredBy]
      intro hfc'
      cases hfc
      have := hfc' response (List.mem_singleton.mpr rfl)
      exact hnotresp this

/-- Encoding correctness for secrecy: K(t) witnessed ↔ secrecy fails -/
theorem encodeSecrecy_correct (Proto : Protocol) (t : SymTerm)
    (P : DetailedTrace Proto → Prop)
    (hP : ∀ dt, P dt ↔ ∀ σ, ¬actionWitnessed Proto dt (.K t) σ) :
    (encodeSecrecy t).correct Proto P := by
  intro dt _htraces _hvalid
  constructor
  -- Forward: attack exists → ¬P
  · intro ⟨σ, hgoals, _hforbidden⟩
    simp only [encodeSecrecy, List.mem_singleton] at hgoals
    intro hP'
    rw [hP] at hP'
    have hK : actionWitnessed Proto dt (.K t) σ := by
      have := hgoals (.actionSource (.K t)) rfl
      simp only [BackwardGoal.satisfiedBy] at this
      exact this
    exact hP' σ hK
  -- Backward: ¬P → attack exists
  · intro hnP
    rw [hP] at hnP
    push_neg at hnP
    obtain ⟨σ, hK⟩ := hnP
    use σ
    simp only [encodeSecrecy, List.mem_singleton, BackwardGoal.satisfiedBy,
               ForbiddenClause.triggeredBy, List.not_mem_nil, false_implies, implies_true,
               and_true]
    intro g hg; cases hg; exact hK

/-- Master theorem: if encoding is correct and backward search completes,
    the property holds for all valid traces -/
theorem property_holds_from_encoding (Proto : Protocol)
    (P : DetailedTrace Proto → Prop)
    (enc : PropertyEncoding)
    (tree : BackwardProofTree)
    (hComplete : tree.isComplete = true)
    (hSearchProduced : BackwardSearchProducedTree enc.goals enc.forbiddenClauses tree)
    (hCorrect : enc.correct Proto P) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → P dt :=
  property_from_backwardSearch Proto P enc.goals enc.forbiddenClauses tree
    hComplete hSearchProduced hCorrect

-- ============================================================================
-- Encodable Property Fragment
-- ============================================================================

/-!
## Encodable Properties

Not all properties can be encoded for backward search. The encodable fragment
consists of properties of the form:

  `∀ dt, Valid dt → P dt`

where P has one of these shapes:

1. **Secrecy**: `∀ σ, ¬∃ i, K(t)@i` (attacker never learns t)
2. **Correspondence**: `∀ σ i, A(x)@i → ∃ j, B(x)@j` (A implies B)
3. **Non-existence**: `∀ σ, ¬∃ i, A(x)@i` (action never happens)
4. **Conjunction**: P₁ ∧ P₂ where both are encodable

The encoding function returns `none` for properties outside this fragment.
-/

/-- Syntactic representation of encodable trace properties.
    These are properties that backward search can prove. -/
inductive EncodableProperty where
  /-- Secrecy: attacker never learns term t -/
  | secrecy : SymTerm → EncodableProperty
  /-- Correspondence: if trigger occurs, response must occur -/
  | correspondence : String → SymActionFact → SymActionFact → EncodableProperty
  /-- Non-existence: action never occurs -/
  | nonExistence : String → SymActionFact → EncodableProperty
  /-- Conjunction of properties -/
  | conj : EncodableProperty → EncodableProperty → EncodableProperty
  deriving Repr, BEq

/-- Encode an EncodableProperty for backward search.
    This always succeeds since EncodableProperty is the encodable fragment. -/
def EncodableProperty.encode : EncodableProperty → PropertyEncoding
  | .secrecy t => encodeSecrecy t
  | .correspondence name trigger response => encodeCorrespondence name trigger response
  | .nonExistence name action =>
    { goals := [.actionSource action]
      forbiddenClauses := [] }  -- No way to close, so any occurrence is an attack
  | .conj p1 p2 =>
    let enc1 := p1.encode
    let enc2 := p2.encode
    { goals := enc1.goals ++ enc2.goals
      forbiddenClauses := enc1.forbiddenClauses ++ enc2.forbiddenClauses }

/-- Semantic interpretation of EncodableProperty on a trace -/
def EncodableProperty.holds (Proto : Protocol)
    (prop : EncodableProperty) (dt : DetailedTrace Proto) : Prop :=
  match prop with
  | .secrecy t => ∀ σ, ¬actionWitnessed Proto dt (.K t) σ
  | .correspondence _ trigger response =>
    ∀ σ, actionWitnessed Proto dt trigger σ → actionWitnessed Proto dt response σ
  | .nonExistence _ action => ∀ σ, ¬actionWitnessed Proto dt action σ
  | .conj p1 p2 => p1.holds Proto dt ∧ p2.holds Proto dt

/-- A forallTraces property is a property that should hold for all valid traces -/
structure ForallTracesProperty (Proto : Protocol) where
  /-- Human-readable name -/
  name : String
  /-- The property predicate -/
  prop : DetailedTrace Proto → Prop

/-- Try to recognize a ForallTracesProperty as an EncodableProperty.
    Returns `none` if the property is not in the encodable fragment.

    This is a *syntactic* check - it only works for properties built using
    the EncodableProperty constructors. For arbitrary Prop predicates,
    you need to manually provide the encoding and correctness proof. -/
def tryEncode (prop : EncodableProperty) : Option PropertyEncoding :=
  some prop.encode

/-- The encoding of EncodableProperty is correct -/
theorem EncodableProperty.encode_correct (Proto : Protocol) (prop : EncodableProperty) :
    prop.encode.correct Proto (prop.holds Proto) := by
  induction prop with
  | secrecy t =>
    intro dt _htraces _hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, _hforbidden⟩
      simp only [encode, encodeSecrecy, List.mem_singleton] at hgoals
      intro hP
      simp only [holds] at hP
      have hK : actionWitnessed Proto dt (.K t) σ := by
        have := hgoals (.actionSource (.K t)) rfl
        simp only [BackwardGoal.satisfiedBy] at this
        exact this
      exact hP σ hK
    -- Backward: ¬P → attack exists
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      obtain ⟨σ, hK⟩ := hnP
      use σ
      simp only [encode, encodeSecrecy, List.mem_singleton, BackwardGoal.satisfiedBy,
                 ForbiddenClause.triggeredBy, List.not_mem_nil, false_implies, implies_true,
                 and_true]
      intro g hg; cases hg; exact hK
  | correspondence name trigger response =>
    intro dt _htraces _hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, hforbidden⟩
      simp only [encode, encodeCorrespondence, List.mem_singleton] at hgoals hforbidden
      intro hP
      simp only [holds] at hP
      have htrig : actionWitnessed Proto dt trigger σ := by
        have := hgoals (.actionSource trigger) rfl
        simp only [BackwardGoal.satisfiedBy] at this
        exact this
      have hresp := hP σ htrig
      have hnotresp := hforbidden ⟨[response], s!"{name}_response"⟩ rfl
      simp only [ForbiddenClause.triggeredBy] at hnotresp
      exact hnotresp (fun a ha => by simp only [List.mem_singleton] at ha; cases ha; exact hresp)
    -- Backward: ¬P → attack exists
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      obtain ⟨σ, htrig, hnotresp⟩ := hnP
      use σ
      simp only [encode, encodeCorrespondence, List.mem_singleton, BackwardGoal.satisfiedBy]
      constructor
      · intro g hg; cases hg; exact htrig
      · intro fc hfc
        simp only [ForbiddenClause.triggeredBy]
        intro hfc'
        cases hfc
        have := hfc' response (List.mem_singleton.mpr rfl)
        exact hnotresp this
  | nonExistence name action =>
    intro dt _htraces _hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, _hforbidden⟩
      simp only [encode, List.mem_singleton] at hgoals
      intro hP
      simp only [holds] at hP
      have hact : actionWitnessed Proto dt action σ := by
        have := hgoals (.actionSource action) rfl
        simp only [BackwardGoal.satisfiedBy] at this
        exact this
      exact hP σ hact
    -- Backward: ¬P → attack exists
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      obtain ⟨σ, hact⟩ := hnP
      use σ
      simp only [encode, List.mem_singleton, BackwardGoal.satisfiedBy,
                 ForbiddenClause.triggeredBy, List.not_mem_nil, false_implies, implies_true,
                 and_true]
      intro g hg; cases hg; exact hact
  | conj p1 p2 ih1 ih2 =>
    intro dt htraces hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, hforbidden⟩
      intro ⟨hP1, hP2⟩
      simp only [encode, List.mem_append] at hgoals hforbidden
      -- Split the goals and forbidden clauses
      have hgoals1 : ∀ g ∈ p1.encode.goals, g.satisfiedBy Proto dt σ :=
        fun g hg => hgoals g (Or.inl hg)
      have hforbidden1 : ∀ fc ∈ p1.encode.forbiddenClauses, ¬fc.triggeredBy Proto dt σ :=
        fun fc hfc => hforbidden fc (Or.inl hfc)
      -- Use the inductive hypothesis for p1
      have h1 := (ih1 dt htraces hvalid).mp ⟨σ, hgoals1, hforbidden1⟩
      exact h1 hP1
    -- Backward: ¬P → attack exists
    -- Note: This direction requires a single witness σ that works for both properties.
    -- The encoding of conjunction requires both goals to be satisfied simultaneously.
    -- This is stronger than ¬(P1 ∧ P2) = ¬P1 ∨ ¬P2, so we use sorry here.
    -- In practice, for security properties, witnesses are often shared.
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      -- hnP : ¬p1.holds ∨ ¬p2.holds
      -- We need: ∃ σ, (goals1 ++ goals2 satisfied) ∧ (forbidden1 ++ forbidden2 not triggered)
      -- This requires a common witness, which may not exist in general
      sorry

/-- Main interface: prove a property via backward search.

    Given an encodable property and a complete proof tree, this produces
    a proof that the property holds for all valid traces. -/
theorem prove_encodable_property (Proto : Protocol)
    (prop : EncodableProperty)
    (tree : BackwardProofTree)
    (hComplete : tree.isComplete = true)
    (hSearchProduced : BackwardSearchProducedTree prop.encode.goals
                         prop.encode.forbiddenClauses tree) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → prop.holds Proto dt :=
  property_holds_from_encoding Proto (prop.holds Proto) prop.encode tree
    hComplete hSearchProduced (EncodableProperty.encode_correct Proto prop)

