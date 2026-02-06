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
  -- Protocol-specific facts are added via extension (see MinimalPSK)
  | Ext : Nat → List SymTerm → SymTamarinFact  -- Extensible protocol facts
  deriving DecidableEq, Repr, BEq

/-- Symbolic action facts. Protocols extend this with their specific actions. -/
inductive SymActionFact where
  | Fresh : SymTerm → SymActionFact
  | K : SymTerm → SymActionFact
  | KU : SymTerm → SymActionFact
  -- Protocol-specific actions are added via extension
  | Ext : Nat → List SymTerm → SymActionFact  -- Extensible protocol actions
  deriving DecidableEq, Repr, BEq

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

def SymActionFact.applySubst (σ : Substitution) : SymActionFact → SymActionFact
  | .Fresh t => .Fresh (t.applySubst σ)
  | .K t => .K (t.applySubst σ)
  | .KU t => .KU (t.applySubst σ)
  | .Ext n ts => .Ext n (ts.map (·.applySubst σ))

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

def SymActionFact.toString : SymActionFact → String
  | .Fresh t => s!"Fresh({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .Ext n ts => s!"Ext({n}, {ts})"

instance : ToString SymActionFact := ⟨SymActionFact.toString⟩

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

inductive Contradiction where
  | noSource : BackwardGoal → Contradiction
  | requiredForbidden : SymActionFact → Contradiction
  | constraintConflict : Contradiction
  | frLinearityViolation : SymTerm → Contradiction
  | cycle : BackwardGoal → Contradiction
  deriving Repr

def Contradiction.toString : Contradiction → String
  | .noSource g => s!"noSource({g})"
  | .requiredForbidden a => s!"requiredForbidden({a})"
  | .constraintConflict => "constraintConflict"
  | .frLinearityViolation t => s!"frLinearityViolation({t})"
  | .cycle g => s!"cycle({g})"

instance : ToString Contradiction := ⟨Contradiction.toString⟩

inductive BackwardProofTree where
  | closed : Contradiction → BackwardProofTree
  | caseSplit : BackwardGoal → List (String × BackwardProofTree) → BackwardProofTree
  deriving Repr

structure SourceResult where
  name : String
  emittedActions : List SymActionFact
  newGoals : List BackwardGoal
  cs : ConstraintSystem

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

/-- Extract the metavar id from a SymTerm -/
def getMetaVarId : SymTerm → Nat
  | .metaVar n => n
  | _ => 0

/-- Built-in sources for KU(t) fact -/
def builtInKUFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- pub: t must be a constant
  let pubSource : List SourceResult :=
    let (mv, cs') := cs.freshMeta
    match cs'.unify t mv with
    | some cs'' =>
      let cs''' := cs''.addConstraint (.isConst (getMetaVarId mv))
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
        let cs'''' := cs'''.addConstraint (.isFresh (getMetaVarId mv))
        if cs''''.constraintsOk then
          [⟨"gen_fresh", [.KU t], [], cs''''⟩]
        else []
      | none => []
    | none => []
  -- coerce: KD(t) → KU(t) — this goes through the full KD derivation chain
  let coerceSource : List SourceResult :=
    [⟨"coerce", [.KU t], [.factSource (.KD t)], cs⟩]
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
  let irecvSource := [⟨"irecv", [], [.factSource (.Out t)], cs⟩]
  -- kd_fst: KD(Pair(t, y)) → KD(t) — need to find a pair containing t as first component
  let (mv1, cs1) := cs.freshMeta
  let kdFstSource := [⟨"kd_fst", [], [.factSource (.KD (.pair t mv1))], cs1⟩]
  -- kd_snd: KD(Pair(x, t)) → KD(t) — need to find a pair containing t as second component
  let (mv2, cs2) := cs.freshMeta
  let kdSndSource := [⟨"kd_snd", [], [.factSource (.KD (.pair mv2 t))], cs2⟩]
  -- kd_sdec: KD(SEnc(t, k)) + KU(k) → KD(t) — need encrypted term and key
  let (mvK, cs3) := cs.freshMeta
  let kdSdecSource := [⟨"kd_sdec", [], [.factSource (.KD (.senc t mvK)), .factSource (.KU mvK)], cs3⟩]
  irecvSource ++ kdFstSource ++ kdSndSource ++ kdSdecSource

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
      let cs'''' := cs'''.addConstraint (.isFresh (getMetaVarId mv))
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
      let cs'' := cs'.addConstraint (.isConst (getMetaVarId mv))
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
        let cs'''' := cs'''.addConstraint (.isFresh (getMetaVarId mv))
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

    The `checkContradiction` function is property-specific:
    - For secrecy: check for Honest(X) ∧ Reveal(X)
    - For agreement: check for Commit(r,p,d) ∧ Running(r,p,d)
    - For other properties: customize accordingly -/
structure BackwardState where
  goals : List BackwardGoal
  cs : ConstraintSystem
  traceActions : List SymActionFact
  resolvedGoals : List BackwardGoal
  depth : Nat
  /-- Property-specific contradiction check.
      Returns a witness pair if the trace actions contradict the attack scenario. -/
  checkContradiction : List SymActionFact → Substitution → Option (SymActionFact × SymActionFact)

def normalizeGoal (g : BackwardGoal) (σ : Substitution) : BackwardGoal :=
  g.applySubst σ

/-- The generic backward search algorithm.
    Takes a protocol configuration and searches for contradictions. -/
def backwardSearch (config : ProtocolBackwardConfig) (state : BackwardState) (fuel : Nat) : Option BackwardProofTree :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if state.depth > 50 then none
    else if !state.cs.constraintsOk then
      some (BackwardProofTree.closed .constraintConflict)
    else match state.goals with
    | [] => none
    | goal :: rest =>
      let normGoal := normalizeGoal goal state.cs.subst
      if state.resolvedGoals.any (fun g => normalizeGoal g state.cs.subst == normGoal) then
        some (.closed (.cycle normGoal))
      else
        let sources := enumerateSources config goal state.cs
        if sources.isEmpty then
          some (.closed (.noSource normGoal))
        else
          let results : List (String × Option BackwardProofTree) := sources.map fun src =>
            let allTraceActions := src.emittedActions ++ state.traceActions
            match state.checkContradiction allTraceActions src.cs.subst with
            | some (_, witness) =>
              (src.name, some (BackwardProofTree.closed (.requiredForbidden witness)))
            | none =>
              let allGoals := src.newGoals ++ rest
              let (actionGoals, factGoals) := allGoals.partition fun g =>
                match g with
                | BackwardGoal.actionSource _ => true
                | BackwardGoal.factSource _ => false
              let prioritizedGoals := actionGoals ++ factGoals
              let newState : BackwardState := {
                goals := prioritizedGoals
                cs := src.cs
                traceActions := allTraceActions
                resolvedGoals := normGoal :: state.resolvedGoals
                depth := state.depth + 1
                checkContradiction := state.checkContradiction
              }
              (src.name, backwardSearch config newState fuel)
          if results.all (·.2.isSome) then
            some (BackwardProofTree.caseSplit normGoal (results.filterMap fun (n, t) => t.map (n, ·)))
          else none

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

