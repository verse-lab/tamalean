import TamaleanMinimal.BackwardSolverState

/-!
# Backward Solver Algorithm

This file implements the backward search algorithm for Tamarin-style protocol
verification. The search is protocol-independent: protocol-specific sources are
provided via `ProtocolBackwardConfig` (defined in `BackwardSolverState.lean`).

## Structure

1. **Built-in Attacker Sources** — Source enumeration for KU, KD, In, Fr, K
   facts/actions (pub, gen_fresh, coerce, isend, ku_pair, ku_senc, ku_hash, etc.)
2. **Combined Source Enumeration** — `enumerateSources` combining built-in and
   protocol sources
3. **Backward Search** — `backwardSearch` DFS algorithm building complete proof trees
4. **Path-Following Search** — `followPath` for lazy, interactive exploration
   (O(path_length × num_sources) instead of O(branching_factor^depth))
5. **Debug and Proof Tree Utilities** — `printProofTree`, `isComplete`,
   `countFrLinearityViolations`, `collectFrViolations`
-/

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
