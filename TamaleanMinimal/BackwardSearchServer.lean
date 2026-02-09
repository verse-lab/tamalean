/-
  BackwardSearch Server Interface

  Provides a REPL interface for the new BackwardSearch implementation.
  Maintains state between requests for interactive exploration.
  Supports path-based navigation with state caching for efficient subtree switching.

  Uses the existing protocol configuration from BackwardSolverAuto to
  get protocol-specific rule sources.

  Usage: lake env lean --run TamaleanMinimal/BackwardSearchServer.lean

  Commands:
    init                    - Initialize with PSK nonce secrecy goal
    choices                 - Show available choices for current goal
    apply <index>           - Apply choice at index
    apply_name <ruleName>   - Apply choice by rule name
    path <a/b/c>            - Navigate to path (caches states for switching)
    back                    - Go back one step
    dot                     - Get DOT visualization
    state                   - Show current state summary
    reset                   - Reset to initial state
    quit/exit               - Exit
-/

import TamaleanMinimal.BackwardSearch
import TamaleanMinimal.BackwardSolverAuto

open BackwardSearch

-- ============================================================================
-- Bridge to Existing Protocol Sources
-- ============================================================================

/-- Convert a SourceResult from the old system to a RuleApplication for the new system -/
def sourceResultToRuleApp (sr : SourceResult) (σ : Subst) : RuleApplication := {
  ruleName := sr.name
  instantiation := { bindings := sr.cs.subst.filter fun (n, _) => !σ.bindings.any (·.1 == n) }
  newGoals := sr.newGoals.map fun goal =>
    match goal with
    | .factSource f => .fact f
    | .actionSource a => .action a
  newConstraints := sr.cs.constraints.map fun c =>
    match c with
    | .isFresh n => .termFresh n
    | .isConst n => .termConst n
    | .isProtocolNonce _ => .termFresh 0  -- Simplification
  frClaims := sr.cs.claimedFr
  emittedActions := sr.emittedActions
}

/-- Get sources for a goal using the existing PSK protocol configuration.
    IMPORTANT: nextMeta must be >= any metavar ID used in the goal to avoid collisions.
    Returns the list of rule applications and the maximum nextMetaVar used. -/
def getProtocolSourcesWithMeta (goal : GoalContent) (σ : Subst) (nextMeta : MetaVarId := ⟨1000⟩) : List RuleApplication × MetaVarId :=
  let cs : ConstraintSystem := { subst := σ.bindings, nextMetaVar := nextMeta }
  let backwardGoal := match goal with
    | .fact f => BackwardGoal.factSource f
    | .action a => BackwardGoal.actionSource a
  let sources := enumerateSources minimalPSKConfig backwardGoal cs
  let apps := sources.map (sourceResultToRuleApp · σ)
  let maxNextMeta := sources.foldl (fun acc sr => if sr.cs.nextMetaVar.id > acc.id then sr.cs.nextMetaVar else acc) nextMeta
  (apps, maxNextMeta)

/-- Get sources for a goal using the existing PSK protocol configuration.
    IMPORTANT: nextMeta must be >= any metavar ID used in the goal to avoid collisions. -/
def getProtocolSources (goal : GoalContent) (σ : Subst) (nextMeta : MetaVarId := ⟨1000⟩) : List RuleApplication :=
  (getProtocolSourcesWithMeta goal σ nextMeta).1

-- ============================================================================
-- Setup for PSK Nonce Secrecy
-- ============================================================================

/-- Create the initial goals for nonce secrecy:
    1. Secret(?0, ?1, ?2) - the secrecy claim
    2. K(?2) - attacker knowledge of the secret
    This matches the old setupNonceSecrecyAuto. -/
def mkNonceSecrecyGoals : List GoalContent :=
  let mA := SymTerm.metaVar ⟨0⟩
  let mB := SymTerm.metaVar ⟨1⟩
  let mS := SymTerm.metaVar ⟨2⟩
  [ .action (.Ext "Secret" [mA, mB, mS])
  , .action (.K mS) ]

/-- Initialize exploration state for nonce secrecy -/
def initNonceSecrecy : ExploreState :=
  let es := ExploreState.init mkNonceSecrecyGoals
  -- The initial goals use metavars 0, 1, 2, so start allocating from 3
  { es with ctx := { es.ctx with nextMeta := ⟨3⟩ } }

-- ============================================================================
-- JSON-like Output
-- ============================================================================

def escapeJson (s : String) : String :=
  s.replace "\\" "\\\\"
    |>.replace "\"" "\\\""
    |>.replace "\n" "\\n"
    |>.replace "\r" "\\r"
    |>.replace "\t" "\\t"

def choicesToJson (es : ExploreState) : String :=
  match es.state.goals with
  | [] => "{\"status\": \"complete\", \"message\": \"No more goals - proof complete\"}"
  | goal :: _ =>
    let goalStr := prettyGoalContent goal.content es.state.subst
    let nl := "\n"
    -- Get sources from the protocol configuration
    let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta
    if apps.isEmpty then
      "{\"status\": \"ok\", \"goal\": \"" ++ escapeJson goalStr ++ "\", \"goalId\": " ++ toString goal.id ++ ", \"choices\": [], \"message\": \"No sources available\"}"
    else
      let appsJson := apps.mapIdx fun i app =>
        let newGoalsStr := app.newGoals.map (prettyGoalContent · es.state.subst) |> ", ".intercalate
        "  {\"index\": " ++ toString i ++ ", \"rule\": \"" ++ escapeJson app.ruleName ++ "\", \"newGoals\": \"" ++ escapeJson newGoalsStr ++ "\"}"
      let appsStr := (",\n").intercalate appsJson
      "{\"status\": \"ok\", \"goal\": \"" ++ escapeJson goalStr ++ "\", \"goalId\": " ++ toString goal.id ++ ", \"choices\": [" ++ nl ++ appsStr ++ nl ++ "]}"

def stateToJson (es : ExploreState) : String :=
  let nl := "\n"
  let goalsJson := es.state.goals.map fun g =>
    let content := prettyGoalContent g.content es.state.subst
    "  {\"id\": " ++ toString g.id ++ ", \"content\": \"" ++ escapeJson content ++ "\"}"
  let goalsStr := (",\n").intercalate goalsJson
  let traceJson := es.state.trace.map fun (action, goalId) =>
    let content := prettyAction action es.state.subst
    "  {\"action\": \"" ++ escapeJson content ++ "\", \"fromGoal\": " ++ toString goalId ++ "}"
  let traceStr := (",\n").intercalate traceJson
  let historyLen := es.history.length
  "{\"numGoals\": " ++ toString es.state.goals.length ++
  ", \"numResolved\": " ++ toString es.state.resolvedGoals.length ++
  ", \"historyDepth\": " ++ toString historyLen ++
  ", \"goals\": [" ++ nl ++ goalsStr ++ nl ++
  "], \"trace\": [" ++ nl ++ traceStr ++ nl ++ "]}"

-- ============================================================================
-- REPL
-- ============================================================================

/-- State cache entry: maps a path to an ExploreState -/
structure PathCache where
  entries : List (List String × ExploreState)
  deriving Repr

namespace PathCache

def empty : PathCache := { entries := [] }

def get (cache : PathCache) (path : List String) : Option ExploreState :=
  cache.entries.find? (·.1 == path) |>.map (·.2)

def set (cache : PathCache) (path : List String) (es : ExploreState) : PathCache :=
  -- Remove old entry if exists, add new one
  let entries' := cache.entries.filter (·.1 != path)
  { entries := (path, es) :: entries' }

/-- Find the longest cached prefix of a path -/
def longestPrefix (cache : PathCache) (path : List String) : Option (List String × ExploreState) :=
  let prefixes := List.range (path.length + 1) |>.map (path.take ·) |>.reverse
  prefixes.findSome? fun p => cache.get p |>.map (p, ·)

end PathCache

/-- Track an applied rule for visualization -/
structure AppliedRule where
  id : Nat
  ruleName : String
  resolvedGoalId : GoalId       -- The goal ID this rule resolved
  resolvedGoal : String         -- The goal this rule resolved (for display)
  createdByRuleId : Option Nat  -- Which rule created the goal we resolved (none = initial)
  premiseIndex : Option Nat     -- Which premise of that rule we satisfied
  premises : List String        -- Input facts (Fr, In, state facts)
  conclusions : List String     -- Output facts produced
  actions : List String         -- Trace actions emitted
  isKU : Bool := false
  deriving Repr

structure ReplState where
  explore : ExploreState
  currentPath : List String      -- Current navigation path
  cache : PathCache              -- Cached states for path navigation
  appliedRules : List AppliedRule  -- Track applied rules for visualization
  deriving Repr

/-- Generate Tamarin-style DOT visualization -/
def generateTamarinDOT (appliedRules : List AppliedRule) (es : ExploreState) (currentPath : List String) : String :=

  -- Header (top-to-bottom layout: earlier steps at top)
  let header := String.join [
    "digraph ConstraintSystem {\n",
    "  // Constraint system visualization: earlier trace facts at top\n",
    "  rankdir=TB;\n",
    "  nodesep=0.5;\n",
    "  ranksep=0.7;\n",
    "  node [fontname=\"Helvetica\", fontsize=10];\n",
    "  edge [fontname=\"Helvetica\", fontsize=9];\n\n"
  ]

  -- Metadata for JavaScript
  let nextRules := match es.state.goals with
    | [] => []
    | goal :: _ => (getProtocolSources goal.content es.state.subst es.ctx.nextMeta).map (·.ruleName)
  let nextRulesStr := ", ".intercalate nextRules
  let pathStr := "/".intercalate currentPath
  let currentGoalStr := match es.state.goals with
    | [] => "Complete"
    | goal :: _ => prettyGoalContent goal.content es.state.subst
  let metadata := s!"  // META_NEXT_RULES: {nextRulesStr}\n  // META_CURRENT_PATH: {pathStr}\n  // META_CURRENT_GOAL: {currentGoalStr}\n\n"

  -- Initial goal node (if no rules applied yet)
  let initialGoalNode := if appliedRules.isEmpty then
    s!"  initial_goal [label=\"Goal: {escapeHTML currentGoalStr}\", shape=ellipse, style=filled, fillcolor=\"#FFE4B5\"];\n\n"
  else ""

  -- Build rule nodes (Tamarin-style tables)
  let ruleNodes := appliedRules.map fun app =>
    let nodeId := s!"rule_{app.id}"
    -- Build HTML table for the rule
    let premisesCells := if app.premises.isEmpty then "<TD>&nbsp;</TD>"
      else app.premises.mapIdx (fun i p => s!"<TD PORT=\"p{i}\">{escapeHTML p}</TD>") |> "".intercalate
    let maxCols := max (if app.premises.isEmpty then 1 else app.premises.length)
                       (if app.conclusions.isEmpty then 1 else app.conclusions.length)
    let actionsLine := if app.actions.isEmpty then ""
      else "<BR/>--[" ++ ", ".intercalate (app.actions.map escapeHTML) ++ "]--&gt;"
    let ruleCell := s!"<TD COLSPAN=\"{maxCols}\">#{app.id}: {escapeHTML app.ruleName}{actionsLine}</TD>"
    let conclusionsCells := if app.conclusions.isEmpty then "<TD>&nbsp;</TD>"
      else app.conclusions.mapIdx (fun i c => s!"<TD PORT=\"c{i}\">{escapeHTML c}</TD>") |> "".intercalate
    let bgColor := if app.isKU then "#D3D3D3" else "#90EE90"
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"", bgColor, "\">",
      "<TR>", premisesCells, "</TR>",
      "<TR>", ruleCell, "</TR>",
      "<TR>", conclusionsCells, "</TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"
  let ruleNodesStr := "".intercalate ruleNodes

  -- Build edges between rules based on goal provenance
  -- Edge direction: from conclusion (where fact is produced) to premise (where fact is consumed)
  -- With TB layout, this puts producers above consumers (happens-before relationship)
  let edges := appliedRules.filterMap fun app =>
    match app.createdByRuleId, app.premiseIndex with
    | some parentId, some pIdx =>
      -- Find the parent rule to get the Fr offset (Fr claims are prepended to premises)
      let parentRule := appliedRules.find? (·.id == parentId)
      let frOffset := parentRule.map (·.premises.filter (·.startsWith "Fr(") |>.length) |>.getD 0
      -- Connect this rule's conclusion to the parent rule's premise (producer → consumer)
      some s!"  rule_{app.id}:c0 -> rule_{parentId}:p{pIdx + frOffset};\n"
    | _, _ =>
      -- Initial goal - no edge needed
      none
  let edgesStr := "".intercalate edges

  -- Show available next steps as clickable nodes
  let nextStepsSection := if nextRules.isEmpty then
    if es.state.goals.isEmpty then
      "  complete [label=\"✓ All goals resolved\", shape=ellipse, style=filled, fillcolor=\"#90EE90\"];\n" ++
      (if appliedRules.isEmpty then "" else s!"  rule_{appliedRules.length - 1} -> complete;\n")
    else
      "  nosource [label=\"✗ No sources available\", shape=ellipse, style=filled, fillcolor=\"#FFB6C1\"];\n" ++
      (if appliedRules.isEmpty then "" else s!"  rule_{appliedRules.length - 1} -> nosource;\n")
  else
    let nextNodes := nextRules.mapIdx fun i ruleName =>
      let newPath := pathStr ++ (if pathStr.isEmpty then "" else "/") ++ ruleName
      s!"  next_{i} [label=\"{escapeHTML ruleName}?\", shape=ellipse, style=filled, fillcolor=\"#ADD8E6\", href=\"/new?path={newPath}\"];\n"
    let nextEdges := nextRules.mapIdx fun i _ =>
      if appliedRules.isEmpty then s!"  initial_goal -> next_{i} [style=dashed];\n"
      else s!"  rule_{appliedRules.length - 1} -> next_{i} [style=dashed];\n"
    "".intercalate nextNodes ++ "".intercalate nextEdges

  let footer := "}\n"

  header ++ metadata ++ initialGoalNode ++ ruleNodesStr ++ edgesStr ++ nextStepsSection ++ footer

/-- Generate DOT visualization using protocol sources (legacy simple version) -/
def generateDOTWithSources (es : ExploreState) : String :=
  let nl := "\n"
  let header := "digraph ProofState {\n  rankdir=TB;\n  node [shape=box];\n\n"

  -- Show current goals
  let goalsSection :=
    if es.state.goals.isEmpty then
      "  subgraph cluster_goals {\n    label=\"Goals (COMPLETE)\";\n    style=filled;\n    color=lightgreen;\n    done [label=\"All goals resolved!\"];\n  }\n\n"
    else
      let goalNodes := es.state.goals.mapIdx fun i g =>
        let label := prettyGoalContent g.content es.state.subst
        let style := if i == 0 then "style=filled, color=yellow" else ""
        "    goal_" ++ toString g.id ++ " [label=\"" ++ label ++ "\" " ++ style ++ "];"
      let goalsJoined := nl.intercalate goalNodes
      "  subgraph cluster_goals {\n    label=\"Open Goals\";\n" ++ goalsJoined ++ "\n  }\n\n"

  -- Show choices for current goal using protocol sources
  let choicesSection := match es.state.goals with
    | [] => ""
    | goal :: _ =>
      let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta
      if apps.isEmpty then
        "  subgraph cluster_choices {\n    label=\"No sources available\";\n    color=red;\n    nosource [label=\"Dead end\"];\n  }\n\n"
      else
        let choiceNodes := apps.mapIdx fun i app =>
          let newGoals := app.newGoals.map (prettyGoalContent · es.state.subst) |> ", ".intercalate
          let fullLabel := if newGoals.isEmpty then app.ruleName else app.ruleName ++ "\\n-> " ++ newGoals
          "    choice_" ++ toString i ++ " [label=\"" ++ fullLabel ++ "\" style=filled color=lightblue];"
        let edges := apps.mapIdx fun i _ =>
          "  goal_" ++ toString goal.id ++ " -> choice_" ++ toString i ++ " [style=dashed];"
        let choicesJoined := nl.intercalate choiceNodes
        let edgesJoined := nl.intercalate edges
        "  subgraph cluster_choices {\n    label=\"Available Choices\";\n" ++ choicesJoined ++ "\n  }\n\n" ++ edgesJoined ++ "\n\n"

  -- Show trace
  let traceSection :=
    if es.state.trace.isEmpty then ""
    else
      let traceNodes := es.state.trace.mapIdx fun i (action, goalId) =>
        let label := prettyAction action es.state.subst
        "    trace_" ++ toString i ++ " [label=\"" ++ label ++ "\\n(from goal " ++ toString goalId ++ ")\"];"
      let traceJoined := nl.intercalate traceNodes
      "  subgraph cluster_trace {\n    label=\"Trace\";\n" ++ traceJoined ++ "\n  }\n\n"

  -- Show resolved goals
  let resolvedSection :=
    if es.state.resolvedGoals.isEmpty then ""
    else
      let resolvedNodes := es.state.resolvedGoals.map fun g =>
        "    resolved_" ++ toString g.id ++ " [label=\"" ++ prettyGoalContent g.content es.state.subst ++ "\" style=filled color=lightgray];"
      let resolvedJoined := nl.intercalate resolvedNodes
      "  subgraph cluster_resolved {\n    label=\"Resolved Goals\";\n" ++ resolvedJoined ++ "\n  }\n\n"

  let footer := "}\n"

  header ++ goalsSection ++ choicesSection ++ traceSection ++ resolvedSection ++ footer

/-- Check if a goal is a fact goal (vs action goal) -/
def isFactGoal (g : Goal) : Bool :=
  match g.content with
  | .fact _ => true
  | .action _ => false

/-- Apply a protocol source to the exploration state -/
def applyProtocolSource (es : ExploreState) (idx : Nat) : Option ExploreState :=
  match es.state.goals with
  | [] => none  -- No goals
  | goal :: rest =>
    let (apps, newNextMeta) := getProtocolSourcesWithMeta goal.content es.state.subst es.ctx.nextMeta
    match apps[idx]? with
    | none => none  -- Invalid index
    | some app =>
      -- Compose substitutions
      match es.state.subst.compose app.instantiation with
      | none => none  -- Substitution failed
      | some σ' =>
        -- Update ctx with the new nextMeta (accounts for metavars allocated by the rule)
        let ctxWithMeta := { es.ctx with nextMeta := newNextMeta }
        -- Allocate goal IDs for new goals
        let (newGoals, ctx') := ctxWithMeta.allocateGoals app.newGoals
        -- Prioritize fact goals over action goals (matches old system behavior)
        let allGoals := newGoals ++ rest
        let (factGoals, actionGoals) := allGoals.partition isFactGoal
        let prioritizedGoals := factGoals ++ actionGoals
        -- Update state
        let newState : ProofState := {
          goals := prioritizedGoals
          subst := σ'
          constraints := es.state.constraints ++ app.newConstraints
          frClaims := app.frClaims.map (·, goal.id) ++ es.state.frClaims
          trace := app.emittedActions.map (·, goal.id) ++ es.state.trace
          resolvedGoals := goal :: es.state.resolvedGoals
        }
        some {
          ctx := ctx'
          state := newState
          history := (es.ctx, es.state) :: es.history
        }

def ReplState.init : ReplState :=
  let es := initNonceSecrecy
  { explore := es
    currentPath := []
    cache := PathCache.empty.set [] es  -- Cache the initial state at empty path
    appliedRules := []
  }

/-- Apply a rule by name instead of index -/
def applyProtocolSourceByName (es : ExploreState) (ruleName : String) : Option (ExploreState × Nat) :=
  match es.state.goals with
  | [] => none
  | goal :: _ =>
    let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta
    match apps.findIdx? (·.ruleName == ruleName) with
    | none => none
    | some idx =>
      applyProtocolSource es idx |>.map (·, idx)

/-- Build an AppliedRule from rule application context.
    σ should be the final substitution (after all rules applied) for consistent variable naming. -/
def mkAppliedRule (id : Nat) (ruleName : String) (goal : Goal) (app : RuleApplication) (σ : Subst)
    (createdByRuleId : Option Nat) (premiseIndex : Option Nat) : AppliedRule :=
  -- Use σ directly - when called from buildAppliedRules, this is the final substitution
  -- which already includes all bindings from all rule applications
  let resolvedGoal := prettyGoalContent goal.content σ
  -- Get premises from newGoals (what needs to be satisfied)
  let premises := app.newGoals.map (prettyGoalContent · σ)
  -- Add Fr claims as premises
  let frPremises := app.frClaims.map fun t => s!"Fr({prettyTerm t σ})"
  -- Get conclusions (what this rule produces - the resolved goal)
  let conclusions := [resolvedGoal]
  -- Get actions
  let actions := app.emittedActions.map (prettyAction · σ)
  -- Check if KU rule
  let isKU := match goal.content with | .fact (.KU _) => true | _ => false
  { id := id
    ruleName := ruleName
    resolvedGoalId := goal.id
    resolvedGoal := resolvedGoal
    createdByRuleId := createdByRuleId
    premiseIndex := premiseIndex
    premises := frPremises ++ premises
    conclusions := conclusions
    actions := actions
    isKU := isKU }

/-- Track which rule created each goal -/
structure GoalProvenance where
  goalId : GoalId
  createdByRuleId : Option Nat  -- None for initial goals
  premiseIndex : Option Nat     -- Which premise of the rule
  deriving Repr, BEq

/-- Intermediate data collected during path replay, before rendering -/
structure RuleAppData where
  id : Nat
  ruleName : String
  goal : Goal
  app : RuleApplication
  createdByRuleId : Option Nat
  premiseIndex : Option Nat

/-- Build applied rules list by replaying from initial state, tracking goal provenance.
    Takes an optional substitution to use for rendering. If provided, uses that substitution
    (from cached state) for consistent variable naming. -/
def buildAppliedRulesWithSubst (path : List String) (renderSubst : Option Subst) : List AppliedRule :=
  -- First pass: collect all rule application data without rendering
  let rec collectData (es : ExploreState) (remainingPath : List String) (id : Nat)
             (goalProvenance : List GoalProvenance) (acc : List RuleAppData)
             : List RuleAppData × ExploreState :=
    match remainingPath with
    | [] => (acc.reverse, es)
    | ruleName :: rest =>
      match es.state.goals with
      | [] => (acc.reverse, es)
      | goal :: _ =>
        let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta
        match apps.find? (·.ruleName == ruleName) with
        | none => (acc.reverse, es)
        | some app =>
          let provenance := goalProvenance.find? (·.goalId == goal.id)
          let createdByRuleId := provenance.bind (·.createdByRuleId)
          let premiseIndex := provenance.bind (·.premiseIndex)
          let ruleData : RuleAppData := {
            id := id
            ruleName := ruleName
            goal := goal
            app := app
            createdByRuleId := createdByRuleId
            premiseIndex := premiseIndex
          }
          match applyProtocolSourceByName es ruleName with
          | none => (acc.reverse, es)
          | some (newEs, _) =>
            let newGoalProvenance := newEs.state.goals.take app.newGoals.length |>.mapIdx fun i g =>
              { goalId := g.id, createdByRuleId := some id, premiseIndex := some i }
            collectData newEs rest (id + 1) (newGoalProvenance ++ goalProvenance) (ruleData :: acc)

  let initialProvenance := initNonceSecrecy.state.goals.map fun g =>
    { goalId := g.id, createdByRuleId := none, premiseIndex := none }
  let (ruleDataList, finalEs) := collectData initNonceSecrecy path 0 initialProvenance []

  -- Use provided substitution if available, otherwise use the computed final substitution
  let finalSubst := renderSubst.getD finalEs.state.subst
  ruleDataList.map fun rd =>
    mkAppliedRule rd.id rd.ruleName rd.goal rd.app finalSubst rd.createdByRuleId rd.premiseIndex

/-- Build applied rules list by replaying from initial state -/
def buildAppliedRules (path : List String) : List AppliedRule :=
  buildAppliedRulesWithSubst path none

/-- Navigate to a path, using cache where possible.
    Returns the new state and whether navigation succeeded. -/
def navigateToPath (state : ReplState) (targetPath : List String) : ReplState × Bool :=
  -- Check if we already have this exact path cached
  match state.cache.get targetPath with
  | some es =>
    -- Rebuild applied rules from path, using cached state's substitution for consistent rendering
    let appliedRules := buildAppliedRulesWithSubst targetPath (some es.state.subst)
    let newState := { state with
      explore := es
      currentPath := targetPath
      appliedRules := appliedRules
    }
    (newState, true)
  | none =>
    -- Find longest cached prefix
    let (startPath, startEs) := state.cache.longestPrefix targetPath |>.getD ([], initNonceSecrecy)
    let remainingPath := targetPath.drop startPath.length

    -- Replay from the cached prefix
    let rec replay (es : ExploreState) (path : List String) (currentPath : List String) (cache : PathCache) : Option (ExploreState × List String × PathCache) :=
      match path with
      | [] => some (es, currentPath, cache)
      | ruleName :: rest =>
        match applyProtocolSourceByName es ruleName with
        | none => none  -- Rule not available
        | some (newEs, _) =>
          let newPath := currentPath ++ [ruleName]
          let newCache := cache.set newPath newEs  -- Cache each step
          replay newEs rest newPath newCache

    match replay startEs remainingPath startPath state.cache with
    | none =>
      -- Navigation failed - stay at current state
      (state, false)
    | some (finalEs, finalPath, finalCache) =>
      -- Rebuild applied rules from path, using final state's substitution for consistent rendering
      let appliedRules := buildAppliedRulesWithSubst finalPath (some finalEs.state.subst)
      let newState := { state with
        explore := finalEs
        currentPath := finalPath
        cache := finalCache
        appliedRules := appliedRules
      }
      (newState, true)

/-- Generate choices JSON with path info -/
def choicesToJsonWithPath (es : ExploreState) (path : List String) : String :=
  let pathStr := "/".intercalate path
  match es.state.goals with
  | [] => "{\"status\": \"complete\", \"path\": \"" ++ escapeJson pathStr ++ "\", \"message\": \"No more goals - proof complete\"}"
  | goal :: _ =>
    let goalStr := prettyGoalContent goal.content es.state.subst
    let nl := "\n"
    let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta
    if apps.isEmpty then
      "{\"status\": \"ok\", \"path\": \"" ++ escapeJson pathStr ++ "\", \"goal\": \"" ++ escapeJson goalStr ++ "\", \"goalId\": " ++ toString goal.id ++ ", \"choices\": [], \"message\": \"No sources available\"}"
    else
      let appsJson := apps.mapIdx fun i app =>
        let newGoalsStr := app.newGoals.map (prettyGoalContent · es.state.subst) |> ", ".intercalate
        "  {\"index\": " ++ toString i ++ ", \"rule\": \"" ++ escapeJson app.ruleName ++ "\", \"newGoals\": \"" ++ escapeJson newGoalsStr ++ "\"}"
      let appsStr := (",\n").intercalate appsJson
      "{\"status\": \"ok\", \"path\": \"" ++ escapeJson pathStr ++ "\", \"goal\": \"" ++ escapeJson goalStr ++ "\", \"goalId\": " ++ toString goal.id ++ ", \"choices\": [" ++ nl ++ appsStr ++ nl ++ "]}"

partial def replLoop (state : ReplState) : IO Unit := do
  IO.println "READY"
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let cmd := line.trim

  if cmd.isEmpty || cmd == "quit" || cmd == "exit" then
    IO.println "{\"status\": \"exit\"}"
    return

  let (newState, output) := processCommand state cmd
  IO.println output
  IO.println "---END---"
  replLoop newState

where
  processCommand (state : ReplState) (cmd : String) : ReplState × String :=
    let words := cmd.splitOn " " |>.filter (· != "")
    match words with
    | ["init"] =>
      (ReplState.init, "{\"status\": \"ok\", \"message\": \"Initialized with nonce secrecy goal\"}")

    | ["choices"] =>
      (state, choicesToJsonWithPath state.explore state.currentPath)

    | ["apply", idxStr] =>
      match idxStr.toNat? with
      | some idx =>
        match state.explore.state.goals with
        | goal :: _ =>
          let apps := getProtocolSources goal.content state.explore.state.subst state.explore.ctx.nextMeta
          match apps[idx]? with
          | some app =>
            match applyProtocolSource state.explore idx with
            | some newExplore =>
              let ruleName := app.ruleName
              let newPath := state.currentPath ++ [ruleName]
              let newCache := state.cache.set newPath newExplore
              -- Find which rule created this goal (search through previous applied rules' premises)
              let createdBy := state.appliedRules.findSome? fun prevRule =>
                prevRule.premises.findIdx? (· == prettyGoalContent goal.content state.explore.state.subst)
                |>.map (prevRule.id, ·)
              let createdByRuleId := createdBy.map (·.1)
              let premiseIndex := createdBy.map (·.2)
              -- Build the applied rule
              let newAppliedRule := mkAppliedRule state.appliedRules.length ruleName goal app state.explore.state.subst createdByRuleId premiseIndex
              let newAppliedRules := state.appliedRules ++ [newAppliedRule]
              let newState := { state with explore := newExplore, currentPath := newPath, cache := newCache, appliedRules := newAppliedRules }
              (newState, "{\"status\": \"ok\", \"applied\": " ++ toString idx ++ ", \"rule\": \"" ++ escapeJson ruleName ++ "\", \"path\": \"" ++ escapeJson ("/".intercalate newPath) ++ "\"}")
            | none =>
              (state, "{\"status\": \"error\", \"message\": \"Failed to apply rule\"}")
          | none =>
            (state, "{\"status\": \"error\", \"message\": \"Invalid choice index: " ++ toString idx ++ "\"}")
        | [] =>
          (state, "{\"status\": \"error\", \"message\": \"No goals to resolve\"}")
      | none =>
        (state, "{\"status\": \"error\", \"message\": \"Invalid index: " ++ idxStr ++ "\"}")

    | ["apply_name", ruleName] =>
      match state.explore.state.goals with
      | goal :: _ =>
        let apps := getProtocolSources goal.content state.explore.state.subst state.explore.ctx.nextMeta
        match apps.find? (·.ruleName == ruleName) with
        | some app =>
          match applyProtocolSourceByName state.explore ruleName with
          | some (newExplore, idx) =>
            let newPath := state.currentPath ++ [ruleName]
            let newCache := state.cache.set newPath newExplore
            -- Find which rule created this goal
            let createdBy := state.appliedRules.findSome? fun prevRule =>
              prevRule.premises.findIdx? (· == prettyGoalContent goal.content state.explore.state.subst)
              |>.map (prevRule.id, ·)
            let createdByRuleId := createdBy.map (·.1)
            let premiseIndex := createdBy.map (·.2)
            -- Build the applied rule
            let newAppliedRule := mkAppliedRule state.appliedRules.length ruleName goal app state.explore.state.subst createdByRuleId premiseIndex
            let newAppliedRules := state.appliedRules ++ [newAppliedRule]
            let newState := { state with explore := newExplore, currentPath := newPath, cache := newCache, appliedRules := newAppliedRules }
            (newState, "{\"status\": \"ok\", \"applied\": " ++ toString idx ++ ", \"rule\": \"" ++ escapeJson ruleName ++ "\", \"path\": \"" ++ escapeJson ("/".intercalate newPath) ++ "\"}")
          | none =>
            (state, "{\"status\": \"error\", \"message\": \"Failed to apply rule\"}")
        | none =>
          (state, "{\"status\": \"error\", \"message\": \"Rule not available: " ++ ruleName ++ "\"}")
      | [] =>
        (state, "{\"status\": \"error\", \"message\": \"No goals to resolve\"}")

    | "path" :: pathParts =>
      -- Parse path like "path b2Send/r1Receive" or "path b2Send r1Receive"
      let pathStr := " ".intercalate pathParts
      let targetPath := pathStr.splitOn "/" |>.filter (· != "")
      let (newState, success) := navigateToPath state targetPath
      if success then
        (newState, choicesToJsonWithPath newState.explore newState.currentPath)
      else
        (state, "{\"status\": \"error\", \"message\": \"Cannot navigate to path: " ++ escapeJson pathStr ++ "\"}")

    | ["back"] =>
      if state.currentPath.isEmpty then
        (state, "{\"status\": \"error\", \"message\": \"Already at root\"}")
      else
        let newPath := state.currentPath.dropLast
        let (newState, success) := navigateToPath state newPath
        if success then
          (newState, "{\"status\": \"ok\", \"message\": \"Went back\", \"path\": \"" ++ escapeJson ("/".intercalate newPath) ++ "\"}")
        else
          -- Fallback: try using the explore.back
          match state.explore.back with
          | some newExplore =>
            let newAppliedRules := state.appliedRules.dropLast
            let newState := { state with explore := newExplore, currentPath := newPath, appliedRules := newAppliedRules }
            (newState, "{\"status\": \"ok\", \"message\": \"Went back one step\"}")
          | none =>
            (state, "{\"status\": \"error\", \"message\": \"Cannot go back\"}")

    | ["dot"] =>
      let dot := generateTamarinDOT state.appliedRules state.explore state.currentPath
      (state, "{\"status\": \"ok\", \"path\": \"" ++ escapeJson ("/".intercalate state.currentPath) ++ "\", \"dot\": \"" ++ escapeJson dot ++ "\"}")

    | ["state"] =>
      (state, stateToJson state.explore)

    | ["subst"] =>
      -- Debug: dump the current substitution bindings
      let bindings := state.explore.state.subst.bindings.map fun (n, t) =>
        s!"{n}: {prettyTerm t Subst.empty}"
      let json := "{\"status\": \"ok\", \"bindings\": [" ++
        "\"".intercalate (bindings.intersperse "\", \"") ++ "\"]}"
      (state, json)

    | ["reset"] =>
      (ReplState.init, "{\"status\": \"ok\", \"message\": \"Reset to initial state\"}")

    | _ =>
      (state, "{\"status\": \"error\", \"message\": \"Unknown command: " ++ cmd ++ "\"}")

def main : IO Unit := do
  IO.println "BackwardSearch REPL"
  IO.println "Commands: init, choices, apply <n>, apply_name <rule>, path <a/b/c>, back, dot, state, reset, quit"
  replLoop ReplState.init
