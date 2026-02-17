/-
  BackwardSearch Server Interface

  Provides a REPL interface for the new BackwardSearch implementation.
  Maintains state between requests for interactive exploration.
  Supports path-based navigation with state caching for efficient subtree switching.

  Uses the existing protocol configuration from BackwardSolverExample to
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
import TamaleanMinimal.BackwardSolverExample

open BackwardSearch

-- ============================================================================
-- Bridge to Existing Protocol Sources
-- ============================================================================

/-- Convert a SourceResult from the old system to a RuleApplication for the new system.
    existingFrClaims: Fr claims that existed BEFORE this rule was applied.
    The frClaims field will contain only the NEW Fr claims introduced by this rule.
    If the source has an Fr conflict, include the conflicting term as a premise and set frConflict. -/
def sourceResultToRuleApp (sr : SourceResult) (σ : Subst) (existingFrClaims : List SymTerm := []) : RuleApplication :=
  -- Compute only the NEW Fr claims (claims in result that weren't in existing)
  let newFrClaims := sr.cs.claimedFr.filter fun claim =>
    !existingFrClaims.any fun existing =>
      claim.fullyResolve sr.cs.subst == existing.fullyResolve sr.cs.subst
  -- If there's an Fr conflict, add the conflicting term to frClaims ONLY if the rule
  -- actually claims Fr. We determine this by checking if the conflicting rule is one
  -- that semantically claims Fr (like gen_fresh for built-in, or protocol rules with
  -- Fr in their premises) vs one that requires const (like pub).
  --
  -- Semantically:
  -- - gen_fresh: "I generate a fresh term, claiming Fr(t)" → show Fr(t) as premise
  -- - pub: "I require a constant, checking t is NOT fresh" → no Fr premise
  -- - Protocol rules with Fr premise: show Fr(t) as premise
  let frClaimsWithConflict := match sr.frConflict with
    | some conflictInfo =>
      -- Check if the conflicting rule claims Fr:
      -- 1. Built-in gen_fresh claims Fr
      -- 2. Protocol rules with Fr in their spec premises claim Fr
      let isGenFresh := conflictInfo.conflictingRule == "gen_fresh"
      let isProtocolRuleWithFr := minimalPSKRules.any fun spec =>
        spec.name == conflictInfo.conflictingRule &&
        spec.premise.any fun p => match p with | .Fr _ => true | _ => false
      if isGenFresh || isProtocolRuleWithFr then
        conflictInfo.term :: newFrClaims
      else
        newFrClaims
    | none => newFrClaims
  {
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
    frClaims := frClaimsWithConflict
    emittedActions := sr.emittedActions
    frConflict := sr.frConflict
  }

/-- Convert (term, goalId, ruleName, ruleIndex) tuples to FrClaimInfo list for the constraint system -/
def frClaimsToInfo (claims : List (SymTerm × GoalId × String × Nat)) : List FrClaimInfo :=
  claims.map fun (t, _, ruleName, ruleIndex) =>
    { term := t, ruleName := ruleName, depth := ruleIndex }

/-- Get sources for a goal using the existing PSK protocol configuration.
    IMPORTANT: nextMeta must be >= any metavar ID used in the goal to avoid collisions.
    Returns the list of rule applications and the maximum nextMetaVar used.
    The existingFrClaims parameter should contain Fr terms already claimed in the proof tree.
    currentRuleIndex is the path position (#N in visualization) for new Fr claims. -/
def getProtocolSourcesWithMeta (goal : GoalContent) (σ : Subst) (nextMeta : MetaVarId := ⟨1000⟩)
    (existingFrClaims : List (SymTerm × GoalId × String × Nat) := [])
    (currentRuleIndex : Nat := 0) : List RuleApplication × MetaVarId :=
  let frTerms := existingFrClaims.map (·.1)
  let frInfo := frClaimsToInfo existingFrClaims
  let cs : ConstraintSystem := {
    subst := σ.bindings,
    nextMetaVar := nextMeta,
    claimedFr := frTerms,
    claimedFrInfo := frInfo,
    currentDepth := currentRuleIndex  -- Use rule index as current depth for new claims
  }
  let backwardGoal := match goal with
    | .fact f => BackwardGoal.factSource f
    | .action a => BackwardGoal.actionSource a
  let sources := enumerateSources minimalPSKConfig backwardGoal cs
  let apps := sources.map (sourceResultToRuleApp · σ frTerms)
  let maxNextMeta := sources.foldl (fun acc sr => if sr.cs.nextMetaVar.id > acc.id then sr.cs.nextMetaVar else acc) nextMeta
  (apps, maxNextMeta)

/-- Get sources for a goal using the existing PSK protocol configuration.
    IMPORTANT: nextMeta must be >= any metavar ID used in the goal to avoid collisions.
    The existingFrClaims parameter should contain Fr terms already claimed in the proof tree.
    currentRuleIndex is the path position (#N in visualization) for new Fr claims. -/
def getProtocolSources (goal : GoalContent) (σ : Subst) (nextMeta : MetaVarId := ⟨1000⟩)
    (existingFrClaims : List (SymTerm × GoalId × String × Nat) := [])
    (currentRuleIndex : Nat := 0) : List RuleApplication :=
  (getProtocolSourcesWithMeta goal σ nextMeta existingFrClaims currentRuleIndex).1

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

/-- Create the initial goals for running_implies_fresh:
    Running('R', 'I', <<A,B>,t>) -/
def mkRunningFreshGoals : List GoalContent :=
  let mA := SymTerm.metaVar ⟨0⟩
  let mB := SymTerm.metaVar ⟨1⟩
  let mT := SymTerm.metaVar ⟨2⟩
  [ .action (.Ext "Running" [.const "R", .const "I", .pair (.pair mA mB) mT]) ]

/-- Create the initial goals for agreement_a:
    Commit('I', 'R', <<A,B>,t>) -/
def mkAgreementAGoals : List GoalContent :=
  let mA := SymTerm.metaVar ⟨0⟩
  let mB := SymTerm.metaVar ⟨1⟩
  let mT := SymTerm.metaVar ⟨2⟩
  [ .action (.Ext "Commit" [.const "I", .const "R", .pair (.pair mA mB) mT]) ]

/-- Create the initial goals for agreement_b:
    Commit('R', 'I', <<A,B>,t>) -/
def mkAgreementBGoals : List GoalContent :=
  let mA := SymTerm.metaVar ⟨0⟩
  let mB := SymTerm.metaVar ⟨1⟩
  let mT := SymTerm.metaVar ⟨2⟩
  [ .action (.Ext "Commit" [.const "R", .const "I", .pair (.pair mA mB) mT]) ]

/-- Initialize exploration state for nonce secrecy -/
def initNonceSecrecy : ExploreState :=
  let es := ExploreState.init mkNonceSecrecyGoals
  -- The initial goals use metavars 0, 1, 2, so start allocating from 3
  { es with ctx := { es.ctx with nextMeta := ⟨3⟩ } }

/-- Initialize exploration state for a given lemma name -/
def initExploreForLemma (lem : String) : ExploreState :=
  let goals := match lem with
    | "running_fresh" => mkRunningFreshGoals
    | "agreement_a" => mkAgreementAGoals
    | "agreement_b" => mkAgreementBGoals
    | _ => mkNonceSecrecyGoals  -- default: secrecy
  let es := ExploreState.init goals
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
    -- Get sources from the protocol configuration (passing existing Fr claims for linearity checking)
    let existingFr := es.state.frClaims
    let ruleIndex := es.history.length
    let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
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
  selectedGoalIdx : Nat := 0     -- Currently selected goal index for UI
  /-- If set, the current state has an Fr linearity contradiction (e.g., after choosing gen_fresh@1 when Fr is already claimed) -/
  frContradiction : Option FrConflictInfo := none
  /-- The initial ExploreState for the current lemma (used for path replay) -/
  initialExplore : ExploreState
  /-- The current lemma name -/
  lemmaName : String := "secrecy"
  deriving Repr

/-- Generate Tamarin-style DOT visualization -/
def generateTamarinDOT (appliedRules : List AppliedRule) (es : ExploreState) (currentPath : List String)
    (selectedGoalIdx : Nat := 0) (frContradiction : Option FrConflictInfo := none) : String :=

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
  let existingFr := es.state.frClaims
  -- Get the selected goal (default to goal 0 if invalid index)
  let goalIdx := if selectedGoalIdx < es.state.goals.length then selectedGoalIdx else 0
  let ruleIndex := es.history.length
  let nextRules := match es.state.goals[goalIdx]? with
    | none => []
    | some goal => (getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex).map (·.ruleName)
  let nextRulesStr := ", ".intercalate nextRules
  let pathStr := "/".intercalate currentPath
  let currentGoalStr := match es.state.goals[goalIdx]? with
    | none => "Complete"
    | some goal => prettyGoalContent goal.content es.state.subst
  -- Deduplicate Fr constraints (comparing fully resolved terms)
  let frConstraintsDedup := existingFr.foldl (fun acc (term, _, _, _) =>
    let resolved := term.fullyResolve es.state.subst.bindings
    if acc.any (fun (_, r) => r == resolved) then acc else (term, resolved) :: acc
    ) ([] : List (SymTerm × SymTerm))
  let frConstraintsStr := frConstraintsDedup.map (fun (t, _) => s!"Fr({prettyTerm t es.state.subst})") |> ", ".intercalate
  -- Add contradiction to metadata if present
  let contradictionStr := match frContradiction with
    | some info => s!"Fr({prettyTerm info.term es.state.subst})"
    | none => ""
  let metadata := s!"  // META_NEXT_RULES: {nextRulesStr}\n  // META_CURRENT_PATH: {pathStr}\n  // META_CURRENT_GOAL: {currentGoalStr}\n  // META_FR_CONSTRAINTS: {frConstraintsStr}\n  // META_CONTRADICTION: {contradictionStr}\n\n"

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

  -- Show Fr-related contradiction if present
  let contradictionSection := match frContradiction with
    | some info =>
      let termStr := prettyTerm info.term es.state.subst
      -- Distinguish between Fr linearity violation and fresh-vs-const conflict
      let label := if info.conflictingRule == "pub" then
        s!"⊥ Fresh/Const Conflict\\nFr({escapeHTML termStr}) claimed at #{info.originalClaim.depth} ({escapeHTML info.originalClaim.ruleName})\\nbut pub requires const"
      else
        s!"⊥ Fr Linearity Violation\\nFr({escapeHTML termStr}) claimed at:\\n• #{info.originalClaim.depth} ({escapeHTML info.originalClaim.ruleName})\\n• #{info.conflictDepth} (current rule)"
      "  contradiction [label=\"" ++ label ++ "\", shape=box, style=filled, fillcolor=\"#FF6B6B\", fontcolor=\"white\"];\n" ++
      (if appliedRules.isEmpty then "" else s!"  rule_{appliedRules.length - 1} -> contradiction [style=bold, color=\"red\"];\n")
    | none => ""

  -- Show available next steps as clickable nodes (only if no contradiction)
  let nextStepsSection := if frContradiction.isSome then ""
    else if nextRules.isEmpty then
      if es.state.goals.isEmpty then
        "  complete [label=\"✓ All goals resolved\", shape=ellipse, style=filled, fillcolor=\"#90EE90\"];\n" ++
        (if appliedRules.isEmpty then "" else s!"  rule_{appliedRules.length - 1} -> complete;\n")
      else
        "  nosource [label=\"✗ No sources available\", shape=ellipse, style=filled, fillcolor=\"#FFB6C1\"];\n" ++
        (if appliedRules.isEmpty then "" else s!"  rule_{appliedRules.length - 1} -> nosource;\n")
    else
      let nextNodes := nextRules.mapIdx fun i ruleName =>
        -- Include goal index in path when not goal 0 (e.g., "ruleName@1")
        let ruleWithGoal := if goalIdx == 0 then ruleName else s!"{ruleName}@{goalIdx}"
        let newPath := pathStr ++ (if pathStr.isEmpty then "" else "/") ++ ruleWithGoal
        s!"  next_{i} [label=\"{escapeHTML ruleName}?\", shape=ellipse, style=filled, fillcolor=\"#ADD8E6\", href=\"/new?path={newPath}\"];\n"
      let nextEdges := nextRules.mapIdx fun i _ =>
        if appliedRules.isEmpty then s!"  initial_goal -> next_{i} [style=dashed];\n"
        else s!"  rule_{appliedRules.length - 1} -> next_{i} [style=dashed];\n"
      "".intercalate nextNodes ++ "".intercalate nextEdges

  let footer := "}\n"

  header ++ metadata ++ initialGoalNode ++ ruleNodesStr ++ edgesStr ++ contradictionSection ++ nextStepsSection ++ footer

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
  let ruleIndex := es.history.length
  let choicesSection := match es.state.goals with
    | [] => ""
    | goal :: _ =>
      let existingFr := es.state.frClaims
      let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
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
    let existingFr := es.state.frClaims
    let ruleIndex := es.history.length
    let (apps, newNextMeta) := getProtocolSourcesWithMeta goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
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
        -- ruleIndex is the path position (#N in visualization)
        let ruleIndex := es.history.length
        let newState : ProofState := {
          goals := prioritizedGoals
          subst := σ'
          constraints := es.state.constraints ++ app.newConstraints
          frClaims := app.frClaims.map (·, goal.id, app.ruleName, ruleIndex) ++ es.state.frClaims
          trace := app.emittedActions.map (·, goal.id) ++ es.state.trace
          resolvedGoals := goal :: es.state.resolvedGoals
        }
        some {
          ctx := ctx'
          state := newState
          history := (es.ctx, es.state) :: es.history
        }

def ReplState.initForLemma (lem : String := "secrecy") : ReplState :=
  let es := initExploreForLemma lem
  { explore := es
    currentPath := []
    cache := PathCache.empty.set [] es
    appliedRules := []
    initialExplore := es
    lemmaName := lem
  }

/-- Apply a rule by name instead of index -/
def applyProtocolSourceByName (es : ExploreState) (ruleName : String) : Option (ExploreState × Nat) :=
  match es.state.goals with
  | [] => none
  | goal :: _ =>
    let existingFr := es.state.frClaims
    let ruleIndex := es.history.length
    let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
    match apps.findIdx? (·.ruleName == ruleName) with
    | none => none
    | some idx =>
      applyProtocolSource es idx |>.map (·, idx)

/-- Apply a rule by name to a specific goal index.
    Reorders goals to put the selected goal first, then applies the rule. -/
def applyProtocolSourceByNameToGoal (es : ExploreState) (ruleName : String) (goalIdx : Nat) : Option (ExploreState × Nat) :=
  if goalIdx == 0 || goalIdx >= es.state.goals.length then
    applyProtocolSourceByName es ruleName
  else
    -- Reorder goals to put the selected goal first
    match es.state.goals[goalIdx]? with
    | none => none
    | some selectedGoal =>
      let otherGoals := es.state.goals.take goalIdx ++ es.state.goals.drop (goalIdx + 1)
      let reorderedState := { es.state with goals := selectedGoal :: otherGoals }
      let reorderedEs := { es with state := reorderedState }
      applyProtocolSourceByName reorderedEs ruleName

/-- Build an AppliedRule from rule application context.
    σ should be the final substitution (after all rules applied) for consistent variable naming.
    baseVar is the nextMeta at the time of rule application, used to instantiate rule spec conclusions. -/
def mkAppliedRule (id : Nat) (ruleName : String) (goal : Goal) (app : RuleApplication) (σ : Subst)
    (createdByRuleId : Option Nat) (premiseIndex : Option Nat) (baseVar : MetaVarId) : AppliedRule :=
  -- Use σ directly - when called from buildAppliedRules, this is the final substitution
  -- which already includes all bindings from all rule applications
  let resolvedGoal := prettyGoalContent goal.content σ
  -- Get premises from newGoals (what needs to be satisfied)
  let premises := app.newGoals.map (prettyGoalContent · σ)
  -- Add Fr claims as premises
  let frPremises := app.frClaims.map fun t => s!"Fr({prettyTerm t σ})"
  -- Get conclusions by looking up the rule spec and instantiating with baseVar
  let conclusions := match minimalPSKRules.find? (fun (spec : ProtocolRuleSpec) => spec.name == ruleName) with
    | some spec =>
      -- Convert spec conclusions to SymFacts and pretty-print them
      spec.conclusion.map fun fp =>
        let symFact := fp.toSymFact baseVar
        prettyFact symFact σ
    | none =>
      -- Built-in rule (like isend, coerce, etc.) - just use the resolved goal
      [resolvedGoal]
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
  baseVar : MetaVarId  -- The nextMeta at time of rule application (for instantiating spec conclusions)

/-- Build applied rules list by replaying from initial state, tracking goal provenance.
    Takes an optional substitution to use for rendering. If provided, uses that substitution
    (from cached state) for consistent variable naming. -/
def buildAppliedRulesWithSubst (initEs : ExploreState) (path : List String) (renderSubst : Option Subst) : List AppliedRule :=
  -- First pass: collect all rule application data without rendering
  let rec collectData (es : ExploreState) (remainingPath : List String) (id : Nat)
             (goalProvenance : List GoalProvenance) (acc : List RuleAppData)
             : List RuleAppData × ExploreState :=
    match remainingPath with
    | [] => (acc.reverse, es)
    | step :: rest =>
      -- Parse goal index from path step (e.g., "ruleName@1")
      let (ruleName, goalIdx) := parsePathStep step
      -- Get the goal to work on (reorder if needed)
      let actualGoalIdx := if goalIdx < es.state.goals.length then goalIdx else 0
      match es.state.goals[actualGoalIdx]? with
      | none => (acc.reverse, es)
      | some goal =>
        let existingFr := es.state.frClaims
        let ruleIndex := es.history.length
        let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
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
            baseVar := es.ctx.nextMeta
          }
          match applyProtocolSourceByNameToGoal es ruleName goalIdx with
          | none => (acc.reverse, es)
          | some (newEs, _) =>
            let newGoalProvenance := newEs.state.goals.take app.newGoals.length |>.mapIdx fun i g =>
              { goalId := g.id, createdByRuleId := some id, premiseIndex := some i }
            collectData newEs rest (id + 1) (newGoalProvenance ++ goalProvenance) (ruleData :: acc)

  let initialProvenance := initEs.state.goals.map fun g =>
    { goalId := g.id, createdByRuleId := none, premiseIndex := none }
  let (ruleDataList, finalEs) := collectData initEs path 0 initialProvenance []

  -- Use provided substitution if available, otherwise use the computed final substitution
  let finalSubst := renderSubst.getD finalEs.state.subst
  ruleDataList.map fun rd =>
    mkAppliedRule rd.id rd.ruleName rd.goal rd.app finalSubst rd.createdByRuleId rd.premiseIndex rd.baseVar

/-- Build applied rules list by replaying from initial state -/
def buildAppliedRules (initEs : ExploreState) (path : List String) : List AppliedRule :=
  buildAppliedRulesWithSubst initEs path none

/-- Result of navigation - either success with optional contradiction, or failure -/
inductive NavResult where
  | success : ExploreState → List String → PathCache → Option FrConflictInfo → NavResult
  | failure : NavResult

/-- Check if the last step of a path has an Fr conflict.
    We need to look at the state BEFORE the last step was applied. -/
def checkFrConflictForLastStep (initEs : ExploreState) (targetPath : List String) : Option FrConflictInfo :=
  match targetPath.getLast? with
  | none => none
  | some lastStep =>
    -- Navigate to the state before the last step
    let prefixPath := targetPath.dropLast
    let rec navigatePrefix (es : ExploreState) (path : List String) : Option ExploreState :=
      match path with
      | [] => some es
      | step :: rest =>
        let (ruleName, goalIdx) := parsePathStep step
        match applyProtocolSourceByNameToGoal es ruleName goalIdx with
        | none => none
        | some (newEs, _) => navigatePrefix newEs rest
    match navigatePrefix initEs prefixPath with
    | none => none
    | some prefixEs =>
      -- Now check if the last step has an Fr conflict
      let (ruleName, goalIdx) := parsePathStep lastStep
      let actualGoalIdx := if goalIdx < prefixEs.state.goals.length then goalIdx else 0
      match prefixEs.state.goals[actualGoalIdx]? with
      | none => none
      | some goal =>
        let existingFr := prefixEs.state.frClaims
        let ruleIndex := prefixEs.history.length
        let apps := getProtocolSources goal.content prefixEs.state.subst prefixEs.ctx.nextMeta existingFr ruleIndex
        match apps.find? (·.ruleName == ruleName) with
        | none => none
        | some app => app.frConflict

/-- Navigate to a path, using cache where possible.
    Returns the new state and whether navigation succeeded.
    If the last step would cause an Fr linearity violation, stores the contradiction info. -/
def navigateToPath (state : ReplState) (targetPath : List String) : ReplState × Bool :=
  let initEs := state.initialExplore
  -- Determine selectedGoalIdx from the last path step (if it has @N suffix)
  let selectedGoalIdx := match targetPath.getLast? with
    | none => 0
    | some lastStep => (parsePathStep lastStep).2
  -- Check if we already have this exact path cached
  match state.cache.get targetPath with
  | some es =>
    -- Rebuild applied rules from path, using cached state's substitution for consistent rendering
    let appliedRules := buildAppliedRulesWithSubst initEs targetPath (some es.state.subst)
    -- Re-check for Fr conflict since the cache doesn't store it
    let frConflict := checkFrConflictForLastStep initEs targetPath
    let newState := { state with
      explore := es
      currentPath := targetPath
      appliedRules := appliedRules
      selectedGoalIdx := selectedGoalIdx
      frContradiction := frConflict
    }
    (newState, true)
  | none =>
    -- Find longest cached prefix
    let (startPath, startEs) := state.cache.longestPrefix targetPath |>.getD ([], initEs)
    let remainingPath := targetPath.drop startPath.length

    -- Replay from the cached prefix, tracking Fr conflicts
    let rec replay (es : ExploreState) (path : List String) (currentPath : List String) (cache : PathCache)
        : NavResult :=
      match path with
      | [] => .success es currentPath cache none
      | step :: rest =>
        let (ruleName, goalIdx) := parsePathStep step
        let actualGoalIdx := if goalIdx < es.state.goals.length then goalIdx else 0
        match es.state.goals[actualGoalIdx]? with
        | none => .failure
        | some goal =>
          let existingFr := es.state.frClaims
          let ruleIndex := es.history.length
          let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
          match apps.find? (·.ruleName == ruleName) with
          | none => .failure
          | some app =>
            match app.frConflict with
            | some conflictInfo =>
              match applyProtocolSourceByNameToGoal es ruleName goalIdx with
              | none => .failure
              | some (newEs, _) =>
                let newPath := currentPath ++ [step]
                let newCache := cache.set newPath newEs
                .success newEs newPath newCache (some conflictInfo)
            | none =>
              match applyProtocolSourceByNameToGoal es ruleName goalIdx with
              | none => .failure
              | some (newEs, _) =>
                let newPath := currentPath ++ [step]
                let newCache := cache.set newPath newEs
                replay newEs rest newPath newCache

    match replay startEs remainingPath startPath state.cache with
    | .failure =>
      (state, false)
    | .success finalEs finalPath finalCache frConflict =>
      let appliedRules := buildAppliedRulesWithSubst initEs finalPath (some finalEs.state.subst)
      let newState := { state with
        explore := finalEs
        currentPath := finalPath
        cache := finalCache
        appliedRules := appliedRules
        selectedGoalIdx := selectedGoalIdx
        frContradiction := frConflict
      }
      (newState, true)

/-- Generate choices JSON with path info, including all goals for goal picker.
    If frContradiction is set, includes a contradiction field in the response. -/
def choicesToJsonWithPath (es : ExploreState) (path : List String) (selectedGoalIdx : Nat := 0)
    (frContradiction : Option FrConflictInfo := none) : String :=
  let pathStr := "/".intercalate path
  let nl := "\n"
  -- Generate JSON for all goals (for goal picker UI)
  let allGoalsJson := es.state.goals.mapIdx fun i g =>
    let content := prettyGoalContent g.content es.state.subst
    let selected := if i == selectedGoalIdx then "true" else "false"
    s!"    \{\"index\": {i}, \"id\": {g.id}, \"content\": \"{escapeJson content}\", \"selected\": {selected}}"
  let allGoalsStr := (",\n").intercalate allGoalsJson
  -- Generate contradiction JSON if present
  let contradictionJson := match frContradiction with
    | some info =>
      let termStr := prettyTerm info.term es.state.subst
      -- Distinguish between Fr linearity violation and fresh-vs-const conflict
      let conflictType := if info.conflictingRule == "pub" then "freshConstConflict" else "frLinearityViolation"
      s!", \"contradiction\": \{\"type\": \"{conflictType}\", \"term\": \"{escapeJson termStr}\", \"originalRule\": \"{escapeJson info.originalClaim.ruleName}\", \"originalDepth\": {info.originalClaim.depth}, \"conflictDepth\": {info.conflictDepth}, \"conflictingRule\": \"{escapeJson info.conflictingRule}\"}"
    | none => ""
  match es.state.goals with
  | [] =>
    "{\"status\": \"complete\", \"path\": \"" ++ escapeJson pathStr ++ "\"" ++ contradictionJson ++ ", \"message\": \"No more goals - proof complete\"}"
  | _ =>
    -- Get the selected goal (or first if invalid index)
    let goalIdx := if selectedGoalIdx < es.state.goals.length then selectedGoalIdx else 0
    match es.state.goals[goalIdx]? with
    | none => "{\"status\": \"error\", \"message\": \"Invalid goal index\"}"
    | some goal =>
      let goalStr := prettyGoalContent goal.content es.state.subst
      let existingFr := es.state.frClaims
      let ruleIndex := es.history.length
      let apps := getProtocolSources goal.content es.state.subst es.ctx.nextMeta existingFr ruleIndex
      if apps.isEmpty then
        "{\"status\": \"ok\", \"path\": \"" ++ escapeJson pathStr ++
        "\", \"goal\": \"" ++ escapeJson goalStr ++
        "\", \"goalId\": " ++ toString goal.id ++
        ", \"selectedGoalIdx\": " ++ toString goalIdx ++
        ", \"allGoals\": [" ++ nl ++ allGoalsStr ++ nl ++ "  ]" ++
        contradictionJson ++
        ", \"choices\": [], \"message\": \"No sources available\"}"
      else
        let appsJson := apps.mapIdx fun i app =>
          let newGoalsStr := app.newGoals.map (prettyGoalContent · es.state.subst) |> ", ".intercalate
          -- Include @goalIdx suffix in rule name when not goal 0
          let ruleWithGoal := if goalIdx == 0 then app.ruleName else s!"{app.ruleName}@{goalIdx}"
          "  {\"index\": " ++ toString i ++ ", \"rule\": \"" ++ escapeJson ruleWithGoal ++ "\", \"newGoals\": \"" ++ escapeJson newGoalsStr ++ "\"}"
        let appsStr := (",\n").intercalate appsJson
        "{\"status\": \"ok\", \"path\": \"" ++ escapeJson pathStr ++
        "\", \"goal\": \"" ++ escapeJson goalStr ++
        "\", \"goalId\": " ++ toString goal.id ++
        ", \"selectedGoalIdx\": " ++ toString goalIdx ++
        ", \"allGoals\": [" ++ nl ++ allGoalsStr ++ nl ++ "  ]" ++
        contradictionJson ++
        ", \"choices\": [" ++ nl ++ appsStr ++ nl ++ "]}"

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
      (ReplState.initForLemma state.lemmaName, "{\"status\": \"ok\", \"message\": \"Initialized\"}")

    | ["init", lem] =>
      (ReplState.initForLemma lem, "{\"status\": \"ok\", \"message\": \"Initialized with " ++ lem ++ "\"}")

    | ["choices"] =>
      (state, choicesToJsonWithPath state.explore state.currentPath state.selectedGoalIdx state.frContradiction)

    | ["apply", idxStr] =>
      match idxStr.toNat? with
      | some idx =>
        match state.explore.state.goals with
        | goal :: _ =>
          let existingFr := state.explore.state.frClaims
          let ruleIndex := state.explore.history.length
          let apps := getProtocolSources goal.content state.explore.state.subst state.explore.ctx.nextMeta existingFr ruleIndex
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
              -- Build the applied rule (baseVar is the nextMeta BEFORE applying the rule)
              let newAppliedRule := mkAppliedRule state.appliedRules.length ruleName goal app state.explore.state.subst createdByRuleId premiseIndex state.explore.ctx.nextMeta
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
        let existingFr := state.explore.state.frClaims
        let ruleIndex := state.explore.history.length
        let apps := getProtocolSources goal.content state.explore.state.subst state.explore.ctx.nextMeta existingFr ruleIndex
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
            -- Build the applied rule (baseVar is the nextMeta BEFORE applying the rule)
            let newAppliedRule := mkAppliedRule state.appliedRules.length ruleName goal app state.explore.state.subst createdByRuleId premiseIndex state.explore.ctx.nextMeta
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
        (newState, choicesToJsonWithPath newState.explore newState.currentPath newState.selectedGoalIdx newState.frContradiction)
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
      let dot := generateTamarinDOT state.appliedRules state.explore state.currentPath state.selectedGoalIdx state.frContradiction
      (state, "{\"status\": \"ok\", \"path\": \"" ++ escapeJson ("/".intercalate state.currentPath) ++ "\", \"dot\": \"" ++ escapeJson dot ++ "\"}")

    | ["state"] =>
      (state, stateToJson state.explore)

    | ["goal", idxStr] =>
      -- Select a goal by index and update selected goal in state
      match idxStr.toNat? with
      | some idx =>
        if idx < state.explore.state.goals.length then
          let newState := { state with selectedGoalIdx := idx }
          (newState, choicesToJsonWithPath state.explore state.currentPath idx state.frContradiction)
        else
          (state, "{\"status\": \"error\", \"message\": \"Invalid goal index: " ++ idxStr ++ "\"}")
      | none =>
        (state, "{\"status\": \"error\", \"message\": \"Invalid goal index: " ++ idxStr ++ "\"}")

    | ["subst"] =>
      -- Debug: dump the current substitution bindings
      let bindings := state.explore.state.subst.bindings.map fun (n, t) =>
        s!"{n}: {prettyTerm t Subst.empty}"
      let json := "{\"status\": \"ok\", \"bindings\": [" ++
        "\"".intercalate (bindings.intersperse "\", \"") ++ "\"]}"
      (state, json)

    | ["lean"] =>
      -- Run full backward search and return BackwardProofTree.toLean
      let initialState := match state.lemmaName with
        | "running_fresh" => runningFreshInitialState
        | "agreement_a" => setupAgreementA_Auto
        | "agreement_b" => setupAgreementB_Auto
        | _ => setupNonceSecrecyAuto
      let fuel := 50
      let leanExpr := match backwardSearch minimalPSKConfig initialState fuel (showPartial := true) with
        | some tree => tree.toLean
        | none => "-- Search returned no tree"
      (state, "{\"status\": \"ok\", \"lean\": \"" ++ escapeJson leanExpr ++ "\"}")

    | ["reset"] =>
      (ReplState.initForLemma state.lemmaName, "{\"status\": \"ok\", \"message\": \"Reset to initial state\"}")

    | ["reset", lem] =>
      (ReplState.initForLemma lem, "{\"status\": \"ok\", \"message\": \"Reset with " ++ lem ++ "\"}")

    | _ =>
      (state, "{\"status\": \"error\", \"message\": \"Unknown command: " ++ cmd ++ "\"}")

def main (args : List String) : IO Unit := do
  let lem := args.head?.getD "secrecy"
  IO.println s!"BackwardSearch REPL ({lem})"
  IO.println "Commands: init [lemma], choices, apply <n>, apply_name <rule>, path <a/b/c>, back, dot, state, reset [lemma], quit"
  replLoop (ReplState.initForLemma lem)
