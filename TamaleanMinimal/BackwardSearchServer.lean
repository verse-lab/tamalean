import TamaleanMinimal.BackwardSolver

/-!
# Backward Search Server Interface

Provides a REPL interface for the intrinsic backward search system.
Maintains state between requests for interactive exploration via the
web-based proof explorer UI.

Supports path-based navigation with state caching for efficient subtree switching,
DOT visualization of proof trees, and Lean code generation for validated proofs.

## Usage

    lake env lean --run TamaleanMinimal/BackwardSearchServer.lean

## Commands

    init                           - Initialize with running_implies_fresh goal
    choices                        - Show available choices for current goal
    step <goalIdx> <sourceIdx>     - Apply source at given indices
    back                           - Undo last step
    lean                           - Generate replayable Lean proof code
    path <g0/s0/g1/s1/...>        - Navigate to path (alternating goalIdx/sourceIdx)
    goal <idx>                     - Select goal by index
    dot                            - Get DOT visualization
    reset                          - Reset to initial state
    quit/exit                      - Exit
-/

-- ============================================================================
-- Utility Functions
-- ============================================================================

def escapeJson (s : String) : String :=
  s.replace "\\" "\\\\"
    |>.replace "\"" "\\\""
    |>.replace "\n" "\\n"
    |>.replace "\r" "\\r"
    |>.replace "\t" "\\t"

def escapeHTML (s : String) : String :=
  s.replace "&" "&amp;"
    |>.replace "<" "&lt;"
    |>.replace ">" "&gt;"
    |>.replace "\"" "&quot;"

-- ============================================================================
-- Intrinsic REPL State
-- ============================================================================

/-- One step in the backward search history -/
structure StepEntry where
  goalIdx : Nat
  sourceIdx : Nat
  sourceName : String
  previousState : @BackwardSearchState MinimalProtocol

/-- State for the backward search REPL -/
structure SearchReplState where
  currentState : @BackwardSearchState MinimalProtocol
  stepHistory : List StepEntry := []
  selectedGoalIdx : Nat := 0

/-- A registered Tamarin-style lemma for interactive backward search. -/
structure TamarinLemma where
  name : String
  description : String
  initState : @BackwardSearchState MinimalProtocol
  varNames : List (Term × String) := []  -- display mapping: (Term.Fresh 0, "I"), ...

/-- Display a TermVar using variable name mappings. -/
def TermVar.describeWith (varNames : List (Term × String)) : TermVar → String
  | .concrete t => (varNames.find? (·.1 == t)).map (·.2) |>.getD (toString t)
  | .metaVar id => s!"?t{id.val}"
  | .skolem name _ => name

-- ============================================================================
-- JSON Generation
-- ============================================================================

/-- Try to perform a step on the given goal, trying factGoal resolution first,
    then actionGoal resolution. Returns the list of successor states. -/
private def tryPerformStep (s : @BackwardSearchState MinimalProtocol) (goalIdx : Nat)
    : Option (List (@BackwardSearchState MinimalProtocol)) :=
  match performStep s goalIdx minimalPSKFseLookup with
  | some step => some step.successors
  | none => performActionStep s goalIdx minimalPSKAfseLookup

/-- Get the source name for a step at the given goal and source index. -/
private def getSourceNameAt (s : @BackwardSearchState MinimalProtocol) (goalIdx sourceIdx : Nat)
    : String :=
  match s.goals[goalIdx]? with
  | some (.factGoal f _) =>
    match minimalPSKFseLookup f with
    | some fse => (fse.sources[sourceIdx]?.map (·.name)).getD "unknown"
    | none => "unknown"
  | some (.actionGoal afp _) =>
    match minimalPSKAfseLookup afp with
    | some afse => (afse.sources[sourceIdx]?.map (·.name)).getD "unknown"
    | none => "unknown"
  | _ => "unknown"

/-- Describe a goal for JSON output -/
def goalToJson (goal : @BackwardSearchGoal MinimalProtocol) (idx : Nat) : String :=
  let desc := escapeJson (@BackwardSearchGoal.describe MinimalProtocol goal)
  let typ := match goal with
    | BackwardSearchGoal.factGoal _ (.concrete _) => "factGoal"
    | BackwardSearchGoal.factGoal _ (.skolem _ _) => "factGoal"
    | BackwardSearchGoal.factGoal _ (.metaIdx _) => "factGoal_meta"
    | BackwardSearchGoal.actionGoal _ _ => "actionGoal"
    | BackwardSearchGoal.custom _ _ => "custom"
  let indexInfo := match goal with
    | BackwardSearchGoal.factGoal _ iv => s!", \"indexVar\": \"{escapeJson iv.describe}\""
    | BackwardSearchGoal.actionGoal _ iv => s!", \"indexVar\": \"{escapeJson iv.describe}\""
    | _ => ""
  let hasFSE := match goal with
    | BackwardSearchGoal.factGoal f _ => (minimalPSKFseLookup f).isSome
    | BackwardSearchGoal.actionGoal _ _ => true
    | BackwardSearchGoal.custom _ _ => false
  let sourcesJson := match goal with
    | BackwardSearchGoal.factGoal f _ =>
      match minimalPSKFseLookup f with
      | some fse =>
        let srcs := fse.sources.mapIdx fun i (src : @FactSource MinimalProtocol) =>
          s!"\{\"index\": {i}, \"name\": \"{escapeJson src.name}\"}"
        "[" ++ ", ".intercalate srcs ++ "]"
      | none => "[]"
    | BackwardSearchGoal.actionGoal afp _ =>
      match minimalPSKAfseLookup afp with
      | some afse =>
        let srcs := afse.sources.mapIdx fun i (src : @ActionFactSource MinimalProtocol) =>
          s!"\{\"index\": {i}, \"name\": \"{escapeJson src.name}\"}"
        "[" ++ ", ".intercalate srcs ++ "]"
      | none => "[]"
    | BackwardSearchGoal.custom _ _ => "[]"
  s!"\{\"index\": {idx}, \"description\": \"{desc}\", \"type\": \"{typ}\"{indexInfo}, \"hasFSE\": {hasFSE}, \"sources\": {sourcesJson}}"

/-- Generate JSON for the current state -/
def stateToJson (ist : SearchReplState) : String :=
  let goals := ist.currentState.goals.mapIdx fun i g => goalToJson g i
  let goalsJson := "[" ++ ", ".intercalate goals ++ "]"
  let numSteps := ist.stepHistory.length
  let constraintsJson := ist.currentState.indexConstraints.map fun ic =>
    s!"\"{escapeJson (IndexConstraint.describe ic)}\""
  let constraintsStr := "[" ++ ", ".intercalate constraintsJson ++ "]"
  s!"\{\"status\": \"ok\", \"goals\": {goalsJson}, \"numSteps\": {numSteps}, \"indexConstraints\": {constraintsStr}}"

-- ============================================================================
-- DOT Visualization
-- ============================================================================

/-- Get the premises, actions, and conclusion description for a step entry by looking up the FSE. -/
private def getStepRuleInfo (entry : StepEntry)
    : List String × List String × String :=
  let conclusion := match entry.previousState.goals[entry.goalIdx]? with
    | some g => @BackwardSearchGoal.describe MinimalProtocol g
    | none => "unknown"
  match entry.previousState.goals[entry.goalIdx]? with
  | some (BackwardSearchGoal.factGoal f _) =>
    match minimalPSKFseLookup f with
    | some fse =>
      match fse.sources[entry.sourceIdx]? with
      | some src =>
        let premises := src.premises.map FactPattern.describe
        let actions := src.actionFacts.map ActionFactPattern.describe
        (premises, actions, conclusion)
      | none => ([], [], conclusion)
    | none => ([], [], conclusion)
  | some (BackwardSearchGoal.actionGoal afp _) =>
    match minimalPSKAfseLookup afp with
    | some afse =>
      match afse.sources[entry.sourceIdx]? with
      | some src =>
        let premises := src.premises.map FactPattern.describe
        let actions := src.actionFacts.map ActionFactPattern.describe
        (premises, actions, conclusion)
      | none => ([], [], conclusion)
    | none => ([], [], conclusion)
  | _ => ([], [], conclusion)

/-- Get the number of premises for a step (used for provenance tracking). -/
private def getStepPremiseCount (entry : StepEntry) : Nat :=
  match entry.previousState.goals[entry.goalIdx]? with
  | some (BackwardSearchGoal.factGoal f _) =>
    match minimalPSKFseLookup f with
    | some fse =>
      match fse.sources[entry.sourceIdx]? with
      | some src => src.premises.length
      | none => 0
    | none => 0
  | some (BackwardSearchGoal.actionGoal afp _) =>
    match minimalPSKAfseLookup afp with
    | some afse =>
      match afse.sources[entry.sourceIdx]? with
      | some src => src.premises.length
      | none => 0
    | none => 0
  | _ => 0

/-- Generate DOT visualization for backward search state.
    Shows Tamarin-style rule boxes with premises/actions/conclusions and
    edges connecting conclusions to the premises they feed.
    The origin box shows the lemma's initial goals. -/
def searchToDot (ist : SearchReplState) (lemmaName : String) : String :=
  let header := String.join [
    "digraph IntrinsicSearch {\n",
    "  rankdir=TB;\n",
    "  nodesep=0.5;\n",
    "  ranksep=0.7;\n",
    "  node [fontname=\"Helvetica\", fontsize=10];\n",
    "  edge [fontname=\"Helvetica\", fontsize=9];\n\n"
  ]
  -- Steps in chronological order
  let steps := ist.stepHistory.reverse
  -- Initial goal count
  let initialGoalCount := match steps.head? with
    | some entry => entry.previousState.goals.length
    | none => ist.currentState.goals.length
  -- Build origin box from initial goals
  let describeGoalAtI : @BackwardSearchGoal MinimalProtocol → String
    | .factGoal fp _ => s!"{FactPattern.describe fp} at i"
    | .actionGoal afp _ => s!"{ActionFactPattern.describe afp} at i"
    | .custom desc _ => desc
  let initialGoalDescs := match steps.head? with
    | some entry => entry.previousState.goals.map describeGoalAtI
    | none => ist.currentState.goals.map describeGoalAtI
  let originPremCells := if initialGoalDescs.isEmpty then "<TD>&nbsp;</TD>"
    else initialGoalDescs.mapIdx (fun i desc =>
      s!"<TD PORT=\"p{i}\">{escapeHTML desc}</TD>") |> "".intercalate
  let originMaxCols := max initialGoalDescs.length 1
  let originRuleCell := s!"<TD COLSPAN=\"{originMaxCols}\">{escapeHTML lemmaName}</TD>"
  let originTable := String.join [
    "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"#90EE90\">",
    "<TR>", originPremCells, "</TR>",
    "<TR>", originRuleCell, "</TR>",
    "</TABLE>"
  ]
  let originNode := s!"  rule_origin [shape=none, label=<{originTable}>];\n\n"
  -- Sentinel value for origin provenance (never a valid step index)
  let ORIGIN := steps.length
  -- Track provenance: initial goals point to origin
  let initProvenance : List (Option (Nat × Nat)) :=
    (List.range initialGoalCount).map (fun i => some (ORIGIN, i))
  -- Process steps: build rule nodes, compute provenance, collect edges
  let (ruleNodesStr, edgesStr, _, _) := steps.foldl (init := ("", "", initProvenance, 0))
    fun (nodesAcc, edgesAcc, provenance, stepIdx) entry =>
      let (premises, actions, conclusion) := getStepRuleInfo entry
      let premCount := getStepPremiseCount entry
      -- Build HTML table for this rule (Tamarin-style)
      let premisesCells := if premises.isEmpty then "<TD>&nbsp;</TD>"
        else premises.mapIdx (fun i p =>
          s!"<TD PORT=\"p{i}\">{escapeHTML p}</TD>") |> "".intercalate
      let maxCols := max (if premises.isEmpty then 1 else premises.length) 1
      let actionsStr := if actions.isEmpty then ""
        else "[" ++ ", ".intercalate (actions.map escapeHTML) ++ "]"
      let ruleCell := s!"<TD COLSPAN=\"{maxCols}\">#i{stepIdx}: {escapeHTML entry.sourceName}{actionsStr}</TD>"
      let conclusionCells := s!"<TD PORT=\"c0\" COLSPAN=\"{maxCols}\">{escapeHTML conclusion}</TD>"
      let table := String.join [
        "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"#90EE90\">",
        "<TR>", premisesCells, "</TR>",
        "<TR>", ruleCell, "</TR>",
        "<TR>", conclusionCells, "</TR>",
        "</TABLE>"
      ]
      let nodeStr := s!"  rule_{stepIdx} [shape=none, label=<{table}>];\n"
      -- Compute edge: conclusion connects to the parent's premise port
      let goalProv := provenance[entry.goalIdx]?  |>.join
      let edgeStr := match goalProv with
        | some (parentStep, premIdx) =>
          if parentStep == ORIGIN then
            s!"  rule_{stepIdx}:c0 -> rule_origin:p{premIdx};\n"
          else
            s!"  rule_{stepIdx}:c0 -> rule_{parentStep}:p{premIdx};\n"
        | none => ""
      -- Update provenance: new premises at front, then surviving goals with resolved removed
      let newPremProv : List (Option (Nat × Nat)) :=
        (List.range premCount).map (fun i => some (stepIdx, i))
      let surviving := provenance.eraseIdx entry.goalIdx
      let newProvenance := newPremProv ++ surviving
      (nodesAcc ++ nodeStr, edgesAcc ++ edgeStr, newProvenance, stepIdx + 1)
  let footer := "}\n"
  header ++ originNode ++ ruleNodesStr ++ edgesStr ++ footer

-- ============================================================================
-- Path Navigation JSON
-- ============================================================================

def runningImpliesFreshSpecificLemma: TamarinLemma := {
  name := "running_implies_fresh_specific",
  description := "∀ I R n #i. Running('R','I',⟨⟨I,R⟩,n⟩) @ #i ==> ∃ #j. Fresh(n) @ #j",
  initState := @BackwardSearchState.mk MinimalProtocol
    (fun dt _tv =>
      (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh (Term.Fresh 2)) j) ∧
        @detailedAtIdx MinimalProtocol dt
        (ActionFact.Running (Term.Const "R") (Term.Const "I")
        (Term.Pair (Term.Pair (Term.Fresh 0) (Term.Fresh 1)) (Term.Fresh 2))) 0)
    [.actionGoal
      (.Running (.concrete (Term.Const "R")) (.concrete (Term.Const "I"))
        (.concrete (Term.Pair (Term.Pair (Term.Fresh 0) (Term.Fresh 1)) (Term.Fresh 2))))
          (.skolem "i" 0)]
    []
    [.notExists (.Fresh (.concrete (Term.Fresh 2)))] ⟨0⟩ ⟨0⟩,
  varNames := [(Term.Fresh 0, "I"), (Term.Fresh 1, "R"), (Term.Fresh 2, "n")]
}

def runningImpliesFreshLemma: TamarinLemma := {
  name := "running_implies_fresh",
  description := "∀ S1 S2 I R n #i. Running(S1, S2, ⟨⟨I,R⟩,n⟩) @ #i ==> ∃ #j. Fresh(n) @ #j",
  initState := @BackwardSearchState.mk MinimalProtocol
    (fun dt tv =>
      (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh (Term.Fresh 2)) j) ∧
        @detailedAtIdx MinimalProtocol dt
        (ActionFact.Running (tv ⟨0⟩) (tv ⟨1⟩)
        (Term.Pair (Term.Pair (Term.Fresh 0) (Term.Fresh 1)) (Term.Fresh 2))) 0)
    [.actionGoal
      (.Running (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)
        (.concrete (Term.Pair (Term.Pair (Term.Fresh 0) (Term.Fresh 1)) (Term.Fresh 2))))
          (.skolem "i" 0)]
    []
    [.notExists (.Fresh (.concrete (Term.Fresh 2)))] ⟨0⟩ ⟨2⟩,
  varNames := [(Term.Fresh 0, "I"), (Term.Fresh 1, "R"), (Term.Fresh 2, "n")]
}

def nonceSecrecyLemma : TamarinLemma := {
  name := "nonce_secrecy",
  description := "∀ A B s #i. Secret(A, B, s) @ #i ==> ((¬(∃ #j. K(s) @ #j)) ∨ (∃ X #r. Reveal(X) @ #r ∧ Honest(X) @ #i))",
  initState := @BackwardSearchState.mk MinimalProtocol
    (fun dt _tv =>
      (¬∃ X r,
        @detailedAtIdx MinimalProtocol dt (ActionFact.Reveal X) r ∧
        @detailedAtIdx MinimalProtocol dt (ActionFact.Honest X) 0) ∧
      @detailedAtIdx MinimalProtocol dt
        (ActionFact.Secret (Term.Fresh 0) (Term.Fresh 1) (Term.Fresh 2)) 0)
    [.actionGoal
      (.Secret (.concrete (Term.Fresh 0)) (.concrete (Term.Fresh 1)) (.concrete (Term.Fresh 2)))
      (.skolem "i" 0)]
    []
    [.exists (.K (.concrete (Term.Fresh 2)))]
    ⟨0⟩ ⟨0⟩,
  varNames := [(Term.Fresh 0, "A"), (Term.Fresh 1, "B"), (Term.Fresh 2, "s")]
}

/-- The default set of lemmas available for backward search exploration. -/
def minimalPSKLemmaRegistry : List TamarinLemma :=
  [runningImpliesFreshSpecificLemma, runningImpliesFreshLemma, nonceSecrecyLemma]

/-- Find a lemma by name in the registry. -/
def findLemma (name : String) : Option TamarinLemma :=
  minimalPSKLemmaRegistry.find? (·.name == name)

/-- The default lemma (first in the registry). -/
def defaultLemma : TamarinLemma :=
  match minimalPSKLemmaRegistry with
  | l :: _ => l
  | [] => { name := "none", description := ""
            initState := @BackwardSearchState.mk MinimalProtocol (fun _ _ => True) [] [] [] ⟨0⟩ ⟨0⟩ }

/-- Generate the enhanced JSON response for path navigation.
    Includes allGoals, choices, path, selectedGoalIdx, goal, indexConstraints,
    property description, and DOT visualization. -/
def pathToJson (ist : SearchReplState) (path : String) (lem : TamarinLemma := defaultLemma) : String :=
  let selectedIdx := if ist.selectedGoalIdx < ist.currentState.goals.length
                     then ist.selectedGoalIdx else 0
  -- allGoals: all goals with selected flag
  let allGoalsJson := ist.currentState.goals.mapIdx fun i g =>
    let desc := escapeJson (@BackwardSearchGoal.describe MinimalProtocol g)
    let sel := if i == selectedIdx then "true" else "false"
    let typ := match g with
      | BackwardSearchGoal.factGoal _ (.concrete _) => "factGoal"
      | BackwardSearchGoal.factGoal _ (.skolem _ _) => "factGoal"
      | BackwardSearchGoal.factGoal _ (.metaIdx _) => "factGoal_meta"
      | BackwardSearchGoal.actionGoal _ _ => "actionGoal"
      | BackwardSearchGoal.custom _ _ => "custom"
    s!"\{\"index\": {i}, \"content\": \"{desc}\", \"selected\": {sel}, \"type\": \"{typ}\"}"
  let allGoalsStr := "[" ++ ", ".intercalate allGoalsJson ++ "]"
  -- goal: description of the selected goal
  let goalDesc := match ist.currentState.goals[selectedIdx]? with
    | some g => escapeJson (@BackwardSearchGoal.describe MinimalProtocol g)
    | none => "Complete"
  -- choices: FSE sources for the selected goal
  let choicesJson := match ist.currentState.goals[selectedIdx]? with
    | some (BackwardSearchGoal.factGoal f _) =>
      match minimalPSKFseLookup f with
      | some fse =>
        let srcs := fse.sources.mapIdx fun i (src : @FactSource MinimalProtocol) =>
          -- rule encodes 2 path segments: goalIdx/sourceIdx
          s!"\{\"index\": {i}, \"rule\": \"{selectedIdx}/{i}\", \"sourceName\": \"{escapeJson src.name}\"}"
        "[" ++ ", ".intercalate srcs ++ "]"
      | none => "[]"
    | some (BackwardSearchGoal.actionGoal afp _) =>
      match minimalPSKAfseLookup afp with
      | some afse =>
        let srcs := afse.sources.mapIdx fun i (src : @ActionFactSource MinimalProtocol) =>
          s!"\{\"index\": {i}, \"rule\": \"{selectedIdx}/{i}\", \"sourceName\": \"{escapeJson src.name}\"}"
        "[" ++ ", ".intercalate srcs ++ "]"
      | none => "[]"
    | _ => "[]"
  -- Index constraints + action constraints
  let indexConstraintsJson := ist.currentState.indexConstraints.map fun ic =>
    s!"\"{escapeJson (IndexConstraint.describe ic)}\""
  let actionConstraintsJson := ist.currentState.actionConstraints.map fun ac =>
    s!"\"{escapeJson (ActionExistenceConstraint.describe ac)}\""
  let constraintsStr := "[" ++ ", ".intercalate (indexConstraintsJson ++ actionConstraintsJson) ++ "]"
  -- Property description
  let propertyDesc := s!"{lem.name}: {lem.description}"
  -- DOT visualization
  let dot := searchToDot ist lem.name
  -- Build response
  if ist.currentState.hasActionContradiction then
    s!"\{\"status\": \"contradicted\", \"path\": \"{escapeJson path}\", \"allGoals\": {allGoalsStr}, \"choices\": [], \"indexConstraints\": {constraintsStr}, \"property\": \"{escapeJson propertyDesc}\", \"dot\": \"{escapeJson dot}\", \"message\": \"Constraint contradiction detected\"}"
  else if ist.currentState.goals.isEmpty then
    s!"\{\"status\": \"complete\", \"path\": \"{escapeJson path}\", \"allGoals\": [], \"choices\": [], \"indexConstraints\": {constraintsStr}, \"property\": \"{escapeJson propertyDesc}\", \"dot\": \"{escapeJson dot}\", \"message\": \"All goals resolved\"}"
  else
    s!"\{\"status\": \"ok\", \"path\": \"{escapeJson path}\", \"goal\": \"{goalDesc}\", \"selectedGoalIdx\": {selectedIdx}, \"allGoals\": {allGoalsStr}, \"choices\": {choicesJson}, \"indexConstraints\": {constraintsStr}, \"property\": \"{escapeJson propertyDesc}\", \"dot\": \"{escapeJson dot}\"}"

-- ============================================================================
-- Lean Code Generation
-- ============================================================================

/-- Generate replayable Lean code from step history.
    Produces a ProofReplay tree definition and a validateReplay call. -/
def searchToLean (ist : SearchReplState) : String :=
  let steps := ist.stepHistory.reverse
  -- Determine the leaf node
  let leaf := if ist.currentState.hasActionContradiction then
    ".contradiction"
  else if ist.currentState.goals.isEmpty then
    ".contradiction -- all goals resolved"
  else
    "sorry /- goals remaining -/"
  -- Build the ProofReplay tree from inside out using foldr
  -- Linear chain: .step goalIdx <| .step goalIdx <| ... <| .contradiction
  let indexed := List.zip steps (List.range steps.length)
  let tree := indexed.foldr (init := leaf) fun (entry, _) inner =>
    let goalDesc := match entry.previousState.goals[entry.goalIdx]? with
      | some g => @BackwardSearchGoal.describe MinimalProtocol g
      | none => "unknown"
    s!".step {entry.goalIdx} <| -- {goalDesc} → {entry.sourceName}\n  {inner}"
  let header := "-- Proof Replay for running_implies_fresh\n" ++
    "-- Generated from interactive backward search\n\n"
  let defn := s!"def myReplay : ProofReplay :=\n  {tree}\n\n"
  let thm := "-- Universal validity: works for all I, R, n, i\n" ++
    "theorem replay_valid (I R n : Term) (i : Nat) :\n" ++
    "    validateReplay (runningImpliesFreshState I R n i) minimalPSKFseLookup (runningImpliesFresh_wf I R n i) myReplay = true := by\n" ++
    "  rfl\n"
  header ++ defn ++ thm

-- ============================================================================
-- Path Replay
-- ============================================================================

/-- Replay a path from the initial state.
    Path encoding: alternating goalIdx/successorIdx segments.
    E.g., "1/0/0/0" = resolve goal 1 → successor 0, then resolve goal 0 → successor 0.
    Returns the final SearchReplState with the replayed history. -/
def replayPath (initState : @BackwardSearchState MinimalProtocol)
    (pathStr : String) : Option SearchReplState :=
  let segments := pathStr.splitOn "/" |>.filter (· != "")
  let segNats := segments.filterMap (·.toNat?)
  -- Must have the same number of valid segments
  if segNats.length != segments.length then none
  else
    -- Process pairs: (goalIdx, successorIdx)
    let rec go (remaining : List Nat) (ist : SearchReplState)
        : Option SearchReplState :=
      match remaining with
      | [] => some ist
      | [goalIdx] =>
        -- Odd segment: just select the goal, don't enter a successor
        some { ist with selectedGoalIdx := goalIdx }
      | goalIdx :: successorIdx :: rest =>
        match tryPerformStep ist.currentState goalIdx with
        | some succs =>
          match succs[successorIdx]? with
          | some succ =>
            let sourceName := getSourceNameAt ist.currentState goalIdx successorIdx
            let entry : StepEntry := {
              goalIdx := goalIdx
              sourceIdx := successorIdx
              sourceName := sourceName
              previousState := ist.currentState
            }
            let newIst : SearchReplState := {
              currentState := succ
              stepHistory := entry :: ist.stepHistory
              selectedGoalIdx := 0
            }
            go rest newIst
          | none => none
        | none => none
    go segNats { currentState := initState }

-- ============================================================================
-- REPL State
-- ============================================================================

structure ReplState where
  searchState : Option SearchReplState := none
  currentLemma : TamarinLemma := defaultLemma

-- ============================================================================
-- REPL Loop
-- ============================================================================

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
    let lem := state.currentLemma
    match words with
    | ["list"] =>
      -- Return available lemmas as JSON
      let lemmasJson := minimalPSKLemmaRegistry.map fun l =>
        s!"\{\"name\": \"{escapeJson l.name}\", \"description\": \"{escapeJson l.description}\"}"
      let currentName := escapeJson lem.name
      (state, s!"\{\"status\": \"ok\", \"lemmas\": [{", ".intercalate lemmasJson}], \"current\": \"{currentName}\"}")

    | ["init"] =>
      let ist : SearchReplState := { currentState := lem.initState }
      let newState := { state with searchState := some ist }
      (newState, stateToJson ist)

    | ["init", name] =>
      match findLemma name with
      | some l =>
        let ist : SearchReplState := { currentState := l.initState }
        let newState := { state with searchState := some ist, currentLemma := l }
        (newState, stateToJson ist)
      | none =>
        let names := minimalPSKLemmaRegistry.map (·.name)
        (state, s!"\{\"status\": \"error\", \"message\": \"Unknown lemma '{escapeJson name}'. Available: {names}\"}")

    | ["choices"] =>
      match state.searchState with
      | none => (state, "{\"status\": \"error\", \"message\": \"State not initialized. Use init first.\"}")
      | some ist => (state, stateToJson ist)

    | ["step", goalIdxStr, sourceIdxStr] =>
      match state.searchState with
      | none => (state, "{\"status\": \"error\", \"message\": \"State not initialized.\"}")
      | some ist =>
        match goalIdxStr.toNat?, sourceIdxStr.toNat? with
        | some goalIdx, some sourceIdx =>
          match tryPerformStep ist.currentState goalIdx with
          | some succs =>
            match succs[sourceIdx]? with
            | some succ =>
              let sourceName := getSourceNameAt ist.currentState goalIdx sourceIdx
              let entry : StepEntry := {
                goalIdx := goalIdx
                sourceIdx := sourceIdx
                sourceName := sourceName
                previousState := ist.currentState
              }
              let newIst : SearchReplState := {
                currentState := succ
                stepHistory := entry :: ist.stepHistory
              }
              let newState := { state with searchState := some newIst }
              (newState, stateToJson newIst)
            | none =>
              (state, s!"\{\"status\": \"error\", \"message\": \"Source index {sourceIdx} out of range\"}")
          | none =>
            (state, s!"\{\"status\": \"error\", \"message\": \"No sources available for goal {goalIdx}\"}")
        | _, _ =>
          (state, "{\"status\": \"error\", \"message\": \"Invalid arguments. Usage: step <goalIdx> <sourceIdx>\"}")

    | ["back"] =>
      match state.searchState with
      | none => (state, "{\"status\": \"error\", \"message\": \"State not initialized.\"}")
      | some ist =>
        match ist.stepHistory with
        | [] => (state, "{\"status\": \"error\", \"message\": \"No steps to undo.\"}")
        | entry :: rest =>
          let newIst : SearchReplState := {
            currentState := entry.previousState
            stepHistory := rest
          }
          let newState := { state with searchState := some newIst }
          (newState, stateToJson newIst)

    | ["lean"] =>
      match state.searchState with
      | none => (state, "{\"status\": \"error\", \"message\": \"State not initialized.\"}")
      | some ist =>
        let leanCode := searchToLean ist
        (state, "{\"status\": \"ok\", \"lean\": \"" ++ escapeJson leanCode ++ "\"}")

    | "path" :: pathParts =>
      -- Navigate to a path (alternating goalIdx/successorIdx segments)
      let pathStr := " ".intercalate pathParts
      let initState := lem.initState
      match replayPath initState pathStr with
      | some ist =>
        let newState := { state with searchState := some ist }
        (newState, pathToJson ist pathStr lem)
      | none =>
        -- Empty path: return initial state
        if pathStr.trim.isEmpty then
          let ist : SearchReplState := { currentState := initState }
          let newState := { state with searchState := some ist }
          (newState, pathToJson ist "" lem)
        else
          (state, s!"\{\"status\": \"error\", \"message\": \"Cannot navigate to path: {escapeJson pathStr}\"}")

    | ["goal", idxStr] =>
      -- Select a goal by index (updates selectedGoalIdx, returns new choices)
      match state.searchState with
      | none => (state, "{\"status\": \"error\", \"message\": \"State not initialized.\"}")
      | some ist =>
        match idxStr.toNat? with
        | some idx =>
          if idx < ist.currentState.goals.length then
            let newIst := { ist with selectedGoalIdx := idx }
            let newState := { state with searchState := some newIst }
            -- Reconstruct path from history
            let pathSegments := ist.stepHistory.reverse.map fun entry =>
              s!"{entry.goalIdx}/{entry.sourceIdx}"
            let pathStr := "/".intercalate pathSegments
            (newState, pathToJson newIst pathStr lem)
          else
            (state, s!"\{\"status\": \"error\", \"message\": \"Invalid goal index: {idx}\"}")
        | none =>
          (state, s!"\{\"status\": \"error\", \"message\": \"Invalid goal index: {escapeJson idxStr}\"}")

    | ["dot"] =>
      -- Generate DOT visualization
      match state.searchState with
      | none => (state, "{\"status\": \"error\", \"message\": \"State not initialized.\"}")
      | some ist =>
        let dot := searchToDot ist lem.name
        (state, "{\"status\": \"ok\", \"dot\": \"" ++ escapeJson dot ++ "\"}")

    | ["reset"] =>
      let ist : SearchReplState := { currentState := lem.initState }
      let newState := { state with searchState := some ist }
      (newState, stateToJson ist)

    | _ =>
      (state, "{\"status\": \"error\", \"message\": \"Unknown command: " ++ cmd ++ "\"}")

-- ============================================================================
-- Main Entry Point
-- ============================================================================

def main (_args : List String) : IO Unit := do
  let lem := defaultLemma
  IO.println s!"BackwardSearch REPL ({lem.name})"
  IO.println "Commands: list, init [name], choices, step <goalIdx> <sourceIdx>, back, lean, path <g/s/...>, goal <idx>, dot, reset, quit"
  replLoop {}
