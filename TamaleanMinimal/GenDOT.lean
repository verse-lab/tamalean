import TamaleanMinimal.BackwardSolverExample

/-
CLI entry point: generate DOT or HTML tree for backward search proofs.
Usage: lake env lean --run TamaleanMinimal/GenDOT.lean [fuel] [style] [path] [lemma]

Arguments:
  fuel   - Search depth (default: 50)
  style  - "tree" for goal-centric tree view (default)
           "tamarin" for Tamarin-style constraint system view
           "html" for HTML tree with clickable links
           "repl" for interactive REPL mode with caching
  path   - Slash-separated rule names for tamarin style (e.g., "b2Send/r1Receive")
           Using Tamarin's naming convention where path is like a directory structure.
           The path determines how deep to show - no separate depth parameter needed.
  lemma  - Which lemma to visualize (default: "secrecy")
           "secrecy" for nonce secrecy
           "running_fresh" for running_implies_fresh
           "agreement_a" for noninjective agreement A
           "agreement_b" for noninjective agreement B
-/

/-- Get the initial state for a given lemma name -/
def getInitialState (lemma_name : String) : _root_.BackwardState :=
  match lemma_name with
  | "running_fresh" => runningFreshInitialState
  | "agreement_a" => setupAgreementA_Auto
  | "agreement_b" => setupAgreementB_Auto
  | _ => setupNonceSecrecyAuto  -- default: secrecy

/-- Check if newPath extends cachedPath (i.e., cachedPath is a prefix of newPath) -/
def isExtensionOf (cachedPath newPath : List String) : Bool :=
  cachedPath.length ≤ newPath.length &&
  (cachedPath.zip newPath).all fun (a, b) => a == b

/-- Get the additional steps needed to extend cachedPath to newPath -/
def getExtension (cachedPath newPath : List String) : List String :=
  newPath.drop cachedPath.length

/-- Generate DOT using cached state if possible -/
def generateWithCache (cache : Option PathSearchResult) (path : List String)
    (initialState : _root_.BackwardState)
    : PathSearchResult × String :=
  match cache with
  | some cached =>
    if isExtensionOf cached.followedPath path then
      -- Can use cache! Only apply the new steps
      let extension := getExtension cached.followedPath path
      if extension.isEmpty then
        -- Same path - just regenerate DOT from cached result
        let apps := pathSearchResultToApps cached minimalPSKRules
        let currentGoalStr := cached.currentGoal.map prettyGoal
        let dot := buildTamarinDOT apps cached.contradiction cached.availableRules path currentGoalStr
        (cached, dot)
      else
        -- Extend from cached state
        let newResult := followPathFrom minimalPSKConfig cached extension
        let apps := pathSearchResultToApps newResult minimalPSKRules
        let currentGoalStr := newResult.currentGoal.map prettyGoal
        let dot := buildTamarinDOT apps newResult.contradiction newResult.availableRules path currentGoalStr
        (newResult, dot)
    else
      -- Path diverges - need fresh computation
      let result := followPath minimalPSKConfig initialState path
      let apps := pathSearchResultToApps result minimalPSKRules
      let currentGoalStr := result.currentGoal.map prettyGoal
      let dot := buildTamarinDOT apps result.contradiction result.availableRules path currentGoalStr
      (result, dot)
  | none =>
    -- No cache - fresh computation
    let result := followPath minimalPSKConfig initialState path
    let apps := pathSearchResultToApps result minimalPSKRules
    let currentGoalStr := result.currentGoal.map prettyGoal
    let dot := buildTamarinDOT apps result.contradiction result.availableRules path currentGoalStr
    (result, dot)

/-- REPL mode: read paths from stdin, output DOT, cache state for incremental updates -/
partial def replLoop (cache : Option PathSearchResult) (initialState : _root_.BackwardState) : IO Unit := do
  IO.println "READY"  -- Signal that we're ready for input
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let line := line.trim
  if line.isEmpty || line == "quit" || line == "exit" then
    return
  let path := if line == "reset" then []
    else line.splitOn "/" |>.filter (· != "")
  let (newCache, dot) := generateWithCache cache path initialState
  IO.println dot
  IO.println "---END---"
  replLoop (some newCache) initialState

def main (args : List String) : IO Unit := do
  let fuel := match args.head? with
    | some s => s.toNat?.getD 50
    | none => 50
  let style := match args.tail.head? with
    | some s => s
    | none => "tree"
  let pathStr := match args.tail.tail.head? with
    | some s => s
    | none => ""
  let lemma_name := match args.tail.tail.tail.head? with
    | some s => s
    | none => "secrecy"

  let initialState := getInitialState lemma_name

  -- Parse path as slash-separated rule names (Tamarin-style directory structure)
  let branchPath := if pathStr.isEmpty then []
    else pathStr.splitOn "/" |>.filter (· != "")

  if style == "repl" then
    IO.println s!"REPL mode ({lemma_name}): enter paths (e.g., 'b2Send/r1Receive'), 'reset' to clear, 'quit' to exit"
    IO.println "Cache enabled for incremental path extension"
    replLoop none initialState
  else
    let output := if style == "tamarin" then
      let result := followPath minimalPSKConfig initialState branchPath
      let apps := pathSearchResultToApps result minimalPSKRules
      let currentGoalStr := result.currentGoal.map prettyGoal
      let invSubst := invertSubst result.cs.subst
      let normalizedContradiction := result.contradiction.map (normalizeContradiction · invSubst)
      let dot := buildTamarinDOT apps normalizedContradiction result.availableRules branchPath currentGoalStr
      -- Also generate the full proof tree Lean expression and append after separator
      let leanExpr := match backwardSearch minimalPSKConfig initialState fuel (showPartial := true) with
        | some tree => tree.toLean
        | none => "-- Search returned no tree"
      dot ++ "\n===LEAN===\n" ++ leanExpr
    else if style == "html" then
      match backwardSearch minimalPSKConfig initialState fuel (showPartial := true) with
      | some tree => tree.toHTMLTree "/graph" fuel
      | none => "<div class=\"error\">No goals to process</div>"
    else if style == "lean" then
      match backwardSearch minimalPSKConfig initialState fuel (showPartial := true) with
      | some tree => tree.toLean
      | none => "-- Search returned no tree"
    else
      match backwardSearch minimalPSKConfig initialState fuel (showPartial := true) with
      | some tree => tree.toDOT
      | none => "digraph G { n0 [label=\"No goals to process\"]; }"
    IO.println output
