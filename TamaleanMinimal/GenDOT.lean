import TamaleanMinimal.BackwardSolverExample

/-
CLI entry point: generate DOT or HTML tree for PSK secrecy proof.
Usage: lake env lean --run TamaleanMinimal/GenDOT.lean [fuel] [style] [path]

Arguments:
  fuel   - Search depth (default: 50)
  style  - "tree" for goal-centric tree view (default)
           "tamarin" for Tamarin-style constraint system view
           "html" for HTML tree with clickable links
           "repl" for interactive REPL mode with caching
  path   - Slash-separated rule names for tamarin style (e.g., "b2Send/r1Receive")
           Using Tamarin's naming convention where path is like a directory structure.
           The path determines how deep to show - no separate depth parameter needed.
-/

/-- Check if newPath extends cachedPath (i.e., cachedPath is a prefix of newPath) -/
def isExtensionOf (cachedPath newPath : List String) : Bool :=
  cachedPath.length ≤ newPath.length &&
  (cachedPath.zip newPath).all fun (a, b) => a == b

/-- Get the additional steps needed to extend cachedPath to newPath -/
def getExtension (cachedPath newPath : List String) : List String :=
  newPath.drop cachedPath.length

/-- Generate DOT using cached state if possible -/
def generateWithCache (cache : Option PathSearchResult) (path : List String)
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
      let result := followPath minimalPSKConfig setupNonceSecrecyAuto path
      let apps := pathSearchResultToApps result minimalPSKRules
      let currentGoalStr := result.currentGoal.map prettyGoal
      let dot := buildTamarinDOT apps result.contradiction result.availableRules path currentGoalStr
      (result, dot)
  | none =>
    -- No cache - fresh computation
    let result := followPath minimalPSKConfig setupNonceSecrecyAuto path
    let apps := pathSearchResultToApps result minimalPSKRules
    let currentGoalStr := result.currentGoal.map prettyGoal
    let dot := buildTamarinDOT apps result.contradiction result.availableRules path currentGoalStr
    (result, dot)

/-- REPL mode: read paths from stdin, output DOT, cache state for incremental updates -/
partial def replLoop (cache : Option PathSearchResult) : IO Unit := do
  IO.println "READY"  -- Signal that we're ready for input
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let line := line.trim
  if line.isEmpty || line == "quit" || line == "exit" then
    return
  let path := if line == "reset" then []
    else line.splitOn "/" |>.filter (· != "")
  let (newCache, dot) := generateWithCache cache path
  IO.println dot
  IO.println "---END---"
  replLoop (some newCache)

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

  -- Parse path as slash-separated rule names (Tamarin-style directory structure)
  let branchPath := if pathStr.isEmpty then []
    else pathStr.splitOn "/" |>.filter (· != "")

  if style == "repl" then
    IO.println "REPL mode: enter paths (e.g., 'b2Send/r1Receive'), 'reset' to clear, 'quit' to exit"
    IO.println "Cache enabled for incremental path extension"
    replLoop none
  else
    let output := if style == "tamarin" then
      generatePskSecrecyTamarinDOTByName fuel branchPath
    else if style == "html" then
      generatePskSecrecyHTMLTree fuel
    else
      generatePskSecrecyDOT fuel
    IO.println output
