/-
  Regression Tests for BackwardSearch Module

  Tests the new clean backward search implementation including:
  - Substitution operations (idempotence, occurs check)
  - Goal management (allocation, application)
  - Choice enumeration
  - Apply and back operations
  - DOT visualization generation
  - Integration with protocol sources
-/
import TamaleanMinimal.BackwardSearchServer

open BackwardSearch

-- ============================================================================
-- Test Utilities
-- ============================================================================

/-- Asserts a condition, printing failure message if false -/
def assertEq' [DecidableEq α] [ToString α] (name : String) (actual expected : α) : IO Bool := do
  if actual == expected then
    IO.println s!"✓ {name}"
    return true
  else
    IO.println s!"✗ {name}: expected {expected}, got {actual}"
    return false

def assertTrue' (name : String) (condition : Bool) : IO Bool := do
  if condition then
    IO.println s!"✓ {name}"
    return true
  else
    IO.println s!"✗ {name}: expected true, got false"
    return false

def assertFalse' (name : String) (condition : Bool) : IO Bool := do
  if !condition then
    IO.println s!"✓ {name}"
    return true
  else
    IO.println s!"✗ {name}: expected false, got true"
    return false

def assertSome' (name : String) (opt : Option α) : IO Bool := do
  match opt with
  | some _ =>
    IO.println s!"✓ {name}"
    return true
  | none =>
    IO.println s!"✗ {name}: expected Some, got None"
    return false

def assertNone' (name : String) (opt : Option α) : IO Bool := do
  match opt with
  | none =>
    IO.println s!"✓ {name}"
    return true
  | some _ =>
    IO.println s!"✗ {name}: expected None, got Some"
    return false

/-- Check if a string contains a substring -/
def containsSubstr (s : String) (sub : String) : Bool :=
  (s.splitOn sub).length >= 2

-- ============================================================================
-- Test: Substitution Idempotence
-- ============================================================================
-- The substitution should satisfy: σ.apply (σ.apply t) = σ.apply t

#eval! do
  IO.println "\n=== Test: Substitution Idempotence ==="
  IO.println "Applying a substitution twice should give the same result as once.\n"

  -- Test 1: Simple binding
  let σ1 := match Subst.empty.extend 0 (.const "a") with
    | some s => s
    | none => Subst.empty
  let t1 := SymTerm.metaVar 0
  let once1 := σ1.apply t1
  let twice1 := σ1.apply once1
  let test1 ← assertTrue' "Simple binding: σ(?0) = σ(σ(?0))" (once1 == twice1)

  -- Test 2: Chained binding ?0 → ?1, ?1 → c
  let σ2base := match Subst.empty.extend 1 (.const "b") with
    | some s => s
    | none => Subst.empty
  let σ2 := match σ2base.extend 0 (.metaVar 1) with
    | some s => s
    | none => σ2base
  let t2 := SymTerm.metaVar 0
  let once2 := σ2.apply t2
  let twice2 := σ2.apply once2
  let test2 ← assertTrue' "Chained binding: σ(?0) = σ(σ(?0)) where ?0→?1, ?1→b" (once2 == twice2)

  -- Test 3: Compound term
  let t3 := SymTerm.pair (.metaVar 0) (.metaVar 1)
  let once3 := σ2.apply t3
  let twice3 := σ2.apply once3
  let test3 ← assertTrue' "Compound term: σ(<?,?>) = σ(σ(<?,?>))" (once3 == twice3)

  -- Test 4: Nested structures
  let σ3 := match Subst.empty.extend 2 (.senc (.const "msg") (.const "key")) with
    | some s => s
    | none => Subst.empty
  let t4 := SymTerm.hash (.metaVar 2)
  let once4 := σ3.apply t4
  let twice4 := σ3.apply once4
  let test4 ← assertTrue' "Nested structure: σ(h(?2)) = σ(σ(h(?2)))" (once4 == twice4)

  let allPassed := test1 && test2 && test3 && test4
  IO.println s!"\nSubstitution idempotence tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Occurs Check
-- ============================================================================
-- The substitution should reject bindings that would create cycles

#eval! do
  IO.println "\n=== Test: Occurs Check ==="
  IO.println "Substitution should reject cyclic bindings.\n"

  -- Test 1: Direct self-reference ?0 → ?0
  let test1 ← assertNone' "Reject ?0 → ?0 (direct self-reference)"
    (Subst.empty.extend 0 (.metaVar 0))

  -- Test 2: Nested self-reference ?0 → <a, ?0>
  let test2 ← assertNone' "Reject ?0 → <a, ?0> (nested self-reference)"
    (Subst.empty.extend 0 (.pair (.const "a") (.metaVar 0)))

  -- Test 3: Deep nesting ?0 → senc(?0, k)
  let test3 ← assertNone' "Reject ?0 → senc(?0, k) (deep self-reference)"
    (Subst.empty.extend 0 (.senc (.metaVar 0) (.const "k")))

  -- Test 4: Valid binding should succeed
  let test4 ← assertSome' "Accept ?0 → ?1 (no cycle)"
    (Subst.empty.extend 0 (.metaVar 1))

  -- Test 5: Indirect cycle through existing bindings
  -- First bind ?1 → ?0, then try to bind ?0 → ?1
  let σ := match Subst.empty.extend 1 (.metaVar 0) with
    | some s => s
    | none => Subst.empty
  let test5 ← assertNone' "Reject indirect cycle: ?1 → ?0 then ?0 → ?1"
    (σ.extend 0 (.metaVar 1))

  let allPassed := test1 && test2 && test3 && test4 && test5
  IO.println s!"\nOccurs check tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Substitution Composition
-- ============================================================================
-- compose should correctly merge substitutions

#eval! do
  IO.println "\n=== Test: Substitution Composition ==="
  IO.println "Composing substitutions should merge bindings correctly.\n"

  -- Test 1: Composing with empty
  let σ1 := match Subst.empty.extend 0 (.const "a") with
    | some s => s
    | none => Subst.empty
  let composed1 := σ1.compose Subst.empty
  let test1 ← assertTrue' "Compose with empty preserves bindings"
    (composed1.isSome && (composed1.getD Subst.empty).apply (.metaVar 0) == SymTerm.const "a")

  -- Test 2: Non-overlapping bindings
  let σ2a := match Subst.empty.extend 0 (.const "a") with
    | some s => s
    | none => Subst.empty
  let σ2b := match Subst.empty.extend 1 (.const "b") with
    | some s => s
    | none => Subst.empty
  let composed2 := σ2a.compose σ2b
  let test2a ← assertTrue' "Non-overlapping: ?0 still maps to 'a'"
    (composed2.isSome && (composed2.getD Subst.empty).apply (.metaVar 0) == SymTerm.const "a")
  let test2b ← assertTrue' "Non-overlapping: ?1 now maps to 'b'"
    (composed2.isSome && (composed2.getD Subst.empty).apply (.metaVar 1) == SymTerm.const "b")

  -- Test 3: Overlapping should extend
  let σ3a := match Subst.empty.extend 0 (.metaVar 1) with
    | some s => s
    | none => Subst.empty
  let σ3b := match Subst.empty.extend 1 (.const "c") with
    | some s => s
    | none => Subst.empty
  let composed3 := σ3a.compose σ3b
  -- After composition, ?0 → ?1 and ?1 → c, so ?0 should resolve to c
  let test3 ← assertTrue' "Overlapping: ?0 → ?1, ?1 → c means ?0 → c"
    (composed3.isSome && (composed3.getD Subst.empty).apply (.metaVar 0) == SymTerm.const "c")

  let allPassed := test1 && test2a && test2b && test3
  IO.println s!"\nSubstitution composition tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: ExploreState Initialization
-- ============================================================================
-- ExploreState.init should properly set up initial state

#eval! do
  IO.println "\n=== Test: ExploreState Initialization ==="
  IO.println "Initial state should have goals but no history.\n"

  let initialGoal := GoalContent.action (.KU (.metaVar 0))
  let es := ExploreState.init [initialGoal]

  let test1 ← assertEq' "Initial state has 1 goal" es.state.goals.length 1
  let test2 ← assertEq' "Initial state has no history" es.history.length 0
  let test3 ← assertEq' "Initial state has no resolved goals" es.state.resolvedGoals.length 0
  let test4 ← assertEq' "Initial state has empty trace" es.state.trace.length 0

  -- Goal should have ID 0
  let goalId := match es.state.goals with
    | [g] => g.id
    | _ => 999
  let test5 ← assertEq' "First goal has ID 0" goalId 0

  let allPassed := test1 && test2 && test3 && test4 && test5
  IO.println s!"\nExploreState initialization tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Apply and Back Operations
-- ============================================================================
-- Apply should add history, back should restore previous state

#eval! do
  IO.println "\n=== Test: Apply and Back Operations ==="
  IO.println "Apply should push to history, back should pop.\n"

  -- Initialize with a KU goal (which has sources)
  let initialGoal := GoalContent.action (.KU (.metaVar 0))
  let es0 := ExploreState.init [initialGoal]

  -- Apply first choice (should be "pub" or similar)
  let es1Opt := es0.applyChoice 0
  let test1 ← assertSome' "Apply choice 0 should succeed" es1Opt
  let es1 := es1Opt.getD es0

  let test2 ← assertEq' "After apply, history has 1 entry" es1.history.length 1
  let test3 ← assertEq' "After apply, goal 0 is resolved" es1.state.resolvedGoals.length 1

  -- Go back
  let es2Opt := es1.back
  let test4 ← assertSome' "Back should succeed" es2Opt
  let es2 := es2Opt.getD es1

  let test5 ← assertEq' "After back, history is empty" es2.history.length 0
  let test6 ← assertEq' "After back, 1 goal is open again" es2.state.goals.length 1
  let test7 ← assertEq' "After back, no resolved goals" es2.state.resolvedGoals.length 0

  -- Try to go back again (should fail)
  let es3Opt := es2.back
  let test8 ← assertNone' "Cannot back from initial state" es3Opt

  let allPassed := test1 && test2 && test3 && test4 && test5 && test6 && test7 && test8
  IO.println s!"\nApply and back tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Choice Enumeration
-- ============================================================================
-- getChoices should return appropriate sources for different goal types

#eval! do
  IO.println "\n=== Test: Choice Enumeration ==="
  IO.println "Different goal types should have different available sources.\n"

  -- Test 1: KU(metavar) should have pub and coerce options
  let kuGoal := GoalContent.action (.KU (.metaVar 0))
  let es1 := ExploreState.init [kuGoal]
  let choices1 := es1.choices
  let test1 ← assertTrue' "KU(?0) has choices" choices1.isSome
  let numChoices1 := match choices1 with
    | some c => c.applications.length
    | none => 0
  let test1b ← assertTrue' "KU(?0) has at least 2 choices (pub, coerce)" (numChoices1 >= 2)

  -- Test 2: KU(const) should have pub option
  let kuConstGoal := GoalContent.action (.KU (.const "public_value"))
  let es2 := ExploreState.init [kuConstGoal]
  let choices2 := es2.choices
  let test2 ← assertTrue' "KU(const) has choices" choices2.isSome
  let hasPub := match choices2 with
    | some c => c.applications.any (·.ruleName == "pub")
    | none => false
  let test2b ← assertTrue' "KU(const) has pub rule" hasPub

  -- Test 3: KU(pair) should have ku_pair decomposition
  let kuPairGoal := GoalContent.action (.KU (.pair (.const "a") (.const "b")))
  let es3 := ExploreState.init [kuPairGoal]
  let choices3 := es3.choices
  let hasKuPair := match choices3 with
    | some c => c.applications.any (·.ruleName == "ku_pair")
    | none => false
  let test3 ← assertTrue' "KU(<a,b>) has ku_pair rule" hasKuPair

  -- Test 4: Fresh action should have fresh rule
  let freshGoal := GoalContent.action (.Fresh (.metaVar 0))
  let es4 := ExploreState.init [freshGoal]
  let choices4 := es4.choices
  let hasFresh := match choices4 with
    | some c => c.applications.any (·.ruleName == "fresh")
    | none => false
  let test4 ← assertTrue' "Fresh(?0) has fresh rule" hasFresh

  let allPassed := test1 && test1b && test2 && test2b && test3 && test4
  IO.println s!"\nChoice enumeration tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: DOT Visualization
-- ============================================================================
-- generateDOT should produce valid DOT output

#eval! do
  IO.println "\n=== Test: DOT Visualization ==="
  IO.println "DOT output should contain expected sections.\n"

  let initialGoal := GoalContent.action (.KU (.metaVar 0))
  let es := ExploreState.init [initialGoal]
  let dot := es.toDOT

  -- Check for required sections
  let test1 ← assertTrue' "DOT contains digraph header" (dot|> fun s => containsSubstr s "digraph ProofState")
  let test2 ← assertTrue' "DOT contains goals cluster" (dot|> fun s => containsSubstr s "cluster_goals")
  let test3 ← assertTrue' "DOT contains choices cluster" (dot|> fun s => containsSubstr s "cluster_choices")
  let test4 ← assertTrue' "DOT ends with closing brace" (dot.endsWith "}\n")

  -- After applying a choice, should have trace
  let es1 := (es.applyChoice 0).getD es
  let dot1 := es1.toDOT
  -- May or may not have trace depending on rule
  let test5 ← assertTrue' "DOT after apply contains resolved section or updated goals"
    (containsSubstr dot1 "cluster_resolved" || containsSubstr dot1 "cluster_goals")

  let allPassed := test1 && test2 && test3 && test4 && test5
  IO.println s!"\nDOT visualization tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Protocol Sources Integration
-- ============================================================================
-- The BackwardSearchServer should properly bridge to protocol sources

#eval! do
  IO.println "\n=== Test: Protocol Sources Integration ==="
  IO.println "Protocol sources should be available through getProtocolSources.\n"

  -- Initialize with nonce secrecy goal
  let es := initNonceSecrecy

  -- Should have at least one goal
  let test1 ← assertEq' "Nonce secrecy has 1 initial goal" es.state.goals.length 1

  -- Get choices using protocol sources
  match es.state.goals with
  | [] =>
    let test2 ← assertFalse' "Should have a goal" true
    return test2
  | goal :: _ =>
    let sources : List RuleApplication := getProtocolSources goal.content es.state.subst
    let test2 ← assertTrue' "Protocol sources are available" (!sources.isEmpty)

    -- Check that known rules are present
    let _hasRule (name : String) := sources.any (fun (r : RuleApplication) => r.ruleName == name)
    let ruleNames := sources.map (fun (r : RuleApplication) => r.ruleName)
    IO.println s!"  Available rules: {ruleNames}"

    -- The PSK protocol should have rules like r1Receive, b2Send, etc.
    -- At least one rule should be available for the Secret action
    let test3 ← assertTrue' "At least one protocol rule available" (sources.length > 0)

    let allPassed := test1 && test2 && test3
    IO.println s!"\nProtocol sources tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
    return allPassed


-- ============================================================================
-- Test: Apply Protocol Sources
-- ============================================================================
-- applyProtocolSource should correctly update state

#eval! do
  IO.println "\n=== Test: Apply Protocol Sources ==="
  IO.println "Applying protocol sources should update exploration state.\n"

  let es0 := initNonceSecrecy
  let initialGoalId := match es0.state.goals with
    | g :: _ => some g.id
    | [] => none

  -- Apply first available protocol source
  let es1Opt := applyProtocolSource es0 0
  let test1 ← assertSome' "Apply protocol source 0 should succeed" es1Opt
  let es1 := es1Opt.getD es0

  let test2 ← assertTrue' "After apply, history has entry" (es1.history.length > 0)
  let test3 ← assertTrue' "After apply, resolved goals increased"
    (es1.state.resolvedGoals.length > 0)

  -- The initial goal should now be in resolved goals
  let test4 ← assertTrue' "Initial goal is now resolved"
    (match initialGoalId with
     | some id => es1.state.resolvedGoals.any (fun g => g.id == id)
     | none => false)

  let allPassed := test1 && test2 && test3 && test4
  IO.println s!"\nApply protocol sources tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: State Persistence Through Multiple Steps
-- ============================================================================
-- Multiple apply operations should accumulate history correctly

#eval! do
  IO.println "\n=== Test: State Persistence ==="
  IO.println "Multiple steps should accumulate history correctly.\n"

  let es0 := initNonceSecrecy

  -- Apply multiple steps (if available)
  let es1Opt := applyProtocolSource es0 0
  let es1 := es1Opt.getD es0
  let test1 ← assertEq' "After 1 step, history has 1 entry"
    (if es1Opt.isSome then es1.history.length else 0) 1

  -- Try second step
  match es1.state.goals with
  | [] =>
    IO.println "  (Proof complete after 1 step)"
    return test1
  | _ =>
    let es2Opt := applyProtocolSource es1 0
    match es2Opt with
    | none =>
      IO.println "  (No second step available)"
      return test1
    | some es2 =>
      let test2 ← assertEq' "After 2 steps, history has 2 entries" es2.history.length 2

      -- Back once
      let es3 := (es2.back).getD es2
      let test3 ← assertEq' "After 1 back, history has 1 entry" es3.history.length 1

      -- Back again
      let es4 := (es3.back).getD es3
      let test4 ← assertEq' "After 2 backs, history is empty" es4.history.length 0

      -- Verify we're back at initial state
      let test5 ← assertEq' "Back to initial goal count" es4.state.goals.length 1

      let allPassed := test1 && test2 && test3 && test4 && test5
      IO.println s!"\nState persistence tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
      return allPassed


-- ============================================================================
-- Test: DOT with Protocol Sources
-- ============================================================================
-- generateDOTWithSources should show protocol-derived choices

#eval! do
  IO.println "\n=== Test: DOT with Protocol Sources ==="
  IO.println "DOT should show protocol rule choices.\n"

  let es := initNonceSecrecy
  let dot := generateDOTWithSources es

  let test1 ← assertTrue' "DOT contains digraph" (dot|> fun s => containsSubstr s "digraph")
  let test2 ← assertTrue' "DOT contains choices cluster" (dot|> fun s => containsSubstr s "cluster_choices")

  -- After applying, should show updated state
  let es1 := (applyProtocolSource es 0).getD es
  let dot1 := generateDOTWithSources es1
  let test3 ← assertTrue' "DOT after apply is valid" (dot1|> fun s => containsSubstr s "digraph")

  let allPassed := test1 && test2 && test3
  IO.println s!"\nDOT with protocol sources tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Run All Tests
-- ============================================================================

#eval! do
  IO.println "╔══════════════════════════════════════════════════════════════════╗"
  IO.println "║         BACKWARD SEARCH MODULE REGRESSION TESTS                  ║"
  IO.println "╚══════════════════════════════════════════════════════════════════╝"
