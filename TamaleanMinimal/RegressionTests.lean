/-
  Regression Tests for Tamalean Backward Solver

  These tests document important bug fixes and ensure they don't regress.
-/
import TamaleanMinimal.BackwardSolverExample
import TamaleanMinimal.BackwardSearchServer

-- ============================================================================
-- Test Utilities
-- ============================================================================

/-- Asserts a condition, printing failure message if false -/
def assertEq [DecidableEq α] [ToString α] (name : String) (actual expected : α) : IO Bool := do
  if actual == expected then
    IO.println s!"✓ {name}"
    return true
  else
    IO.println s!"✗ {name}: expected {expected}, got {actual}"
    return false

def assertTrue (name : String) (condition : Bool) : IO Bool := do
  if condition then
    IO.println s!"✓ {name}"
    return true
  else
    IO.println s!"✗ {name}: expected true, got false"
    return false

def assertFalse (name : String) (condition : Bool) : IO Bool := do
  if !condition then
    IO.println s!"✓ {name}"
    return true
  else
    IO.println s!"✗ {name}: expected false, got true"
    return false

def assertSome (name : String) (opt : Option α) : IO Bool := do
  match opt with
  | some _ =>
    IO.println s!"✓ {name}"
    return true
  | none =>
    IO.println s!"✗ {name}: expected Some, got None"
    return false

def assertNone (name : String) (opt : Option α) : IO Bool := do
  match opt with
  | none =>
    IO.println s!"✓ {name}"
    return true
  | some _ =>
    IO.println s!"✗ {name}: expected None, got Some"
    return false

-- ============================================================================
-- Test: Forbidden Clause Matching Requires Consistent Unification
-- ============================================================================
-- Bug: Previously, ForbiddenClause.isSatisfied would fire even when different
-- variables appeared in Honest(?X) and Reveal(?Y), treating them as unrelated
-- patterns rather than requiring X == Y.
--
-- Fix: ForbiddenClause.isSatisfied now tracks clause variables and builds a
-- consistent assignment. Only fires when all clause variables resolve to the
-- same values.

#eval! do
  IO.println "\n=== Test: Forbidden Clause Matching ==="
  IO.println "These tests ensure forbidden clauses only fire when variables match consistently.\n"

  -- Create a forbidden clause: [Honest(?1000), Reveal(?1000)]
  -- The same variable ?1000 must appear in both actions
  let clauseVar : Nat := 1000
  let forbiddenHonestReveal : ForbiddenClause := {
    name := "honest_reveal"
    actions := [.Ext honestActionName [.metaVar clauseVar], .Ext revealActionName [.metaVar clauseVar]]
  }

  -- Test 1: Same entity in both actions → should fire
  let cs1 : ConstraintSystem := {
    traceActions := [.Ext honestActionName [.fresh 1], .Ext revealActionName [.fresh 1]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test1 ← assertTrue
    "Honest($1) ∧ Reveal($1) should satisfy forbidden clause [Honest(?X), Reveal(?X)]"
    (forbiddenHonestReveal.isSatisfied cs1)

  -- Test 2: Different entities → should NOT fire
  let cs2 : ConstraintSystem := {
    traceActions := [.Ext honestActionName [.fresh 1], .Ext revealActionName [.fresh 2]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test2 ← assertFalse
    "Honest($1) ∧ Reveal($2) should NOT satisfy forbidden clause [Honest(?X), Reveal(?X)]"
    (forbiddenHonestReveal.isSatisfied cs2)

  -- Test 3: Metavars that resolve to the same value via substitution → should fire
  let cs3 : ConstraintSystem := {
    subst := [(0, .fresh 1), (20, .fresh 1)]  -- Both resolve to $1
    traceActions := [.Ext honestActionName [.metaVar 0], .Ext revealActionName [.metaVar 20]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test3 ← assertTrue
    "Honest(?0) ∧ Reveal(?20) where ?0→$1, ?20→$1 should fire (variables unify)"
    (forbiddenHonestReveal.isSatisfied cs3)

  -- Test 4: Metavars that resolve to different values → should NOT fire
  let cs4 : ConstraintSystem := {
    subst := [(0, .fresh 1), (20, .fresh 2)]  -- Resolve to different values
    traceActions := [.Ext honestActionName [.metaVar 0], .Ext revealActionName [.metaVar 20]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test4 ← assertFalse
    "Honest(?0) ∧ Reveal(?20) where ?0→$1, ?20→$2 should NOT fire (different entities)"
    (forbiddenHonestReveal.isSatisfied cs4)

  -- Test 5: Unrelated metavars (not in subst) → should NOT fire
  let cs5 : ConstraintSystem := {
    subst := []  -- No substitution - metavars are unrelated
    traceActions := [.Ext honestActionName [.metaVar 0], .Ext revealActionName [.metaVar 20]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test5 ← assertFalse
    "Honest(?0) ∧ Reveal(?20) with no substitution should NOT fire (unrelated variables)"
    (forbiddenHonestReveal.isSatisfied cs5)

  let allPassed := test1 && test2 && test3 && test4 && test5
  IO.println s!"\nForbidden clause tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Fr Linearity (Nonce Uniqueness)
-- ============================================================================
-- Bug: claimFr used applySubst (single-level) instead of fullyResolve (transitive),
-- so chains like ?6 → ?19 → ?28 weren't detected as duplicates.
--
-- Fix: claimFr now uses fullyResolve to transitively resolve substitutions,
-- correctly detecting that Fr(?6) and Fr(?19) claim the same underlying value
-- when ?6 → ?19 → ?28.

#eval! do
  IO.println "\n=== Test: Fr Linearity (Nonce Uniqueness) ==="
  IO.println "Each Fr(x) can only be claimed once - fresh values are unique.\n"

  -- Test 1: Direct duplicate - same metavar
  let cs1 : ConstraintSystem := { claimedFr := [.metaVar 5] }
  let test1 ← assertNone "Claiming Fr(?5) twice should fail"
    (cs1.claimFr (.metaVar 5))

  -- Test 2: Direct duplicate - same fresh constant
  let cs2 : ConstraintSystem := { claimedFr := [.fresh 1] }
  let test2 ← assertNone "Claiming Fr($1) twice should fail"
    (cs2.claimFr (.fresh 1))

  -- Test 3: Transitive chain - ?6 → ?19, claiming both
  let cs3 : ConstraintSystem := {
    subst := [(6, .metaVar 19)]
    claimedFr := [.metaVar 6]  -- Already claimed ?6
  }
  let test3 ← assertNone "Fr(?19) should fail when ?6 already claimed and ?6 → ?19"
    (cs3.claimFr (.metaVar 19))

  -- Test 4: Longer transitive chain - ?6 → ?19 → ?28
  let cs4 : ConstraintSystem := {
    subst := [(6, .metaVar 19), (19, .metaVar 28)]
    claimedFr := [.metaVar 6]  -- Already claimed ?6
  }
  let test4 ← assertNone "Fr(?28) should fail when ?6 claimed and ?6 → ?19 → ?28"
    (cs4.claimFr (.metaVar 28))

  -- Test 5: Different variables - should succeed
  let cs5 : ConstraintSystem := { claimedFr := [.metaVar 5] }
  let test5 ← assertSome "Claiming Fr(?10) should succeed when only Fr(?5) claimed"
    (cs5.claimFr (.metaVar 10))

  -- Test 6: Reverse chain check - claiming ?6 when ?28 is claimed and ?6 → ?28
  let cs6 : ConstraintSystem := {
    subst := [(6, .metaVar 19), (19, .metaVar 28)]
    claimedFr := [.metaVar 28]  -- ?28 already claimed
  }
  let test6 ← assertNone "Fr(?6) should fail when ?28 claimed and ?6 → ?19 → ?28"
    (cs6.claimFr (.metaVar 6))

  let allPassed := test1 && test2 && test3 && test4 && test5 && test6
  IO.println s!"\nFr linearity tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Path Following with Fr Linearity
-- ============================================================================
-- Integration test: The path b2Send/r1Receive/initB/registerPsk/isend/coerce→irecv/
-- i1Send/initA should NOT have registerPsk available as a next rule, because
-- the PSK's Fr fact was already claimed by the earlier registerPsk.

#eval! do
  IO.println "\n=== Test: Path Following with Nonce Uniqueness ==="
  IO.println "Tests that source enumeration correctly rejects duplicate Fr claims.\n"

  let path := ["b2Send", "r1Receive", "initB", "registerPsk", "isend", "coerce→irecv", "i1Send", "initA"]
  let result := followPath minimalPSKConfig setupNonceSecrecyAuto path

  -- At this point, registerPsk should NOT be available because it would
  -- require a second Fr claim for the PSK (which is already unified with
  -- the first registerPsk's PSK)
  let hasRegisterPsk := result.availableRules.contains "registerPsk"

  let test1 ← assertFalse
    "After initA, registerPsk should NOT be available (nonce already claimed)"
    hasRegisterPsk

  -- Also verify no contradiction yet - the path should be valid up to this point
  let test2 ← assertTrue
    "Path up to initA should not have a contradiction"
    result.contradiction.isNone

  IO.println s!"\nAvailable rules after initA: {result.availableRules}"

  let allPassed := test1 && test2
  IO.println s!"\nPath following tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Invalid Path Should Fail Gracefully
-- ============================================================================
-- When a user requests a rule that isn't available (e.g., because Fr claim
-- would fail), the path follower should indicate this clearly.

#eval! do
  IO.println "\n=== Test: Invalid Path Handling ==="
  IO.println "Tests that requesting an unavailable rule is handled properly.\n"

  -- This path tries to use registerPsk twice, which should fail
  let path := ["b2Send", "r1Receive", "initB", "registerPsk", "isend",
               "coerce→irecv", "i1Send", "initA", "registerPsk"]  -- Second registerPsk should fail
  let result := followPath minimalPSKConfig setupNonceSecrecyAuto path

  -- The path should stop before the second registerPsk
  -- (or report an error - checking available rules shows it wasn't followed)
  IO.println s!"Followed path: {result.followedPath}"
  IO.println s!"Requested path: {path}"

  -- The followed path should be shorter than requested (second registerPsk rejected)
  let test1 ← assertTrue
    "Followed path should be shorter than requested (invalid step rejected)"
    (result.followedPath.length < path.length || result.contradiction.isSome)

  IO.println s!"\nInvalid path tests: {if test1 then "ALL PASSED" else "SOME FAILED"}"
  return test1


-- ============================================================================
-- Test: Rule Conclusions Are Consistent
-- ============================================================================
-- Bug: The visualization showed different conclusions for the same rule depending
-- on which goal it satisfied (e.g., initA showing Setup_I or Psk as conclusion).
--
-- Fix: pathSearchResultToApps now uses the rule's actual conclusions from the
-- spec, not just the satisfied goal.

#eval! do
  IO.println "\n=== Test: Rule Conclusions Consistency ==="
  IO.println "Tests that the same rule always shows its actual conclusions.\n"

  -- Path with two initA applications
  let path := ["b2Send", "r1Receive", "initB", "registerPsk", "isend",
               "coerce→irecv", "i1Send", "initA", "initA"]
  let result := followPath minimalPSKConfig setupNonceSecrecyAuto path
  let apps := pathSearchResultToApps result minimalPSKRules

  -- Find all initA rules
  let initARules := apps.filter fun (app : ProofRuleApp) => app.ruleName == "initA"

  -- Each initA should have exactly 2 conclusions (Setup_I and Psk)
  let test1 ← assertTrue
    "All initA rules should have exactly 2 conclusions"
    (initARules.all (·.conclusions.length == 2))

  -- Both conclusions should include Setup_I and Psk (by fact type)
  let getFactType (s : String) : String :=
    match s.splitOn "(" with | [] => s | h :: _ => h
  let hasSetupI (app : ProofRuleApp) : Bool :=
    app.conclusions.any (fun c => getFactType c == "Setup_I")
  let hasPsk (app : ProofRuleApp) : Bool :=
    app.conclusions.any (fun c => getFactType c == "Psk")

  let test2 ← assertTrue
    "All initA rules should have Setup_I in conclusions"
    (initARules.all hasSetupI)

  let test3 ← assertTrue
    "All initA rules should have Psk in conclusions"
    (initARules.all hasPsk)

  IO.println s!"Found {initARules.length} initA rule applications"
  for app in initARules do
    IO.println s!"  #{app.id} conclusions: {app.conclusions}"

  let allPassed := test1 && test2 && test3
  IO.println s!"\nRule conclusions tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Metavar Collision in Source Enumeration
-- ============================================================================
-- Bug: getProtocolSources hardcoded nextMetaVar := 100, but goals could use
-- higher metavar IDs (e.g., ?102, ?103). When rules like registerPsk allocated
-- their own variables starting from 100, they could collide with goal variables,
-- causing false constraint conflicts (isFresh vs isConst for the same metavar).
--
-- Fix: Pass proper nextMeta from ExploreState.ctx.nextMeta, track maximum
-- nextMetaVar used by source enumeration, and update ctx after each rule application.
--
-- This test ensures registerPsk is available as a choice when it should be,
-- even when goal metavar IDs are high.

#eval! do
  IO.println "\n=== Test: Metavar Collision in Source Enumeration ==="
  IO.println "Tests that rule sources are correctly enumerated without metavar ID collisions.\n"

  -- Navigate to path b2Send/r1Receive/initB
  -- At this point, the goal is Psk(?102, ?102, ?103) and registerPsk should be available
  let path1 := ["b2Send", "r1Receive", "initB"]
  let result1 := followPath minimalPSKConfig setupNonceSecrecyAuto path1

  -- registerPsk should be available (it was missing before the fix due to metavar collision)
  let hasRegisterPsk1 := result1.availableRules.contains "registerPsk"
  let test1 ← assertTrue
    "registerPsk should be available at path b2Send/r1Receive/initB"
    hasRegisterPsk1

  -- After initA, the goal changes to an action goal (isend), so registerPsk is not expected
  -- But initA and initB should both be available since the Psk goal can be resolved by either
  let hasInitA := result1.availableRules.contains "initA"
  let hasInitB := result1.availableRules.contains "initB"
  let test2 ← assertTrue
    "initA and initB should be available at path b2Send/r1Receive/initB"
    (hasInitA && hasInitB)

  IO.println s!"Available rules after initB: {result1.availableRules}"

  let allPassed := test1 && test2
  IO.println s!"\nMetavar collision tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Edge Connection in DOT Visualization
-- ============================================================================
-- Bug: Edges in DOT output connected entire rule applications instead of
-- connecting specific conclusions to specific premises. For example, isend's
-- conclusion was connected to registerPsk instead of r1Receive's In premise.
--
-- Fix: Track goal provenance (which rule created each goal and which premise
-- index it corresponds to). When generating edges, connect the rule's conclusion
-- port (c0) to the parent rule's specific premise port (pN), accounting for
-- Fr claims that are prepended to the premises list.
--
-- This test uses buildAppliedRules to verify edge connections are correct.

#eval! do
  IO.println "\n=== Test: Edge Connection in DOT Visualization ==="
  IO.println "Tests that edges connect specific conclusions to specific premises.\n"

  -- Path: b2Send/r1Receive/initB/registerPsk/isend
  -- The isend rule should connect to r1Receive's In premise (index 1 in premises),
  -- not to registerPsk which comes later in the path
  let path := ["b2Send", "r1Receive", "initB", "registerPsk", "isend"]
  let appliedRules : List AppliedRule := buildAppliedRules path

  -- Find the isend rule
  let isendRule : Option AppliedRule := appliedRules.find? (fun (r : AppliedRule) => r.ruleName == "isend")

  let test1 ← assertSome "isend rule should be in applied rules" isendRule

  -- isend should be connected to a rule that has "In(" in its premises
  -- In this path, that's r1Receive (id=1), not registerPsk (id=3)
  let test2 ← match isendRule with
    | some rule =>
      -- isend should be connected to r1Receive (the rule with the In premise)
      -- r1Receive is rule id 1 in this path
      let isConnectedToR1Receive := rule.createdByRuleId == some 1
      assertTrue
        "isend should be connected to r1Receive (rule id 1), not registerPsk"
        isConnectedToR1Receive
    | none =>
      assertFalse "isend rule not found" true

  -- Also verify registerPsk connects to initB's Psk premise
  let registerPskRule : Option AppliedRule := appliedRules.find? (fun (r : AppliedRule) => r.ruleName == "registerPsk")

  let test3 ← match registerPskRule with
    | some rule =>
      -- registerPsk should be connected to initB (which is rule id 2)
      let isConnectedToInitB := rule.createdByRuleId == some 2
      assertTrue
        "registerPsk should be connected to initB (rule id 2)"
        isConnectedToInitB
    | none =>
      assertFalse "registerPsk rule not found" true

  -- Print debug info
  IO.println "Applied rules:"
  for rule in appliedRules do
    IO.println s!"  #{rule.id} {rule.ruleName}: createdByRuleId={rule.createdByRuleId}, premiseIndex={rule.premiseIndex}"

  let allPassed := test1 && test2 && test3
  IO.println s!"\nEdge connection tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Edge Direction in DOT (Happens-Before Ordering)
-- ============================================================================
-- Bug: Edges in DOT output were pointing in the wrong direction, making the
-- visualization confusing. The edge direction should represent happens-before:
-- a fact is produced in a conclusion, then consumed in a premise. The arrow
-- should go from conclusion to premise, pointing downward.
--
-- Fix: Use rankdir=TB (top-to-bottom) and edge direction from conclusion (c0)
-- to premise (pN). This places producers above consumers, with arrows pointing
-- downward to indicate the happens-before relationship.
--
-- This test verifies the DOT output has correct layout and edge directions.

#eval! do
  IO.println "\n=== Test: Edge Direction in DOT (Happens-Before Ordering) ==="
  IO.println "Tests that edges point from conclusion to premise (producer → consumer).\n"

  -- Build the DOT for a path with multiple rules
  let path := ["b2Send", "r1Receive", "initB", "registerPsk", "isend"]
  let appliedRules : List AppliedRule := buildAppliedRules path

  -- Generate DOT (we need to create a minimal ExploreState for this)
  -- For simplicity, we'll just check the edge patterns directly from buildAppliedRules

  -- Test 1: Check that edges go from child conclusion to parent premise
  -- registerPsk (id=3) should connect TO initB (id=2), meaning:
  -- rule_3:c0 -> rule_2:pN (registerPsk's conclusion → initB's premise)
  let registerPskRule : Option AppliedRule := appliedRules.find? (fun r => r.ruleName == "registerPsk")
  let test1 ← match registerPskRule with
    | some rule =>
      -- The edge should be: rule_3:c0 -> rule_2:pN
      -- This means registerPsk (producer) connects TO initB (consumer)
      -- With TB layout, registerPsk will be ABOVE initB
      let edgeGoesToParent := rule.createdByRuleId == some 2
      assertTrue
        "registerPsk's conclusion should connect TO initB's premise (producer → consumer)"
        edgeGoesToParent
    | none =>
      assertFalse "registerPsk rule not found" true

  -- Test 2: isend (id=4) should connect TO r1Receive (id=1)
  let isendRule : Option AppliedRule := appliedRules.find? (fun r => r.ruleName == "isend")
  let test2 ← match isendRule with
    | some rule =>
      let edgeGoesToParent := rule.createdByRuleId == some 1
      assertTrue
        "isend's conclusion should connect TO r1Receive's premise (producer → consumer)"
        edgeGoesToParent
    | none =>
      assertFalse "isend rule not found" true

  -- Test 3: Verify happens-before ordering by checking rule IDs
  -- In protocol execution order:
  --   registerPsk produces Psk (happens first)
  --   initB consumes Psk, produces Setup_R (happens second)
  --   isend produces In (happens at some point)
  --   r1Receive consumes Setup_R and In, produces St_R_1 (happens later)
  --   b2Send consumes St_R_1 (happens last)
  -- With edges from producer to consumer and TB layout, producers are above consumers
  let initBRule := appliedRules.find? (fun (r : AppliedRule) => r.ruleName == "initB")
  let r1ReceiveRule := appliedRules.find? (fun (r : AppliedRule) => r.ruleName == "r1Receive")

  let test3 ← match (initBRule, r1ReceiveRule, registerPskRule) with
    | (some initB, some r1Receive, some registerPsk) =>
      -- registerPsk produces what initB consumes, so registerPsk should be "above" initB
      -- In terms of edges: registerPsk:c0 -> initB:pN means registerPsk is the source
      -- With TB, source is above target
      let registerPskAboveInitB := registerPsk.createdByRuleId == some initB.id
      -- initB produces what r1Receive consumes
      let initBAboveR1Receive := initB.createdByRuleId == some r1Receive.id
      assertTrue
        "Happens-before: registerPsk above initB, initB above r1Receive"
        (registerPskAboveInitB && initBAboveR1Receive)
    | _ =>
      assertFalse "Could not find required rules" true

  IO.println "Edge direction pattern: rule_X:c0 -> rule_Y:pN (producer → consumer)"
  IO.println "With rankdir=TB, this places producers ABOVE consumers (happens-before)"

  let allPassed := test1 && test2 && test3
  IO.println s!"\nEdge direction tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: claimFr Stores Resolved Terms
-- ============================================================================
-- Bug: claimFr was storing the original unresolved term `t` in claimedFr instead
-- of the fully resolved term `t'`. This caused inconsistent metavariable IDs to
-- be displayed - e.g., Psk showed psk as ?16 but Fr showed ?19.
--
-- Fix: claimFr now stores `t'` (the fully resolved term) instead of `t`,
-- ensuring consistent metavariable IDs throughout the constraint system.
--
-- Regression path: b2Send/r1Receive/initB/registerPsk - at this path, the psk
-- variable should have the same ID in Psk(..., psk) and Fr(psk).

#eval! do
  IO.println "\n=== Test: claimFr Stores Resolved Terms ==="
  IO.println "Tests that claimFr stores the canonical (resolved) metavariable ID.\n"

  -- Test 1: When claiming Fr(?19) where ?19 → ?16, the stored term should be ?16
  let cs1 : ConstraintSystem := {
    subst := [(19, .metaVar 16)]
    claimedFr := []
  }
  let result1 := cs1.claimFr (.metaVar 19)
  let test1 ← match result1 with
    | some cs' =>
      -- The stored term should be ?16 (the resolved form), not ?19
      let storedTerm := cs'.claimedFr.head?
      match storedTerm with
      | some (.metaVar 16) =>
        assertTrue "claimFr should store ?16 (resolved), not ?19 (original)" true
      | some t =>
        assertFalse s!"claimFr stored {t} instead of ?16" true
      | none =>
        assertFalse "claimFr didn't store anything" true
    | none =>
      assertFalse "claimFr unexpectedly failed" true

  -- Test 2: Longer chain - claiming ?28 where ?28 → ?19 → ?16 should store ?16
  let cs2 : ConstraintSystem := {
    subst := [(28, .metaVar 19), (19, .metaVar 16)]
    claimedFr := []
  }
  let result2 := cs2.claimFr (.metaVar 28)
  let test2 ← match result2 with
    | some cs' =>
      let storedTerm := cs'.claimedFr.head?
      match storedTerm with
      | some (.metaVar 16) =>
        assertTrue "claimFr should store ?16 (fully resolved through chain)" true
      | some t =>
        assertFalse s!"claimFr stored {t} instead of ?16" true
      | none =>
        assertFalse "claimFr didn't store anything" true
    | none =>
      assertFalse "claimFr unexpectedly failed" true

  -- Test 3: When the term resolves to a fresh constant, that should be stored
  let cs3 : ConstraintSystem := {
    subst := [(19, .fresh 42)]
    claimedFr := []
  }
  let result3 := cs3.claimFr (.metaVar 19)
  let test3 ← match result3 with
    | some cs' =>
      let storedTerm := cs'.claimedFr.head?
      match storedTerm with
      | some (.fresh 42) =>
        assertTrue "claimFr should store $42 (resolved fresh constant)" true
      | some t =>
        assertFalse s!"claimFr stored {t} instead of $42" true
      | none =>
        assertFalse "claimFr didn't store anything" true
    | none =>
      assertFalse "claimFr unexpectedly failed" true

  let allPassed := test1 && test2 && test3
  IO.println s!"\nclaimFr resolution tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Test: Fr Goal Resolution is a Leaf (No New Subgoals)
-- ============================================================================
-- Bug: In the proof explorer UI, navigating to i1Send/fr@1 for the
-- running_fresh lemma showed the remaining sibling goals (e.g., Setup_I)
-- as children of the fr@1 node. This made it look like the Fr branch
-- was not resolved, displaying "case initA / by sorry" under "solve(Fr(?2))".
--
-- Root cause: The fr rule resolves Fr(?2) with 0 new subgoals. After fr@1,
-- the remaining goals are siblings (from the parent level), not children of
-- the fr step. The UI must detect this and mark the fr@1 node as complete.
--
-- Fix: The client computes newSubgoalCount = currentGoals - parentGoals + 1.
-- When newSubgoalCount <= 0, the node is marked as complete (leaf).
-- This test verifies the server-side behavior that the fix relies on.

#eval! do
  IO.println "\n=== Test: Fr Goal Resolution is a Leaf (No New Subgoals) ==="
  IO.println "Tests that fr@1 resolves Fr(?2) without adding new subgoals.\n"

  -- Initialize state for running_fresh lemma
  let initialState := ReplState.initForLemma "running_fresh"

  -- Navigate to i1Send
  let (stateAfterI1Send, success1) := navigateToPath initialState ["i1Send"]
  let test1 ← assertTrue
    "Navigate to i1Send should succeed"
    success1

  let goalCountAfterI1Send := stateAfterI1Send.explore.state.goals.length
  IO.println s!"  Goals after i1Send: {goalCountAfterI1Send}"

  -- Navigate to i1Send/fr@1
  let (stateAfterFr, success2) := navigateToPath initialState ["i1Send", "fr@1"]
  let test2 ← assertTrue
    "Navigate to i1Send/fr@1 should succeed"
    success2

  let goalCountAfterFr := stateAfterFr.explore.state.goals.length
  IO.println s!"  Goals after fr@1: {goalCountAfterFr}"

  -- Key assertion: newSubgoalCount = currentGoals - parentGoals + 1
  -- For fr@1: the fr rule resolves 1 goal and adds 0 new subgoals
  -- So: goalCountAfterFr = goalCountAfterI1Send - 1 + 0
  let newSubgoalCount := goalCountAfterFr + 1 - goalCountAfterI1Send
  IO.println s!"  newSubgoalCount = {goalCountAfterFr} + 1 - {goalCountAfterI1Send} = {newSubgoalCount}"

  let test3 ← assertEq
    "fr rule should add 0 new subgoals (newSubgoalCount = 0)"
    newSubgoalCount
    0

  -- Verify the remaining goals are all from the parent (siblings, not children)
  -- After fr@1, the remaining goals should NOT include any Fr goal
  let hasRemainingFr := stateAfterFr.explore.state.goals.any fun g =>
    match g.content with
    | .fact (.Fr _) => true
    | _ => false
  let test4 ← assertFalse
    "After fr@1, no Fr goals should remain (Fr was resolved)"
    hasRemainingFr

  let allPassed := test1 && test2 && test3 && test4
  IO.println s!"\nFr leaf resolution tests: {if allPassed then "ALL PASSED" else "SOME FAILED"}"
  return allPassed


-- ============================================================================
-- Run All Tests
-- ============================================================================

#eval! do
  IO.println "╔══════════════════════════════════════════════════════════════════╗"
  IO.println "║           TAMALEAN REGRESSION TEST SUITE                        ║"
  IO.println "╚══════════════════════════════════════════════════════════════════╝"
