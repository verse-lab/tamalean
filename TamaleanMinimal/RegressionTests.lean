/-
  Regression Tests for Tamalean Backward Solver

  These tests document important bug fixes and ensure they don't regress.
-/
import TamaleanMinimal.BackwardSolverAuto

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

  -- Get action IDs (hashes of action names)
  let honestId := honestActionName.hash.toNat
  let revealId := revealActionName.hash.toNat

  -- Create a forbidden clause: [Honest(?1000), Reveal(?1000)]
  -- The same variable ?1000 must appear in both actions
  let clauseVar : Nat := 1000
  let forbiddenHonestReveal : ForbiddenClause := {
    name := "honest_reveal"
    actions := [.Ext honestId [.metaVar clauseVar], .Ext revealId [.metaVar clauseVar]]
  }

  -- Test 1: Same entity in both actions → should fire
  let cs1 : ConstraintSystem := {
    traceActions := [.Ext honestId [.fresh 1], .Ext revealId [.fresh 1]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test1 ← assertTrue
    "Honest($1) ∧ Reveal($1) should satisfy forbidden clause [Honest(?X), Reveal(?X)]"
    (forbiddenHonestReveal.isSatisfied cs1)

  -- Test 2: Different entities → should NOT fire
  let cs2 : ConstraintSystem := {
    traceActions := [.Ext honestId [.fresh 1], .Ext revealId [.fresh 2]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test2 ← assertFalse
    "Honest($1) ∧ Reveal($2) should NOT satisfy forbidden clause [Honest(?X), Reveal(?X)]"
    (forbiddenHonestReveal.isSatisfied cs2)

  -- Test 3: Metavars that resolve to the same value via substitution → should fire
  let cs3 : ConstraintSystem := {
    subst := [(0, .fresh 1), (20, .fresh 1)]  -- Both resolve to $1
    traceActions := [.Ext honestId [.metaVar 0], .Ext revealId [.metaVar 20]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test3 ← assertTrue
    "Honest(?0) ∧ Reveal(?20) where ?0→$1, ?20→$1 should fire (variables unify)"
    (forbiddenHonestReveal.isSatisfied cs3)

  -- Test 4: Metavars that resolve to different values → should NOT fire
  let cs4 : ConstraintSystem := {
    subst := [(0, .fresh 1), (20, .fresh 2)]  -- Resolve to different values
    traceActions := [.Ext honestId [.metaVar 0], .Ext revealId [.metaVar 20]]
    forbiddenClauses := [forbiddenHonestReveal]
  }
  let test4 ← assertFalse
    "Honest(?0) ∧ Reveal(?20) where ?0→$1, ?20→$2 should NOT fire (different entities)"
    (forbiddenHonestReveal.isSatisfied cs4)

  -- Test 5: Unrelated metavars (not in subst) → should NOT fire
  let cs5 : ConstraintSystem := {
    subst := []  -- No substitution - metavars are unrelated
    traceActions := [.Ext honestId [.metaVar 0], .Ext revealId [.metaVar 20]]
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
-- Run All Tests
-- ============================================================================

#eval! do
  IO.println "╔══════════════════════════════════════════════════════════════════╗"
  IO.println "║           TAMALEAN REGRESSION TEST SUITE                        ║"
  IO.println "╚══════════════════════════════════════════════════════════════════╝"
