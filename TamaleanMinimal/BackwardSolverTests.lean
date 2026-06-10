import TamaleanMinimal.BackwardSolver

/-!
# Backward Solver Tests

Smoke tests and regression tests for the backward search framework.
Tests cover:
- FSE lookup correctness
- performStep mechanics
- Action contradiction detection
- Proof replay validation
- The running_implies_fresh example
-/

-- ============================================================================
-- FSE Lookup Tests
-- ============================================================================

/-- minimalPSKFseLookup returns Some for Fr -/
example : (minimalPSKFseLookup (.Fr (.skolem "x" (Term.Fresh 0)))).isSome = true := by rfl

/-- minimalPSKFseLookup returns Some for Setup_I -/
example : (minimalPSKFseLookup (.Setup_I (.skolem "I" (Term.Fresh 1)) (.metaVar ⟨0⟩) (.skolem "R" (Term.Fresh 2)) (.metaVar ⟨1⟩))).isSome = true := by rfl

/-- minimalPSKFseLookup returns Some for Psk -/
example : (minimalPSKFseLookup (.Psk (.skolem "I" (Term.Fresh 1)) (.skolem "R" (Term.Fresh 2)) (.metaVar ⟨0⟩))).isSome = true := by rfl

/-- minimalPSKFseLookup returns Some for St_I_1 -/
example : (minimalPSKFseLookup (.St_I_1 (.skolem "I" (Term.Fresh 1)) (.metaVar ⟨0⟩) (.skolem "R" (Term.Fresh 2)) (.metaVar ⟨1⟩) (.metaVar ⟨2⟩))).isSome = true := by rfl

-- ============================================================================
-- Well-formedness Tests
-- ============================================================================

private lemma runningImpliesFresh_wf_test (I R n : Term) (i : Nat) :
    (runningImpliesFreshState I R n i).wf := by
  refine ⟨?_, ?_, ?_⟩
  · simp [runningImpliesFreshState]
  · intro g hg
    simp [runningImpliesFreshState] at hg
    rcases hg with rfl | rfl
    · simp [IndexVar.metaLt, FactPattern.metaLt, TermPattern.metaLt,
        TermPattern.skolem, TermPattern.metaVar, TermVar.metaLt, runningImpliesFreshState]
      decide
    · simp [IndexVar.metaLt, FactPattern.metaLt, TermPattern.metaLt,
        TermPattern.skolem, TermPattern.metaVar, TermVar.metaLt, runningImpliesFreshState]
  · simp [runningImpliesFreshState]

/-- The initial running_implies_fresh state is well-formed -/
example : (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0).wf :=
  runningImpliesFresh_wf_test (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0

-- ============================================================================
-- Proof Replay Tests
-- ============================================================================

/-- The running_implies_fresh replay validates to true (kernel reduction) -/
example : validateReplay
    (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
    minimalPSKFseLookup
    (runningImpliesFresh_wf_test (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
    runningImpliesFreshReplay1 = true := by rfl

/-- The expanded running_implies_fresh replay validates to true (kernel reduction) -/
example : validateReplay
    (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
    minimalPSKFseLookup
    (runningImpliesFresh_wf_test (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
    runningImpliesFreshReplay2 = true := by rfl

/-- The main theorem: running_implies_fresh is proved for arbitrary terms -/
example :
    ∀ dt, (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0).contradicts dt :=
  runningImpliesFresh_contradicted (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0

-- ============================================================================
-- performStep Smoke Tests
-- ============================================================================

/-- performStep succeeds on goal 0 of the initial state -/
example : (performStep
    (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
    0 minimalPSKFseLookup).isSome = true := by rfl

/-- performStep succeeds on goal 1 of the initial state -/
example : (performStep
    (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
    1 minimalPSKFseLookup).isSome = true := by rfl

-- ============================================================================
-- Action Contradiction Detection Tests
-- ============================================================================

/-- The initial state has no action contradiction (only ¬∃ Fresh(n), no ∃ yet) -/
example : (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0).hasActionContradiction = false := by rfl
