import TamaleanMinimal.BuiltIn
import Mathlib.Data.Multiset.Basic

-- ============================================================================
-- Tactics and Helpers for Automating Trace Construction
-- ============================================================================

-- The goal is to reduce boilerplate in executable lemma proofs.
-- Currently, each step requires:
--   1. have hs_in : s = frame + premise := by native_decide
--   2. have hs_out : s' = frame + conclusion := by native_decide
--   3. rw [hs_in, hs_out]
--   4. exact Step.mk rule frame
--
-- Limitations: Lean's macro system has difficulty with type inference for
-- multisets when metavariables are involved. The macros below provide
-- some convenience but still require explicit arguments.

-- ============================================================================
-- Helper Functions (noncomputable, for specification)
-- ============================================================================

-- Compute next state given current state and rule premise/conclusion
noncomputable def applyRule (state : Multiset TamarinFact) (premise conclusion : Multiset TamarinFact) :
    Option (Multiset TamarinFact) :=
  if premise ≤ state then
    some ((state - premise) + conclusion)
  else
    none

-- Extract frame from state and premise
def extractFrame (state premise : Multiset TamarinFact) : Multiset TamarinFact :=
  state - premise

-- ============================================================================
-- Helper Lemmas
-- ============================================================================

variable {Proto : Protocol}

-- Lemma: if premise ≤ state, then state = (state - premise) + premise
lemma state_eq_frame_add_premise (state premise : Multiset TamarinFact) (h : premise ≤ state) :
    state = (state - premise) + premise := by
  rw [Multiset.sub_add_cancel h]

-- ============================================================================
-- Simplified Step Construction
-- ============================================================================

-- The standard pattern for proving Step goals after DetailedSteps.ext:
--
--   have hs_in : s_prev = frame + premise := by native_decide
--   have hs_out : s_next = frame + conclusion := by native_decide
--   rw [hs_in, hs_out]
--   exact Step.mk rule frame
--
-- This macro provides a shorthand when the frame is the empty multiset:
macro "step_empty_frame" r:ident : tactic =>
  `(tactic| (
    have hs_in : _ = (∅ : TamarinState) + _ := by native_decide
    have hs_out : _ = (∅ : TamarinState) + _ := by native_decide
    rw [hs_in, hs_out]
    exact Step.mk $r ∅
  ))

-- For non-empty frames, the user provides the frame explicitly:
-- This is a documentation example, not a working macro (due to type inference)
--
-- Example usage pattern:
--   have hs_in : s_prev = frame + premise := by native_decide
--   have hs_out : s_next = frame + conclusion := by native_decide
--   rw [hs_in, hs_out]
--   exact Step.mk r frame

-- ============================================================================
-- Documentation: Trace Construction Patterns
-- ============================================================================

/-
## Pattern 1: Fr rule with empty frame
For rules that generate fresh values (premise = ∅):

  have hsteps_n : DetailedSteps s0 trace n s_n := by
    apply DetailedSteps.ext ra_n prev_trace (n-1)
    · exact hsteps_(n-1)
    · exact Step.mk r_n s_(n-1)

The frame is the previous state because Fr rules have empty premise.

## Pattern 2: Rule consuming some facts
For rules with non-empty premise, we need to prove multiset equalities:

  have hsteps_n : DetailedSteps s0 trace n s_n := by
    apply DetailedSteps.ext ra_n prev_trace (n-1) hsteps_(n-1)
    have hs_in : s_(n-1) = frame + premise := by native_decide
    have hs_out : s_n = frame + conclusion := by native_decide
    rw [hs_in, hs_out]
    exact Step.mk r_n frame

Where frame = s_(n-1) - premise (computed manually or by inspection).

## Choosing the frame
- If premise = ∅: frame = s_(n-1)
- If premise ⊆ s_(n-1): frame = s_(n-1) - premise (as multiset)
- The frame must satisfy: s_(n-1) = frame + premise

## Common frames
- For Fr rules: frame = previous state
- For rules consuming all of a fact: frame = state without that fact
- For rules with disjoint premise/conclusion from rest of state: frame = rest of state
-/

