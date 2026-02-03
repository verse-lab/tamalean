import TamaleanMinimal.BuiltIn
import Mathlib.Data.Multiset.Basic

-- ============================================================================
-- Protocol-Independent Reflection-based Trace Verification
-- ============================================================================
--
-- This file contains the core infrastructure for reflection-based trace
-- verification that works for any protocol. Protocol-specific definitions
-- (rule tags, step constructors) should be defined separately.
--
-- Approach: Define traces as data, verify validity computationally, then
-- lift to proofs. This allows writing:
--
--   def myTrace := [step1, step2, ...]
--   theorem executable : ... := trace_valid_of_decide myTrace (by native_decide)
--
-- The key is making trace validity decidable so native_decide can verify it.

-- ============================================================================
-- Trace Specification as Data
-- ============================================================================

-- A step specification captures premise, action label, and conclusion as data
structure StepSpec where
  premise : List TamarinFact
  action : List ActionFact
  conclusion : List TamarinFact
  deriving DecidableEq

-- A trace specification is a list of steps
abbrev TraceSpec := List StepSpec

-- Convert lists to multisets
def StepSpec.premiseMultiset (s : StepSpec) : Multiset TamarinFact :=
  Multiset.ofList s.premise

def StepSpec.actionMultiset (s : StepSpec) : Multiset ActionFact :=
  Multiset.ofList s.action

def StepSpec.conclusionMultiset (s : StepSpec) : Multiset TamarinFact :=
  Multiset.ofList s.conclusion

-- ============================================================================
-- Computable State Transitions
-- ============================================================================

-- Check if premise is a subset of state (decidable for finite multisets)
def premiseSubset (state : List TamarinFact) (premise : List TamarinFact) : Bool :=
  premise.all (fun f => state.count f >= premise.count f)

-- Apply a step: remove premise facts, add conclusion facts
-- Returns none if premise is not satisfied
def applyStepSpec (state : List TamarinFact) (step : StepSpec) : Option (List TamarinFact) :=
  if premiseSubset state step.premise then
    -- Remove premise facts one by one
    let stateAfterRemove := step.premise.foldl (fun s f => s.erase f) state
    -- Add conclusion facts
    some (stateAfterRemove ++ step.conclusion)
  else
    none

-- Execute a trace from initial state, returning final state or none if invalid
def executeTrace (steps : TraceSpec) : Option (List TamarinFact) :=
  steps.foldlM (fun state step => applyStepSpec state step) []

-- Check if a trace is valid (can be executed from empty state)
def isValidTrace (steps : TraceSpec) : Bool :=
  (executeTrace steps).isSome

-- ============================================================================
-- Computing Intermediate States
-- ============================================================================

-- Execute trace and collect all intermediate states
def executeTraceWithStates (steps : TraceSpec) : Option (List (List TamarinFact)) :=
  let rec go (steps : TraceSpec) (state : List TamarinFact) (acc : List (List TamarinFact)) :
      Option (List (List TamarinFact)) :=
    match steps with
    | [] => some (acc ++ [state])
    | step :: rest =>
      match applyStepSpec state step with
      | none => none
      | some newState => go rest newState (acc ++ [state])
  go steps [] [[]]

-- Get the state at a specific step index (0 = initial state)
def getStateAt (steps : TraceSpec) (idx : Nat) : Option (List TamarinFact) :=
  match executeTraceWithStates steps with
  | none => none
  | some states => states[idx]?

-- ============================================================================
-- Utility Functions
-- ============================================================================

-- Convert List to Multiset
def listToMultiset (l : List TamarinFact) : Multiset TamarinFact :=
  Multiset.ofList l

-- Note: Converting Multiset to List requires Quot.unquot which is unsafe.
-- Instead of RuleApplication.toStepSpec, we define RuleTag.toStepSpec directly
-- in TraceReflection.lean using the rule parameters.

-- ============================================================================
-- Soundness Lemmas: Connecting Computational Validity to Proofs
-- ============================================================================

-- Key lemma: premiseSubset implies multiset subset
lemma premiseSubset_implies_le (state premise : List TamarinFact)
    (h : premiseSubset state premise = true) :
    (premise : Multiset TamarinFact) ≤ (state : Multiset TamarinFact) := by
  unfold premiseSubset at h
  rw [List.all_eq_true] at h
  rw [Multiset.le_iff_count]
  intro a
  by_cases ha : a ∈ premise
  · have hcount := h a ha
    simp only [decide_eq_true_eq, ge_iff_le] at hcount
    simp only [Multiset.coe_count]
    exact hcount
  · simp only [Multiset.coe_count]
    have hcount_zero : premise.count a = 0 := List.count_eq_zero_of_not_mem ha
    omega

-- Helper: List.foldl erase corresponds to multiset subtraction
-- We need to be careful with coercions: the foldl operates on Lists
lemma foldl_erase_eq_sub (state premise : List TamarinFact) :
    (↑(premise.foldl (fun s f => List.erase s f) state) : Multiset TamarinFact) =
    (↑state : Multiset TamarinFact) - (↑premise : Multiset TamarinFact) := by
  induction premise generalizing state with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    -- Goal: ↑(xs.foldl (fun s f => s.erase f) (state.erase x)) = ↑state - ↑(x :: xs)
    rw [ih (state.erase x)]
    -- Goal: ↑(state.erase x) - ↑xs = ↑state - ↑(x :: xs)
    -- Use Multiset.coe_erase: (↑l).erase a = ↑(l.erase a)
    rw [← Multiset.coe_erase]
    -- Goal: (↑state).erase x - ↑xs = ↑state - ↑(x :: xs)
    -- ↑(x :: xs) = x ::ₘ ↑xs (by Multiset.cons_coe)
    rw [← Multiset.cons_coe]
    -- Goal: (↑state).erase x - ↑xs = ↑state - (x ::ₘ ↑xs)
    -- Use Multiset.sub_cons: s - a ::ₘ t = s.erase a - t
    rw [Multiset.sub_cons]
    -- Done

-- Key lemma: applyStepSpec corresponds to state transition
lemma applyStepSpec_eq (state : List TamarinFact) (step : StepSpec)
    (h : premiseSubset state step.premise = true) :
    applyStepSpec state step = some ((step.premise.foldl (fun s f => s.erase f) state) ++ step.conclusion) := by
  unfold applyStepSpec
  simp only [h, ↓reduceIte]

-- Main soundness lemma: if applyStepSpec succeeds, we can construct the multiset equality
lemma applyStepSpec_multiset (state : List TamarinFact) (step : StepSpec)
    (newState : List TamarinFact)
    (h : applyStepSpec state step = some newState) :
    (newState : Multiset TamarinFact) = ((state : Multiset TamarinFact) - (step.premise : Multiset TamarinFact)) + (step.conclusion : Multiset TamarinFact) := by
  unfold applyStepSpec at h
  split at h
  case isTrue hprem =>
    injection h with heq
    rw [← heq]
    -- Use Multiset.coe_add: ↑s + ↑t = ↑(s ++ t)
    rw [← Multiset.coe_add]
    congr 1
    exact foldl_erase_eq_sub state step.premise
  case isFalse => contradiction

-- Check if a trace has a Finish action
def hasFinishAction (steps : TraceSpec) : Bool :=
  steps.any (fun s => s.action.any (fun a => a == ActionFact.Finish))

-- Check if a specific action appears in a trace
def hasAction (steps : TraceSpec) (a : ActionFact) : Bool :=
  steps.any (fun s => s.action.any (fun a' => a' == a))

-- ============================================================================
-- Built-in Rule Step Constructors (Protocol-Independent)
-- ============================================================================

-- These steps work for any protocol since they use built-in rules

-- Fresh rule step: [] --[Fresh(f)]--> [Fr(f)]
def frStep (n : Nat) : StepSpec :=
  { premise := []
  , action := [ActionFact.Fresh (Term.Fresh n)]
  , conclusion := [TamarinFact.Fr (Term.Fresh n)] }

-- irecv step: [Out(m)] --> [KD(m)]
def irecvStep (m : Term) : StepSpec :=
  { premise := [TamarinFact.Out m]
  , action := []
  , conclusion := [TamarinFact.KD m] }

-- coerce step: [KD(m)] --[KU(m)]--> [KU(m)]
def coerceStep (m : Term) : StepSpec :=
  { premise := [TamarinFact.KD m]
  , action := [ActionFact.KU m]
  , conclusion := [TamarinFact.KU m] }

-- isend step: [KU(m)] --[K(m)]--> [In(m)]
def isendStep (m : Term) : StepSpec :=
  { premise := [TamarinFact.KU m]
  , action := [ActionFact.K m]
  , conclusion := [TamarinFact.In m] }

-- Forwarding chain: Out(m) → In(m) via irecv, coerce, isend
def forwardSteps (m : Term) : List StepSpec :=
  [irecvStep m, coerceStep m, isendStep m]

-- ============================================================================
-- Built-in Rule Constructors (Parameterized by Protocol)
-- ============================================================================

-- These create actual Rule proofs for built-in rules

-- For the Fr rule:
def frRuleFromTag (Proto : Protocol) (n : Nat) : Rule (Proto := Proto)
    ∅ {ActionFact.Fresh (Term.Fresh n)} {TamarinFact.Fr (Term.Fresh n)} :=
  Rule.builtIn (BuiltInRule.fr (f := Term.Fresh n) trivial)

-- For irecv rule:
def irecvRuleFromTag (Proto : Protocol) (m : Term) : Rule (Proto := Proto)
    {TamarinFact.Out m} ∅ {TamarinFact.KD m} :=
  Rule.builtIn (BuiltInRule.irecv (x := m))

-- For coerce rule:
def coerceRuleFromTag (Proto : Protocol) (m : Term) : Rule (Proto := Proto)
    {TamarinFact.KD m} {ActionFact.KU m} {TamarinFact.KU m} :=
  Rule.builtIn (BuiltInRule.coerce (x := m))

-- For isend rule:
def isendRuleFromTag (Proto : Protocol) (m : Term) : Rule (Proto := Proto)
    {TamarinFact.KU m} {ActionFact.K m} {TamarinFact.In m} :=
  Rule.builtIn (BuiltInRule.isend (x := m))

-- ============================================================================
-- Matching StepSpec to Built-in Rules
-- ============================================================================

-- Returns the fresh term if the step matches the Fr rule pattern
def matchFrRule (s : StepSpec) : Option Term :=
  match s.premise, s.conclusion with
  | [], [TamarinFact.Fr f] =>
    match f with
    | Term.Fresh _ => some f
    | _ => none
  | _, _ => none

-- Lemma: if matchFrRule returns some f, then the step matches the Fr rule
lemma matchFrRule_spec (s : StepSpec) (f : Term) (h : matchFrRule s = some f) :
    IsFresh f ∧ s.premise = [] ∧ s.conclusion = [TamarinFact.Fr f] := by
  simp only [matchFrRule] at h
  match hp : s.premise, hc : s.conclusion with
  | [], [TamarinFact.Fr f'] =>
    simp only [hp, hc] at h
    match f' with
    | Term.Fresh n =>
      simp only [Option.some.injEq] at h
      constructor
      · exact h ▸ trivial
      · constructor <;> simp only [hp, hc, h]
    | Term.Const _ => simp at h
    | Term.Hash _ => simp at h
    | Term.SEnc _ _ => simp at h
    | Term.Pair _ _ => simp at h
  | [], [] => simp [hp, hc] at h
  | [], [TamarinFact.In _] => simp [hp, hc] at h
  | [], [TamarinFact.Out _] => simp [hp, hc] at h
  | [], [TamarinFact.KD _] => simp [hp, hc] at h
  | [], [TamarinFact.KU _] => simp [hp, hc] at h
  | [], [TamarinFact.Psk _ _ _] => simp [hp, hc] at h
  | [], [TamarinFact.Setup_I _ _ _ _] => simp [hp, hc] at h
  | [], [TamarinFact.Setup_R _ _ _ _] => simp [hp, hc] at h
  | [], [TamarinFact.St_I_1 _ _ _ _ _] => simp [hp, hc] at h
  | [], [TamarinFact.St_R_1 _ _ _ _ _] => simp [hp, hc] at h
  | [], [TamarinFact.St_I_2 _ _ _ _ _] => simp [hp, hc] at h
  | [], [TamarinFact.St_R_2 _ _ _ _ _] => simp [hp, hc] at h
  | [], _ :: _ :: _ => simp [hp, hc] at h
  | _ :: _, _ => simp [hp, hc] at h

-- ============================================================================
-- Main Automation Strategy
-- ============================================================================

-- The key insight: We can use native_decide for multiset equality proofs
-- because Multiset equality is decidable when the element type has DecidableEq.

-- Example: Prove that two list-derived multisets are equal
example : (Multiset.ofList [TamarinFact.Fr (Term.Fresh 0)] : Multiset TamarinFact) =
          {TamarinFact.Fr (Term.Fresh 0)} := by native_decide

-- Example: More complex multiset equality
example : (Multiset.ofList [TamarinFact.Fr (Term.Fresh 0), TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 1)] : Multiset TamarinFact) =
          {TamarinFact.Fr (Term.Fresh 0), TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 1)} := by native_decide

-- ============================================================================
-- Soundness Framework Overview
-- ============================================================================

-- The main theorem we want to prove (protocol-specifically):
-- If executeTrace succeeds, we can build a DetailedTrace

-- This requires:
-- 1. For each step, we can build the corresponding Rule
-- 2. For each step, we can build the Step proof
-- 3. We can chain all steps into DetailedSteps

-- The Step proof requires showing:
--   state_in = frame + premise
--   state_out = frame + conclusion
-- where frame = state_in - premise

-- Since executeTrace computes the states, we know the multiset
-- equalities hold computationally. We use native_decide to lift these
-- to proofs.

-- ============================================================================
-- Documentation: Extending for New Protocols
-- ============================================================================

/-
To use this infrastructure for a new protocol:

1. Define protocol-specific step constructors:
   ```
   def myProtocolStep1 (args...) : StepSpec := { ... }
   def myProtocolStep2 (args...) : StepSpec := { ... }
   ```

2. Define a RuleTag inductive for your protocol:
   ```
   inductive MyRuleTag where
     -- Built-in rules (use same pattern)
     | fr (n : Nat)
     | irecv (m : Term)
     | coerce (m : Term)
     | isend (m : Term)
     -- Protocol-specific rules
     | myRule1 (args...)
     | myRule2 (args...)
   ```

3. Implement RuleTag.toStepSpec using your step constructors

4. Implement RuleTag.toRuleApplication using your protocol's Rule type

5. Define your tagged trace and verify with #eval isValidTaggedTrace

6. Use the soundness theorem to lift to DetailedTraces proofs
-/

