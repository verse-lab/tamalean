import TamaleanMinimal.BackwardSolver
import TamaleanMinimal.HelperLemmata
import TamaleanMinimal.Solver

/-!
# MinimalPSK Examples

Executable and backward-search examples for the MinimalPSK protocol.
-/

-- ============================================================================
-- Example 1: reveal_executable
-- Shows that there exists a trace where a Reveal action occurs.
-- ============================================================================

lemma reveal_executable : existsTrace MinimalProtocol
    (∃ i s, (ActionFact.Reveal (Term.Const s)) @ i) := by
  obtain ⟨tr, htraces, hvalid, ⟨idx, hmem⟩⟩ :=
    solveAndCheck_sound MinimalProtocol { maxDepth := 20, constants := ["A", "B"] }
      (traceHas (ActionFact.Reveal (Term.Const "A")))
      (show
        solveAndCheck MinimalProtocol { maxDepth := 20, constants := ["A", "B"] }
          (traceHas (ActionFact.Reveal (Term.Const "A"))) = true by native_decide)
  exact ⟨tr, htraces, hvalid, idx.val, "A", htraces, idx.isLt, hmem⟩

-- Same as above, but kept as a solver-focused smoke theorem.
lemma reveal_executable' : existsTrace MinimalProtocol
    (∃ i s, (ActionFact.Reveal (Term.Const s)) @ i) :=
  reveal_executable

-- ============================================================================
-- Example 2: finish_executable
-- Shows that there exists a trace where the full protocol completes (Finish action).
-- This exercises registerPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive,
-- and attacker relaying through Out -> KD -> KU -> In.
-- ============================================================================

lemma finish_executable : existsTrace MinimalProtocol
    (∃ i, ActionFact.Finish @ i) := by
  obtain ⟨tr, htraces, hvalid, ⟨idx, hmem⟩⟩ :=
    solveAndCheck_sound MinimalProtocol { maxDepth := 30, constants := ["A", "B"] }
      (traceHas ActionFact.Finish)
      (show
        solveAndCheck MinimalProtocol { maxDepth := 30, constants := ["A", "B"] }
          (traceHas ActionFact.Finish) = true by native_decide)
  exact ⟨tr, htraces, hvalid, idx.val, htraces, idx.isLt, hmem⟩

-- ============================================================================
-- Debug: print a MinimalProtocol search state
-- ============================================================================

private def padRight (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def printSearchState (ss : SearchState MinimalProtocol) : IO Unit := do
  IO.println s!"Steps: {ss.n}, freshCounter: {ss.freshCounter}"
  IO.println s!"Linear state: {repr ss.stateList}"
  IO.println s!"Persistent state: {repr ss.persistentList}"
  IO.println ""
  let entries := (ss.traceList.zip ss.ruleNames).zipIdx
  let idxWidth := max 3 (toString ss.n |>.length)
  let nameWidth := max 4 (ss.ruleNames.foldl (fun acc n => max acc n.length) 0)
  IO.println s!"  {padRight "Idx" idxWidth}  {padRight "Rule" nameWidth}  Action Label"
  IO.println s!"  {String.ofList (List.replicate idxWidth '-')}  {String.ofList (List.replicate nameWidth '-')}  ------------"
  for ((label, name), i) in entries do
    let actions := ", ".intercalate (label.map toString)
    let idx := padRight (toString i) idxWidth
    let rule := padRight name nameWidth
    IO.println s!"  {idx}  {rule}  [{actions}]"

#eval do
  let config : SearchConfig := { maxDepth := 30, constants := ["A", "B"] }
  let some ss := solve config (fun ss =>
    let hasFinish := ss.traceList.any (fun l => ActionFact.Finish ∈ l)
    if hasFinish then some ss else none)
    | IO.println "No solution found"
  printSearchState ss

-- ============================================================================
-- Example 1 (Detailed Trace version): reveal_executable_detailed
-- Same semantic example as above, lifted through the solver-produced trace.
-- ============================================================================

lemma reveal_executable_detailed_trace :
    ∃ tr : Trace,
      Traces (Proto := MinimalProtocol) tr ∧
      Valid (Proto := MinimalProtocol) tr ∧
      ∃ i s, atIdx MinimalProtocol tr (ActionFact.Reveal (Term.Const s)) i := by
  exact reveal_executable

-- ============================================================================
-- Backward Search Examples
-- ============================================================================

private abbrev tvA : TermVar := .metaVar ⟨0⟩
private abbrev tvB : TermVar := .metaVar ⟨1⟩
private abbrev tvS : TermVar := .metaVar ⟨2⟩
private abbrev tvT : TermVar := .metaVar ⟨2⟩
private abbrev idx0 : IndexVar := .metaIdx ⟨0⟩

private def attackConstraints : MinimalDetailedTrace → TermValuation → Prop :=
  fun _ _ => True

-- ============================================================================
-- Example: nonce_secrecy (backward search)
-- ============================================================================

/-- Negated nonce secrecy setup:
    Secret(A,B,s) and K(s) are both required as action goals. -/
def setup_nonce_secrecy : @BackwardSearchState MinimalProtocol :=
  { constraints := attackConstraints
    goals := [.actionGoal (.Secret tvA tvB tvS) idx0,
              .actionGoal (.K tvS) idx0]
    indexConstraints := []
    actionConstraints := []
    nextIndexMeta := ⟨1⟩
    nextTermMeta := ⟨3⟩ }

example : (performActionStep setup_nonce_secrecy 0 minimalPSKAfseLookup).isSome = true := by
  rfl

example : (minimalPSKAfseLookup (.Secret tvA tvB tvS)).isSome = true := by
  rfl

-- ============================================================================
-- Example: noninjective_agreement_A (backward search)
-- ============================================================================

/-- Negated noninjective agreement for initiator commit:
    Commit('I','R', <<A,B>,t>) is the action goal to explain backwards. -/
def setup_noninjective_agreement_A : @BackwardSearchState MinimalProtocol :=
  { constraints := attackConstraints
    goals := [.actionGoal
      (.Commit (.concrete (Term.Const "I")) (.concrete (Term.Const "R"))
        (.concrete (Term.Pair (Term.Pair (Term.Const "A") (Term.Const "B")) (Term.Fresh 0))))
      idx0]
    indexConstraints := []
    actionConstraints := []
    nextIndexMeta := ⟨1⟩
    nextTermMeta := ⟨0⟩ }

example : (performActionStep setup_noninjective_agreement_A 0 minimalPSKAfseLookup).isSome = true := by
  rfl

-- ============================================================================
-- Example: noninjective_agreement_B (backward search)
-- ============================================================================

/-- Negated noninjective agreement for responder commit:
    Commit('R','I', <<A,B>,t>) is the action goal to explain backwards. -/
def setup_noninjective_agreement_B : @BackwardSearchState MinimalProtocol :=
  { constraints := attackConstraints
    goals := [.actionGoal
      (.Commit (.concrete (Term.Const "R")) (.concrete (Term.Const "I"))
        (.concrete (Term.Pair (Term.Pair (Term.Const "A") (Term.Const "B")) (Term.Fresh 0))))
      idx0]
    indexConstraints := []
    actionConstraints := []
    nextIndexMeta := ⟨1⟩
    nextTermMeta := ⟨0⟩ }

example : (performActionStep setup_noninjective_agreement_B 0 minimalPSKAfseLookup).isSome = true := by
  rfl

-- ============================================================================
-- Example: injective_agreement_A (backward search)
-- ============================================================================

/-- The injective-agreement search starts from the same commit source as the
    noninjective agreement example; uniqueness/injectivity is a separate protocol
    invariant, while the backward step explains the commit action. -/
def setup_injective_agreement_A : @BackwardSearchState MinimalProtocol :=
  setup_noninjective_agreement_A

example : (performActionStep setup_injective_agreement_A 0 minimalPSKAfseLookup).isSome = true := by
  rfl

-- ============================================================================
-- Certified backward-search replay example
-- ============================================================================

example :
    ∀ dt, (runningImpliesFreshState (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0).contradicts dt :=
  runningImpliesFresh_contradicted (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0
