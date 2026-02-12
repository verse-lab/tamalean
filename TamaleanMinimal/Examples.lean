import TamaleanMinimal.Fact
import TamaleanMinimal.HelperLemmata
import TamaleanMinimal.Rule
import TamaleanMinimal.Solver
import TamaleanMinimal.Term
import TamaleanMinimal.LegacyBackwardSolver

open MinimalPSK

-- ============================================================================
-- Example 1: reveal_executable
-- Shows that there exists a trace where a Reveal action occurs
-- ============================================================================

lemma reveal_executable : existsTrace MinimalProtocol
    (∃ i s, (ActionFact.Reveal (Term.Const s)) @ i) := by
  let s0 : TamarinState := ∅
  let l1 : ActionLabel := { ActionFact.Fresh (Term.Fresh 0) }
  let s1 : TamarinState := { TamarinFact.Fr (Term.Fresh 0) }
  let l2 : ActionLabel := { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
  let s2 : TamarinState := { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
  let l3 : ActionLabel := { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") }
  let s3 : TamarinState := { TamarinFact.Out (Term.Fresh 0) }
  have hsteps0 : Steps (Proto := MinimalProtocol) s0 [] 0 s0 :=
    by
      apply Steps.rfl
  have hsteps1 : Steps (Proto := MinimalProtocol) s0 [l1] 1 s1 :=
    by
      apply Steps.ext (Rule.builtIn (BuiltInRule.fr (by { unfold IsFresh; simp }))) []
      {
        apply Steps.rfl
      }
      {
        apply Step.mk (Rule.builtIn (BuiltInRule.fr (by { unfold IsFresh; simp }))) ∅
      }
  have hstep2 : Steps (Proto := MinimalProtocol) s0 [l1, l2] 2 s2 :=
    by
      apply Steps.ext (Rule.protocol (MinimalProtocolRule.registerPsk (by { unfold IsFresh; simp }) (by { unfold IsConst; simp }) (by { unfold IsConst; simp }))) [l1]
      {
        exact hsteps1
      }
      {
        apply Step.mk (Rule.protocol (MinimalProtocolRule.registerPsk (by { unfold IsFresh; simp }) (by { unfold IsConst; simp }) (by { unfold IsConst; simp }))) ∅
      }
  have hstep3 : Steps (Proto := MinimalProtocol) s0 [l1, l2, l3] 3 s3 :=
    by
      apply Steps.ext (Rule.protocol MinimalProtocolRule.revealPsk) [l1, l2]
      {
        exact hstep2
      }
      {
        apply Step.mk (Rule.protocol MinimalProtocolRule.revealPsk) ∅
      }
  have htraces : Traces (Proto := MinimalProtocol) [l1, l2, l3] :=
    by
      apply Traces.mk
      apply Exists.intro 3
      apply Exists.intro s3
      exact hstep3
  apply Exists.intro [l1, l2, l3]
  refine ⟨htraces, ?_, ?_⟩
  · -- Valid [l1, l2, l3]
    intro f1 f2 i j h1 h2 hij
    exfalso; apply hij
    unfold atIdx at h1 h2
    obtain ⟨_, hi, hf1⟩ := h1
    obtain ⟨_, hj, hf2⟩ := h2
    simp at hi hj
    have hi0 : i = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rfl
      · simp [l2] at hf1
      · simp [l3] at hf1
    have hj0 : j = 0 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rfl
      · simp [l2] at hf2
      · simp [l3] at hf2
    omega
  · apply Exists.intro 2
    apply Exists.intro "A"
    unfold atIdx
    apply And.intro htraces
    simp
    unfold l3
    simp

-- Same as above, but proved automatically by the certified solver
lemma reveal_executable' : existsTrace MinimalProtocol
    (∃ i s, (ActionFact.Reveal (Term.Const s)) @ i) := by
  let revealCheck : Bool :=
    solveAndCheck MinimalProtocol { maxDepth := 10, constants := ["A", "B"] }
      (traceHas (ActionFact.Reveal (Term.Const "A")))
  obtain ⟨tr, htraces, hvalid, ⟨⟨idx, hidx⟩, hmem⟩⟩ :=
    solveAndCheck_sound MinimalProtocol _ _ (show revealCheck = true by native_decide)
  exact ⟨tr, htraces, hvalid, idx, "A", htraces, hidx, hmem⟩

-- ============================================================================
-- Example 2: finish_executable
-- Shows that there exists a trace where the full protocol completes (Finish action)
-- This exercises the full protocol: registerPsk → initA → initB → i1Send →
-- r1Receive → b2Send → a2Receive (with attacker relaying messages)
-- ============================================================================

lemma finish_executable : existsTrace MinimalProtocol
    (∃ i, ActionFact.Finish @ i) := by
  obtain ⟨tr, htraces, hvalid, ⟨⟨idx, hidx⟩, hmem⟩⟩ :=
    solveAndCheck_sound MinimalProtocol _ _ (show
      solveAndCheck MinimalProtocol { maxDepth := 50, constants := ["A", "B"] }
        (traceHas ActionFact.Finish) = true by native_decide)
  exact ⟨tr, htraces, hvalid, idx, htraces, hidx, hmem⟩

-- ============================================================================
-- Debug: print a MinimalProtocol search state
-- ============================================================================

private def padRight (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def printSearchState (ss : SearchState MinimalProtocol) : IO Unit := do
  IO.println s!"Steps: {ss.n}, freshCounter: {ss.freshCounter}"
  IO.println s!"State: {repr ss.stateList}"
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

-- #eval uses the compiler, where Multiset.toList is available
#eval do
  let config : SearchConfig := { maxDepth := 100, constants := ["A", "B"] }
  let some ss := solve config (fun ss =>
    let hasFinish := ss.traceList.any (fun l => ActionFact.Finish ∈ l)
    if hasFinish then some ss else none)
    | IO.println "No solution found"
  printSearchState ss

-- ============================================================================
-- Example 1 (Detailed Trace version): reveal_executable_detailed
-- Same as above but using DetailedTrace for deterministic execution
-- ============================================================================

lemma reveal_executable_detailed :
    ∃ dt : MinimalDetailedTrace,
      DetailedTraces dt ∧
      ∃ i s, detailedAtIdx dt (ActionFact.Reveal (Term.Const s)) i :=
  by
    let s0 : TamarinState := ∅
    let s1 : TamarinState := { TamarinFact.Fr (Term.Fresh 0) }
    let s2 : TamarinState := { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
    let s3 : TamarinState := { TamarinFact.Out (Term.Fresh 0) }

    have hfr : IsFresh (Term.Fresh 0) := by unfold IsFresh; simp
    have hA : IsConst (Term.Const "A") := by unfold IsConst; simp
    have hB : IsConst (Term.Const "B") := by unfold IsConst; simp

    let r1 : MinimalRule ∅ { ActionFact.Fresh (Term.Fresh 0) } { TamarinFact.Fr (Term.Fresh 0) } :=
      Rule.builtIn (BuiltInRule.fr hfr)
    let r2 : MinimalRule { TamarinFact.Fr (Term.Fresh 0) } { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) } { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) } :=
      Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)
    let r3 : MinimalRule { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) } { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") } { TamarinFact.Out (Term.Fresh 0) } :=
      Rule.protocol MinimalProtocolRule.revealPsk

    let ra1 : MinimalRuleApplication := ⟨∅, { ActionFact.Fresh (Term.Fresh 0) }, { TamarinFact.Fr (Term.Fresh 0) }, r1⟩
    let ra2 : MinimalRuleApplication := ⟨{ TamarinFact.Fr (Term.Fresh 0) }, { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, r2⟩
    let ra3 : MinimalRuleApplication := ⟨{ TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") }, { TamarinFact.Out (Term.Fresh 0) }, r3⟩

    let dt : MinimalDetailedTrace := [ra1, ra2, ra3]

    have hsteps1 : DetailedSteps s0 [ra1] 1 s1 :=
      by
        apply DetailedSteps.ext ra1 []
        · apply DetailedSteps.rfl
        · apply Step.mk r1 ∅

    have hsteps2 : DetailedSteps s0 [ra1, ra2] 2 s2 :=
      by
        apply DetailedSteps.ext ra2 [ra1]
        · exact hsteps1
        · apply Step.mk r2 ∅

    have hsteps3 : DetailedSteps s0 [ra1, ra2, ra3] 3 s3 :=
      by
        apply DetailedSteps.ext ra3 [ra1, ra2]
        · exact hsteps2
        · apply Step.mk r3 ∅

    have hdtTraces : DetailedTraces dt :=
      by
        apply DetailedTraces.mk
        apply Exists.intro 3
        apply Exists.intro s3
        exact hsteps3

    apply Exists.intro dt
    apply And.intro hdtTraces
    apply Exists.intro 2
    apply Exists.intro "A"
    unfold detailedAtIdx
    apply And.intro hdtTraces
    have hlt : 2 < dt.length := by unfold dt; simp
    apply Exists.intro hlt
    unfold dt ra3
    simp

-- ============================================================================
-- Backward Search Examples
-- ============================================================================

-- ============================================================================
-- Example: nonce_secrecy (backward search)
-- ============================================================================

/-- The nonce_secrecy property (matching Tamarin):
    ∀ A B s #i. Secret(A,B,s) @ i
      ==> not (Ex #j. K(s) @j)
          | (Ex X #r. Reveal(X) @ r & Honest(X) @i)

    Negation (attack scenario):
    Secret(A,B,s) @ i ∧ K(s) @ j ∧ ¬(∃ X r. Reveal(X) @ r ∧ Honest(X) @ i)

    The search tracks all actions on the trace. When both Honest(X) and Reveal(X)
    appear on the trace, this witnesses the existential and contradicts the attack. -/
def setup_nonce_secrecy : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mS := SymTerm.metaVar 2
  { goals := [.actionSource (.Secret mA mB mS),
              .actionSource (.K mS)]
    cs := cs
    traceActions := []
    resolvedGoals := []
    depth := 0 }

#eval! do
  IO.println "=== nonce_secrecy (backward search) ==="
  match backwardSearch setup_nonce_secrecy 500 with
  | some tree =>
    IO.println "✓ All branches closed!"
    printProofTree tree
  | none =>
    IO.println "✗ Search did not complete"

-- ============================================================================
-- Example: noninjective_agreement_A (backward search)
-- ============================================================================

/-- noninjective_agreement_A:
    ∀ A B t #i. Commit('I', 'R', <A, B, t>) @ i
      ==> (Ex #j. Running('I', 'R', <A, B, t>) @j)
          | (Ex C #r. Reveal(C) @ r & Honest(C) @ i)

    Negation (attack scenario):
    Commit('I', 'R', <A, B, t>) @ i ∧ ¬Running('I', 'R', <A, B, t>) ∧ ¬(Reveal ∧ Honest)

    Contradiction occurs when:
    1. Reveal(C) ∧ Honest(C) on trace, OR
    2. Running('I', 'R', <A, B, t>) on trace (witnesses the existential) -/
def setup_noninjective_agreement_A : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mT := SymTerm.metaVar 2
  { goals := [.actionSource (.Commit (.const "I") (.const "R") (.pair (.pair mA mB) mT))]
    cs := cs
    traceActions := []
    resolvedGoals := []
    depth := 0 }

#eval! do
  IO.println "\n=== noninjective_agreement_A (backward search) ==="
  match backwardSearch setup_noninjective_agreement_A 500 with
  | some tree =>
    IO.println "✓ All branches closed!"
    printProofTree tree
  | none =>
    IO.println "✗ Search did not complete (need Running witness extension)"

-- ============================================================================
-- Example: noninjective_agreement_B (backward search)
-- ============================================================================

/-- noninjective_agreement_B:
    ∀ A B t #i. Commit('R', 'I', <A, B, t>) @ i
      ==> (Ex #j. Running('R', 'I', <A, B, t>) @j)
          | (Ex C #r. Reveal(C) @ r & Honest(C) @ i) -/
def setup_noninjective_agreement_B : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mT := SymTerm.metaVar 2
  { goals := [.actionSource (.Commit (.const "R") (.const "I") (.pair (.pair mA mB) mT))]
    cs := cs
    traceActions := []
    resolvedGoals := []
    depth := 0 }

#eval! do
  IO.println "\n=== noninjective_agreement_B (backward search) ==="
  match backwardSearch setup_noninjective_agreement_B 500 with
  | some tree =>
    IO.println "✓ All branches closed!"
    printProofTree tree
  | none =>
    IO.println "✗ Search did not complete (need Running witness extension)"

-- ============================================================================
-- Example: injective_agreement_A (backward search)
-- ============================================================================

/-- injective_agreement_A:
    ∀ A B t #i. Commit('I', 'R', <A, B, t>) @ i
      ==> ((Ex #j. Running('I', 'R', <A, B, t>) @j)
           & (All #ii. Commit('I', 'R', <A, B, t>) @ ii ==> #i = #ii))
          | (Ex C #r. Reveal(C) @ r & Honest(C) @ i)

    Note: The injectivity part (All #ii. Commit @ ii ==> #i = #ii) requires additional
    mechanism to track. For this protocol, once we prove Running exists, the injective
    agreement follows from the protocol structure (each session produces one Commit).

    For the backward search, we use the same setup as noninjective - the search proves
    that Running must exist (or Reveal of honest party), which is the main part.
    The injectivity would need to be proven separately via protocol invariants. -/
def setup_injective_agreement_A : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mT := SymTerm.metaVar 2
  { goals := [.actionSource (.Commit (.const "I") (.const "R") (.pair (.pair mA mB) mT))]
    cs := cs
    traceActions := []
    resolvedGoals := []
    depth := 0 }

#eval! do
  IO.println "\n=== injective_agreement_A (backward search) ==="
  IO.println "(Note: injectivity part requires separate proof via protocol invariants)"
  match backwardSearch setup_injective_agreement_A 500 with
  | some tree =>
    IO.println "✓ All branches closed - Running witness found!"
    -- Print summary instead of full tree (same as noninjective_agreement_A)
    IO.println "  (same proof tree as noninjective_agreement_A)"
  | none =>
    IO.println "✗ Search did not complete"
