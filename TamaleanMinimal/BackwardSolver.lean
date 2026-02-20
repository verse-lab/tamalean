import TamaleanMinimal.BackwardSolverGeneric
import TamaleanMinimal.Rule

/-!
# Backward Solver — MinimalPSK Protocol

Protocol-specific backward search components for the MinimalPSK protocol.
Contains `FactSourceEnumeration` instances for each fact produced by protocol rules
(`frSourceEnumeration`, `setupISourceEnumeration`, `pskSourceEnumeration`),
the FSE lookup function (`minimalPSKFseLookup`), and a worked example proving
the "Running implies Fresh" property via `replayToProof`.

Protocol-independent infrastructure is in `BackwardSolverGeneric.lean`.
-/

-- ============================================================================
-- MinimalPSK FactSourceEnumeration Instances (Framework Usage Example)
-- ============================================================================

/-- FactSourceEnumeration for Fr(t): the only rule producing Fr is the built-in fr rule.
    When Fr(t.eval tv) is in the state, Fr_implies_creation gives us ∃ k, Fresh (t.eval tv) at k. -/
def frSourceEnumeration (t : TermVar) : @FactSourceEnumeration MinimalProtocol (.Fr t) where
  sources := [{ name := "fr"
                newConstraints := fun dt tv => ∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh (t.eval tv)) k
                premises := []
                actionFacts := [.Fresh t]
                actionFactsSound := by
                  intro afp hmem dt tv hnew
                  simp at hmem; subst hmem
                  simp [ActionExistenceConstraint.semanticMeaning, ActionFactPattern.eval]
                  exact hnew }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by simp [ActionFactPattern.termVars, FactPattern.termVars],
           by intro tv htv; simp at htv⟩
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    refine ⟨_, List.Mem.head _, ?_⟩
    -- Fr was produced by the built-in fr rule at some step idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    refine ⟨idx', hidx, ?_, by intro p hp; simp at hp⟩
    -- newConstraints: ∃ k, Fresh n at k
    unfold factOccursAt at hfact
    obtain ⟨dt', tail, s', hdt_eq, hsteps, hFr_in_s⟩ := hfact
    obtain ⟨k, _, hFresh_k, _⟩ := Fr_implies_creation hsteps hFr_in_s
    refine ⟨k, ?_⟩
    have htraces' : DetailedTraces (dt' ++ tail) := by rw [hdt_eq]; exact htraces
    have := detailedAtIdx_transitive hFresh_k htraces'
    rw [hdt_eq] at this
    exact this

/-- FactSourceEnumeration for Setup_I: the only rule producing Setup_I is initA.
    When Setup_I(I, sid, R, psk) is in the state, it was produced by initA,
    which consumed Fr(sid) and Psk(I, R, psk) from the state at the rule's step.

    ## General Pattern for Implementing FSE for an Arbitrary Fact

    To implement `FactSourceEnumeration` for a fact `f` in a protocol:

    1. **Identify all rules producing `f`**: Scan `ProtocolRule` for rules with `f ∈ Q`
       (conclusion). Each such rule becomes one entry in `sources`.

    2. **For each producing rule**: Create a `FactSource` with:
       - `name`: human-readable rule name
       - `newConstraints`: additional conditions learned (often `fun _ => True`)
       - `premises`: the TamarinFacts consumed by the rule. The framework handles
         introducing a fresh index meta variable j for the rule step and creating
         `factGoal p j` subgoals for each premise p.

    3. **Prove completeness**: Use `factOccursAt_ruleAppliedAt` to get the producing
       rule and its step `idx'`, then case-split on rules (`cases r`). For each case:
       - Built-in rules: `simp at hq` to eliminate non-producing rules
       - Protocol rules: `cases pr` to match the specific rule constructor
       - For the matching rule: provide `idx'` as the witness for `j`, `hidx` for
         `j < i`, and use `ruleAppliedAt_factOccursAt` to show premises occur at `idx'`. -/
def setupISourceEnumeration (a b c d : TermVar) :
    @FactSourceEnumeration MinimalProtocol (.Setup_I a b c d) where
  sources := [{ name := "initA"
                newConstraints := fun _ _ => True
                premises := [.Fr b, .Psk a c d]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; simp [FactPattern.termVars] at htv ⊢; tauto⟩
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    -- Setup_I was produced by some rule at idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    -- Case split: only initA produces Setup_I
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @initA sid' I' R' psk' hid hI hR =>
        simp at hq
        obtain ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩ := hq
        refine ⟨_, List.Mem.head _, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        cases hp with
        | inl hfr =>
          subst hfr; simp [FactPattern.eval]
          rw [hb_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
        | inr hpsk =>
          subst hpsk; simp [FactPattern.eval]
          rw [ha_eq, hc_eq, hd_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

/-- FactSourceEnumeration for Psk(a, b, c): the only rule producing Psk is registerPsk.
    registerPsk consumes Fr(psk) and produces Psk(A, B, psk). -/
def pskSourceEnumeration (a b c : TermVar) :
    @FactSourceEnumeration MinimalProtocol (.Psk a b c) where
  sources := [{ name := "registerPsk"
                newConstraints := fun _ _ => True
                premises := [.Fr c]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; simp [FactPattern.termVars] at htv ⊢; tauto⟩
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @registerPsk psk' A' B' hfr hA hB =>
        simp at hq
        obtain ⟨ha_eq, hb_eq, hc_eq⟩ := hq
        refine ⟨_, List.Mem.head _, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp [FactPattern.eval]
        rw [hc_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

-- ============================================================================
-- FSE Lookup
-- ============================================================================

/-- FSE lookup for MinimalPSK protocol.
    Maps each fact pattern to its FactSourceEnumeration (if available). -/
def minimalPSKFseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration MinimalProtocol fp)
  | .Fr t => some (frSourceEnumeration t)
  | .Setup_I a b c d => some (setupISourceEnumeration a b c d)
  | .Psk a b c => some (pskSourceEnumeration a b c)
  | _ => none

-- ============================================================================
-- Example: Proving Running → Fresh for MinimalPSK
-- ============================================================================

/-- The initial backward search state for: "Running at step i implies Fresh exists."
    Encodes the negation: assumes ¬∃ j, Fresh(n) @ j, and that Running(...) @ i holds,
    then searches for sources of Setup_I(I, ?sid, R, ?psk) and Fr(n) to derive
    a contradiction. -/
def runningImpliesFreshState (I R n : Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol
  (fun dt _tv => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i)
  [.factGoal (.Setup_I (.skolem "I" I) (.metaVar ⟨0⟩) (.skolem "R" R) (.metaVar ⟨1⟩)) (.skolem "i" i),
   .factGoal (.Fr (.skolem "n" n)) (.skolem "i" i)]
  [] [.notExists (.Fresh (.skolem "n" n))] ⟨0⟩ ⟨2⟩

-- ============================================================================
-- Supporting Lemmas
-- ============================================================================

private lemma runningImpliesFresh_actionConstraintInvariant (I R n : Term) (i : Nat) :
    ActionConstraintInvariant (runningImpliesFreshState I R n i) := by
  intro ac hac dt tv htraces hvalid hconst
  simp only [runningImpliesFreshState] at hac hconst
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hac
  subst hac
  simp only [ActionExistenceConstraint.semanticMeaning, ActionFactPattern.eval, TermVar.eval]
  exact hconst.1

private lemma runningImpliesFresh_skolemConsistentAll (I R n : Term) (i : Nat) :
    (runningImpliesFreshState I R n i).skolemConsistentAll := by
  unfold BackwardSearchState.skolemConsistentAll SkolemConsistent runningImpliesFreshState
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ActionExistenceConstraint.termVars, ActionFactPattern.termVars,
    BackwardSearchGoal.termVars, FactPattern.termVars,
    List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
  intro name t1 t2 h1 h2
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    (try simp_all) <;>
    (rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all)

private lemma runningImpliesFresh_wf (I R n : Term) (i : Nat) : (runningImpliesFreshState I R n i).wf := by
  constructor
  · -- indexConstraints = []
    simp [runningImpliesFreshState]
  · -- goals
    intro g hg fp iv heq
    simp [runningImpliesFreshState] at hg
    rcases hg with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := heq
      simp only [IndexVar.metaLt, FactPattern.metaLt, TermVar.metaLt, runningImpliesFreshState]
      decide
    · obtain ⟨rfl, rfl⟩ := heq
      exact ⟨trivial, trivial⟩

-- ============================================================================
-- Proof Replay and Main Theorem
-- ============================================================================

def runningImpliesFreshReplay1 : ProofReplay :=
  .step 1 <| -- Fr(n) at i → fr
  .contradiction

/-- The proof replay tree for Running → Fresh.
    Each `.step goalIdx` resolves the first open goal with its unique source:
    - Step 0: Setup_I(I, ?t0, R, ?t1) at i → initA (produces Fr(?t0) and Psk(I, R, ?t1) subgoals)
    - Step 0: Fr(?t0) at ?i0 → fr
    - Step 0: Psk(I, R, ?t1) at ?i0 → registerPsk (produces Fr(?t1) subgoal)
    - Step 0: Fr(?t1) at ?i2 → fr
    - Step 0: Fr(n) at i → fr (produces Fresh(n) ∃-constraint, contradicting ¬∃ j, Fresh(n))
    - contradiction: hasActionContradiction detects Fresh(n) ∃ vs ¬∃ -/
def runningImpliesFreshReplay2 : ProofReplay :=
  .step 0 <| -- Setup_I(I, ?t0, R, ?t1) at i → initA
  .step 0 <| -- Fr(?t0) at ?i0 → fr
  .step 0 <| -- Psk(I, R, ?t1) at ?i0 → registerPsk
  .step 0 <| -- Fr(?t1) at ?i2 → fr
  .step 0 <| -- Fr(n) at i → fr
  .contradiction

/-- The replay validates (checked by kernel reduction). -/
theorem runningImpliesFresh_replay_valid1 (I R n : Term) (i : Nat) :
    validateReplay (runningImpliesFreshState I R n i) minimalPSKFseLookup
      (runningImpliesFresh_wf I R n i) runningImpliesFreshReplay1 = true := by rfl

theorem runningImpliesFresh_replay_valid2 (I R n : Term) (i : Nat) :
    validateReplay (runningImpliesFreshState I R n i) minimalPSKFseLookup
      (runningImpliesFresh_wf I R n i) runningImpliesFreshReplay2 = true := by rfl

/-- Main theorem: Running(R, I, ⟨⟨I, R⟩, n⟩) at step i implies ∃ j, Fresh(n) at j.
    Proved by contradiction: the negation state `runningImpliesFreshState` contradicts
    all valid detailed traces, established via `replayToProof`. -/
theorem runningImpliesFresh_contradicted (I R n : Term) (i : Nat) :
    ∀ dt, (runningImpliesFreshState I R n i).contradicts dt :=
  replayToProof (runningImpliesFreshState I R n i) minimalPSKFseLookup
    runningImpliesFreshReplay1
    (runningImpliesFresh_actionConstraintInvariant I R n i)
    (runningImpliesFresh_skolemConsistentAll I R n i)
    (runningImpliesFresh_wf I R n i)
    (by rfl)
