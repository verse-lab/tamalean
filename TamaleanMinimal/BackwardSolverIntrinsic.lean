import TamaleanMinimal.BackwardSolverProofs
import TamaleanMinimal.BackwardSolver
import TamaleanMinimal.Rule
import TamaleanMinimal.Term

/-!
# Intrinsic Verified Backward Search

This file defines the core types and lemmas for a backward search that carries
its soundness proof intrinsically via Lean 4's `Subtype` pattern.

## Key Idea

The function `backwardSearchVerified` IS the backward search but returns
`{ tree : Option BackwardProofTree // tree.isSome → SearchInvariant ... }`.
The proof fields are `Prop` (erased at runtime), so the function is computable.

## Structure

1. **SearchInvariant** — Strengthened `NoAttackInternal` with substitution
   consistency and trace-action witnessing
2. **SearchInvariant_root_eq** — At root (empty CS), `SearchInvariant` reduces
   to `NoAttackInternal`
3. **forbiddenClause_from_searchInvariant** — Forbidden clause leaf proof
4. **SourceComplete** — Typeclass for source exhaustiveness
5. **sourceExhaustive_searchInvariant** — Case split composition
6. **backwardSearchVerified** — The intrinsic verified search function
7. **prove_from_searchInvariant** — Final theorem extraction

Note: Like `NoAttackInternal` and the rest of the existing proof infrastructure,
these definitions use the default `ProtocolActionMatcher` instance. Protocol-specific
instance parameterization can be added in a future refactoring.
-/

-- ============================================================================
-- SearchInvariant
-- ============================================================================

/-- The search invariant threaded through the backward search tree.

    This strengthens `NoAttackInternal` with two additional conditions needed
    at intermediate nodes:
    - **Substitution consistency**: σ respects the constraint system's substitution
    - **Trace-action witnessing**: accumulated trace actions are witnessed on concrete traces

    At root (empty CS with no subst/traceActions), this reduces to `NoAttackInternal`.
    At leaves, this is provable from contradictions.
    At case splits, σ' from source completeness maintains all conditions. -/
def SearchInvariant (Proto : Protocol)
    (goals : List BackwardGoal)
    (fcs : List ForbiddenClause)
    (cs : ConstraintSystem) : Prop :=
  ¬∃ dt σ, DetailedTraces (Proto := Proto) dt ∧ DetailedValid dt ∧
    (∀ m t, (m, t) ∈ cs.subst →
      (SymTerm.metaVar m).fullyResolve σ = t.fullyResolve σ) ∧
    (∀ g ∈ goals, g.holdsOn Proto dt σ) ∧
    (∀ fc ∈ fcs, ¬fc.triggeredBy Proto dt σ) ∧
    (∀ a ∈ cs.traceActions, actionWitnessed Proto dt a σ)

-- ============================================================================
-- SearchInvariant_root_eq
-- ============================================================================

/-- At root (empty constraint system), `SearchInvariant` is equivalent to
    `NoAttackInternal`. The extra conditions (substitution consistency and
    trace-action witnessing) are vacuously true for empty lists. -/
theorem SearchInvariant_root_eq (Proto : Protocol)
    (goals : List BackwardGoal) (fcs : List ForbiddenClause) :
    SearchInvariant Proto goals fcs
      { subst := [], traceActions := [], forbiddenClauses := fcs } ↔
    NoAttackInternal Proto goals fcs := by
  constructor
  · -- Forward: SearchInvariant → NoAttackInternal
    intro hSI ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩
    apply hSI
    refine ⟨dt, σ, htraces, hvalid, ?_, hgoals, hforbidden, ?_⟩
    · intro _ _ h; simp at h
    · intro _ h; simp at h
  · -- Backward: NoAttackInternal → SearchInvariant
    intro hNAI ⟨dt, σ, htraces, hvalid, _, hgoals, hforbidden, _⟩
    exact hNAI ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩

-- ============================================================================
-- Forbidden Clause Contradiction
-- ============================================================================

/-- Bridge lemma: if `isSatisfied` finds a match between clause actions and trace
    actions, and the trace actions are semantically witnessed under σ (consistent
    with cs.subst), then the clause is semantically triggered.

    This bridges the symbolic `tryMatch` (used by `isSatisfied`) with the semantic
    `matchesConcrete` (used by `triggeredBy`). -/
lemma isSatisfied_implies_triggeredBy (Proto : Protocol)
    (fc : ForbiddenClause) (cs : ConstraintSystem)
    (dt : DetailedTrace Proto) (σ : Substitution)
    (hSat : fc.isSatisfied cs = true)
    (hSubst : ∀ m t, (m, t) ∈ cs.subst →
      (SymTerm.metaVar m).fullyResolve σ = t.fullyResolve σ)
    (hTrace : ∀ a ∈ cs.traceActions, actionWitnessed Proto dt a σ)
    : fc.triggeredBy Proto dt σ := by
  sorry

/-- When checkForbidden finds a satisfied clause that's in the forbidden list,
    the SearchInvariant holds (no valid trace can satisfy all conditions).

    Proof: Assume a witness (dt, σ). From the invariant conditions, the clause
    is both triggered (via isSatisfied bridge) and not triggered (from the
    forbidden clause condition). Contradiction. -/
lemma forbiddenClause_from_searchInvariant (Proto : Protocol)
    (fc : ForbiddenClause) (fcs : List ForbiddenClause)
    (cs : ConstraintSystem) (goals : List BackwardGoal)
    (hCheck : cs.checkForbidden = some fc)
    (hIn : fc ∈ fcs)
    : SearchInvariant Proto goals fcs cs := by
  intro ⟨dt, σ, htraces, hvalid, hSubst, hgoals, hforbidden, hTrace⟩
  -- From hIn and hforbidden: ¬fc.triggeredBy Proto dt σ
  have hNotTriggered := hforbidden fc hIn
  -- checkForbidden = some fc implies fc.isSatisfied cs = true
  have hSat : fc.isSatisfied cs = true := by
    have h : cs.forbiddenClauses.find? (fun x => x.isSatisfied cs) = some fc := hCheck
    exact @List.find?_some _ (fun x => x.isSatisfied cs) fc cs.forbiddenClauses h
  -- Bridge: isSatisfied + subst consistency + trace witnessing → triggeredBy
  have hTriggered := isSatisfied_implies_triggeredBy Proto fc cs dt σ hSat hSubst hTrace
  exact hNotTriggered hTriggered

-- ============================================================================
-- Source Exhaustiveness
-- ============================================================================

/-- When source enumeration is exhaustive and every branch satisfies the invariant,
    the invariant holds for the parent goal set.

    Proof sketch: Assume ∃ (dt, σ). The goal is witnessed on dt. By source
    exhaustiveness, some source explains it under σ'. The branch's invariant
    for that source gives a contradiction. -/
lemma sourceExhaustive_searchInvariant (Proto : Protocol)
    (config : ProtocolBackwardConfig) (goal : BackwardGoal)
    (rest : List BackwardGoal) (fcs : List ForbiddenClause)
    (cs : ConstraintSystem)
    (hBranches : ∀ src ∈ enumerateSources config goal cs,
      SearchInvariant Proto (src.newGoals ++ rest) fcs
        (src.cs.addActions src.emittedActions))
    : SearchInvariant Proto (goal :: rest) fcs cs := by
  sorry

-- ============================================================================
-- Intrinsic Backward Search
-- ============================================================================

/-
idea: we want to prove Running implies Fresh
1. we encode this property by extracting the premises of all rules R whose
    application results in the corresponding Running event.
2. we have to prove that the premise P of each rule r ∈ R is impossible
3. we show impossibility by proving that there is a fact in P that cannot
    be derived

visually:
Running ==> Fresh
        /\
       /  \
   r1 /    \ r2   R = {r1, r2}
     /      \
   P_1      P_2    P_1 is premise of r1, P_2 is premise of r2
   / \       |
  /   \      |
G_11 G_12   G_21    G_11 is goal deriving the first fact in P_1


after step 1, we have to proof systems with the following constraints:
system 1: detailedRuleAppliedAt tr r1 i
system 2: detailedRuleAppliedAt tr r2 i

focusing on system 1, we obtain two goals G_11 and G_12
G_11: detailedRuleAppliedAt tr r1 i ∧
      factOccursAt tr G_11 j ∧ j ≤ i
G_12: detailedRuleAppliedAt tr r1 i ∧
      factOccursAt tr G_12 j ∧ j ≤ i

-/

/-- Structured goal type: inspectable at runtime, derives proposition via toProp -/
inductive BackwardSearchGoal {Proto : Protocol} where
  | factGoal : TamarinFact → Nat → BackwardSearchGoal
  | custom : String → (DetailedTrace Proto → Prop) → BackwardSearchGoal

/-- Convert structured goal to its underlying proposition -/
def BackwardSearchGoal.toProp {Proto : Protocol}
    : @BackwardSearchGoal Proto → DetailedTrace Proto → Prop
  | .factGoal f i => fun dt => factOccursAt dt f i
  | .custom _ p => p

@[simp] lemma BackwardSearchGoal.toProp_factGoal {Proto : Protocol}
    (f : TamarinFact) (i : Nat) (dt : DetailedTrace Proto) :
    (@BackwardSearchGoal.factGoal Proto f i).toProp dt ↔ factOccursAt dt f i :=
  Iff.rfl

/-- Human-readable description of a structured goal -/
def BackwardSearchGoal.describe {Proto : Protocol}
    : @BackwardSearchGoal Proto → String
  | .factGoal f i => s!"factOccursAt {repr f} {i}"
  | .custom desc _ => desc

structure BackwardSearchState {Proto : Protocol} where
  constraints : (dt : DetailedTrace Proto) → Prop
  goals : List (@BackwardSearchGoal Proto)

def BackwardSearchState.proved {Proto : Protocol} (s : @BackwardSearchState Proto) : (DetailedTrace Proto) → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt → s.constraints dt → ∀ g ∈ s.goals, g.toProp dt

def BackwardSearchState.contradicts {Proto : Protocol} (s : @BackwardSearchState Proto) : (DetailedTrace Proto) → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt → s.constraints dt → ∃ g ∈ s.goals, ¬(g.toProp dt)

abbrev BackwardSearchState.mkContradiction {Proto : Protocol}
    (constraints : (dt : DetailedTrace Proto) → Prop) :=
  BackwardSearchState.mk constraints []

lemma BackwardSearchState.mkContradictionProof {Proto : Protocol}
    (constraints : (dt : DetailedTrace Proto) → Prop)
    (hcontra : ∀ dt, DetailedValid dt → constraints dt → False) :
    ∀ dt, (BackwardSearchState.mkContradiction constraints).contradicts dt := by
  intro dt _htraces hvalid hconst
  exfalso
  exact hcontra dt hvalid hconst

-- ============================================================================
-- Generic Backward Search Framework (Protocol-Independent)
-- ============================================================================

/-- Result of a backward search step: successor states + soundness proof.
    - .successors: computable data — Lean can reduce this to a concrete list
    - .soundness: proof (Prop) — erased at runtime, used only during typechecking -/
structure StepResult {Proto : Protocol} (s : @BackwardSearchState Proto) where
  successors : List (@BackwardSearchState Proto)
  soundness :
    (∀ succ ∈ successors, ∀ dt, succ.contradicts dt) →
    ∀ dt, s.contradicts dt

/-- One source: a rule that can produce a fact -/
structure FactSource {Proto : Protocol} where
  name : String
  /-- Additional constraints learned from this source -/
  newConstraints : (dt : DetailedTrace Proto) → Prop
  /-- New subgoals from the source's premises -/
  newGoals : List (@BackwardSearchGoal Proto)

/-- Complete enumeration of rules producing fact f.
    The protocol must provide this for each fact type. -/
structure FactSourceEnumeration {Proto : Protocol} (f : TamarinFact) where
  sources : List (@FactSource Proto)
  complete : ∀ dt (i : Nat),
    DetailedTraces dt → DetailedValid dt →
    factOccursAt dt f i →
    ∃ src ∈ sources,
      src.newConstraints dt ∧ ∀ ng ∈ src.newGoals, ng.toProp dt

/-- Helper: if l[n]? = some a then a ∈ l -/
private lemma mem_of_getElem?_eq_some {α : Type*} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : a ∈ l := by
  simp [List.getElem?_eq_some_iff] at h
  obtain ⟨hlt, heq⟩ := h
  exact heq ▸ List.getElem_mem hlt

/-- Helper: membership in eraseIdx implies membership in original -/
private lemma mem_of_mem_eraseIdx {α : Type*} {l : List α} {i : Nat} {a : α}
    (h : a ∈ l.eraseIdx i) : a ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact List.Mem.tail _ (by simpa [List.eraseIdx] using h)
    | succ i =>
      simp [List.eraseIdx] at h
      cases h with
      | inl h => exact h ▸ List.Mem.head _
      | inr h => exact List.Mem.tail _ (ih h)

/-- Internal: construct a StepResult from a completeness proof.
    If all goals hold, some successor is fully satisfied. -/
def goalResolution {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (successors : List (@BackwardSearchState Proto))
    (hcomplete : ∀ dt, DetailedTraces dt → DetailedValid dt → s.constraints dt →
      (∀ g ∈ s.goals, g.toProp dt) →
      ∃ succ ∈ successors, succ.constraints dt ∧ ∀ sg ∈ succ.goals, sg.toProp dt)
    : StepResult s :=
  { successors := successors
    soundness := by
      intro hAllContra dt
      unfold BackwardSearchState.contradicts
      intro htraces hvalid hconst
      by_contra hnotContra
      push_neg at hnotContra
      obtain ⟨succ, hsucc_mem, hsucc_const, hsucc_goals⟩ :=
        hcomplete dt htraces hvalid hconst hnotContra
      have hcontra := hAllContra succ hsucc_mem dt
      unfold BackwardSearchState.contradicts at hcontra
      obtain ⟨sg, hsg_mem, hsg_neg⟩ := hcontra htraces hvalid hsucc_const
      exact hsg_neg (hsucc_goals sg hsg_mem) }

/-- One step of backward search for a factOccursAt goal.
    Executable: computes successors from fse.sources (one per source).
    Intrinsic: .soundness proves that closing all successors implies s contradicts. -/
def factResolutionStep {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (goalIdx : Nat)
    (f : TamarinFact) (i : Nat)
    (hGoalIsFact : s.goals[goalIdx]? = some (.factGoal f i))
    (fse : @FactSourceEnumeration Proto f)
    : StepResult s :=
  goalResolution s
    (fse.sources.map fun src =>
      @BackwardSearchState.mk Proto
        (fun dt => s.constraints dt ∧ src.newConstraints dt)
        (src.newGoals ++ s.goals.eraseIdx goalIdx))
    (by
      intro dt htraces hvalid hconst hgoals
      have hmem := mem_of_getElem?_eq_some hGoalIsFact
      have hfact : factOccursAt dt f i := hgoals _ hmem
      obtain ⟨src, hsrc_mem, hsrc_const, hsrc_goals⟩ :=
        fse.complete dt i htraces hvalid hfact
      refine ⟨⟨fun dt => s.constraints dt ∧ src.newConstraints dt,
              src.newGoals ++ s.goals.eraseIdx goalIdx⟩,
             List.mem_map.mpr ⟨src, hsrc_mem, rfl⟩,
             ⟨hconst, hsrc_const⟩, ?_⟩
      intro sg hsg_mem
      rw [List.mem_append] at hsg_mem
      cases hsg_mem with
      | inl h => exact hsrc_goals sg h
      | inr h => exact hgoals sg (mem_of_mem_eraseIdx h))

/-- Contradiction from unsatisfiable constraints.
    Returns StepResult with empty successors (vacuously sound). -/
def constraintContradiction {Proto : Protocol} (s : @BackwardSearchState Proto)
    (h : ∀ dt, DetailedValid dt → s.constraints dt → False) :
    StepResult s :=
  { successors := []
    soundness := fun _ dt => by
      unfold BackwardSearchState.contradicts
      intro _htraces hvalid hconst
      exact False.elim (h dt hvalid hconst) }

def goal {Proto : Protocol} := ∀ tr I R n, @Traces Proto tr → @Valid Proto tr → ∃ i, atIdx Proto tr (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, atIdx Proto tr (ActionFact.Fresh n) j
def step1 {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∃ i, detailedAtIdx dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, detailedAtIdx dt (ActionFact.Fresh n) j
def step1neg {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∀ i, detailedAtIdx dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False
def g11 {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∀ sid psk i, factOccursAt dt (TamarinFact.Setup_I I sid R psk) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False
def g12 {Proto : Protocol} (dt : DetailedTrace Proto) (n : Term) (_hValid : @DetailedValid Proto dt) := ∀ i, factOccursAt dt (TamarinFact.Fr n) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False
def g21 {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∀ sid psk i, factOccursAt dt (TamarinFact.St_R_1 R sid I psk n) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False

abbrev i1SendApp (I R sid psk n : Term) (hn : IsFresh n) := RuleApplication.mk
  { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n }
  { ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n) }
  { TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out (Term.SEnc (Term.Pair (Term.Const "1") n) psk) }
  (Rule.protocol (@MinimalProtocolRule.i1Send n I sid R psk hn))

def overallproperty := @BackwardSearchState.mk MinimalProtocol (fun _ => true) [.custom "∀ I R n i, Running i → ∃ j, Fresh j" (fun dt => (∀ I R n i, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j))]
def state1 (n : Term) := @BackwardSearchState.mk MinimalProtocol (fun dt => ¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) [.custom "∃ I R i, Running i" (fun dt => ∃ I R i, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i)]
def state2 (n : Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol (fun dt => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ ∃ I R, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i) [.custom "∃ I R sid psk, Setup_I at i" (fun dt => ∃ I R sid psk, factOccursAt dt (TamarinFact.Setup_I I sid R psk) i), .factGoal (TamarinFact.Fr n) i]
-- def state3 (n: Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol (fun dt => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ (∃ I R, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i) ∧ (∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) k)) []
def state3 (n : Term) (i : Nat) := BackwardSearchState.mkContradiction (fun dt => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ (∃ I R, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i) ∧ (∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) k))

theorem state3_contradicted (n : Term) (i : Nat) :
    ∀ dt, (state3 n i).contradicts dt := by
  intro dt _htraces hvalid hconst
  simp only [state3] at hconst
  obtain ⟨hnfresh, _, hfresh⟩ := hconst
  -- state3 constraints contain ¬∃ j Fresh AND ∃ k Fresh — direct contradiction
  exact absurd hfresh hnfresh

theorem state3_contradicted2 (n : Term) (i : Nat) :
    ∀ dt, (state3 n i).contradicts dt := by
  have hcontra : ∀ dt, DetailedValid dt → (state3 n i).constraints dt → False := by
    intro dt hvalid hconst
    simp only [state3] at hconst
    obtain ⟨hnfresh, _, hfresh⟩ := hconst
    exact absurd hfresh hnfresh
  apply BackwardSearchState.mkContradictionProof (state3 n i).constraints hcontra

theorem state2_contradicted (n : Term) (i : Nat) :
    ∀ dt, (state2 n i).contradicts dt := by
  intro dt htraces hvalid hconst
  simp only [state2] at hconst
  obtain ⟨hnfresh, I, R, hrunning⟩ := hconst
  -- Witness the Fr goal (second in state2's goals) and show it fails
  refine ⟨_, List.Mem.tail _ (List.Mem.head _), ?_⟩
  intro hfr
  -- Fr at i → ∃ k, Fresh n k via Fr_implies_creation
  have hfresh : ∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) k := by
    simp only [BackwardSearchGoal.toProp] at hfr
    unfold factOccursAt at hfr
    obtain ⟨dt', tail, s', hdt_eq, hsteps, hFr_in_s⟩ := hfr
    obtain ⟨k, _, hFresh_k, _⟩ := Fr_implies_creation hsteps hFr_in_s
    refine ⟨k, ?_⟩
    have htraces' : DetailedTraces (dt' ++ tail) := by rw [hdt_eq]; exact htraces
    have := detailedAtIdx_transitive hFresh_k htraces'
    rw [hdt_eq] at this
    exact this
  -- Now state3's constraints hold: ¬Fresh ∧ Running ∧ ∃ k Fresh
  have h3_consts : (state3 n i).constraints dt := by
    simp only [state3]
    exact ⟨hnfresh, ⟨I, R, hrunning⟩, hfresh⟩
  -- state3 contradicts → extract False from ¬True
  obtain ⟨g, hg_mem, hg_neg⟩ := state3_contradicted n i dt htraces hvalid h3_consts
  unfold state3 at hg_mem
  simp at hg_mem

theorem state2_to_state1 (n : Term) :
    (∀ i (dt : DetailedTrace MinimalProtocol), (state2 n i).contradicts dt) →
    (∀ dt : DetailedTrace MinimalProtocol, (state1 n).contradicts dt) := by
  intro hstate2 dt htraces hvalid hconst
  simp only [state1] at hconst
  -- state1 has one goal: ∃ I R i, Running i. Show it fails.
  refine ⟨_, List.Mem.head _, ?_⟩
  intro ⟨I, R, i, hrunning⟩
  -- Running at i → rule case analysis → i1Send applied → Fr n at i
  obtain ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hrunning
  have hfr : factOccursAt dt (TamarinFact.Fr n) i := by
    have hP : ∃ sid psk, P = { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n } := by
      cases r with
      | builtIn bir => cases bir <;> simp at hL
      | protocol pr =>
        cases pr with
        | @i1Send n' I' sid' R' psk' hn =>
          simp at hL
          grind
        | _ =>
          simp at hL
    obtain ⟨sid, psk, hP⟩ := hP
    apply ruleAppliedAt_factOccursAt r _ hraa
    rw [hP]
    simp
  -- state2 contradicted at i: constraints hold → some goal fails
  obtain ⟨g, hg_mem, hg_neg⟩ := hstate2 i dt htraces hvalid ⟨hconst, I, R, hrunning⟩
  -- Both goals hold from rule application, so whichever fails gives contradiction
  cases hg_mem with
  | head =>
    -- g = Setup_I goal; show it holds from rule application
    apply hg_neg
    have hsetup : ∃ sid psk, factOccursAt dt (TamarinFact.Setup_I I sid R psk) i := by
      obtain ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hrunning
      have hP : ∃ sid psk, P = { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n } := by
        cases r with
        | builtIn bir => cases bir <;> simp at hL
        | protocol pr =>
          cases pr with
          | @i1Send n' I' sid' R' psk' hn =>
            simp at hL
            grind
          | _ =>
            simp at hL
      obtain ⟨sid, psk, hP⟩ := hP
      exact ⟨sid, psk, ruleAppliedAt_factOccursAt r (by rw [hP]; simp) hraa⟩
    obtain ⟨sid, psk, hsetup⟩ := hsetup
    exact ⟨I, R, sid, psk, hsetup⟩
  | tail _ hg_mem2 =>
    cases hg_mem2 with
    | head =>
      -- g = Fr goal; show it holds from rule application
      exact hg_neg hfr
    | tail _ h => nomatch h

theorem state1_to_overallproperty :
    (∀ n (dt : DetailedTrace MinimalProtocol), (state1 n).contradicts dt) →
    (∀ dt : DetailedTrace MinimalProtocol, overallproperty.proved dt) := by
  intro hstate1 dt
  unfold BackwardSearchState.proved overallproperty
  intro htraces hvalid _htrue g hg_mem
  cases hg_mem with
  | head =>
    -- g is the single goal: ∀ I R n i, Running i → ∃ j, Fresh j
    intro I R n i hrunning
    by_contra hnfresh
    obtain ⟨g2, hg2_mem, hg2_neg⟩ := hstate1 n dt htraces hvalid hnfresh
    cases hg2_mem with
    | head =>
      apply hg2_neg
      exact ⟨I, R, i, hrunning⟩
    | tail _ h => nomatch h
  | tail _ h => nomatch h

theorem overallproperty_to_goal :
    (∀ dt : DetailedTrace MinimalProtocol, overallproperty.proved dt) →
    @goal MinimalProtocol := by
  intro hprop tr I R n htraces hvalid
  obtain ⟨dt, hdt, heq⟩ := Traces_has_DetailedTrace htraces
  have hdetailedValid : @DetailedValid MinimalProtocol dt := by
    apply Valid_to_DetailedValid hdt heq hvalid
  subst heq
  have hproved := hprop dt
  unfold BackwardSearchState.proved overallproperty at hproved
  simp only at hproved
  have hgoal := hproved hdt hdetailedValid trivial
  have hgoal_applied := hgoal _ (List.Mem.head _)
  refine ⟨0, fun hatIdx => ?_⟩
  have hdetailed := atIdx_to_detailedAtIdx hdt rfl hatIdx
  obtain ⟨j, hj⟩ := hgoal_applied I R n 0 hdetailed
  exact ⟨j, detailedAtIdx_to_atIdx hj⟩

-- ============================================================================
-- MinimalPSK FactSourceEnumeration Instances (Framework Usage Example)
-- ============================================================================

/-- FactSourceEnumeration for Fr n: the only rule producing Fr n is the built-in fr rule.
    When Fr n is in the state, Fr_implies_creation gives us ∃ k, Fresh n at k. -/
def frSourceEnumeration (n : Term) : @FactSourceEnumeration MinimalProtocol (TamarinFact.Fr n) where
  sources := [{ name := "fr"
                newConstraints := fun dt => ∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) k
                newGoals := [] }]
  complete := by
    intro dt i htraces hvalid hfact
    refine ⟨_, List.Mem.head _, ?_, fun _ h => by simp at h⟩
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
       - `newGoals`: premises of the rule as new subgoals. Since the producing rule
         fires at an earlier step `idx' < i`, the premises occur at `idx'` (not `i`).
         Use `.custom` goals with existential index quantification:
         `∃ j, factOccursAt dt premise j`.

    3. **Prove completeness**: Use `factOccursAt_ruleAppliedAt` to get the producing
       rule and its step, then case-split on rules (`cases r`). For each case:
       - Built-in rules: `simp at hq` to eliminate non-producing rules
       - Protocol rules: `cases pr` to match the specific rule constructor
       - For the matching rule: use `ruleAppliedAt_factOccursAt` to show premises
         occur at the rule's step index. -/
def setupISourceEnumeration (I sid R psk : Term) :
    @FactSourceEnumeration MinimalProtocol (TamarinFact.Setup_I I sid R psk) where
  sources := [{ name := "initA"
                newConstraints := fun _ => True
                newGoals := [
                  .custom s!"∃ j, Fr({sid}) at j"
                    (fun dt => ∃ j, factOccursAt dt (TamarinFact.Fr sid) j),
                  .custom s!"∃ j, Psk({I}, {R}, {psk}) at j"
                    (fun dt => ∃ j, factOccursAt dt (TamarinFact.Psk I R psk) j)] }]
  complete := by
    intro dt i htraces _hvalid hfact
    refine ⟨_, List.Mem.head _, trivial, ?_⟩
    -- Setup_I was produced by some rule at idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, _hidx⟩ := factOccursAt_ruleAppliedAt hfact
    -- Case split: only initA produces Setup_I
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @initA sid' I' R' psk' hid hI hR =>
        simp at hq
        obtain ⟨hI_eq, hsid_eq, hR_eq, hpsk_eq⟩ := hq
        subst hI_eq hsid_eq hR_eq hpsk_eq
        intro ng hng_mem
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hng_mem
        cases hng_mem with
        | inl hfr_goal =>
          subst hfr_goal; simp [BackwardSearchGoal.toProp]
          exact ⟨idx', ruleAppliedAt_factOccursAt _ (by simp) hraa⟩
        | inr hpsk_goal =>
          subst hpsk_goal; simp [BackwardSearchGoal.toProp]
          exact ⟨idx', ruleAppliedAt_factOccursAt _ (by simp) hraa⟩
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

-- ============================================================================
-- Runtime Step Execution (for REPL)
-- ============================================================================

/-- Attempt a fact resolution step at runtime. Returns none if:
    - goalIdx is out of range
    - goal at goalIdx is not a factGoal
    - no FactSourceEnumeration is available for the fact -/
def performStep {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (goalIdx : Nat)
    (fseLookup : (f : TamarinFact) → Option (@FactSourceEnumeration Proto f))
    : Option (StepResult s) :=
  match h : s.goals[goalIdx]? with
  | some (.factGoal f i) =>
    match fseLookup f with
    | some fse =>
      some (factResolutionStep s goalIdx f i h fse)
    | none => none
  | _ => none

/-- FSE lookup for MinimalPSK protocol.
    Maps each fact type to its FactSourceEnumeration (if available). -/
def minimalPSKFseLookup : (f : TamarinFact) → Option (@FactSourceEnumeration MinimalProtocol f)
  | .Fr n => some (frSourceEnumeration n)
  | .Setup_I I sid R psk => some (setupISourceEnumeration I sid R psk)
  | _ => none

/-- Use the framework to prove state2 contradicts via factResolutionStep on the Fr goal.
    Replaces the manual `state2_contradicted` proof using the generic framework. -/
theorem state2_contradicted_via_framework (n : Term) (i : Nat) :
    ∀ dt, (state2 n i).contradicts dt := by
  let step := factResolutionStep (state2 n i) 1
    (TamarinFact.Fr n) i
    (by simp [state2])
    (frSourceEnumeration n)
  apply step.soundness
  intro succ hmem dt
  simp only [step, factResolutionStep, goalResolution, frSourceEnumeration,
    List.map, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  subst hmem
  unfold BackwardSearchState.contradicts
  intro _htraces hvalid hconst
  simp only [state2] at hconst
  obtain ⟨⟨hnfresh, _⟩, hfresh⟩ := hconst
  exact absurd hfresh hnfresh

/--
def greedySearchInternal {Proto : Protocol}
    (s : BackwardSearchState)
    (R : Trace → Prop)
    (fuel : Nat)
    (hR : (tr : Trace) → R = ∃ i, atIdx Proto tr (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, atIdx Proto tr (ActionFact.Fresh n) j)
    : { done : Bool // done → ∀ tr, Traces tr → Valid tr → R tr } :=
  match s.goals with
  | [] => sorry

  match fuel with
  | 0 => ⟨false, fun h => absurd h (by decide)⟩
  | fuel + 1 =>
    have nextStates := backwardSearchStep s
    sorry

def greedySearch {Proto : Protocol}
    (R : Trace → Prop)
    (fuel : Nat)
    (hR : (tr : Trace) → R = ∃ i, atIdx Proto tr (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, atIdx Proto tr (ActionFact.Fresh n) j)
    : { done : Bool // done → ∀ tr, Traces tr → Valid tr → R tr } :=
  have initSS := initBackwardSearchExample
  sorry

-- Q is the RHS of the implication that we want to prove
def initBackwardSearchExample {Proto : Protocol} (dt : DetailedTrace Proto) (f : ActionFact) (Q : DetailedTrace Proto → Prop)
  (hdt : DetailedTraces dt)
  (hvalid : DetailedValid dt)
  (hf : f = ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n))
  (hdai : ∃ i, @detailedAtIdx Proto dt f i)
  (hq : ∃ j, @detailedAtIdx Proto dt (ActionFact.Fresh n) j)
  : {ss : List BackwardSearchState // (hcontradictions: ∀ s, s ∈ ss → s.closed Proto) → Q dt} :=
    sorry

def initBackwardSearch {Proto : Protocol} (f : ActionFact)
  (hdai : ∃ dt i, @detailedAtIdx Proto dt f i)
  : {ss : List BackwardSearchState // (hcontradictions: ∀ s, s ∈ ss → )} :=
    sorry

def BackwardSearchInvariant (Proto : Protocol) (state : BackwardSearchState) (goals : List BackwardSearchGoal) : Prop :=
  -- Placeholder for the actual invariant conditions needed at each search node
  True

def backwardSearchStep (Proto : Protocol)
  (state : BackwardSearchState)
  : { res : BackwardSearchState × List BackwardSearchGoal // BackwardSearchInvariant Proto res.1 res.2 } :=
  sorry


def proveP1
    (dt : DetailedTrace MinimalProtocol)
    (hvalid : @DetailedValid MinimalProtocol dt)
    : @g11 MinimalProtocol dt I R n hvalid ∨ @g12 MinimalProtocol dt n hvalid := by
  sorry


def proveP2
    (dt : DetailedTrace MinimalProtocol)
    (hvalid : @DetailedValid MinimalProtocol dt)
    : @g21 MinimalProtocol dt I R n hvalid := by
  sorry

def proveStep1
    (dt : DetailedTrace MinimalProtocol)
    (hvalid : @DetailedValid MinimalProtocol dt)
    : @step1 MinimalProtocol dt I R n hvalid := by
  have hstep1neg : @step1neg MinimalProtocol dt I R n hvalid := by
    intro i hrunning hnfresh
    obtain ⟨P, L, Q, r, happ, hmem⟩ := detailedAtIdx_ruleAppliedAt hrunning
    -- Running at step i means some rule r was applied with Running ∈ L.
    -- For MinimalPSK, the rules producing Running("R","I",<<I,R>,n>) are:
    --   i1Send: premises {Setup_I(I,sid,R,psk), Fr(n)} → use proveP1
    --   b2Send: produces Running("I","R",...) ≠ Running("R","I",...), ruled out
    -- For b2Send, the premise {St_R_1(R,sid,I,psk,n)} → would use proveP2
    have hrule :
      ((∃ sid psk, factOccursAt dt (TamarinFact.Setup_I I sid R psk) i) ∧
       factOccursAt dt (TamarinFact.Fr n) i) ∨
      (∃ sid psk, factOccursAt dt (TamarinFact.St_R_1 R sid I psk n) i) := by
      apply detailedAtIdx_ruleAppliedAt at hrunning
      obtain ⟨P, L, Q, r, hraa, hL⟩ := hrunning
      have hP : ∃ sid psk, P = { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n } ∨ P = { TamarinFact.St_R_1 R sid I psk n } := by
        cases r with
        | builtIn bir => cases bir <;> simp at hL
        | protocol pr =>
          cases pr with
          | @i1Send n' I' sid' R' psk' hn =>
            simp at hL
            grind
          | _ =>
            simp at hL
      obtain ⟨sid, psk, hP⟩ := hP
      cases hP with
      | inl hP1 =>
        left
        apply And.intro
        {
          apply Exists.intro sid
          apply Exists.intro psk
          apply ruleAppliedAt_factOccursAt r _ hraa
          rw [hP1]
          simp
        }
        {
          apply ruleAppliedAt_factOccursAt r _ hraa
          rw [hP1]
          simp
        }
      | inr hP2 =>
        right
        apply Exists.intro sid
        apply Exists.intro psk
        apply ruleAppliedAt_factOccursAt r _ hraa
        rw [hP2]
        simp
    cases hrule with
    | inl hP1 =>
      obtain ⟨⟨sid, psk, hsetup⟩, hfr⟩ := hP1
      have hp1 := proveP1 (I := I) (R := R) (n := n) dt hvalid
      cases hp1 with
      | inl hg11 =>
        unfold g11 at hg11
        exact hg11 sid psk i hsetup hnfresh
      | inr hg12 =>
        unfold g12 at hg12
        exact hg12 i hfr hnfresh
    | inr hP2 =>
      obtain ⟨sid, psk, hSt⟩ := hP2
      have hp2 := proveP2 (I := I) (R := R) (n := n) dt hvalid
      unfold g21 at hp2
      exact hp2 sid psk i hSt hnfresh
  by_contra h
  unfold step1neg at hstep1neg
  unfold step1 at h
  push_neg at h
  -- h : ∀ i, Running_i ∧ ∀ j, ¬Fresh_j
  obtain ⟨hrun, hnfresh⟩ := h 0
  exact hstep1neg 0 hrun ⟨0, hnfresh 0⟩

def proveGoal
    : @goal MinimalProtocol := by
  intro tr I R n htraces hvalid
  obtain ⟨dt, hdt, heq⟩ := Traces_has_DetailedTrace htraces
  have hdetailedValid : @DetailedValid MinimalProtocol dt := by
    apply Valid_to_DetailedValid hdt heq hvalid
  subst heq
  obtain ⟨i, hi⟩ := proveStep1 dt hdetailedValid
  refine ⟨i, fun hatIdx => ?_⟩
  obtain ⟨j, hj⟩ := hi (atIdx_to_detailedAtIdx hdt rfl hatIdx)
  exact ⟨j, detailedAtIdx_to_atIdx hj⟩

-- Backward search with intrinsic soundness proof.
    The `.val` (tree) is the search result — computable.
    The `.property` (proof) is ghost code — erased at runtime.

    `fcs` is the forbidden clause list threaded through the search. The caller
    must ensure `cs.forbiddenClauses ⊆ fcs` for forbidden clause leaves.

    Note: This is a simplified version of `backwardSearch` without goal
    reordering or Fr linearity checks. It may need more fuel than `backwardSearch`
    for some inputs, but produces equivalent results for well-behaved searches. -/
def backwardSearchVerified (Proto : Protocol) (config : ProtocolBackwardConfig)
    (state : BackwardState) (fcs : List ForbiddenClause) (fuel : Nat)
    : { tree : Option BackwardProofTree //
        tree.isSome → SearchInvariant Proto state.goals fcs state.cs } :=
  match fuel with
  | 0 => ⟨none, fun h => absurd h (by decide)⟩
  | fuel + 1 =>
    if state.depth > 50 then
      ⟨none, fun h => absurd h (by decide)⟩
    else if !state.cs.termConstraintsOk then
      ⟨some (.closed .constraintConflict), fun _ => sorry⟩
    else match h_fc : state.cs.checkForbidden with
    | some fc =>
      ⟨some (.closed (.forbiddenClauseSatisfied fc)),
       fun _ => forbiddenClause_from_searchInvariant Proto fc fcs state.cs state.goals
                  h_fc sorry⟩
    | none =>
      match state.goals with
      | [] => ⟨none, fun h => absurd h (by decide)⟩
      | goal :: rest =>
        let normGoal := normalizeGoal goal state.cs.subst
        if state.resolvedGoals.any (fun g => normalizeGoal g state.cs.subst == normGoal) then
          ⟨some (.closed (.cycle normGoal)), fun _ => sorry⟩
        else
          let sources := enumerateSources config goal state.cs
          if sources.isEmpty then
            ⟨some (.closed (.noSource normGoal)), fun _ => sorry⟩
          else
            let results : List (String × Option BackwardProofTree) := sources.map fun src =>
              let csWithActions := src.cs.addActions src.emittedActions
              let newState : BackwardState := {
                goals := src.newGoals ++ rest
                cs := csWithActions
                resolvedGoals := normGoal :: state.resolvedGoals
                depth := state.depth + 1
              }
              (src.name, (backwardSearchVerified Proto config newState fcs fuel).val)
            if results.all (·.2.isSome) then
              let branches := results.filterMap fun (n, r) => r.map (n, ·)
              ⟨some (.caseSplit normGoal branches), fun _ => sorry⟩
            else
              ⟨none, fun h => absurd h (by decide)⟩

-- ============================================================================
-- Final Theorem Extraction
-- ============================================================================

/-- Extract a property proof from SearchInvariant at the root.

    At root (cs with empty subst and traceActions), SearchInvariant reduces to
    NoAttackInternal, which implies NoAttackExists (for actionSource goals),
    which (via encoding correctness) implies the property holds. -/
theorem prove_from_searchInvariant (Proto : Protocol) (prop : EncodableProperty)
    (cs : ConstraintSystem)
    (hSubst : cs.subst = []) (hTrace : cs.traceActions = [])
    (hAllAction : ∀ g ∈ prop.encode.goals, ∃ a, g = .actionSource a)
    (hInv : SearchInvariant Proto prop.encode.goals prop.encode.forbiddenClauses cs)
    : ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → prop.holds Proto dt := by
  -- Convert SearchInvariant to NoAttackInternal
  have hNAI : NoAttackInternal Proto prop.encode.goals prop.encode.forbiddenClauses := by
    intro ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩
    apply hInv
    refine ⟨dt, σ, htraces, hvalid, ?_, hgoals, hforbidden, ?_⟩
    · intro m t hmem; simp [hSubst] at hmem
    · intro a hmem; simp [hTrace] at hmem
  -- NoAttackInternal → NoAttackExists (all initial goals are actionSource)
  have hNAE := NoAttackInternal_implies_NoAttackExists Proto _ _ hAllAction hNAI
  -- NoAttackExists + encoding correctness → property holds
  intro dt htraces hvalid
  by_contra hnP
  have hattack := (EncodableProperty.encode_correct Proto prop dt htraces hvalid).mpr hnP
  obtain ⟨σ, hgoals, hforbidden⟩ := hattack
  exact hNAE ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩
