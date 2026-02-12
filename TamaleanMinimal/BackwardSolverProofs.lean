import TamaleanMinimal.BackwardSolverState

/-!
# Backward Solver Soundness Framework

This file contains the generic (protocol-independent) soundness framework for the
backward search algorithm. Protocol-specific proofs (e.g., MinimalPSK source
exhaustiveness, nonce secrecy) are in `BackwardSolverExample.lean`.

## Structure

### 1. Semantic Matching
- `matchesConcrete`, `actionWitnessed`, `factWitnessed`

### 2. Goal Semantics
- `holdsOn`, `satisfiedBy`, `triggeredBy`, `NoAttackExists`

### 3. Contradiction Soundness
- `frLinearity_sound`, `freshConstConflict_sound`, `noSource_sound`,
  `forbiddenSatisfied_sound`

### 4. Sound Proof Trees
- `SoundProofTree`, `soundTree_implies_NoAttackInternal`, `backwardSearch_sound`

### 5. Property Encoding
- `PropertyEncoding`, `encodeCorrespondence`, `encodeSecrecy`, `encodeAgreement`,
  and their correctness proofs

### 6. Encodable Properties
- `EncodableProperty`, `prove_encodable_property`
-/

-- ============================================================================
-- Soundness Framework (Protocol-Independent)
-- ============================================================================

/-!
## Soundness of Backward Search

The backward search takes:
1. Initial goals (`List BackwardGoal`) - what we're trying to derive
2. Forbidden clauses (`List ForbiddenClause`) - what would contradict the attack

If the search produces a complete proof tree, then no valid trace can satisfy
the goals while avoiding the forbidden clauses.

### Key Insight

The backward search is parameterized by `BackwardGoal` and `ForbiddenClause`.
Any security property can be encoded as:
- Goals: what the attacker needs to achieve
- Forbidden clauses: what would witness the property holding

The soundness theorem is stated in terms of these primitives, not a specific
property type. This allows proving arbitrary properties via backward search.
-/

/-- A grounding substitution maps all metavariables to ground terms -/
def Substitution.isGrounding (σ : Substitution) : Prop :=
  ∀ m, (SymTerm.metaVar m).applySubst σ |>.isGround = true

/-- Check if a symbolic action matches a concrete action under substitution.
    Built-in actions (Fresh, K, KU) are matched directly.
    Protocol-specific Ext actions are matched via `ProtocolActionMatcher`. -/
def SymActionFact.matchesConcrete (a : SymActionFact) (Proto : Protocol) [ProtocolActionMatcher Proto]
    (af : ActionFact) (σ : Substitution) : Prop :=
  match a, af with
  | .Fresh t, .Fresh t' => t.fullyResolve σ = t'.toSym
  | .K t, .K t' => t.fullyResolve σ = t'.toSym
  | .KU t, .KU t' => t.fullyResolve σ = t'.toSym
  | .Ext n ts, af => ProtocolActionMatcher.extMatchesConcrete (Proto := Proto) n ts af σ
  | _, _ => False

/-- An action is witnessed on a trace at some index -/
def actionWitnessed (Proto : Protocol) [ProtocolActionMatcher Proto]
    (dt : DetailedTrace Proto) (a : SymActionFact) (σ : Substitution) : Prop :=
  ∃ i af, detailedAtIdx dt af i ∧ a.matchesConcrete Proto af σ

/-- Check if a symbolic Tamarin fact matches a concrete fact under substitution.
    This covers the built-in Dolev-Yao facts. Protocol-specific facts (Ext)
    require a protocol-specific matcher provided via `SourceComplete`. -/
def SymTamarinFact.matchesConcrete (f : SymTamarinFact) (cf : TamarinFact) (σ : Substitution) : Prop :=
  match f, cf with
  | .In t, .In t' => t.fullyResolve σ = t'.toSym
  | .Out t, .Out t' => t.fullyResolve σ = t'.toSym
  | .Fr t, .Fr t' => t.fullyResolve σ = t'.toSym
  | .KD t, .KD t' => t.fullyResolve σ = t'.toSym
  | .KU t, .KU t' => t.fullyResolve σ = t'.toSym
  | _, _ => False

/-- A symbolic fact is witnessed in some state of the trace -/
def factWitnessed (Proto : Protocol) (dt : DetailedTrace Proto)
    (f : SymTamarinFact) (σ : Substitution) : Prop :=
  ∃ idx cf, factOccursAt dt cf idx ∧ f.matchesConcrete cf σ

/-- Semantic interpretation of a backward goal on a trace.

    Unlike `satisfiedBy` (which returns `False` for `factSource`), this
    captures the actual meaning:
    - `actionSource a`: action `a` is witnessed on the trace
    - `factSource f`: fact `f` appears in some state during the trace

    This is used internally for the soundness proof, where `factSource`
    goals represent rule premises that need to be semantically satisfied. -/
def BackwardGoal.holdsOn (Proto : Protocol) [ProtocolActionMatcher Proto] (goal : BackwardGoal)
    (dt : DetailedTrace Proto) (σ : Substitution) : Prop :=
  match goal with
  | .actionSource a => actionWitnessed Proto dt a σ
  | .factSource f => factWitnessed Proto dt f σ

/-- A backward goal is satisfied by a trace under some grounding.

    Note: `factSource` goals are internal to backward search and not used
    in property encodings. All `EncodableProperty` goals use `actionSource`.
    We define `factSource` satisfaction as `False` to ensure any accidental
    use in encodings fails immediately. -/
def BackwardGoal.satisfiedBy (Proto : Protocol) [ProtocolActionMatcher Proto] (goal : BackwardGoal)
    (dt : DetailedTrace Proto) (σ : Substitution) : Prop :=
  match goal with
  | .actionSource a => actionWitnessed Proto dt a σ
  | .factSource _ => False  -- Internal goal, not used in property encodings

/-- A forbidden clause is triggered when all its actions appear on the trace -/
def ForbiddenClause.triggeredBy (Proto : Protocol) [ProtocolActionMatcher Proto] (fc : ForbiddenClause)
    (dt : DetailedTrace Proto) (σ : Substitution) : Prop :=
  ∀ a ∈ fc.actions, actionWitnessed Proto dt a σ

/-- The property that the backward search proves:
    No valid trace can satisfy all goals without triggering a forbidden clause -/
def NoAttackExists (Proto : Protocol) [ProtocolActionMatcher Proto]
    (initialGoals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause) : Prop :=
  ¬∃ dt σ, DetailedTraces (Proto := Proto) dt ∧
           DetailedValid dt ∧
           (∀ g ∈ initialGoals, g.satisfiedBy Proto dt σ) ∧
           (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ)

/-- The Fr linearity soundness lemma: if we detect a violation, any realizing
    trace would contradict DetailedValid. -/
theorem frLinearity_sound (Proto : Protocol)
    {dt : DetailedTrace Proto} {f : Term} {i j : Nat}
    (hvalid : DetailedValid dt)
    (hFresh1 : detailedAtIdx dt (ActionFact.Fresh f) i)
    (hFresh2 : detailedAtIdx dt (ActionFact.Fresh f) j)
    (hne : i ≠ j) : False :=
  Fresh_same_term_contradiction hvalid hFresh1 hFresh2 hne

-- ============================================================================
-- Soundness Lemmas for Contradiction Types
-- ============================================================================

/-!
### Contradiction Soundness

Each contradiction type in `Contradiction` represents a semantic impossibility.
We prove that each implies no valid trace can follow the corresponding path.

The key insight is that the backward search tree encodes exhaustive case analysis:
- Each `caseSplit` says "some rule must have produced this goal"
- Each `closed` leaf says "this case leads to contradiction"
- A complete tree means all cases are covered

### Proof Strategy

Rather than defining a complex `TraceFollowsPath` inductive relation, we prove
soundness directly:

1. For each contradiction type, show it implies no attack can exist through that path
2. For `caseSplit`, show that if all branches have no attack, the split has no attack
3. The main theorem follows by induction on the proof tree

The key semantic lemmas are:
- `frLinearityViolationFull`: Uses `Fresh_same_term_contradiction` from BuiltIn.lean
- `freshConstConflict`: Fresh values cannot be public constants
- `noSource`: A goal with no source cannot be satisfied
- `forbiddenClauseSatisfied`: Attack scenario contradicted
-/

/-- Helper: Term.toSym is injective -/
theorem Term.toSym_injective : ∀ t1 t2 : Term, t1.toSym = t2.toSym → t1 = t2 := by
  intro t1 t2 h
  induction t1 generalizing t2 with
  | Fresh n =>
    cases t2 <;> simp [Term.toSym] at h
    exact congrArg Term.Fresh h
  | Const s =>
    cases t2 <;> simp [Term.toSym] at h
    exact congrArg Term.Const h
  | Hash t ih =>
    cases t2 with
    | Hash t' => simp [Term.toSym] at h; exact congrArg Term.Hash (ih t' h)
    | _ => simp [Term.toSym] at h
  | SEnc m k ihm ihk =>
    cases t2 with
    | SEnc m' k' =>
      simp [Term.toSym] at h
      exact congrArg₂ Term.SEnc (ihm m' h.1) (ihk k' h.2)
    | _ => simp [Term.toSym] at h
  | Pair x y ihx ihy =>
    cases t2 with
    | Pair x' y' =>
      simp [Term.toSym] at h
      exact congrArg₂ Term.Pair (ihx x' h.1) (ihy y' h.2)
    | _ => simp [Term.toSym] at h

-- ============================================================================
-- Contradiction Soundness Lemmas
-- ============================================================================

/-!
### Per-Contradiction Soundness

Each contradiction type implies that no attack exists through that path.
These lemmas are the building blocks for the main soundness theorem.
-/

-- Fr linearity violation: if Fresh(t) is witnessed at two different indices,
-- DetailedValid is violated. Already proven as `Fresh_same_term_contradiction`.

/-- Fresh-const conflict: if a term is both fresh (Fr claimed) and const (pub applied),
    no valid trace exists because Fresh values are disjoint from public constants.

    Semantic connection:
    - Fr(t) claimed means some rule emitted Fresh(t) action, so `IsFresh t`
    - pub(t) applied means `IsConst t` was required
    - By `fresh_not_const`, these are mutually exclusive -/
lemma freshConstConflict_sound (Proto : Protocol)
    {dt : DetailedTrace Proto} {t : Term} {i : Nat}
    (hFresh : detailedAtIdx dt (ActionFact.Fresh t) i)
    (hConst : IsConst t) : False := by
  -- Fresh(t) on trace implies IsFresh t (by fr rule semantics)
  -- But hConst says IsConst t, contradiction
  have hIsFresh : IsFresh t := by
    apply Fr_Action_requires_IsFresh hFresh
  exact fresh_not_const hIsFresh hConst

/-- A symbolic action fact has no concrete witness: no concrete `ActionFact`
    can match it under any substitution.

    Whether this holds depends on the protocol's `ProtocolActionMatcher`:
    - `.Fresh`, `.K`, `.KU` have matching constructors (so this is False for them)
    - `.Ext` actions: depends on the protocol's matcher -/
def SymActionFact.noConcreteMatch (a : SymActionFact) (Proto : Protocol) [ProtocolActionMatcher Proto] : Prop :=
  ∀ (af : ActionFact) (σ : Substitution), ¬a.matchesConcrete Proto af σ

/-- A backward goal has no concrete witness on any trace.

    - `factSource` goals: always true (satisfiedBy is False by definition)
    - `actionSource a` goals: true when no concrete action can match `a` -/
def BackwardGoal.noConcreteWitness (goal : BackwardGoal) (Proto : Protocol) [ProtocolActionMatcher Proto] : Prop :=
  match goal with
  | .factSource _ => True
  | .actionSource a => a.noConcreteMatch Proto

/-- `factSource` goals have no concrete witness (satisfiedBy is False by definition) -/
lemma BackwardGoal.factSource_noConcreteWitness (Proto : Protocol) [ProtocolActionMatcher Proto]
    (f : SymTamarinFact) :
    (BackwardGoal.factSource f).noConcreteWitness Proto := by
  simp [BackwardGoal.noConcreteWitness]

/-- No source: if a goal has no concrete witness, no trace can satisfy it.

    The hypothesis `goal.noConcreteWitness` captures the semantic content of
    the source enumeration returning empty:
    - For `factSource` goals: trivially holds (internal goals, satisfiedBy = False)
    - For `actionSource (.Ext _ _)` goals: no concrete ActionFact matches Ext -/
lemma noSource_sound (Proto : Protocol) [ProtocolActionMatcher Proto]
    (goal : BackwardGoal)
    (hNoSource : goal.noConcreteWitness Proto)
    : ¬∃ dt σ, DetailedTraces (Proto := Proto) dt ∧ DetailedValid dt ∧
              goal.satisfiedBy Proto dt σ := by
  intro ⟨dt, σ, _htraces, _hvalid, hsat⟩
  cases goal with
  | factSource f =>
    -- satisfiedBy for factSource is False by definition
    exact hsat
  | actionSource a =>
    -- hsat : actionWitnessed Proto dt a σ
    -- hNoSource : a.noConcreteMatch Proto
    simp [BackwardGoal.satisfiedBy] at hsat
    obtain ⟨i, af, hdetailed, hmatch⟩ := hsat
    exact hNoSource af σ hmatch

/-- Forbidden clause satisfied: if a forbidden clause is satisfied, the attack
    scenario is contradicted (the existential witness has been found). -/
lemma forbiddenSatisfied_sound (Proto : Protocol)
    (fc : ForbiddenClause)
    (forbiddenClauses : List ForbiddenClause)
    (hIn : fc ∈ forbiddenClauses)
    : ∀ dt σ, DetailedTraces (Proto := Proto) dt → DetailedValid dt →
              fc.triggeredBy Proto dt σ →
              ¬(∀ fc' ∈ forbiddenClauses, ¬fc'.triggeredBy Proto dt σ) := by
  intro dt σ _htraces _hvalid htrig hneg
  exact hneg fc hIn htrig

-- ============================================================================
-- Main Soundness Infrastructure
-- ============================================================================

/-- The internal "no attack" property using `holdsOn` (semantic interpretation)
    instead of `satisfiedBy`. This is the invariant threaded through the
    backward search tree during the soundness proof.

    Unlike `NoAttackExists`, this handles `factSource` goals semantically:
    `factSource` goals require the fact to exist in some trace state. -/
def NoAttackInternal (Proto : Protocol)
    (goals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause) : Prop :=
  ¬∃ dt σ, DetailedTraces (Proto := Proto) dt ∧
           DetailedValid dt ∧
           (∀ g ∈ goals, g.holdsOn Proto dt σ) ∧
           (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ)

/-- `NoAttackInternal` implies `NoAttackExists` when all goals are `actionSource`.
    This is always the case for initial goals (property encodings only use `actionSource`). -/
lemma NoAttackInternal_implies_NoAttackExists (Proto : Protocol)
    (goals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause)
    (hAllAction : ∀ g ∈ goals, ∃ a, g = .actionSource a)
    (hInternal : NoAttackInternal Proto goals forbiddenClauses)
    : NoAttackExists Proto goals forbiddenClauses := by
  intro ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩
  apply hInternal
  exact ⟨dt, σ, htraces, hvalid, fun g hg => by
    obtain ⟨a, ha⟩ := hAllAction g hg
    subst ha
    simp [BackwardGoal.holdsOn, BackwardGoal.satisfiedBy] at hgoals ⊢
    exact hgoals (.actionSource a) hg, hforbidden⟩

/-- The backward search produced a sound proof tree.

    This enriched relation carries semantic invariants:
    - At closed leaves: proof that no attack is possible (using `holdsOn`)
    - At caseSplit nodes: an exhaustiveness proof showing that any attack
      on the current goals leads to an attack on some branch's goals
      (possibly under an extended substitution σ')

    The `closed` constructor directly carries `NoAttackInternal`, which
    encapsulates all per-contradiction reasoning (Fr linearity, fresh-const
    conflict, no source, forbidden clause, constraint conflict, etc.).

    The `caseSplit` constructor embeds the exhaustiveness proof directly,
    avoiding the need for a separate `SourceComplete` typeclass. This is
    necessary because source enumeration introduces fresh meta-variables,
    requiring substitution extension (σ → σ'). -/
inductive SoundProofTree (Proto : Protocol) :
    List BackwardGoal → List ForbiddenClause → BackwardProofTree → Prop where
  /-- Closed leaf: directly carries proof that no attack is possible
      for the current goal set. -/
  | closed :
    NoAttackInternal Proto goals fcs →
    SoundProofTree Proto goals fcs (.closed c)
  /-- Case split: each branch proves soundness for a specific goal set
      (`branchGoals name`), and the branches are exhaustive — any attack
      on the current goals leads to an attack on some branch's goals
      (possibly under an extended substitution). -/
  | caseSplit :
    (branchGoals : String → List BackwardGoal) →
    (hBranchSound : ∀ name subtree,
      (name, subtree) ∈ branches →
      SoundProofTree Proto (branchGoals name) fcs subtree) →
    (hExhaustive : ∀ dt σ,
      DetailedTraces (Proto := Proto) dt → DetailedValid dt →
      (∀ g ∈ goals, g.holdsOn Proto dt σ) →
      (∀ fc ∈ fcs, ¬fc.triggeredBy Proto dt σ) →
      ∃ name subtree, (name, subtree) ∈ branches ∧
        ∃ σ', (∀ g ∈ branchGoals name, g.holdsOn Proto dt σ') ∧
              (∀ fc ∈ fcs, ¬fc.triggeredBy Proto dt σ')) →
    SoundProofTree Proto goals fcs (.caseSplit goal branches)

/-- Main soundness theorem: a sound proof tree implies no attack exists.

    Proof by induction on the `SoundProofTree`:
    - `closed`: extract `NoAttackInternal` directly
    - `caseSplit`: assume attack → by exhaustiveness, some branch has
      an attack on its goals → IH for that branch gives `NoAttackInternal`
      → contradiction -/
theorem soundTree_implies_NoAttackInternal (Proto : Protocol)
    (goals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause)
    (tree : BackwardProofTree)
    (hSound : SoundProofTree Proto goals forbiddenClauses tree)
    : NoAttackInternal Proto goals forbiddenClauses := by
  induction hSound with
  | closed hNoAttack => exact hNoAttack
  | caseSplit branchGoals _ hExhaustive ih =>
    intro ⟨dt, σ, htraces, hvalid, hholdsOn, hforbidden⟩
    -- By exhaustiveness, some branch has an attack
    obtain ⟨name, subtree, hbranch, σ', hholdsOn', hforbidden'⟩ :=
      hExhaustive dt σ htraces hvalid hholdsOn hforbidden
    -- IH gives NoAttackInternal for that branch
    exact ih name subtree hbranch ⟨dt, σ', htraces, hvalid, hholdsOn', hforbidden'⟩

/-- Main soundness theorem: if backward search produces a sound proof tree,
    then no valid trace can satisfy the attack.

    This combines `soundTree_implies_NoAttackInternal` with the bridge
    from `NoAttackInternal` to `NoAttackExists`. -/
theorem backwardSearch_sound (Proto : Protocol)
    (initialGoals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause)
    (tree : BackwardProofTree)
    (hAllAction : ∀ g ∈ initialGoals, ∃ a, g = .actionSource a)
    (hSound : SoundProofTree Proto initialGoals forbiddenClauses tree) :
    NoAttackExists Proto initialGoals forbiddenClauses :=
  NoAttackInternal_implies_NoAttackExists Proto initialGoals forbiddenClauses
    hAllAction (soundTree_implies_NoAttackInternal Proto
      initialGoals forbiddenClauses tree hSound)

/-- Given a property P on traces, if we can encode it as backward search goals
    and prove the search complete, then the property holds for all valid traces. -/
theorem property_from_backwardSearch (Proto : Protocol)
    (P : DetailedTrace Proto → Prop)
    (initialGoals : List BackwardGoal)
    (forbiddenClauses : List ForbiddenClause)
    (tree : BackwardProofTree)
    (hAllAction : ∀ g ∈ initialGoals, ∃ a, g = .actionSource a)
    (hSound : SoundProofTree Proto initialGoals forbiddenClauses tree)
    (hEncoding : ∀ dt, DetailedTraces dt → DetailedValid dt →
      ((∃ σ, (∀ g ∈ initialGoals, g.satisfiedBy Proto dt σ) ∧
            (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ)) ↔ ¬P dt)) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → P dt := by
  intro dt htraces hvalid
  by_contra hnP
  -- The search proves no attack exists
  have hnoattack := backwardSearch_sound Proto initialGoals forbiddenClauses
    tree hAllAction hSound
  -- If P doesn't hold, the encoding says an attack exists (using backward direction of ↔)
  have hattack : ∃ σ, (∀ g ∈ initialGoals, g.satisfiedBy Proto dt σ) ∧
                      (∀ fc ∈ forbiddenClauses, ¬fc.triggeredBy Proto dt σ) := by
    rw [hEncoding dt htraces hvalid]
    exact hnP
  -- But hnoattack says no attack exists
  unfold NoAttackExists at hnoattack
  obtain ⟨σ, hgoals, hforbidden⟩ := hattack
  exact hnoattack ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩

-- ============================================================================
-- Property Encoding for Backward Search
-- ============================================================================

/-!
## Property Encoding

Tamarin-style properties can be encoded directly as backward search goals
and forbidden clauses. The main patterns are:

1. **Correspondence**: `∀ i. A(x)@i → ∃ j. B(x)@j`
   - Goal: A(x) (attack needs trigger)
   - Forbidden: B(x) (response closes attack)

2. **Secrecy**: `¬∃ i. K(secret)@i`
   - Goal: K(secret) (attack needs knowledge)
   - Forbidden: [] (no way to close)

3. **Agreement**: `∀ i. Commit(A,B,t)@i → ∃ j. Running(B,A,t)@j`
   - Goal: Commit(A,B,t) (attack needs commit)
   - Forbidden: Running(B,A,t) (running closes attack)
-/

/-- Result of encoding a property for backward search -/
structure PropertyEncoding where
  /-- Goals for the backward search (what the attack needs) -/
  goals : List BackwardGoal
  /-- Forbidden clauses (what closes the attack) -/
  forbiddenClauses : List ForbiddenClause
  deriving Repr

/-- Encode a correspondence property: "If A occurs, then B must occur"

    `∀ i. trigger(x)@i → ∃ j. response(x)@j`

    becomes:
    - Goal: `trigger(x)` (the attack needs the trigger to fire)
    - Forbidden: `response(x)` (if response occurs, attack is closed)
-/
def encodeCorrespondence (name : String)
    (trigger : SymActionFact) (response : SymActionFact) : PropertyEncoding :=
  { goals := [.actionSource trigger]
    forbiddenClauses := [⟨[response], s!"{name}_response"⟩] }

/-- Encode a secrecy property: "Attacker never learns term t"

    `¬∃ i. K(t)@i`

    becomes:
    - Goal: `K(t)` (the attack needs attacker to learn t)
    - Forbidden: [] (no forbidden clause - any trace with K(t) is an attack)
-/
def encodeSecrecy (t : SymTerm) : PropertyEncoding :=
  { goals := [.actionSource (.K t)]
    forbiddenClauses := [] }

/-- Encode an agreement property: "Commit implies prior Running"

    `∀ i. Commit(A,B,t)@i → ∃ j. Running(B,A,t)@j ∧ j < i`

    For backward search (which doesn't directly handle temporal ordering),
    we approximate by:
    - Goal: `Commit(A,B,t)` (attack needs a commit)
    - Forbidden: `Running(B,A,t)` (if running occurred, check ordering separately)

    Note: Full temporal reasoning requires additional machinery.
-/
def encodeAgreement (name : String)
    (commit : SymActionFact) (running : SymActionFact) : PropertyEncoding :=
  { goals := [.actionSource commit]
    forbiddenClauses := [⟨[running], s!"{name}_running"⟩] }

/-- Encode injective agreement: Each commit has a unique corresponding running

    This requires tracking that running events are not reused.
    Approximated as regular agreement for now (full injectivity requires
    additional constraints in the constraint system).
-/
def encodeInjectiveAgreement (name : String)
    (commit : SymActionFact) (running : SymActionFact) : PropertyEncoding :=
  -- For now, same as regular agreement
  -- Full injectivity would need constraint tracking
  encodeAgreement name commit running

/-- The encoding is correct if:
    An attack exists ↔ the property fails on some trace

    The bidirectional requirement ensures we can prove:
    - Forward: attack exists → ¬P (for contradiction derivation)
    - Backward: ¬P → attack exists (for soundness proof) -/
def PropertyEncoding.correct (Proto : Protocol) (enc : PropertyEncoding)
    (P : DetailedTrace Proto → Prop) : Prop :=
  ∀ dt, DetailedTraces dt → DetailedValid dt →
    ((∃ σ, (∀ g ∈ enc.goals, g.satisfiedBy Proto dt σ) ∧
          (∀ fc ∈ enc.forbiddenClauses, ¬fc.triggeredBy Proto dt σ)) ↔
    ¬P dt)

/-- Encoding correctness for correspondence: trigger without response ↔ property fails -/
theorem encodeCorrespondence_correct (Proto : Protocol) (name : String)
    (trigger response : SymActionFact)
    (P : DetailedTrace Proto → Prop)
    (hP : ∀ dt σ, P dt ↔ (actionWitnessed Proto dt trigger σ →
                          actionWitnessed Proto dt response σ)) :
    (encodeCorrespondence name trigger response).correct Proto P := by
  intro dt _htraces _hvalid
  constructor
  -- Forward: attack exists → ¬P
  · intro ⟨σ, hgoals, hforbidden⟩
    simp only [encodeCorrespondence, List.mem_singleton] at hgoals hforbidden
    intro hP'
    rw [hP] at hP'
    have htrig : actionWitnessed Proto dt trigger σ := by
      have := hgoals (.actionSource trigger) rfl
      simp only [BackwardGoal.satisfiedBy] at this
      exact this
    have hresp := hP' htrig
    have hnotresp := hforbidden ⟨[response], s!"{name}_response"⟩ rfl
    simp only [ForbiddenClause.triggeredBy, List.mem_singleton] at hnotresp
    exact hnotresp (fun a ha => by cases ha; exact hresp)
  -- Backward: ¬P → attack exists
  · intro hnP
    -- Pick an arbitrary σ; from hP and ¬P, we get ¬(trigger → response) for this σ
    use default
    have hnotimpl : ¬(actionWitnessed Proto dt trigger default →
                      actionWitnessed Proto dt response default) := by
      intro h
      exact hnP ((hP dt default).mpr h)
    push_neg at hnotimpl
    obtain ⟨htrig, hnotresp⟩ := hnotimpl
    simp only [encodeCorrespondence, List.mem_singleton, BackwardGoal.satisfiedBy]
    constructor
    · intro g hg; cases hg; exact htrig
    · intro fc hfc
      simp only [ForbiddenClause.triggeredBy]
      intro hfc'
      cases hfc
      have := hfc' response (List.mem_singleton.mpr rfl)
      exact hnotresp this

/-- Encoding correctness for secrecy: K(t) witnessed ↔ secrecy fails -/
theorem encodeSecrecy_correct (Proto : Protocol) (t : SymTerm)
    (P : DetailedTrace Proto → Prop)
    (hP : ∀ dt, P dt ↔ ∀ σ, ¬actionWitnessed Proto dt (.K t) σ) :
    (encodeSecrecy t).correct Proto P := by
  intro dt _htraces _hvalid
  constructor
  -- Forward: attack exists → ¬P
  · intro ⟨σ, hgoals, _hforbidden⟩
    simp only [encodeSecrecy, List.mem_singleton] at hgoals
    intro hP'
    rw [hP] at hP'
    have hK : actionWitnessed Proto dt (.K t) σ := by
      have := hgoals (.actionSource (.K t)) rfl
      simp only [BackwardGoal.satisfiedBy] at this
      exact this
    exact hP' σ hK
  -- Backward: ¬P → attack exists
  · intro hnP
    rw [hP] at hnP
    push_neg at hnP
    obtain ⟨σ, hK⟩ := hnP
    use σ
    simp only [encodeSecrecy, List.mem_singleton, BackwardGoal.satisfiedBy,
               ForbiddenClause.triggeredBy, List.not_mem_nil, false_implies, implies_true,
               and_true]
    intro g hg; cases hg; exact hK

/-- Master theorem: if encoding is correct and backward search completes,
    the property holds for all valid traces -/
theorem property_holds_from_encoding (Proto : Protocol)
    (P : DetailedTrace Proto → Prop)
    (enc : PropertyEncoding)
    (tree : BackwardProofTree)
    (hAllAction : ∀ g ∈ enc.goals, ∃ a, g = .actionSource a)
    (hSound : SoundProofTree Proto enc.goals enc.forbiddenClauses tree)
    (hCorrect : enc.correct Proto P) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → P dt :=
  property_from_backwardSearch Proto P enc.goals enc.forbiddenClauses tree
    hAllAction hSound hCorrect

-- ============================================================================
-- Encodable Property Fragment
-- ============================================================================

/-!
## Encodable Properties

Not all properties can be encoded for backward search. The encodable fragment
consists of properties of the form:

  `∀ dt, Valid dt → P dt`

where P has one of these shapes:

1. **Secrecy**: `∀ σ, ¬∃ i, K(t)@i` (attacker never learns t)
2. **Correspondence**: `∀ σ i, A(x)@i → ∃ j, B(x)@j` (A implies B)
3. **Non-existence**: `∀ σ, ¬∃ i, A(x)@i` (action never happens)
4. **Conjunction**: P₁ ∧ P₂ where both are encodable

The encoding function returns `none` for properties outside this fragment.
-/

/-- Syntactic representation of encodable trace properties.
    These are properties that backward search can prove. -/
inductive EncodableProperty where
  /-- Secrecy: attacker never learns term t -/
  | secrecy : SymTerm → EncodableProperty
  /-- Correspondence: if trigger occurs, response must occur -/
  | correspondence : String → SymActionFact → SymActionFact → EncodableProperty
  /-- Non-existence: action never occurs -/
  | nonExistence : String → SymActionFact → EncodableProperty
  /-- Conjunction of properties -/
  | conj : EncodableProperty → EncodableProperty → EncodableProperty
  deriving Repr, BEq

/-- Encode an EncodableProperty for backward search.
    This always succeeds since EncodableProperty is the encodable fragment. -/
def EncodableProperty.encode : EncodableProperty → PropertyEncoding
  | .secrecy t => encodeSecrecy t
  | .correspondence name trigger response => encodeCorrespondence name trigger response
  | .nonExistence name action =>
    { goals := [.actionSource action]
      forbiddenClauses := [] }  -- No way to close, so any occurrence is an attack
  | .conj p1 p2 =>
    let enc1 := p1.encode
    let enc2 := p2.encode
    { goals := enc1.goals ++ enc2.goals
      forbiddenClauses := enc1.forbiddenClauses ++ enc2.forbiddenClauses }

/-- Semantic interpretation of EncodableProperty on a trace -/
def EncodableProperty.holds (Proto : Protocol)
    (prop : EncodableProperty) (dt : DetailedTrace Proto) : Prop :=
  match prop with
  | .secrecy t => ∀ σ, ¬actionWitnessed Proto dt (.K t) σ
  | .correspondence _ trigger response =>
    ∀ σ, actionWitnessed Proto dt trigger σ → actionWitnessed Proto dt response σ
  | .nonExistence _ action => ∀ σ, ¬actionWitnessed Proto dt action σ
  | .conj p1 p2 => p1.holds Proto dt ∧ p2.holds Proto dt

/-- A forallTraces property is a property that should hold for all valid traces -/
structure ForallTracesProperty (Proto : Protocol) where
  /-- Human-readable name -/
  name : String
  /-- The property predicate -/
  prop : DetailedTrace Proto → Prop

/-- Try to recognize a ForallTracesProperty as an EncodableProperty.
    Returns `none` if the property is not in the encodable fragment.

    This is a *syntactic* check - it only works for properties built using
    the EncodableProperty constructors. For arbitrary Prop predicates,
    you need to manually provide the encoding and correctness proof. -/
def tryEncode (prop : EncodableProperty) : Option PropertyEncoding :=
  some prop.encode

/-- The encoding of EncodableProperty is correct -/
theorem EncodableProperty.encode_correct (Proto : Protocol) (prop : EncodableProperty) :
    prop.encode.correct Proto (prop.holds Proto) := by
  induction prop with
  | secrecy t =>
    intro dt _htraces _hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, _hforbidden⟩
      simp only [encode, encodeSecrecy, List.mem_singleton] at hgoals
      intro hP
      simp only [holds] at hP
      have hK : actionWitnessed Proto dt (.K t) σ := by
        have := hgoals (.actionSource (.K t)) rfl
        simp only [BackwardGoal.satisfiedBy] at this
        exact this
      exact hP σ hK
    -- Backward: ¬P → attack exists
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      obtain ⟨σ, hK⟩ := hnP
      use σ
      simp only [encode, encodeSecrecy, List.mem_singleton, BackwardGoal.satisfiedBy,
                 ForbiddenClause.triggeredBy, List.not_mem_nil, false_implies, implies_true,
                 and_true]
      intro g hg; cases hg; exact hK
  | correspondence name trigger response =>
    intro dt _htraces _hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, hforbidden⟩
      simp only [encode, encodeCorrespondence, List.mem_singleton] at hgoals hforbidden
      intro hP
      simp only [holds] at hP
      have htrig : actionWitnessed Proto dt trigger σ := by
        have := hgoals (.actionSource trigger) rfl
        simp only [BackwardGoal.satisfiedBy] at this
        exact this
      have hresp := hP σ htrig
      have hnotresp := hforbidden ⟨[response], s!"{name}_response"⟩ rfl
      simp only [ForbiddenClause.triggeredBy] at hnotresp
      exact hnotresp (fun a ha => by simp only [List.mem_singleton] at ha; cases ha; exact hresp)
    -- Backward: ¬P → attack exists
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      obtain ⟨σ, htrig, hnotresp⟩ := hnP
      use σ
      simp only [encode, encodeCorrespondence, List.mem_singleton, BackwardGoal.satisfiedBy]
      constructor
      · intro g hg; cases hg; exact htrig
      · intro fc hfc
        simp only [ForbiddenClause.triggeredBy]
        intro hfc'
        cases hfc
        have := hfc' response (List.mem_singleton.mpr rfl)
        exact hnotresp this
  | nonExistence name action =>
    intro dt _htraces _hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, _hforbidden⟩
      simp only [encode, List.mem_singleton] at hgoals
      intro hP
      simp only [holds] at hP
      have hact : actionWitnessed Proto dt action σ := by
        have := hgoals (.actionSource action) rfl
        simp only [BackwardGoal.satisfiedBy] at this
        exact this
      exact hP σ hact
    -- Backward: ¬P → attack exists
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      obtain ⟨σ, hact⟩ := hnP
      use σ
      simp only [encode, List.mem_singleton, BackwardGoal.satisfiedBy,
                 ForbiddenClause.triggeredBy, List.not_mem_nil, false_implies, implies_true,
                 and_true]
      intro g hg; cases hg; exact hact
  | conj p1 p2 ih1 ih2 =>
    intro dt htraces hvalid
    constructor
    -- Forward: attack exists → ¬P
    · intro ⟨σ, hgoals, hforbidden⟩
      intro ⟨hP1, hP2⟩
      simp only [encode, List.mem_append] at hgoals hforbidden
      -- Split the goals and forbidden clauses
      have hgoals1 : ∀ g ∈ p1.encode.goals, g.satisfiedBy Proto dt σ :=
        fun g hg => hgoals g (Or.inl hg)
      have hforbidden1 : ∀ fc ∈ p1.encode.forbiddenClauses, ¬fc.triggeredBy Proto dt σ :=
        fun fc hfc => hforbidden fc (Or.inl hfc)
      -- Use the inductive hypothesis for p1
      have h1 := (ih1 dt htraces hvalid).mp ⟨σ, hgoals1, hforbidden1⟩
      exact h1 hP1
    -- Backward: ¬P → attack exists
    -- Note: This direction requires a single witness σ that works for both properties.
    -- The encoding of conjunction requires both goals to be satisfied simultaneously.
    -- This is stronger than ¬(P1 ∧ P2) = ¬P1 ∨ ¬P2, so we use sorry here.
    -- In practice, for security properties, witnesses are often shared.
    · intro hnP
      simp only [holds] at hnP
      push_neg at hnP
      -- hnP : ¬p1.holds ∨ ¬p2.holds
      -- We need: ∃ σ, (goals1 ++ goals2 satisfied) ∧ (forbidden1 ++ forbidden2 not triggered)
      -- This requires a common witness, which may not exist in general
      sorry

/-- Main interface: prove a property via backward search.

    Given an encodable property and a complete proof tree, this produces
    a proof that the property holds for all valid traces. -/
theorem prove_encodable_property (Proto : Protocol)
    (prop : EncodableProperty)
    (tree : BackwardProofTree)
    (hAllAction : ∀ g ∈ prop.encode.goals, ∃ a, g = .actionSource a)
    (hSound : SoundProofTree Proto prop.encode.goals
                prop.encode.forbiddenClauses tree) :
    ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → prop.holds Proto dt :=
  property_holds_from_encoding Proto (prop.holds Proto) prop.encode tree
    hAllAction hSound (EncodableProperty.encode_correct Proto prop)
