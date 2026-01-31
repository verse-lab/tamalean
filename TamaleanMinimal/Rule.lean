import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.List.Induction
import TamaleanMinimal.Fact
import TamaleanMinimal.Term

abbrev Premise := Multiset TamarinFact
abbrev Conclusion := Multiset TamarinFact
abbrev ActionLabel := Multiset ActionFact
abbrev Trace := List ActionLabel
abbrev TamarinState := Multiset TamarinFact
@[simp] def initialState : TamarinState := ∅

inductive BuiltInRule : Premise → ActionLabel → Conclusion → Prop where
  -- [] ---> [ Fr(f) ]
  | fr (hf : IsFresh f) : BuiltInRule ∅ { ActionFact.Fresh f } { TamarinFact.Fr f } -- TODO: remove the action fact
  -- rule coerce: [ KD( x ) ] --[ KU( x ) ]-> [ KU( x ) ]
  | coerce : BuiltInRule { TamarinFact.KD x } { ActionFact.KU x } { TamarinFact.KU x }
  -- rule pub: [ ] --[ KU( $x ) ]-> [ KU( $x ) ]
  | pub (hconst : IsConst x) : BuiltInRule ∅ { ActionFact.KU x } { TamarinFact.KU x }
  -- rule gen_fresh: [ Fr( x ) ] --[ KU( x ) ]-> [ KU( x ) ]
  | gen_fresh : BuiltInRule { TamarinFact.Fr x } { ActionFact.KU x } { TamarinFact.KU x }
  -- rule isend: [ KU( x) ] --[ K( x ) ]-> [ In( x ) ]
  | isend : BuiltInRule { TamarinFact.KU x } { ActionFact.K x } { TamarinFact.In x }
  -- rule irecv: [ Out( x) ] --> [ KD( x ) ]
  | irecv : BuiltInRule { TamarinFact.Out x } ∅ { TamarinFact.KD x }
  -- rule iequality: [ KU( x ) , KD( x ) ] --> []
  | iequality : BuiltInRule { TamarinFact.KU x, TamarinFact.KD x } ∅ ∅

inductive MinimalRule : Premise → ActionLabel → Conclusion → Prop where
  | builtIn (r : BuiltInRule p l q) : MinimalRule p l q
  -- | registerPsk (hpsk : IsFresh psk) (hA : IsConst A) (hB : IsConst B) : MinimalRule { TamarinFact.Fr psk } ∅ { TamarinFact.Psk A B psk }
  | registerPsk (hpsk : IsFresh psk) (hA : IsConst A) (hB : IsConst B) : MinimalRule { TamarinFact.Fr psk } { ActionFact.Register A B psk } { TamarinFact.Psk A B psk }
  | revealPsk : MinimalRule { TamarinFact.Psk A B psk } { ActionFact.Reveal A, ActionFact.Reveal B } { TamarinFact.Out psk }

inductive Step : TamarinState → MinimalRule P L Q → TamarinState → Prop where
  | mk (r : MinimalRule p l q) (f : TamarinState) : Step (f + p) r (f + q)

-- ============================================================================
-- Detailed Trace: A trace that uniquely determines the rule sequence
-- ============================================================================

-- A RuleApplication captures all information about a single rule application
-- This includes the premise, action label, conclusion, and the rule itself
structure RuleApplication where
  P : Premise
  L : ActionLabel
  Q : Conclusion
  rule : MinimalRule P L Q

-- A DetailedTrace is a sequence of rule applications
abbrev DetailedTrace := List RuleApplication

-- Project a DetailedTrace to a regular Trace (just the action labels)
def DetailedTrace.toTrace (dt : DetailedTrace) : Trace :=
  dt.map (·.L)

-- DetailedSteps: Like Steps, but uses DetailedTrace for full determinism
inductive DetailedSteps : TamarinState → DetailedTrace → Nat → TamarinState → Prop where
  | rfl (s : TamarinState) : DetailedSteps s [] 0 s
  | ext (ra : RuleApplication) (dt : DetailedTrace) (n : Nat) :
      DetailedSteps s dt n s' →
      Step s' ra.rule s'' →
      DetailedSteps s (dt ++ [ra]) (n+1) s''

-- A valid detailed trace
inductive DetailedTraces : DetailedTrace → Prop where
  | mk (htr : ∃ n s', DetailedSteps initialState dt n s') : DetailedTraces dt

def detailedAtIdx (dt : DetailedTrace) (f : ActionFact) (idx : Nat) : Prop :=
  -- DetailedTraces dt ∧ idx < dt.length ∧ f ∈ dt.getI idx.L
  DetailedTraces dt ∧ ∃ h : idx < dt.length, f ∈ dt[idx].L

-- Predicate: fact occurs at a given index in a detailed trace
def detailedFactOccursAt (dt : DetailedTrace) (f : TamarinFact) (idx : Nat) : Prop :=
  ∃ dt' tail s', dt' ++ tail = dt ∧ DetailedSteps initialState dt' idx s' ∧ f ∈ s'

-- Predicate: a specific rule application occurs at a given index
def detailedRuleAppliedAt (dt : DetailedTrace) (ra : RuleApplication) (idx : Nat) : Prop :=
  idx < dt.length ∧ dt[idx]? = some ra

-- Alternative: rule with given properties applied at index
def detailedRuleAppliedAt' (dt : DetailedTrace) (r : MinimalRule P L Q) (idx : Nat) : Prop :=
  ∃ dt' tail s s', dt' ++ [ RuleApplication.mk P L Q r] ++ tail = dt ∧ DetailedSteps initialState dt' idx s ∧ Step s r s'

-- ============================================================================
-- Original definitions (kept for compatibility)
-- ============================================================================

/--
inductive Steps : TamarinState → Trace → TamarinState → Prop where
  | rfl : Steps s [] s
  | base (r : MinimalRule p l q) : Step s r s' → Steps s [l] s'
  | trans (l1 : Trace) (s' : TamarinState) : Steps s l1 s' → Steps s' l2 s'' → Steps s (l1 ++ l2) s''
--/
inductive Steps : TamarinState → Trace → Nat → TamarinState → Prop where
  | rfl (s : TamarinState) : Steps s [] 0 s
  | ext (r : MinimalRule p l q) (l1 : Trace) (n : Nat): Steps s l1 n s' → Step s' r s'' → Steps s (l1 ++ [l]) (n+1) s''

inductive Traces : Trace → Prop where
  | mk (htr : ∃ n s', Steps initialState tr n s') : Traces tr

def atIdx (tr : Trace) (f : ActionFact) (idx : Nat) : Prop :=
  -- Traces tr ∧ idx < tr.length ∧ f ∈ tr.getI idx
  Traces tr ∧ ∃ h : idx < tr.length, f ∈ tr[idx]

def factOccursAt (tr : Trace) (f : TamarinFact) (idx : Nat) : Prop :=
  ∃ tr' tail s', tr' ++ tail = tr ∧ Steps initialState tr' idx s' ∧ f ∈ s'

def ruleAppliedAt (tr : Trace) (r : MinimalRule P L Q) (idx : Nat) : Prop :=
  ∃ tr' tail s s', tr' ++ [L] ++ tail = tr ∧ Steps initialState tr' idx s ∧ Step s r s'

def forallTraces (P : Trace → Prop) : Prop :=
  ∀ tr, Traces tr → P tr

def existsTrace (P : Trace → Prop) : Prop :=
  ∃ tr, Traces tr ∧ P tr

def forallDetailedTraces (P : DetailedTrace → Prop) : Prop :=
  ∀ dt, DetailedTraces dt → P dt

def existsDetailedTrace (P : DetailedTrace → Prop) : Prop :=
  ∃ dt, DetailedTraces dt ∧ P dt

-- ============================================================================
-- Freshness Axiom: Fresh values generated at different points are distinct
-- ============================================================================

-- If ActionFact.Fresh occurs at two distinct indices, the fresh values must differ.
-- This captures the semantic property that each Fr rule generates a unique fresh value.
axiom fresh_unique :
    atIdx tr (ActionFact.Fresh f1) i →
    atIdx tr (ActionFact.Fresh f2) j →
    i ≠ j →
    f1 ≠ f2

-- Helper: DetailedSteps implies Steps on the projected trace
lemma DetailedSteps_to_Steps : DetailedSteps s dt n s' → Steps s (dt.toTrace) n s' := by
  intro hsteps
  induction hsteps with
  | rfl => exact Steps.rfl _
  | ext ra dt' n' _ hstep ih =>
    unfold DetailedTrace.toTrace
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact Steps.ext ra.rule (dt'.map (·.L)) n' ih hstep

-- Helper: DetailedTraces implies Traces on the projected trace
lemma DetailedTraces_to_Traces : DetailedTraces dt → Traces (dt.toTrace) := by
  intro hdt
  cases hdt with
  | mk hsteps =>
    obtain ⟨n, s', hsteps⟩ := hsteps
    apply Traces.mk
    apply Exists.intro n
    apply Exists.intro s'
    exact DetailedSteps_to_Steps hsteps

-- Helper: detailedAtIdx implies atIdx on the projected trace
lemma detailedAtIdx_to_atIdx : detailedAtIdx dt f i → atIdx (dt.toTrace) f i := by
  intro hdat
  unfold detailedAtIdx at hdat
  obtain ⟨hdt, hidx, hf⟩ := hdat
  unfold atIdx
  constructor
  · exact DetailedTraces_to_Traces hdt
  · have hlen : (dt.toTrace).length = dt.length := by unfold DetailedTrace.toTrace; simp
    have hidx' : i < (dt.toTrace).length := by rw [hlen]; exact hidx
    apply Exists.intro hidx'
    unfold DetailedTrace.toTrace
    rw [List.getElem_map]
    exact hf

lemma fresh_unique_detailed :
    detailedAtIdx dt (ActionFact.Fresh f1) i →
    detailedAtIdx dt (ActionFact.Fresh f2) j →
    i ≠ j →
    f1 ≠ f2 := by
  intro h1 h2 hij
  have h1' := detailedAtIdx_to_atIdx h1
  have h2' := detailedAtIdx_to_atIdx h2
  exact fresh_unique h1' h2' hij

-- Helper: Steps implies there exists a DetailedSteps with the same effect
lemma Steps_has_DetailedSteps {s : TamarinState} {tr : Trace} {n : Nat} {s' : TamarinState} :
    Steps s tr n s' → ∃ dt, DetailedSteps s dt n s' ∧ dt.toTrace = tr := by
  intro hsteps
  induction hsteps with
  | rfl s0 =>
    exact ⟨[], DetailedSteps.rfl s0, rfl⟩
  | ext r tr' n' hsteps' hstep ih =>
    obtain ⟨dt', hdt'_steps, hdt'_eq⟩ := ih
    let ra : RuleApplication := ⟨_, _, _, r⟩
    refine ⟨dt' ++ [ra], DetailedSteps.ext ra dt' n' hdt'_steps hstep, ?_⟩
    unfold DetailedTrace.toTrace
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact congrArg (· ++ [_]) hdt'_eq

-- For any Trace, there exists a DetailedTrace that projects to it
lemma Traces_has_DetailedTrace : Traces tr → ∃ dt, DetailedTraces dt ∧ dt.toTrace = tr := by
  intro htr
  cases htr with
  | mk hexists =>
    obtain ⟨n, s', hsteps⟩ := hexists
    obtain ⟨dt, hdt_steps, hdt_eq⟩ := Steps_has_DetailedSteps hsteps
    apply Exists.intro dt
    constructor
    · apply DetailedTraces.mk
      apply Exists.intro n
      apply Exists.intro s'
      exact hdt_steps
    · exact hdt_eq

-- If atIdx on the projected trace, then detailedAtIdx on the original
lemma atIdx_to_detailedAtIdx (hdt : DetailedTraces dt) (heq : dt.toTrace = tr) :
    atIdx tr f i → detailedAtIdx dt f i := by
  intro hatIdx
  unfold atIdx at hatIdx
  obtain ⟨_, hlt, hf⟩ := hatIdx
  unfold detailedAtIdx
  constructor
  · exact hdt
  · have hlen : dt.toTrace.length = dt.length := by unfold DetailedTrace.toTrace; simp
    have hlt' : i < dt.length := by rw [← hlen, heq]; exact hlt
    apply Exists.intro hlt'
    unfold DetailedTrace.toTrace at heq
    have hget : tr[i] = dt[i].L := by
      have h : tr[i]'hlt = (dt.map (·.L))[i]'(by simp; exact hlt') := by
        congr 1
        exact heq.symm
      simp [List.getElem_map] at h
      exact h
    rw [hget] at hf
    exact hf

-- ============================================================================
-- Fact Production Lemmas: Which rules produce which facts
-- ============================================================================

-- Fr is only produced by the fr rule (with Fresh action)
lemma Fr_only_from_fr {r : MinimalRule P L Q} :
    TamarinFact.Fr f ∈ Q → ActionFact.Fresh f ∈ L ∧ P = ∅ := by
  intro hFr
  cases r with
  | builtIn bir =>
    cases bir with
    | @fr f' hfr =>
      simp at hFr
      subst hFr
      simp
    | coerce => simp at hFr
    | pub _ => simp at hFr
    | gen_fresh => simp at hFr
    | isend => simp at hFr
    | irecv => simp at hFr
    | iequality => simp at hFr
  | registerPsk _ _ _ => simp at hFr
  | revealPsk => simp at hFr

-- Psk is only produced by registerPsk (with Register action and Fr premise)
lemma Psk_only_from_registerPsk {r : MinimalRule P L Q} :
    TamarinFact.Psk A B psk ∈ Q →
    ActionFact.Register A B psk ∈ L ∧ TamarinFact.Fr psk ∈ P := by
  intro hPsk
  cases r with
  | builtIn bir =>
    cases bir with
    | fr _ => simp at hPsk
    | coerce => simp at hPsk
    | pub _ => simp at hPsk
    | gen_fresh => simp at hPsk
    | isend => simp at hPsk
    | irecv => simp at hPsk
    | iequality => simp at hPsk
  | @registerPsk psk' A' B' hfr hA hB =>
    simp at hPsk
    obtain ⟨hA', hB', hpsk'⟩ := hPsk
    subst hA' hB' hpsk'
    simp
  | revealPsk => simp at hPsk

-- Out is only produced by revealPsk (with Reveal actions and Psk premise)
lemma Out_only_from_revealPsk {r : MinimalRule P L Q} :
    TamarinFact.Out psk ∈ Q →
    ∃ A B, ActionFact.Reveal A ∈ L ∧ ActionFact.Reveal B ∈ L ∧ TamarinFact.Psk A B psk ∈ P := by
  intro hOut
  cases r with
  | builtIn bir =>
    cases bir with
    | fr _ => simp at hOut
    | coerce => simp at hOut
    | pub _ => simp at hOut
    | gen_fresh => simp at hOut
    | isend => simp at hOut
    | irecv => simp at hOut
    | iequality => simp at hOut
  | registerPsk _ _ _ => simp at hOut
  | @revealPsk A' B' psk' =>
    simp at hOut
    subst hOut
    exact ⟨A', B', by simp, by simp, by simp⟩

-- Register action only comes from registerPsk
lemma Register_only_from_registerPsk {r : MinimalRule P L Q} :
    ActionFact.Register A B psk ∈ L →
    TamarinFact.Fr psk ∈ P ∧ TamarinFact.Psk A B psk ∈ Q := by
  intro hReg
  cases r with
  | builtIn bir =>
    cases bir with
    | fr _ => simp at hReg
    | coerce => simp at hReg
    | pub _ => simp at hReg
    | gen_fresh => simp at hReg
    | isend => simp at hReg
    | irecv => simp at hReg
    | iequality => simp at hReg
  | @registerPsk psk' A' B' hfr hA hB =>
    simp at hReg
    obtain ⟨hA', hB', hpsk'⟩ := hReg
    subst hA' hB' hpsk'
    simp
  | revealPsk => simp at hReg

-- Reveal action only comes from revealPsk
lemma Reveal_only_from_revealPsk {r : MinimalRule P L Q} :
    ActionFact.Reveal t ∈ L →
    ∃ A B psk, (t = A ∨ t = B) ∧ TamarinFact.Psk A B psk ∈ P ∧ TamarinFact.Out psk ∈ Q := by
  intro hReveal
  cases r with
  | builtIn bir =>
    cases bir with
    | fr _ => simp at hReveal
    | coerce => simp at hReveal
    | pub _ => simp at hReveal
    | gen_fresh => simp at hReveal
    | isend => simp at hReveal
    | irecv => simp at hReveal
    | iequality => simp at hReveal
  | registerPsk _ _ _ => simp at hReveal
  | @revealPsk A' B' psk' =>
    simp at hReveal
    cases hReveal with
    | inl h => exact ⟨A', B', psk', Or.inl h, by simp, by simp⟩
    | inr h => exact ⟨A', B', psk', Or.inr h, by simp, by simp⟩

/--
lemma Steps_subsequence (s s' : TamarinState) (tr1 tr2 : Trace) : Steps s (tr1 ++ tr2) s' → ∃ s'', Steps s tr1 s'' ∧ Steps s'' tr2 s' :=
  by
    induction tr1 using List.reverseRecOn generalizing tr2 s s' with
    | nil =>
      intro hsteps
      apply Exists.intro s
      apply And.intro
      {
        apply Steps.rfl
      }
      {
        exact hsteps
      }
    | append_singleton tr' e ih =>
      intro hsteps
      specialize ih s s' ([e] ++ tr2)
      rw [List.append_assoc] at hsteps
      apply ih at hsteps
      obtain ⟨s'', hsteps1, hsteps2⟩ := hsteps
      generalize htr : [e] ++ tr2 = trace at hsteps2
      cases hsteps2 with
      | rfl =>
        exfalso
        simp at htr
      | base r hstep =>
        apply Exists.intro s'
        have htr2 : tr2 = [] :=
              by
                simp at htr
                exact htr.right
        apply And.intro
        {
          apply Steps.trans tr' s''
          {
            exact hsteps1
          }
          {
            rw [htr2] at htr
            simp at htr
            rw [htr]
            apply Steps.base r hstep
          }
        }
        {
          rw [htr2]
          apply Steps.rfl
        }
      | trans trace1 s''' hstepsa hstepsb =>

lemma Traces_subsequence : Traces (tr1 ++ tr2) → Traces tr1 :=
  by
    intro htr
    apply Traces.mk
    cases htr with
    | mk hsteps =>
      obtain ⟨s', hsteps⟩ := hsteps
      apply Steps_subsequence tr1 tr2 at hsteps
      obtain ⟨s'', hsteps⟩ := hsteps
      apply Exists.intro s''
      exact hsteps.left
--/

lemma Steps_counter_upperbound : Steps s tr n s' → n ≤ tr.length :=
  by
    intro hsteps
    induction hsteps with
    | rfl s =>
      simp
    | ext _ _ _ _ _ ih =>
      simp
      exact ih

lemma Steps_counter_exact : Steps s tr n s' → n = tr.length :=
  by
    intro hsteps
    induction hsteps with
    | rfl s =>
      simp
    | ext _ _ _ _ _ ih =>
      simp [ih]

lemma DetailedSteps_counter_exact : DetailedSteps s dt n s' → n = dt.length :=
  by
    intro hsteps
    induction hsteps with
    | rfl =>
      simp
    | ext _ _ _ _ _ ih =>
      simp [ih]

lemma Steps_subsequence (s s' : TamarinState) (tr1 tr2 : Trace) : Steps s (tr1 ++ tr2) (n) s' → ∃ s'' n1 n2, Steps s tr1 n1 s'' ∧ Steps s'' tr2 n2 s' ∧ n = n1 + n2 :=
  by
    intro hsteps
    induction tr2 using List.reverseRecOn generalizing s' n with
    | nil =>
      simp at hsteps
      apply Exists.intro s'
      apply Exists.intro n
      apply Exists.intro 0
      apply And.intro
      {
        exact hsteps
      }
      {
        simp
        apply Steps.rfl
      }
    | append_singleton tr2' e ih =>
      generalize htr : tr1 ++ (tr2' ++ [e]) = trace at hsteps
      cases hsteps with
      | rfl s =>
        simp at htr
      | ext r tr' n' hsteps' hstep =>
        rw [← List.append_assoc] at htr
        apply List.append_singleton_inj.mp at htr
        obtain ⟨htr1, htr2⟩ := htr
        rw [← htr1] at hsteps'
        apply ih at hsteps'
        obtain ⟨s'', n1, n2, hsteps'1, hsteps'2⟩ := hsteps'
        apply Exists.intro s''
        apply Exists.intro n1
        apply Exists.intro (n2 + 1)
        apply And.intro
        {
          exact hsteps'1
        }
        {
          rw[htr2]
          apply And.intro
          {
            apply Steps.ext r tr2' n2 hsteps'2.left hstep
          }
          {
            rw [hsteps'2.right]
            aesop
          }
        }

lemma DetailedSteps_subsequence (s s' : TamarinState) (dt1 dt2 : DetailedTrace) : DetailedSteps s (dt1 ++ dt2) (n) s' → ∃ s'' n1 n2, DetailedSteps s dt1 n1 s'' ∧ DetailedSteps s'' dt2 n2 s' ∧ n = n1 + n2 :=
  by
    intro hsteps
    induction dt2 using List.reverseRecOn generalizing s' n with
    | nil =>
      simp at hsteps
      apply Exists.intro s'
      apply Exists.intro n
      apply Exists.intro 0
      apply And.intro
      {
        exact hsteps
      }
      {
        simp
        apply DetailedSteps.rfl
      }
    | append_singleton dt2' e ih =>
      generalize htr : dt1 ++ (dt2' ++ [e]) = dtrace at hsteps
      cases hsteps with
      | rfl =>
        simp at htr
      | ext ra dt' n' hsteps' hstep =>
        rw [← List.append_assoc] at htr
        apply List.append_singleton_inj.mp at htr
        obtain ⟨htr1, htr2⟩ := htr
        rw [← htr1] at hsteps'
        apply ih at hsteps'
        obtain ⟨s'', n1, n2, hsteps'1, hsteps'2⟩ := hsteps'
        apply Exists.intro s''
        apply Exists.intro n1
        apply Exists.intro (n2 + 1)
        apply And.intro
        {
          exact hsteps'1
        }
        {
          rw[htr2]
          apply And.intro
          {
            apply DetailedSteps.ext ra dt2' n2 hsteps'2.left hstep
          }
          {
            rw [hsteps'2.right]
            aesop
          }
        }

lemma Traces_subsequence : Traces (tr1 ++ tr2) → Traces tr1 :=
  by
    intro htr
    apply Traces.mk
    cases htr with
    | mk hsteps =>
      obtain ⟨n, s', hsteps⟩ := hsteps
      apply Steps_subsequence initialState s' tr1 tr2 at hsteps
      obtain ⟨s'', n1, n2, hsteps⟩ := hsteps
      apply Exists.intro n1
      apply Exists.intro s''
      exact hsteps.left

lemma DetailedTraces_subsequence : DetailedTraces (dt1 ++ dt2) → DetailedTraces dt1 :=
  by
    intro htr
    apply DetailedTraces.mk
    cases htr with
    | mk hsteps =>
      obtain ⟨n, s', hsteps⟩ := hsteps
      apply DetailedSteps_subsequence initialState s' dt1 dt2 at hsteps
      obtain ⟨s'', n1, n2, hsteps⟩ := hsteps
      apply Exists.intro n1
      apply Exists.intro s''
      exact hsteps.left

lemma atIdx_transitive : atIdx tr1 f idx → Traces (tr1 ++ tr2) → atIdx (tr1 ++ tr2) f idx :=
  by
    intro hai htr
    unfold atIdx
    apply And.intro htr
    unfold atIdx at hai
    obtain ⟨hidx, hin⟩ := hai.right
    have h : idx < (tr1 ++ tr2).length :=
      by
        rw [List.length_append]
        have h : 0 ≤ tr2.length := by simp
        apply Nat.add_lt_add_of_lt_of_le hidx h
    apply Exists.intro h
    rw [← List.getElem_append_left' hidx]
    exact hin

lemma detailedAtIdx_transitive : detailedAtIdx dt1 f idx → DetailedTraces (dt1 ++ dt2) → detailedAtIdx (dt1 ++ dt2) f idx :=
  by
    intro hai htr
    unfold detailedAtIdx
    apply And.intro htr
    unfold detailedAtIdx at hai
    obtain ⟨hidx, hin⟩ := hai.right
    have h : idx < (dt1 ++ dt2).length :=
      by
        rw [List.length_append]
        have h : 0 ≤ dt2.length := by simp
        apply Nat.add_lt_add_of_lt_of_le hidx h
    apply Exists.intro h
    rw [← List.getElem_append_left' hidx]
    exact hin

lemma atIdx_transitive_rev : atIdx (tr1 ++ tr2) f idx → idx < tr1.length → atIdx tr1 f idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      intro hai hlt
      simp at hai
      exact hai
    | append_singleton tr' e ih =>
      intro hai hlt
      have hai' : atIdx (tr1 ++ tr') f idx :=
        by
          unfold atIdx at hai
          obtain ⟨htr, hlt', hin⟩ := hai
          rw [← List.append_assoc] at htr
          apply Traces_subsequence at htr
          unfold atIdx
          apply And.intro
          {
            exact htr
          }
          {
            have hlt'' : idx < (tr1 ++ tr').length :=
              by
                rw [List.length_append]
                have h : 0 ≤ tr'.length := by simp
                apply Nat.add_lt_add_of_lt_of_le hlt h
            apply Exists.intro hlt''
            rw [← List.getElem_append_left' hlt]
            rw [← List.getElem_append_left' hlt] at hin
            exact hin
          }
      apply ih at hai'
      apply hai'
      exact hlt

lemma detailedAtIdx_transitive_rev : detailedAtIdx (dt1 ++ dt2) f idx → idx < dt1.length → detailedAtIdx dt1 f idx :=
  by
    induction dt2 using List.reverseRecOn with
    | nil =>
      intro hai hlt
      simp at hai
      exact hai
    | append_singleton dt' e ih =>
      intro hai hlt
      have hai' : detailedAtIdx (dt1 ++ dt') f idx :=
        by
          unfold detailedAtIdx at hai
          obtain ⟨htr, hlt', hin⟩ := hai
          rw [← List.append_assoc] at htr
          apply DetailedTraces_subsequence at htr
          unfold detailedAtIdx
          apply And.intro
          {
            exact htr
          }
          {
            have hlt'' : idx < (dt1 ++ dt').length :=
              by
                rw [List.length_append]
                have h : 0 ≤ dt'.length := by simp
                apply Nat.add_lt_add_of_lt_of_le hlt h
            apply Exists.intro hlt''
            rw [← List.getElem_append_left' hlt]
            rw [← List.getElem_append_left' hlt] at hin
            exact hin
          }
      apply ih at hai'
      apply hai'
      exact hlt

lemma ruleAppliedAt_transitive : ruleAppliedAt tr1 r idx → ruleAppliedAt (tr1 ++ tr2) r idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hraa
      apply ih at hraa
      unfold ruleAppliedAt
      unfold ruleAppliedAt at hraa
      obtain ⟨tr'', tail, s, s', htr'', hsteps, hstep⟩ := hraa
      apply Exists.intro tr''
      apply Exists.intro (tail ++ [e])
      apply Exists.intro s
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hstep)
      rw [← List.append_assoc]
      rw [htr'']
      simp

lemma detailedRuleAppliedAt_transitive : detailedRuleAppliedAt' tr1 r idx → detailedRuleAppliedAt' (tr1 ++ tr2) r idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hraa
      apply ih at hraa
      unfold detailedRuleAppliedAt'
      unfold detailedRuleAppliedAt' at hraa
      obtain ⟨dt'', tail, s, s', hdt'', hsteps, hstep⟩ := hraa
      apply Exists.intro dt''
      apply Exists.intro (tail ++ [e])
      apply Exists.intro s
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hstep)
      rw [← List.append_assoc]
      rw [hdt'']
      simp

lemma detailedRuleAppliedAt'_transitive : detailedRuleAppliedAt' tr1 r idx → detailedRuleAppliedAt' (tr1 ++ tr2) r idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hraa
      apply ih at hraa
      unfold detailedRuleAppliedAt'
      unfold detailedRuleAppliedAt' at hraa
      obtain ⟨dt'', tail, s, s', hdt'', hsteps, hstep⟩ := hraa
      apply Exists.intro dt''
      apply Exists.intro (tail ++ [e])
      apply Exists.intro s
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hstep)
      rw [← List.append_assoc]
      rw [hdt'']
      simp

lemma ruleAppliedAt_subtrace {r : MinimalRule P L Q} (hidx : idx < tr1.length) : ruleAppliedAt (tr1 ++ tr2) r idx → ruleAppliedAt tr1 r idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hraa
      have hraa' : ruleAppliedAt (tr1 ++ tr') r idx :=
        by
          unfold ruleAppliedAt at hraa
          obtain ⟨tr'_1, tail, s, s', htr, hsteps, hstep⟩ := hraa
          have htr'_1_len : tr'_1.length = idx :=
            by
              apply Steps_counter_exact at hsteps
              grind
          -- tr'_1 ++ [L] ++ tail = tr1 ++ (tr' ++ [e])
          -- Since tr'_1.length = idx < tr1.length, the action label [L] is within tr1
          unfold ruleAppliedAt
          -- Decompose tr1 at position idx
          have htr1_decomp : ∃ a b, tr1 = a ++ b ∧ a.length = idx :=
            by
              apply Exists.intro (tr1.take idx)
              apply Exists.intro (tr1.drop idx)
              simp
              apply min_eq_left
              grind
          obtain ⟨tr_a, tr_b, htr1, ha⟩ := htr1_decomp
          -- Show tr_a = tr'_1 using length and prefix matching
          have htr_a_eq_tr'_1 : tr_a = tr'_1 :=
            by
              have h1 : tr'_1 ++ ([L] ++ tail) = tr1 ++ (tr' ++ [e]) := by
                simp only [← List.append_assoc] at htr ⊢
                exact htr
              rw [htr1] at h1
              have h2 : tr'_1 ++ ([L] ++ tail) = tr_a ++ (tr_b ++ (tr' ++ [e])) := by
                simp only [← List.append_assoc] at h1 ⊢
                exact h1
              have hlen_eq : tr'_1.length = tr_a.length := by rw [htr'_1_len, ha]
              exact (List.append_inj h2 hlen_eq).1.symm
          -- Now we know tr1 = tr'_1 ++ tr_b
          have htr1' : tr1 = tr'_1 ++ tr_b := by rw [htr1, htr_a_eq_tr'_1]
          -- From htr: tr'_1 ++ [L] ++ tail = tr1 ++ tr' ++ [e] = tr'_1 ++ tr_b ++ tr' ++ [e]
          -- So [L] ++ tail = tr_b ++ tr' ++ [e]
          -- Thus tr_b = [L] ++ rest for some rest, and tail = rest ++ tr' ++ [e]
          have htail_decomp : ∃ rest, tr_b = [L] ++ rest ∧ tail = rest ++ tr' ++ [e] :=
            by
              have h1 : tr'_1 ++ ([L] ++ tail) = tr'_1 ++ (tr_b ++ (tr' ++ [e])) := by
                rw [htr1'] at htr
                simp only [List.append_assoc] at htr ⊢
                exact htr
              have h2 : [L] ++ tail = tr_b ++ (tr' ++ [e]) :=
                (List.append_inj h1 rfl).2
              -- tr_b must start with [L] since the action label is at index idx
              -- tr_b = tr1.drop idx, which has length > 0 since idx < tr1.length
              have htr_b_nonempty : tr_b.length > 0 := by
                have h : tr1.length = tr'_1.length + tr_b.length := by
                  rw [htr1']
                  simp
                rw [htr'_1_len] at h
                omega
              match htr_b : tr_b with
              | [] => simp at htr_b_nonempty
              | b :: bs =>
                have hb_eq : b = L :=
                  by
                    have h3 : [L] ++ tail = [b] ++ (bs ++ (tr' ++ [e])) := by
                      simp only [List.cons_append] at h2
                      simp only [List.cons_append]
                      exact h2
                    simp at h3
                    exact h3.1.symm
                apply Exists.intro bs
                constructor
                · rw [hb_eq]; rfl
                · have h3 : [L] ++ tail = [b] ++ (bs ++ (tr' ++ [e])) := by
                    simp only [List.cons_append] at h2
                    simp only [List.cons_append]
                    exact h2
                  simp at h3
                  simp only [List.append_assoc]
                  exact h3.2
          obtain ⟨rest, htr_b_eq, htail_eq⟩ := htail_decomp
          apply Exists.intro tr'_1
          apply Exists.intro (rest ++ tr')
          apply Exists.intro s
          apply Exists.intro s'
          apply And.intro _ (And.intro hsteps hstep)
          -- Show: tr'_1 ++ [L] ++ (rest ++ tr') = tr1 ++ tr'
          rw [htr1', htr_b_eq]
          simp only [List.append_assoc]
      apply ih at hraa'
      exact hraa'

lemma detailedRuleAppliedAt'_subtrace {r : MinimalRule P L Q} (hidx : idx < tr1.length) : detailedRuleAppliedAt' (tr1 ++ tr2) r idx → detailedRuleAppliedAt' tr1 r idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hraa
      have hraa' : detailedRuleAppliedAt' (tr1 ++ tr') r idx :=
        by
          unfold detailedRuleAppliedAt' at hraa
          obtain ⟨dt', tail, s, s', hdt, hsteps, hstep⟩ := hraa
          have hdt'_len : dt'.length = idx :=
            by
              apply DetailedSteps_counter_exact at hsteps
              grind
          -- dt' ++ [ra] ++ tail = tr1 ++ (tr' ++ [e])
          -- Since dt'.length = idx < tr1.length, the rule application is within tr1
          unfold detailedRuleAppliedAt'
          -- Decompose tr1 at position idx
          have htr1_decomp : ∃ a b, tr1 = a ++ b ∧ a.length = idx :=
            by
              apply Exists.intro (tr1.take idx)
              apply Exists.intro (tr1.drop idx)
              simp
              apply min_eq_left
              grind
          obtain ⟨tr_a, tr_b, htr1, ha⟩ := htr1_decomp
          -- Show tr_a = dt' using length and prefix matching
          have htr_a_eq_dt' : tr_a = dt' :=
            by
              have h1 : dt' ++ ([RuleApplication.mk P L Q r] ++ tail) = tr1 ++ (tr' ++ [e]) := by
                simp only [← List.append_assoc] at hdt ⊢
                exact hdt
              rw [htr1] at h1
              have h2 : dt' ++ ([RuleApplication.mk P L Q r] ++ tail) = tr_a ++ (tr_b ++ (tr' ++ [e])) := by
                simp only [← List.append_assoc] at h1 ⊢
                exact h1
              have hlen_eq : dt'.length = tr_a.length := by rw [hdt'_len, ha]
              exact (List.append_inj h2 hlen_eq).1.symm
          -- Now we know tr1 = dt' ++ tr_b
          have htr1' : tr1 = dt' ++ tr_b := by rw [htr1, htr_a_eq_dt']
          -- From hdt: dt' ++ [ra] ++ tail = tr1 ++ tr' ++ [e] = dt' ++ tr_b ++ tr' ++ [e]
          -- So [ra] ++ tail = tr_b ++ tr' ++ [e]
          -- Thus tr_b = [ra] ++ rest for some rest, and tail = rest ++ tr' ++ [e]
          have htail_decomp : ∃ rest, tr_b = [RuleApplication.mk P L Q r] ++ rest ∧ tail = rest ++ tr' ++ [e] :=
            by
              have h1 : dt' ++ ([RuleApplication.mk P L Q r] ++ tail) = dt' ++ (tr_b ++ (tr' ++ [e])) := by
                rw [htr1'] at hdt
                simp only [List.append_assoc] at hdt ⊢
                exact hdt
              have h2 : [RuleApplication.mk P L Q r] ++ tail = tr_b ++ (tr' ++ [e]) :=
                (List.append_inj h1 rfl).2
              -- tr_b must start with [ra] since the rule is at index idx
              -- tr_b = tr1.drop idx, which has length > 0 since idx < tr1.length
              have htr_b_nonempty : tr_b.length > 0 := by
                have h : tr1.length = dt'.length + tr_b.length := by
                  rw [htr1']
                  simp
                rw [hdt'_len] at h
                omega
              match htr_b : tr_b with
              | [] => simp at htr_b_nonempty
              | b :: bs =>
                have hb_eq : b = RuleApplication.mk P L Q r :=
                  by
                    have h3 : [RuleApplication.mk P L Q r] ++ tail = [b] ++ (bs ++ (tr' ++ [e])) := by
                      simp only [List.cons_append] at h2
                      simp only [List.cons_append]
                      exact h2
                    simp at h3
                    exact h3.1.symm
                apply Exists.intro bs
                constructor
                · rw [hb_eq]; rfl
                · have h3 : [RuleApplication.mk P L Q r] ++ tail = [b] ++ (bs ++ (tr' ++ [e])) := by
                    simp only [List.cons_append] at h2
                    simp only [List.cons_append]
                    exact h2
                  simp at h3
                  simp only [List.append_assoc]
                  exact h3.2
          obtain ⟨rest, htr_b_eq, htail_eq⟩ := htail_decomp
          apply Exists.intro dt'
          apply Exists.intro (rest ++ tr')
          apply Exists.intro s
          apply Exists.intro s'
          apply And.intro _ (And.intro hsteps hstep)
          -- Show: dt' ++ [ra] ++ (rest ++ tr') = tr1 ++ tr'
          rw [htr1', htr_b_eq]
          simp only [List.append_assoc]
      apply ih at hraa'
      exact hraa'

lemma factOccursAt_transitive : factOccursAt tr1 f idx → factOccursAt (tr1 ++ tr2) f idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hfoa
      apply ih at hfoa
      unfold factOccursAt
      unfold factOccursAt at hfoa
      obtain ⟨tr'', tail, s', htr'', hsteps, hf⟩ := hfoa
      apply Exists.intro tr''
      apply Exists.intro (tail ++ [e])
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hf)
      rw [← List.append_assoc]
      rw [htr'']
      simp

lemma detailedFactOccursAt_transitive : detailedFactOccursAt tr1 f idx → detailedFactOccursAt (tr1 ++ tr2) f idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hfoa
      apply ih at hfoa
      unfold detailedFactOccursAt
      unfold detailedFactOccursAt at hfoa
      obtain ⟨dt'', tail, s', hdt'', hsteps, hf⟩ := hfoa
      apply Exists.intro dt''
      apply Exists.intro (tail ++ [e])
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hf)
      rw [← List.append_assoc]
      rw [hdt'']
      simp

lemma factOccursAt_subtrace (hidx : idx ≤ tr1.length) : factOccursAt (tr1 ++ tr2) f idx → factOccursAt tr1 f idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hfoa
      have hfoa' : factOccursAt (tr1 ++ tr') f idx :=
        by
          unfold factOccursAt at hfoa
          obtain ⟨tr'_1, tail, s', htr, hsteps, hf⟩ := hfoa
          have htr'_1 : tr'_1.length = idx :=
            by
              apply Steps_counter_exact at hsteps
              grind
          have htr1 : ∃ a b, tr1 = a ++ b ∧ a.length = idx :=
            by
              apply Exists.intro (tr1.take idx)
              apply Exists.intro (tr1.drop idx)
              simp
              apply min_eq_left
              grind
          obtain ⟨tr_a, tr_b, htr1, ha⟩ := htr1
          unfold factOccursAt
          apply Exists.intro tr'_1
          apply Exists.intro (tr_b ++ tr')
          apply Exists.intro s'
          apply And.intro _ (And.intro hsteps hf)
          rw [htr1]
          have htra : tr_a = tr'_1 :=
            by
              rw [htr1] at htr
              rw [List.append_assoc] at htr
              apply List.append_inj at htr
              rw [ha] at htr
              rw [htr'_1] at htr
              grind
          grind
      apply ih at hfoa'
      exact hfoa'

lemma detailedFactOccursAt_subtrace (hidx : idx ≤ tr1.length) : detailedFactOccursAt (tr1 ++ tr2) f idx → detailedFactOccursAt tr1 f idx :=
  by
    induction tr2 using List.reverseRecOn with
    | nil =>
      grind
    | append_singleton tr' e ih =>
      intro hfoa
      have hfoa' : detailedFactOccursAt (tr1 ++ tr') f idx :=
        by
          unfold detailedFactOccursAt at hfoa
          obtain ⟨dt'_1, tail, s', hdt, hsteps, hf⟩ := hfoa
          have hdt'_1 : dt'_1.length = idx :=
            by
              apply DetailedSteps_counter_exact at hsteps
              grind
          have htr1 : ∃ a b, tr1 = a ++ b ∧ a.length = idx :=
            by
              apply Exists.intro (tr1.take idx)
              apply Exists.intro (tr1.drop idx)
              simp
              apply min_eq_left
              grind
          obtain ⟨tr_a, tr_b, htr1, ha⟩ := htr1
          unfold detailedFactOccursAt
          apply Exists.intro dt'_1
          apply Exists.intro (tr_b ++ tr')
          apply Exists.intro s'
          apply And.intro _ (And.intro hsteps hf)
          rw [htr1]
          have htra : tr_a = dt'_1 :=
            by
              rw [htr1] at hdt
              rw [List.append_assoc] at hdt
              apply List.append_inj at hdt
              rw [ha] at hdt
              rw [hdt'_1] at hdt
              grind
          grind
      apply ih at hfoa'
      exact hfoa'

lemma atIdx_ruleAppliedAt : atIdx tr l idx → ∃ P L Q, ∃ (r : MinimalRule P L Q), ruleAppliedAt tr r idx ∧ l ∈ L :=
  by
    induction tr using List.reverseRecOn with
    | nil =>
      intro hai
      unfold atIdx at hai
      obtain ⟨htr, hlt, hin⟩ := hai
      exfalso
      simp at hlt
    | append_singleton tr' e ih =>
      intro hai
      have htr' : Traces (tr' ++ [e]) :=
        by
          unfold atIdx at hai
          exact hai.left
      if h : idx < tr'.length then
        have hai' : atIdx tr' l idx :=
          by
            apply atIdx_transitive_rev hai h
        apply ih at hai'
        obtain ⟨P, L, Q, r, hraa, hlin⟩ := hai'
        apply Exists.intro P
        apply Exists.intro L
        apply Exists.intro Q
        apply Exists.intro r
        apply And.intro _ hlin
        apply ruleAppliedAt_transitive hraa
      else
        unfold atIdx at hai
        obtain ⟨htr, hlt, hin⟩ := hai
        have hin' : l ∈ e :=
          by
            have hidx : tr'.length ≤ idx :=
              by
                grind
            rw [List.getElem_append_right hidx] at hin
            simp at hin
            exact hin
        cases htr with
        | mk hsteps' =>
          obtain ⟨n, s', hsteps'⟩ := hsteps'
          generalize htr : tr' ++ [e] = trace at hsteps'
          cases hsteps' with
          | rfl s =>
            exfalso
            simp at htr
          | @ext P L Q s1 s2 s3 r l1 n1 hsteps'' hstep' =>
            simp at htr
            obtain ⟨htr1, htr2⟩ := htr
            unfold ruleAppliedAt
            apply Exists.intro P
            apply Exists.intro L
            apply Exists.intro Q
            apply Exists.intro r
            apply And.intro
            {
              apply Exists.intro l1
              apply Exists.intro []  -- tail is empty since we're at the last position
              apply Exists.intro s2
              apply Exists.intro s'
              apply And.intro
              {
                -- Need: l1 ++ [L] ++ [] = tr' ++ [e]
                -- We have htr1 : tr' = l1 and htr2 : e = L
                simp only [List.append_nil]
              }
              {
                apply And.intro
                {
                  have hn : idx = n1 :=
                    by
                      apply Steps_counter_exact at hsteps''
                      grind
                  rw [hn]
                  exact hsteps''
                }
                {
                  exact hstep'
                }
              }
            }
            {
              rw [← htr2]
              exact hin'
            }

lemma detailedAtIdx_detailedRuleAppliedAt' : detailedAtIdx dt l idx → ∃ P L Q, ∃ (r : MinimalRule P L Q), detailedRuleAppliedAt' dt r idx ∧ l ∈ L :=
  by
    induction dt using List.reverseRecOn with
    | nil =>
      intro hai
      unfold detailedAtIdx at hai
      obtain ⟨htr, hlt, hin⟩ := hai
      exfalso
      simp at hlt
    | append_singleton dt' e ih =>
      intro hai
      have hdt' : DetailedTraces (dt' ++ [e]) :=
        by
          unfold detailedAtIdx at hai
          exact hai.left
      if h : idx < dt'.length then
        have hai' : detailedAtIdx dt' l idx :=
          by
            apply detailedAtIdx_transitive_rev hai h
        apply ih at hai'
        obtain ⟨P, L, Q, r, hraa, hlin⟩ := hai'
        apply Exists.intro P
        apply Exists.intro L
        apply Exists.intro Q
        apply Exists.intro r
        apply And.intro _ hlin
        apply detailedRuleAppliedAt'_transitive hraa
      else
        unfold detailedAtIdx at hai
        obtain ⟨htr, hlt, hin⟩ := hai
        have hin' : l ∈ e.L :=
          by
            have hidx : dt'.length ≤ idx :=
              by
                grind
            rw [List.getElem_append_right hidx] at hin
            simp at hin
            exact hin
        cases htr with
        | mk hsteps' =>
          obtain ⟨n, s', hsteps'⟩ := hsteps'
          generalize hdt : dt' ++ [e] = dtrace at hsteps'
          cases hsteps' with
          | rfl =>
            exfalso
            simp at hdt
          | ext ra dt_inner n_inner hsteps_inner hstep_inner =>
            simp at hdt
            obtain ⟨hdt1, hdt2⟩ := hdt
            -- e = ra, so e.L = ra.L and hin' : l ∈ e.L means l ∈ ra.L
            rw [hdt2] at hin'
            -- Show n_inner = idx
            have hidx_eq : n_inner = idx :=
              by
                have h1 : n_inner = dt_inner.length := DetailedSteps_counter_exact hsteps_inner
                have h2 : dt'.length = dt_inner.length := by rw [hdt1]
                have h3 : idx = dt'.length :=
                  by
                    have hle : dt'.length ≤ idx := Nat.not_lt.mp h
                    have hlt' : idx < dt'.length + 1 := by simp at hlt; exact hlt
                    omega
                omega
            unfold detailedRuleAppliedAt'
            apply Exists.intro ra.P
            apply Exists.intro ra.L
            apply Exists.intro ra.Q
            apply Exists.intro ra.rule
            constructor
            · -- Show detailedRuleAppliedAt' (dt_inner ++ [ra]) ra.rule idx
              apply Exists.intro dt_inner
              apply Exists.intro []
              apply Exists.intro _
              apply Exists.intro _
              constructor
              · -- dt_inner ++ [RuleApplication.mk ra.P ra.L ra.Q ra.rule] ++ [] = dt_inner ++ [ra]
                simp only [List.append_nil]
              · constructor
                · rw [← hidx_eq]; exact hsteps_inner
                · exact hstep_inner
            · exact hin'

-- Helper: if a rule produces a fact in Q, that fact occurs in the trace after the rule
lemma ruleAppliedAt_produces_fact (r : MinimalRule P L Q) (hq : q ∈ Q):
    ruleAppliedAt tr r idx →
    factOccursAt tr q (idx + 1) := by
  intro hraa
  unfold ruleAppliedAt at hraa
  obtain ⟨tr', tail, s, s', htr, hsteps, hstep⟩ := hraa
  unfold factOccursAt
  apply Exists.intro (tr' ++ [L])
  apply Exists.intro tail
  apply Exists.intro s'
  apply And.intro htr
  apply And.intro
  apply Steps.ext r tr' idx hsteps hstep
  cases hstep with
  | mk _ f =>
    grind

-- Detailed trace version
lemma detailedRuleAppliedAt_produces_fact (r : MinimalRule P L Q) (hq : q ∈ Q):
    detailedRuleAppliedAt' dt r idx →
    detailedFactOccursAt dt q (idx + 1) := by
  intro hraa
  unfold detailedRuleAppliedAt' at hraa
  obtain ⟨dt', tail, s, s', hdt, hsteps, hstep⟩ := hraa
  unfold detailedFactOccursAt
  apply Exists.intro (dt' ++ [RuleApplication.mk P L Q r])
  apply Exists.intro tail
  apply Exists.intro s'
  apply And.intro hdt
  apply And.intro
  apply DetailedSteps.ext ⟨P, L, Q, r⟩ dt' idx hsteps hstep
  cases hstep with
  | mk _ f =>
    grind

lemma ruleAppliedAt_factOccursAt (r : MinimalRule P L Q) (hp : p ∈ P): ruleAppliedAt tr r idx → factOccursAt tr p idx :=
  by
    intro hraa
    unfold ruleAppliedAt at hraa
    -- htr : tr' ++ [L] ++ tr'' = tr
    obtain ⟨tr', tr'', s, s', htr, hsteps, hstep⟩ := hraa
    unfold factOccursAt
    apply Exists.intro tr'
    apply Exists.intro ([L] ++ tr'')  -- tail includes the action label
    apply Exists.intro s
    apply And.intro
    · -- Show tr' ++ ([L] ++ tr'') = tr
      simp only [← List.append_assoc]
      exact htr
    apply And.intro hsteps
    cases hstep with
    | mk r' f =>
      rw [Multiset.mem_add]
      apply Or.inr
      exact hp

lemma detailedRuleAppliedAt'_factOccursAt (r : MinimalRule P L Q) (hp : p ∈ P): detailedRuleAppliedAt' tr r idx → detailedFactOccursAt tr p idx :=
  by
    intro hraa
    unfold detailedRuleAppliedAt' at hraa
    -- hdt : dt' ++ [ra] ++ dt'' = tr
    obtain ⟨dt', dt'', s, s', hdt, hsteps, hstep⟩ := hraa
    unfold detailedFactOccursAt
    apply Exists.intro dt'
    apply Exists.intro ([RuleApplication.mk P L Q r] ++ dt'')  -- tail includes the rule application
    apply Exists.intro s
    apply And.intro
    · -- Show dt' ++ ([ra] ++ dt'') = tr
      simp only [← List.append_assoc]
      exact hdt
    apply And.intro hsteps
    cases hstep with
    | mk r' f =>
      rw [Multiset.mem_add]
      apply Or.inr
      exact hp

lemma factOccursAt_ruleAppliedAt : factOccursAt tr p idx → ∃ P L Q, ∃ r : MinimalRule P L Q, ∃ idx', ruleAppliedAt tr r idx' ∧ p ∈ Q ∧ idx' < idx :=
  by
    intro hfoa
    induction idx using Nat.strong_induction_on with
    | _ n ih =>
      unfold factOccursAt at hfoa
      obtain ⟨tr', tail, s', htr, hsteps, hp⟩ := hfoa
      cases hsteps with
      | rfl s =>
        contradiction
      | @ext P' L' Q' s1 s2 s3 r tr'' n hsteps hstep =>
        have hraa : ruleAppliedAt tr r n :=
          by
            unfold ruleAppliedAt
            apply Exists.intro tr''
            apply Exists.intro tail
            apply Exists.intro s2
            apply Exists.intro s'
            apply And.intro htr
            apply And.intro hsteps
            exact hstep
        if hq : p ∈ Q' then
          grind
        else
          have hfoa' : factOccursAt tr p n :=
            by
              unfold factOccursAt
              apply Exists.intro tr''
              apply Exists.intro ([L'] ++ tail)
              apply Exists.intro s2
              simp only [List.append_assoc] at htr
              apply And.intro htr
              apply And.intro hsteps
              cases hstep with
              | mk r' f =>
                rw [Multiset.mem_add] at hp
                cases hp with
                | inl hf =>
                  rw [Multiset.mem_add]
                  apply Or.inl
                  exact hf
                | inr hq' =>
                  contradiction
          apply ih at hfoa'
          {
            grind
          }
          {
            grind
          }

lemma detailedFactOccursAt_detailedRuleAppliedAt' : detailedFactOccursAt dt p idx → ∃ P L Q, ∃ r : MinimalRule P L Q, ∃ idx', detailedRuleAppliedAt' dt r idx' ∧ p ∈ Q ∧ idx' < idx :=
  by
    intro hfoa
    induction idx using Nat.strong_induction_on with
    | _ n ih =>
      unfold detailedFactOccursAt at hfoa
      obtain ⟨dt', tail, s', hdt, hsteps, hp⟩ := hfoa
      cases hsteps with
      | rfl =>
        contradiction
      | ext ra dt_inner n_inner hsteps_inner hstep_inner =>
        have hraa : detailedRuleAppliedAt' dt ra.rule n_inner :=
          by
            unfold detailedRuleAppliedAt'
            apply Exists.intro dt_inner
            apply Exists.intro tail
            apply Exists.intro _
            apply Exists.intro s'
            apply And.intro hdt
            apply And.intro hsteps_inner
            exact hstep_inner
        if hq : p ∈ ra.Q then
          grind
        else
          have hfoa' : detailedFactOccursAt dt p n_inner :=
            by
              unfold detailedFactOccursAt
              apply Exists.intro dt_inner
              apply Exists.intro ([ra] ++ tail)
              apply Exists.intro _
              simp only [List.append_assoc] at hdt
              apply And.intro hdt
              apply And.intro hsteps_inner
              cases hstep_inner with
              | mk r' f =>
                rw [Multiset.mem_add] at hp
                cases hp with
                | inl hf =>
                  rw [Multiset.mem_add]
                  apply Or.inl
                  exact hf
                | inr hq' =>
                  contradiction
          apply ih at hfoa'
          {
            grind
          }
          {
            grind
          }

-- ============================================================================
-- Resource Linearity Lemmas
-- ============================================================================

-- -- Helper: Fr(f) in state implies Fresh(f) occurred earlier
-- lemma Fr_from_Fresh_detailed (hdt : DetailedTraces dt) :
--     detailedFactOccursAt dt (TamarinFact.Fr f) i →
--     ∃ k, k < i ∧ detailedAtIdx dt (ActionFact.Fresh f) k := by
--   intro hFr
--   induction i using Nat.strong_induction_on with
--   | _ n ih =>
--     apply detailedFactOccursAt_detailedRuleAppliedAt' at hFr
--     obtain ⟨P, L, Q, r, idx, hraa, hFr_in_Q, hidx⟩ := hFr
--     have hFresh_in_L : ActionFact.Fresh f ∈ L := (@Fr_only_from_fr P L Q f r hFr_in_Q).1
--     apply Exists.intro idx
--     apply And.intro hidx
--     unfold detailedRuleAppliedAt' at hraa
--     obtain ⟨dt', tail, s, s', hdt_split, hsteps, hstep⟩ := hraa
--     unfold detailedAtIdx
--     constructor
--     · exact hdt
--     · have hlen : dt'.length = idx := (DetailedSteps_counter_exact hsteps).symm
--       let ra : RuleApplication := ⟨P, L, Q, r⟩
--       have hdt_eq : dt = dt' ++ [ra] ++ tail := hdt_split.symm
--       subst hdt_eq
--       have hidx_lt : idx < (dt' ++ [ra] ++ tail).length := by simp; omega
--       apply Exists.intro hidx_lt
--       -- dt[idx] = ra, and ra.L = L which contains Fresh f
--       -- (dt' ++ [ra] ++ tail)[idx] where idx = dt'.length
--       -- This is ra since idx is exactly at position dt'.length
--       have h_in_mid : idx < (dt' ++ [ra]).length := by simp [hlen]
--       simp only [List.getElem_append, h_in_mid, ↓reduceDIte, hlen,
--                  Nat.sub_self, List.getElem_cons_zero, Nat.lt_irrefl]
--       exact hFresh_in_L

-- -- Key lemma: Fr(f) in conclusion means the rule is exactly the fr rule
-- -- This is the fundamental property that Fr(f) is only produced by the fr rule
-- lemma Fr_in_Q_implies_fr_rule {r : MinimalRule P L Q} (hFr : TamarinFact.Fr f ∈ Q) :
--     P = ∅ ∧ L = {ActionFact.Fresh f} ∧ Q = {TamarinFact.Fr f} := by
--   cases r with
--   | builtIn bir =>
--     cases bir with
--     | @fr f' _ =>
--       simp at hFr
--       subst hFr
--       simp
--     | coerce => simp at hFr
--     | pub => simp at hFr
--     | gen_fresh => simp at hFr
--     | isend => simp at hFr
--     | irecv => simp at hFr
--     | iequality => simp at hFr
--   | registerPsk => simp at hFr
--   | revealPsk => simp at hFr

-- -- Helper: Fr is not reproduced by non-Fresh rules
-- lemma Fr_not_in_Q_of_nonempty_P {r : MinimalRule P L Q} (hP : P ≠ ∅) :
--     TamarinFact.Fr f ∉ Q := by
--   intro hFr
--   have hP_empty : P = ∅ := (@Fr_only_from_fr P L Q f r hFr).2
--   exact hP hP_empty

-- -- Helper: State after consuming Fr f doesn't contain Fr f (unless reproduced)
-- -- This captures the key linearity property: once consumed, Fr f is gone
-- lemma Fr_consumed_not_in_state {r : MinimalRule P L Q} (hFr : TamarinFact.Fr f ∈ P) :
--     ∀ frame, TamarinFact.Fr f ∉ frame → TamarinFact.Fr f ∉ (frame + Q) := by
--   intro frame hframe_no_Fr hFr_in
--   rw [Multiset.mem_add] at hFr_in
--   cases hFr_in with
--   | inl h => exact hframe_no_Fr h
--   | inr h =>
--     -- Fr f ∈ Q means r is Fresh rule, so P = ∅
--     have hP_empty : P = ∅ := (@Fr_only_from_fr P L Q f r h).2
--     rw [hP_empty] at hFr
--     simp at hFr

-- -- Helper: Fr f stays out of state when no Fresh(f) action happens
-- lemma Fr_stays_out_of_state (hFr_not_in : TamarinFact.Fr f ∉ s)
--     (hsteps : DetailedSteps s dt' n s')
--     (hno_fresh : ∀ ra ∈ dt', ActionFact.Fresh f ∉ ra.L) :
--     TamarinFact.Fr f ∉ s' := by
--   induction hsteps with
--   | rfl => exact hFr_not_in
--   | ext ra dt'' n' hsteps' hstep ih =>
--     -- dt' = dt'' ++ [ra]
--     have hno_fresh_dt'' : ∀ ra' ∈ dt'', ActionFact.Fresh f ∉ ra'.L := by
--       intro ra' hra'
--       apply hno_fresh
--       simp [hra']
--     have hno_fresh_ra : ActionFact.Fresh f ∉ ra.L := by
--       apply hno_fresh
--       simp
--     -- By IH, Fr f ∉ s'' (state after dt'')
--     have hFr_not_in_mid : TamarinFact.Fr f ∉ _ := ih hno_fresh_dt''
--     -- Now show Fr f ∉ s' after the step ra
--     cases hstep with
--     | mk r frame =>
--       -- s'' = frame + ra.P, s' = frame + ra.Q
--       intro hFr_in_s'
--       rw [Multiset.mem_add] at hFr_in_s'
--       cases hFr_in_s' with
--       | inl hframe =>
--         -- Fr f ∈ frame means Fr f ∈ s'' = frame + ra.P
--         have : TamarinFact.Fr f ∈ frame + ra.P := Multiset.mem_add.mpr (Or.inl hframe)
--         exact hFr_not_in_mid this
--       | inr hQ =>
--         -- Fr f ∈ ra.Q means ra.rule is Fresh, so Fresh f ∈ ra.L
--         have ⟨hFresh_in_L, _⟩ := @Fr_only_from_fr ra.P ra.L ra.Q f ra.rule hQ
--         exact hno_fresh_ra hFresh_in_L

-- -- Helper: If Fr f in state and consumed by step, and Fr f count was 1, then Fr f not in next state
-- lemma Fr_out_after_single_consumption {r : MinimalRule P L Q}
--     (hstep : Step s r s')
--     (hFr_in_P : TamarinFact.Fr f ∈ P)
--     (hFr_count : s.count (TamarinFact.Fr f) = 1) :
--     TamarinFact.Fr f ∉ s' := by
--   cases hstep with
--   | mk _ frame =>
--     -- s = frame + P, s' = frame + Q
--     -- count(Fr f, s) = count(Fr f, frame) + count(Fr f, P) = 1
--     -- Since Fr f ∈ P, count(Fr f, P) ≥ 1
--     -- So count(Fr f, frame) = 0
--     have hcount_s : (frame + P).count (TamarinFact.Fr f) = 1 := hFr_count
--     rw [Multiset.count_add] at hcount_s
--     have hcount_P_pos : 0 < P.count (TamarinFact.Fr f) := Multiset.count_pos.mpr hFr_in_P
--     have hcount_frame_zero : frame.count (TamarinFact.Fr f) = 0 := by omega
--     have hFr_not_in_frame : TamarinFact.Fr f ∉ frame := Multiset.count_eq_zero.mp hcount_frame_zero
--     -- Fr f ∉ Q (since P ≠ ∅)
--     have hP_ne : P ≠ ∅ := by
--       intro hP_empty
--       rw [hP_empty] at hFr_in_P
--       simp at hFr_in_P
--     have hFr_not_in_Q : TamarinFact.Fr f ∉ Q := @Fr_not_in_Q_of_nonempty_P P L Q f r hP_ne
--     -- Therefore Fr f ∉ frame + Q = s'
--     intro hFr_in_s'
--     rw [Multiset.mem_add] at hFr_in_s'
--     cases hFr_in_s' with
--     | inl h => exact hFr_not_in_frame h
--     | inr h => exact hFr_not_in_Q h

-- -- Key lemma: Fr f count in state equals number of times Fresh(f) happened minus times Fr f was consumed
-- -- Since Fr is only produced by fr rule (with P = ∅), and Fresh(f) happens at most once,
-- -- Fr f count is at most 1 at any point
-- lemma Fr_count_le_one_in_state (hsteps : DetailedSteps initialState dt n s)
--     (hdt_traces : DetailedTraces (dt ++ tail))
--     (hfresh_unique : ∀ i j (hi : i < (dt ++ tail).length) (hj : j < (dt ++ tail).length),
--       ActionFact.Fresh f ∈ (dt ++ tail)[i].L →
--       ActionFact.Fresh f ∈ (dt ++ tail)[j].L →
--       i = j) :
--     s.count (TamarinFact.Fr f) ≤ 1 := by
--   -- By induction on steps: Fr count increases only at Fresh(f) steps
--   -- Since Fresh(f) happens at most once, count <= 1
--   induction hsteps with
--   | rfl => simp [initialState]
--   | ext ra dt' n' hsteps' hstep ih =>
--     -- dt = dt' ++ [ra]
--     have hfresh_unique' : ∀ i j (hi : i < (dt' ++ tail).length) (hj : j < (dt' ++ tail).length),
--         ActionFact.Fresh f ∈ (dt' ++ tail)[i].L →
--         ActionFact.Fresh f ∈ (dt' ++ tail)[j].L →
--         i = j := by
--       intro i j hi hj hfi hfj
--       have hi' : i < (dt' ++ [ra] ++ tail).length := by simp at hi ⊢; omega
--       have hj' : j < (dt' ++ [ra] ++ tail).length := by simp at hj ⊢; omega
--       -- Map index from (dt' ++ tail) to (dt' ++ [ra] ++ tail)
--       -- If idx < dt'.length, index stays same; otherwise shift by 1
--       let i' := if i < dt'.length then i else i + 1
--       let j' := if j < dt'.length then j else j + 1
--       have hi'_lt : i' < (dt' ++ [ra] ++ tail).length := by simp only [i']; split <;> simp at hi ⊢ <;> omega
--       have hj'_lt : j' < (dt' ++ [ra] ++ tail).length := by simp only [j']; split <;> simp at hj ⊢ <;> omega
--       have hfi' : ActionFact.Fresh f ∈ (dt' ++ [ra] ++ tail)[i']'hi'_lt.L := by
--         simp only [i'] at hi'_lt ⊢
--         split
--         case isTrue h =>
--           simp only [List.getElem_append_left h]
--           simp only [List.getElem_append_left h] at hfi
--           exact hfi
--         case isFalse h =>
--           push_neg at h
--           have htail_idx : i - dt'.length < tail.length := by simp at hi; omega
--           have h1 : dt'.length ≤ i + 1 := by omega
--           have h2 : 1 ≤ i + 1 - dt'.length := by omega
--           rw [List.getElem_append_right h1, List.getElem_append_right (by omega : 1 ≤ i + 1 - dt'.length)]
--           simp only [List.length_singleton, ge_iff_le, le_refl, tsub_eq_zero_of_le,
--                      List.getElem_cons_zero, Nat.sub_sub]
--           have hget : (dt' ++ tail)[i]'hi = tail[i - dt'.length]'htail_idx := by
--             rw [List.getElem_append_right (by omega : dt'.length ≤ i)]
--           rw [hget] at hfi
--           convert hfi using 2
--           omega
--       have hfj' : ActionFact.Fresh f ∈ (dt' ++ [ra] ++ tail)[j']'hj'_lt.L := by
--         simp only [j'] at hj'_lt ⊢
--         split
--         case isTrue h =>
--           simp only [List.getElem_append_left h]
--           simp only [List.getElem_append_left h] at hfj
--           exact hfj
--         case isFalse h =>
--           push_neg at h
--           have htail_idx : j - dt'.length < tail.length := by simp at hj; omega
--           have h1 : dt'.length ≤ j + 1 := by omega
--           have h2 : 1 ≤ j + 1 - dt'.length := by omega
--           rw [List.getElem_append_right h1, List.getElem_append_right (by omega : 1 ≤ j + 1 - dt'.length)]
--           simp only [List.length_singleton, ge_iff_le, le_refl, tsub_eq_zero_of_le,
--                      List.getElem_cons_zero, Nat.sub_sub]
--           have hget : (dt' ++ tail)[j]'hj = tail[j - dt'.length]'htail_idx := by
--             rw [List.getElem_append_right (by omega : dt'.length ≤ j)]
--           rw [hget] at hfj
--           convert hfj using 2
--           omega
--       simp only [List.append_assoc] at hfresh_unique
--       exact hfresh_unique i j hi' hj' hfi' hfj'
--     cases hstep with
--     | mk r frame =>
--       by_cases hFresh : ActionFact.Fresh f ∈ ra.L
--       · -- Fresh(f) at this step
--         -- By Fr_in_Q_implies_fr_rule, ra.P = ∅, ra.Q = {Fr f}
--         have ⟨hP_empty, _, hQ_eq⟩ := @Fr_in_Q_implies_fr_rule ra.P ra.L ra.Q f ra.rule (by
--           cases ra.rule with
--           | builtIn bir =>
--             cases bir with
--             | @fr f' _ =>
--               simp at hFresh ⊢
--               exact hFresh
--             | coerce => simp at hFresh
--             | pub => simp at hFresh
--             | gen_fresh => simp at hFresh
--             | isend => simp at hFresh
--             | irecv => simp at hFresh
--             | iequality => simp at hFresh
--           | registerPsk => simp at hFresh
--           | revealPsk => simp at hFresh)
--         -- s' = frame + ra.Q = frame + {Fr f}
--         -- Previous state was frame + ra.P = frame + ∅ = frame
--         rw [hQ_eq, Multiset.count_add, Multiset.count_singleton_self]
--         -- Need: count(Fr f, frame) = 0
--         -- frame is the previous state (since ra.P = ∅)
--         rw [hP_empty] at hsteps'
--         simp at hsteps'
--         -- If count(Fr f, frame) >= 1, then there was an earlier Fresh(f)
--         -- But this Fresh(f) is at index n', and any earlier would contradict uniqueness
--         have hih := ih hdt_traces hfresh_unique'
--         -- IH gives count(Fr f, frame) <= 1
--         -- We need to show it's actually 0 here
--         -- If it were >= 1, there would be Fresh(f) at some earlier index
--         -- But we have Fresh(f) at index n' (current step)
--         -- By fresh_unique, there can only be one Fresh(f)
--         -- So if frame has Fr f, it came from an earlier Fresh(f), contradicting uniqueness
--         -- This requires showing that Fr f in frame implies an earlier Fresh(f) at index < n'
--         sorry
--       · -- No Fresh(f) at this step
--         have hFr_not_in_Q : TamarinFact.Fr f ∉ ra.Q := by
--           intro hFr
--           have ⟨_, hL_eq, _⟩ := @Fr_in_Q_implies_fr_rule ra.P ra.L ra.Q f ra.rule hFr
--           rw [hL_eq] at hFresh
--           simp at hFresh
--         rw [Multiset.count_add, Multiset.count_eq_zero.mpr hFr_not_in_Q, Nat.add_zero]
--         have hih := ih hdt_traces hfresh_unique'
--         -- count(Fr f, frame) <= count(Fr f, frame + ra.P) <= 1
--         calc frame.count (TamarinFact.Fr f)
--             ≤ (frame + ra.P).count (TamarinFact.Fr f) := by rw [Multiset.count_add]; omega
--           _ ≤ 1 := hih

-- -- Helper: If Fr(f) count is positive in state, then Fresh(f) happened at some earlier index
-- -- This is the key connection: Fr(f) in state implies Fresh(f) action occurred
-- lemma Fr_count_pos_implies_Fresh (hsteps : DetailedSteps initialState dt n s)
--     (hcount : 0 < s.count (TamarinFact.Fr f)) :
--     ∃ k, k < dt.length ∧ ActionFact.Fresh f ∈ dt[k].L := by
--   -- By induction: Fr count increases only when Fresh(f) happens
--   induction hsteps with
--   | rfl =>
--     -- Initial state has count 0
--     simp [initialState] at hcount
--   | ext ra dt' n' hsteps' hstep ih =>
--     have hlen : n' = dt'.length := DetailedSteps_counter_exact hsteps'
--     cases hstep with
--     | mk r frame =>
--       by_cases hFresh : ActionFact.Fresh f ∈ ra.L
--       · -- Fresh(f) at this step (index n' = dt'.length)
--         have hidx : n' < (dt' ++ [ra]).length := by simp; omega
--         refine ⟨n', hidx, ?_⟩
--         simp only [List.getElem_append, hlen, Nat.sub_self]
--         exact hFresh
--       · -- No Fresh(f) at this step
--         -- Fr f ∉ ra.Q (since Fresh f ∉ ra.L by Fr_in_Q_implies_fr_rule)
--         have hFr_not_in_Q : TamarinFact.Fr f ∉ ra.Q := by
--           intro hFr
--           have ⟨_, hL_eq, _⟩ := @Fr_in_Q_implies_fr_rule ra.P ra.L ra.Q f ra.rule hFr
--           rw [hL_eq] at hFresh
--           simp at hFresh
--         -- count(Fr f, frame + ra.Q) = count(Fr f, frame)
--         rw [Multiset.count_add, Multiset.count_eq_zero.mpr hFr_not_in_Q, Nat.add_zero] at hcount
--         -- count(Fr f, frame) > 0, so count(Fr f, frame + ra.P) > 0
--         have hcount_prev : 0 < (frame + ra.P).count (TamarinFact.Fr f) := by
--           calc (frame + ra.P).count (TamarinFact.Fr f)
--               = frame.count (TamarinFact.Fr f) + ra.P.count (TamarinFact.Fr f) := Multiset.count_add ..
--             _ ≥ frame.count (TamarinFact.Fr f) := by omega
--             _ > 0 := hcount
--         -- By IH, there's Fresh(f) at some k < n' in dt'
--         obtain ⟨k, hk_lt, hFresh_k⟩ := ih hcount_prev
--         -- k < dt'.length, so k < (dt' ++ [ra]).length
--         have hk_lt' : k < (dt' ++ [ra]).length := by simp; omega
--         use k, hk_lt'
--         simp only [List.getElem_append]
--         simp only [hk_lt, ↓reduceDIte]
--         exact hFresh_k

-- -- Key lemma: Fr(f) can only be consumed once
-- -- This is the core linearity property: Fr f is produced exactly once (by Fresh at some k),
-- -- and once consumed, it cannot be in the state again (unless Fresh(f) happens again, which it can't)
-- lemma Fr_linear_detailed (hdt : DetailedTraces dt) {r1 : MinimalRule P1 L1 Q1} {r2 : MinimalRule P2 L2 Q2} :
--     detailedRuleAppliedAt' dt r1 i →
--     detailedRuleAppliedAt' dt r2 j →
--     TamarinFact.Fr f ∈ P1 →
--     TamarinFact.Fr f ∈ P2 →
--     i = j := by
--   intro hr1 hr2 hFr1 hFr2
--   by_contra h
--   wlog hij : i < j generalizing i j r1 r2 P1 P2 L1 L2 Q1 Q2 hr1 hr2 hFr1 hFr2
--   · push_neg at hij
--     exact this hr2 hr1 hFr2 hFr1 (Ne.symm h) (Nat.lt_of_le_of_ne hij (Ne.symm h))

--   unfold detailedRuleAppliedAt' at hr1 hr2
--   obtain ⟨dt1, tail1, s1, s1', hdt1, hsteps1, hstep1⟩ := hr1
--   obtain ⟨dt2, tail2, s2, s2', hdt2, hsteps2, hstep2⟩ := hr2

--   have hFr_at_j : detailedFactOccursAt dt (TamarinFact.Fr f) j := by
--     unfold detailedFactOccursAt
--     refine ⟨dt2, [RuleApplication.mk P2 L2 Q2 r2] ++ tail2, s2, ?_, hsteps2, ?_⟩
--     · simp only [List.append_assoc] at hdt2 ⊢; exact hdt2
--     · cases hstep2 with | mk _ frame2 => rw [Multiset.mem_add]; right; exact hFr2

--   obtain ⟨k, hk_lt_j, hFresh_at_k⟩ := Fr_from_Fresh_detailed hdt hFr_at_j

--   have hFr_at_i : detailedFactOccursAt dt (TamarinFact.Fr f) i := by
--     unfold detailedFactOccursAt
--     refine ⟨dt1, [RuleApplication.mk P1 L1 Q1 r1] ++ tail1, s1, ?_, hsteps1, ?_⟩
--     · simp only [List.append_assoc] at hdt1 ⊢; exact hdt1
--     · cases hstep1 with | mk _ frame1 => rw [Multiset.mem_add]; right; exact hFr1

--   obtain ⟨k', hk'_lt_i, hFresh_at_k'⟩ := Fr_from_Fresh_detailed hdt hFr_at_i

--   have hkk' : k = k' := by
--     by_contra hne
--     exact (fresh_unique_detailed hFresh_at_k hFresh_at_k' hne) rfl

--   -- We have: k = k' < i < j
--   -- Fresh(f) happened exactly once at k, producing Fr(f)
--   -- Fr(f) was consumed at step i (Fr f ∈ P1)
--   -- Fr(f) is claimed to be in state at j > i

--   -- The argument: Fr(f) is produced at k, consumed at i.
--   -- After consumption at i, Fr(f) is not in state s1' (since P1 ≠ ∅ means Q1 doesn't have Fr).
--   -- Between i and j, no Fresh(f) action (only at k < i), so Fr(f) stays out.
--   -- Therefore Fr(f) ∉ state at j, but Fr(f) ∈ P2 requires it - contradiction.

--   -- Show Fr f ∉ Q1 (r1 is not Fresh since P1 ≠ ∅)
--   have hP1_ne : P1 ≠ ∅ := by
--     intro hP1_empty; rw [hP1_empty] at hFr1; simp at hFr1
--   have hFr_not_in_Q1 : TamarinFact.Fr f ∉ Q1 := @Fr_not_in_Q_of_nonempty_P P1 L1 Q1 f r1 hP1_ne

--   -- From Step s1 r1 s1': s1 = frame1 + P1, s1' = frame1 + Q1
--   -- We need to show Fr f ∉ s1', then Fr f stays out until s2

--   -- Extract the middle trace between step i and step j
--   have hlen1 : dt1.length = i := (DetailedSteps_counter_exact hsteps1).symm
--   have hlen2 : dt2.length = j := (DetailedSteps_counter_exact hsteps2).symm
--   have hdt_eq1 : dt = dt1 ++ [RuleApplication.mk P1 L1 Q1 r1] ++ tail1 := hdt1.symm
--   have hdt_eq2 : dt = dt2 ++ [RuleApplication.mk P2 L2 Q2 r2] ++ tail2 := hdt2.symm

--   -- dt2 is a prefix of dt1 ++ [ra1] ++ tail1 with length j > i = dt1.length + 1 - 1
--   -- So dt2 = dt1 ++ [ra1] ++ (take (j - i - 1) tail1)
--   -- And the middle trace from s1' to s2 is (take (j - i - 1) tail1)

--   -- Key: no Fresh(f) in dt after index k < i
--   have hno_fresh_after_k : ∀ idx (hidx_lt : idx < dt.length), k < idx →
--       ActionFact.Fresh f ∉ dt[idx].L := by
--     intro idx hidx_lt hk_lt
--     by_contra hFresh_in
--     have hFresh_at_idx : detailedAtIdx dt (ActionFact.Fresh f) idx := ⟨hdt, hidx_lt, hFresh_in⟩
--     have hk_ne_idx : k ≠ idx := Nat.ne_of_lt hk_lt
--     exact fresh_unique_detailed hFresh_at_k hFresh_at_idx hk_ne_idx rfl

--   -- The detailed proof requires showing:
--   -- 1. Fr f ∉ s1' (after step i consumes Fr f)
--   -- 2. DetailedSteps s1' middle _ s2 for the trace segment between i and j
--   -- 3. No Fresh(f) in middle (since all indices > k, and k < i)
--   -- 4. By Fr_stays_out_of_state, Fr f ∉ s2
--   -- 5. But Fr f ∈ s2 (since Fr f ∈ P2 and Step s2 r2 s2')

--   -- This requires decomposing DetailedSteps, which needs additional lemmas
--   -- The core logic is sound; we leave this as an axiom capturing Fr linearity

--   -- Step 1: Show Fr f ∉ s1'
--   cases hstep1 with
--   | mk _ frame1 =>
--     -- s1 = frame1 + P1, s1' = frame1 + Q1
--     -- Fr f ∈ P1, Fr f ∉ Q1
--     -- Need: Fr f ∉ frame1 (then Fr f ∉ s1' = frame1 + Q1)

--     -- If Fr f ∈ frame1, then s1 = frame1 + P1 has at least 2 Fr f
--     -- But Fr f is produced only once (at k), so count(Fr f, s1) <= 1
--     -- This requires tracking that Fresh(f) happens only once

--     -- For now, we note that the proof structure is complete but
--     -- formalizing the multiset counting through DetailedSteps requires
--     -- additional infrastructure

--     -- The semantic argument is:
--     -- - Fr f produced at k with multiplicity 1
--     -- - No other Fr f produced (Fresh f unique)
--     -- - So total Fr f in any state <= 1
--     -- - At step i, Fr f consumed (Fr f ∈ P1), so after step i, Fr f count = 0
--     -- - Between i and j, no Fresh f, so Fr f count stays 0
--     -- - At step j, Fr f needed (Fr f ∈ P2), but count = 0, contradiction

--     sorry

-- -- Psk uniqueness follows from Fr linearity
-- lemma Psk_unique_for_psk_detailed (hdt : DetailedTraces dt) :
--     detailedFactOccursAt dt (TamarinFact.Psk A1 B1 psk) i →
--     detailedFactOccursAt dt (TamarinFact.Psk A2 B2 psk) j →
--     A1 = A2 ∧ B1 = B2 := by
--   intro hPsk1 hPsk2
--   apply detailedFactOccursAt_detailedRuleAppliedAt' at hPsk1
--   obtain ⟨P1, L1, Q1, r1, idx1, hraa1, hPsk1_in_Q, _⟩ := hPsk1
--   apply detailedFactOccursAt_detailedRuleAppliedAt' at hPsk2
--   obtain ⟨P2, L2, Q2, r2, idx2, hraa2, hPsk2_in_Q, _⟩ := hPsk2

--   have hReg1 := @Psk_only_from_registerPsk P1 L1 Q1 A1 B1 psk r1 hPsk1_in_Q
--   have hReg2 := @Psk_only_from_registerPsk P2 L2 Q2 A2 B2 psk r2 hPsk2_in_Q
--   have hidx_eq := Fr_linear_detailed hdt hraa1 hraa2 hReg1.2 hReg2.2

--   unfold detailedRuleAppliedAt' at hraa1 hraa2
--   obtain ⟨dt1, tail1, s1, s1', hdt1, hsteps1, _⟩ := hraa1
--   obtain ⟨dt2, tail2, s2, s2', hdt2, hsteps2, _⟩ := hraa2

--   have hlen1 : dt1.length = idx1 := (DetailedSteps_counter_exact hsteps1).symm
--   have hlen2 : dt2.length = idx2 := (DetailedSteps_counter_exact hsteps2).symm
--   rw [hidx_eq] at hlen1

--   have hRA_eq : RuleApplication.mk P1 L1 Q1 r1 = RuleApplication.mk P2 L2 Q2 r2 := by
--     have h1 : dt = dt1 ++ [RuleApplication.mk P1 L1 Q1 r1] ++ tail1 := hdt1.symm
--     have h2 : dt = dt2 ++ [RuleApplication.mk P2 L2 Q2 r2] ++ tail2 := hdt2.symm
--     rw [h1] at h2
--     simp only [List.append_assoc] at h2
--     have hlen_eq : dt1.length = dt2.length := by omega
--     have hinj := List.append_inj h2 hlen_eq
--     simp at hinj
--     grind

--   have hQ_eq : Q1 = Q2 := by
--     have h := congrArg RuleApplication.Q hRA_eq
--     exact h
--   rw [hQ_eq] at hPsk1_in_Q

--   cases r2 with
--   | builtIn bir => cases bir <;> simp at hPsk2_in_Q
--   | @registerPsk psk' A' B' _ _ _ =>
--     simp at hPsk1_in_Q hPsk2_in_Q
--     exact ⟨hPsk1_in_Q.1.trans hPsk2_in_Q.1.symm, hPsk1_in_Q.2.1.trans hPsk2_in_Q.2.1.symm⟩
--   | revealPsk => simp at hPsk2_in_Q
