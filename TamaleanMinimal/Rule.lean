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
  ∃ tr' tail s s', tr' ++ tail = tr ∧ Steps initialState tr' idx s ∧ Step s r s'

def forallTraces (P : Trace → Prop) : Prop :=
  ∀ tr, Traces tr → P tr

def existsTrace (P : Trace → Prop) : Prop :=
  ∃ tr, Traces tr ∧ P tr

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

-- lemma atIdx_transitive : atIdx tr1 f idx → Traces (tr1 ++ tr2) → atIdx (tr1 ++ tr2) f idx :=
--   by
--     sorry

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

lemma ruleAppliedAt_subtrace (hidx : idx < tr1.length) : ruleAppliedAt (tr1 ++ tr2) r idx → ruleAppliedAt tr1 r idx :=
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
          -- have htail : tail = tr1.drop tr'_1.length ++ tr' ++ [e] :=
          --   by
          --     rw [htr1] at htr
          --     rw [List.append_assoc] at htr
          --     apply List.append_inj at htr
          --     rw [ha] at htr
          --     rw [htr'_1] at htr
          --     simp at htr
          --     obtain ⟨htra, htail⟩ := htr
          --     rw [htr1]
          --     rw [htra]
          --     simp
          --     rw [htail]
          unfold ruleAppliedAt
          apply Exists.intro tr'_1
          apply Exists.intro (tr_b ++ tr')
          apply Exists.intro s
          apply Exists.intro s'
          apply And.intro _ (And.intro hsteps hstep)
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
              apply Exists.intro [e]
              apply Exists.intro s2
              apply Exists.intro s'
              apply And.intro
              {
                simp
                exact htr2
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

lemma ruleAppliedAt_factOccursAt (r : MinimalRule P L Q) (hp : p ∈ P): ruleAppliedAt tr r idx → factOccursAt tr p idx :=
  by
    intro hraa
    unfold ruleAppliedAt at hraa
    obtain ⟨tr', tr'', s, s', htr, hsteps, hstep⟩ := hraa
    unfold factOccursAt
    apply Exists.intro tr'
    apply Exists.intro tr''
    apply Exists.intro s
    apply And.intro htr
    apply And.intro hsteps
    cases hstep with
    | mk r' f =>
      rw [Multiset.mem_add]
      apply Or.inr
      exact hp

lemma ruleAppliedAt_factOccursAt_neg (r : MinimalRule P L Q) (hq : p ∉ Q): ruleAppliedAt tr r idx → factOccursAt tr p (idx+1) → factOccursAt tr p idx :=
  by
    induction tr using List.reverseRecOn with
    | nil =>
      intro raa foa'
      exfalso
      unfold factOccursAt at foa'
      obtain ⟨tr, tr', s, htr, hsteps⟩ := foa'
      simp at htr
      obtain ⟨hsteps, hs⟩ := hsteps
      apply Steps_counter_exact at hsteps
      grind
    | append_singleton tr' e ih =>
      if hidx : idx < tr'.length then
        intro hraa hfoa
        apply ruleAppliedAt_subtrace hidx at hraa
        apply ih at hraa
        apply factOccursAt_subtrace hidx at hfoa
        apply hraa at hfoa
        apply factOccursAt_transitive hfoa
      else
        intro hraa hfoa
        unfold ruleAppliedAt at hraa
        obtain ⟨tr'_1, tr'', s, s', htr, hsteps, hstep⟩ := hraa
        rw [← htr] at hfoa
        unfold factOccursAt at hfoa
        obtain ⟨tr1, tail, s'', htr', hsteps', hp⟩ := hfoa
        unfold factOccursAt
        cases hsteps' with
        | @ext P' L' Q' s1 s2 s3 r' tr1 n' hsteps'' hstep' =>
          apply Exists.intro _
          apply Exists.intro _
          apply Exists.intro s
          apply And.intro
          {
            exact htr
          }
          {
            apply And.intro hsteps
            cases hstep with
            | mk r f =>
              generalize hs : f + P = s at hsteps
              cases hsteps with
              | rfl _ =>
                exfalso
                apply Steps_counter_exact at hsteps''
                simp at htr
                rw [htr] at htr'
                simp at htr'
                have htr1 : tr1 = [] :=
                  by
                    apply List.length_eq_zero_iff.mp
                    grind
                rw [htr1] at htr'
                simp at htr'
                simp at hidx


              | @ext P'' L'' Q'' s4 s5 s6 r'' tr =>


          }






        have hfoa' : factOccursAt tr' p idx :=
          by
            apply ih at hfoa
            {
              exact hidx
            }
            {
              exact hraa
            }
        exact hfoa'
      else

    intro hraa hfoa
    unfold ruleAppliedAt at hraa
    obtain ⟨tr', tr'', s, s', htr, hsteps, hstep⟩ := hraa
    unfold factOccursAt
    apply Exists.intro tr'
    apply Exists.intro tr''
    apply Exists.intro s
    apply And.intro htr
    apply And.intro hsteps
    unfold factOccursAt at hfoa
    obtain ⟨tr1, tail, s'', htr', hsteps', hp⟩ := hfoa
    cases hsteps' with
      | @ext P' L' Q' s1 s2 s3 r' tr1 n' hsteps'' hstep' =>
        have htr'' : tr1 = tr' ∧ s = s2 :=
          by
            rw [← htr'] at htr
            simp at htr
            apply Steps_counter_exact at hsteps
            apply Steps_counter_exact at hsteps''
            apply List.append_inj at htr
            rw [hsteps] at hsteps''
            apply htr at hsteps''
            apply And.intro
            {
              grind
            }
            {

            }
        rw [htr''] at hp
        apply And.intro
        {
          rw [← htr'] at htr
          exact htr.right
        }
        {
          exact hsteps''
        }
    cases hstep with
    | mk r f =>



      rw [← htr'] at htr


        sorry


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
            apply Exists.intro ([L'] ++ tail)
            apply Exists.intro s2
            apply Exists.intro s'
            rw [List.append_assoc] at htr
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
              rw [List.append_assoc] at htr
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
