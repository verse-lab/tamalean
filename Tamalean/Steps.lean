import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Tamalean.Fact
import Tamalean.Term

abbrev Premise := Multiset TamarinFact
abbrev Conclusion := Multiset TamarinFact
abbrev ActionLabel := Multiset TamarinFact
abbrev TamarinState := Multiset TamarinFact
structure Rule where
  name : String
  premise : Premise
  label : ActionLabel
  conclusion : Conclusion

notation "rule " n ":" p "`--`" l "`->`" q => Rule.mk n p l q
notation "rule " n ":" p "`-->`" q => Rule.mk n p ∅ q

@[simp] def initialState : TamarinState := ∅

-- semantic model
-- think about framing facts around a transition
inductive Step : Rule × TamarinState × InstFn → TamarinState → Prop where
  | mk (r : Rule) (σ : InstFn) (s : TamarinState)
      (hcond : (instantiateMultiFact r.premise σ) ⊆ s)
      (hs : IsGroundMultiFact s) :
    Step (r, s, σ) (s - (instantiateMultiFact r.premise σ) + (instantiateMultiFact r.conclusion σ))

lemma step_preserves_groundness (r : Rule) (s : TamarinState) (σ : InstFn) (s' : TamarinState)
  (hstep : Step (r, s, σ) s') :
  IsGroundMultiFact s' :=
  by
    cases hstep with
    | mk r σ s hcond hs =>
      have hq : IsGroundMultiFact (instantiateMultiFact r.conclusion σ) :=
        instantiateMultiFact_ground r.conclusion σ
      intro f hf
      have hf2 : f ∈ s - (instantiateMultiFact r.premise σ) ∨ f ∈ instantiateMultiFact r.conclusion σ :=
        Multiset.mem_add.1 hf
      have hps : s - (instantiateMultiFact r.premise σ) ⊆ s :=
        by
          apply Multiset.Le.subset
          apply Multiset.sub_le_self s (instantiateMultiFact r.premise σ)
      have hf3 : f ∈ s - (instantiateMultiFact r.premise σ) → f ∈ s :=
        by
          intro h
          apply Multiset.mem_of_subset
          exact hps
          exact h
      cases hf2 with
      | inl h_in =>
        unfold IsGroundMultiFact at hs
        apply hs
        apply hf3
        exact h_in
      | inr h_in =>
        unfold IsGroundMultiFact at hq
        apply hq
        exact h_in

@[simp] lemma step_satisfies_premise : Step (r, s, σ) s' → instantiateMultiFact r.premise σ ⊆ s :=
  by
    intro h
    cases h with
    | mk r σ s hcond hs =>
      exact hcond

@[simp] lemma fact_added_or_before (t : TamarinFact) (s' : TamarinState) (ht : t ∈ s') : Step (r, s, σ) s' → t ∈ s ∨ t ∈ instantiateMultiFact r.conclusion σ ∧ instantiateMultiFact r.premise σ ⊆ s :=
  by
    intro h
    cases h with
    | mk r σ s hcond hs =>
      have ht2 : t ∈ s - (instantiateMultiFact r.premise σ) + (instantiateMultiFact r.conclusion σ) :=
        ht
      have ht3 : t ∈ s - (instantiateMultiFact r.premise σ) ∨ t ∈ instantiateMultiFact r.conclusion σ :=
        Multiset.mem_add.1 ht2
      cases ht3 with
      | inl h_in =>
        have hps : s - (instantiateMultiFact r.premise σ) ⊆ s :=
          by
            apply Multiset.Le.subset
            apply Multiset.sub_le_self s (instantiateMultiFact r.premise σ)
        have hf3 : t ∈ s - (instantiateMultiFact r.premise σ) → t ∈ s :=
          by
            intro h
            apply Multiset.mem_of_subset
            exact hps
            exact h
        left
        exact hf3 h_in
      | inr h_in =>
        right
        apply And.intro
        {
          exact h_in
        }
        {
          exact hcond
        }

abbrev Trace := List ActionLabel
inductive Steps {R : Set Rule} : TamarinState → TamarinState → Trace → Prop where
  | base (s s' : TamarinState) (r : Rule) (σ : InstFn) (hr : r ∈ R) : Step (r, s, σ) s' → Steps s s' [instantiateMultiFact r.label σ]
  | trans (s s' s'' : TamarinState) : Steps s s' tr → Steps s' s'' tr' → Steps s s'' (tr ++ tr')

inductive StepsCounted {R : Set Rule} : TamarinState → TamarinState → Nat → Trace → Prop where
  | rfl (s s' : TamarinState) : StepsCounted s s' 0 []
  | base (s s' : TamarinState) (r : Rule) (σ : InstFn) (hr : r ∈ R) : Step (r, s, σ) s' → StepsCounted s s' 1 [instantiateMultiFact r.label σ]
  | trans (s s' s'': TamarinState) : StepsCounted s s' n tr → StepsCounted s' s'' n' tr' → StepsCounted s s'' (n + n') (tr ++ tr')

lemma Steps_implies_StepsCounted {R : Set Rule} {s s' : TamarinState} {tr : Trace} :
  @Steps R s s' tr → ∃ n, @StepsCounted R s s' n tr :=
  by
    intro hsteps
    induction hsteps with
    | base s s' r σ hr hstep =>
      apply Exists.intro 1
      apply StepsCounted.base
      {
        exact hr
      }
      {
        exact hstep
      }
    | @trans tr tr' s s' s'' hsteps1 hsteps2 ih1 ih2 =>
      apply Exists.elim ih1
      intro n ih1
      apply Exists.elim ih2
      intro n' ih2
      apply Exists.intro (n + n')
      apply StepsCounted.trans
      {
        exact ih1
      }
      {
        exact ih2
      }

/-
lemma Steps_implies_StepsCounted_shorter {R : Set Rule} {s s' : TamarinState} {tr : Trace} (n : Nat) :
  @Steps R s s' tr → n ≤ tr.length → ∃ sn tr', @StepsCounted R s sn n tr' ∧ tr' = tr.take n :=
  by
    intro hsteps hlen
    induction hsteps generalizing n with
    | base s s' r σ hr hstep =>
      apply Exists.intro s'
      apply Exists.intro [instantiateMultiFact r.label σ]
      simp at hlen
      cases n with
      | zero =>
        apply StepsCounted.base s s'
      | succ n' =>
        apply StepsCounted.base s s

      {
        exact hr
      }
      {
        exact hstep
      }

      cases n with
      | zero =>
        apply Exists.intro s
        apply Exists.intro []
        apply And.intro
        {
          apply StepsCounted.rfl
        }
        {
          simp
        }
      | succ n' =>
        apply Exists.intro s'
        apply Exists.intro [instantiateMultiFact r.label σ]
        apply And.intro
        {
          apply StepsCounted.base
          {
            exact hr
          }
          {
            exact hstep
          }
        }
        {
          simp
        }
    | @trans tr tr' s s' s'' hsteps1 hsteps2 ih1 ih2 =>
      cases n with
      | zero =>
        apply Exists.intro s
        apply Exists.intro []
        apply And.intro
        {
          apply StepsCounted.rfl
        }
        {
          simp
        }
      | succ n' =>
        have hlen1 : n' + 1 ≤ tr.length + tr'.length :=
          by
            apply Nat.le_of_succ_le_succ
            exact hlen
        have hcases : n' < tr.length ∨ n' ≥ tr.length :=
          Nat.lt_or_ge n' tr.length
        cases hcases with
        | inl hlt =>
          have hsteps1_counted := ih1 (n' + 1) (Nat.le_of_lt_succ hlt)
          apply Exists.elim hsteps1_counted
          intro sn1 ih1'
          apply Exists.elim ih1'
          intro tr1 ih1''
          have hsteps2_counted := ih2 0 (Nat.zero_le _)
          apply Exists.elim hsteps2_counted
          intro sn2 ih2'
          apply Exists.elim ih2'
          intro tr2 ih2''
          apply Exists.intro sn2
          apply Exists.intro (tr1 ++ tr2)
          apply And.intro
          {
-/

def traces {R : Set Rule} : Set Trace :=
  { tr | ∃ s', @Steps R initialState s' tr }

def atIdx (tr : Trace) (f : TamarinFact) (idx : Nat) : Prop :=
  idx < tr.length ∧ f ∈ tr.getI idx

def stateAtIdx {R : Set Rule} (tr : Trace) (s : TamarinState) (idx : Nat) : Prop :=
  idx < tr.length ∧ @StepsCounted R initialState s idx tr
