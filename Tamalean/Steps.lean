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

def traces {R : Set Rule} : Set Trace :=
  { tr | ∃ s', @Steps R initialState s' tr }
