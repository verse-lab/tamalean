import Tamalean.BuiltIn
import Tamalean.Steps

-- rule Init_A: [ Fr(f) ] --> [ S1(hash(f)) ]
abbrev Init_A_Rule : Rule := rule "Init_A": [ "Fr"(Term.Var "f") ] `-->` [ "S1"(Term.Hash (Term.Var "f")) ]

lemma fresh_rule_example : ∃ σ s', Step (Fresh_Rule, initialState, σ) s' := by
  apply Exists.intro (fun _ => ⟨Term.Const, IsGroundTerm.const⟩)
  apply Exists.intro { "Fr"(Term.Const) }
  apply Step.mk
  {
    simp
  }
  {
    unfold IsGroundMultiFact
    simp
  }

lemma rule_example : ∃ σ s' σ' s'', Step (Fresh_Rule, initialState, σ) s' ∧ Step (Init_A_Rule, s', σ') s'' := by
  apply Exists.intro (fun x => ⟨Term.Const, IsGroundTerm.const⟩)
  apply Exists.intro { "Fr"(Term.Const) }
  apply Exists.intro (fun x => ⟨Term.Const, IsGroundTerm.const⟩)
  apply Exists.intro { "S1"(Term.Hash (Term.Const))}
  apply And.intro
  {
    apply Step.mk
    {
      simp
    }
    {
      unfold IsGroundMultiFact
      simp
    }
  }
  {
    apply Step.mk
    {
      unfold Init_A_Rule
      simp
      unfold instantiateTerm
      simp
    }
    {
      unfold IsGroundMultiFact
      simp
      apply IsGroundFact.tamarinFact
      apply IsGroundTerm.const
    }
  }

lemma s1_unreachable_with_only_Init_A_Rule : "S1"(t) ∈ s' → ¬ @Steps { Init_A_Rule } initialState s' tr :=
  by
    have ih : ∀ s t1, "S1"(t1) ∉ s → (∀ t2, "Fr"(t2) ∉ s) → @Steps { Init_A_Rule } s s' tr → "S1"(t1) ∉ s' ∧ (∀ t3, "Fr"(t3) ∉ s'):=
      by
        intro s t1 hns hns' hsteps
        induction hsteps with
        | base s s' r σ hr hstep =>
          rw [hr] at hstep
          apply step_satisfies_premise at hstep
          simp at hstep
          apply hns' at hstep
          contradiction
        | trans s s' s'' hsteps1 hsteps2 ih1 ih2 =>
          apply ih2
          apply And.left
          apply ih1
          exact hns
          exact hns'
          apply And.right
          apply ih1
          exact hns
          exact hns'
    have hempty : ∀ f, f ∉ initialState :=
      by
        intro f
        simp
    have hinit : @Steps { Init_A_Rule } initialState s' tr → "S1"(t) ∉ s' :=
      by
        intro hsteps
        apply And.left
        apply ih initialState
        {
          apply hempty
        }
        {
          intro t2
          apply hempty
        }
        {
          exact hsteps
        }
    contrapose
    exact hinit

lemma s2_unreachable_with_both_rules : "S2"(t) ∈ s' → ¬ @Steps { Fresh_Rule, Init_A_Rule } initialState s' tr :=
  by
    have hi : ∀ s s', "S2"(t) ∉ s → @Steps { Fresh_Rule, Init_A_Rule } s s' tr → "S2"(t) ∉ s' :=
      by
        intro s s' hs hsteps
        induction hsteps with
        | base s s' r σ hr hstep =>
          intro hs'
          apply fact_added_or_before at hstep
          {
            cases hstep with
            | inl hbefore =>
              apply hs at hbefore
              contradiction
            | inr hadd =>
              cases hr with
              | inl hfresh =>
                rw [hfresh] at hadd
                simp at hadd
              | inr hinit =>
                rw [hinit] at hadd
                simp at hadd
          }
          {
            exact hs'
          }
        | trans s s' s'' hsteps1 hsteps2 ih1 ih2 =>
          apply ih2
          apply ih1
          exact hs
    intro hs' hsteps
    apply hi initialState s'
    {
      simp
    }
    {
      exact hsteps
    }
    {
      exact hs'
    }

-- rule Init_B: [ Fr(f) ] --> [ S1(hash(f)) ]
abbrev Init_B_Rule : Rule := rule "Init_B": [ "Fr"(Term.Var "f") ] `--` ["InitB"(Term.Var "f")] `->` [ "S1"(Term.Hash (Term.Var "f")) ]

/-
lemma secret_unknown_to_attacker : ∀ tr, tr ∈ @traces (All_BuiltIn_Rules ∪ { Init_B_Rule }) → (∃ i, atIdx tr ("InitB"(Term.Var "f")) i) → (¬∃ j, atIdx tr ("K"(Term.Var f)) j) :=
  by
    let R := All_BuiltIn_Rules ∪ { Init_B_Rule }
    intro tr htr hInitBIdx hKIdx
    apply Exists.elim hInitBIdx
    intro i hInitBIdx
    apply Exists.elim hKIdx
    intro j hKIdx
    unfold traces at htr
    apply Exists.elim htr
    intro s' hsteps
    unfold atIdx at hInitBIdx
    have hsi : ∃ si, @stateAtIdx R tr si i :=
      by
        apply Steps_implies_StepsCounted at hsteps
        apply Exists.elim hsteps
        intro n hcounted
-/
