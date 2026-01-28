import TamaleanMinimal.Fact
import TamaleanMinimal.Rule
import TamaleanMinimal.Term

/--
lemma reveal_executable : existsTrace (fun tr => ∃ i s, atIdx tr (ActionFact.Reveal (Term.Const s)) i) :=
  by
    unfold existsTrace
    simp
    apply Exists.intro [{ ActionFact.Fresh (Term.Fresh 0) }, { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") }]
    apply And.intro
    {
      apply Traces.mk
      apply Exists.intro { TamarinFact.Out (Term.Fresh 0) } -- TODO: Psk(A, B, psk) would technically be still here
      apply Steps.trans [{ ActionFact.Fresh (Term.Fresh 0) }, { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }] { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
      {
        have hfr : IsFresh (Term.Fresh 0) := by
            unfold IsFresh
            simp
        apply Steps.trans [{ ActionFact.Fresh (Term.Fresh 0) }] { TamarinFact.Fr (Term.Fresh 0) }
        {
          apply Steps.base (MinimalRule.builtIn (BuiltInRule.fr hfr))
          apply Step.mk (MinimalRule.builtIn (BuiltInRule.fr hfr)) ∅
        }
        {
          have hA : IsConst (Term.Const "A") := by
            unfold IsConst
            simp
          have hB : IsConst (Term.Const "B") := by
            unfold IsConst
            simp
          apply Steps.base (MinimalRule.registerPsk hfr hA hB)
          apply Step.mk (MinimalRule.registerPsk hfr hA hB) ∅
        }
      }
      {
        apply Steps.base
        apply Step.mk MinimalRule.revealPsk ∅
      }
    }
    {
      apply Exists.intro 2
      apply Exists.intro "A"
      unfold atIdx
      unfold List.getI
      simp
    }
--/
lemma reveal_executable : existsTrace (fun tr => ∃ i s, atIdx tr (ActionFact.Reveal (Term.Const s)) i) :=
  by
    unfold existsTrace
    simp
    let s0 : TamarinState := ∅
    let l1 : ActionLabel := { ActionFact.Fresh (Term.Fresh 0) }
    let s1 : TamarinState := { TamarinFact.Fr (Term.Fresh 0) }
    let l2 : ActionLabel := { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
    let s2 : TamarinState := { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
    let l3 : ActionLabel := { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") }
    let s3 : TamarinState := { TamarinFact.Out (Term.Fresh 0) }
    have hsteps0 : Steps s0 [] 0 s0 :=
      by
        apply Steps.rfl
    have hsteps1 : Steps s0 [l1] 1 s1 :=
      by
        apply Steps.ext (MinimalRule.builtIn (BuiltInRule.fr (by { unfold IsFresh; simp }))) []
        {
          apply Steps.rfl
        }
        {
          apply Step.mk (MinimalRule.builtIn (BuiltInRule.fr (by { unfold IsFresh; simp }))) ∅
        }
    have hstep2 : Steps s0 [l1, l2] 2 s2 :=
      by
        apply Steps.ext (MinimalRule.registerPsk (by { unfold IsFresh; simp }) (by { unfold IsConst; simp }) (by { unfold IsConst; simp })) [l1]
        {
          exact hsteps1
        }
        {
          apply Step.mk (MinimalRule.registerPsk (by { unfold IsFresh; simp }) (by { unfold IsConst; simp }) (by { unfold IsConst; simp })) ∅
        }
    have hstep3 : Steps s0 [l1, l2, l3] 3 s3 :=
      by
        apply Steps.ext MinimalRule.revealPsk [l1, l2]
        {
          exact hstep2
        }
        {
          apply Step.mk MinimalRule.revealPsk ∅
        }
    have htraces : Traces [l1, l2, l3] :=
      by
        apply Traces.mk
        apply Exists.intro 3
        apply Exists.intro s3
        exact hstep3
    apply Exists.intro [l1, l2, l3]
    apply And.intro htraces
    apply Exists.intro 2
    apply Exists.intro "A"
    unfold atIdx
    apply And.intro htraces
    simp
    unfold l3
    simp

lemma attacker_knows (hfr : IsFresh psk) (hK : factOccursAt tr (TamarinFact.KU psk) i ∨ factOccursAt tr (TamarinFact.KD psk) i) : ∃ j, factOccursAt tr (TamarinFact.Out psk) l ∨ factOccursAt tr (TamarinFact.Fr psk) j ∧ j < i :=
  by
    induction i using Nat.strong_induction_on with
    | _ n ih =>
      cases hK with
          | inl hKU =>
            apply factOccursAt_ruleAppliedAt at hKU
            obtain ⟨P, L, Q, r, i, hraa, hq, houtIdx⟩ := hKU
            if hp : (TamarinFact.Out psk) ∈ P then
              apply Exists.intro i
              apply Or.inl
              cases r with
              | builtIn bir =>
                cases bir with
                | fr _ =>
                  contradiction
                | coerce =>
                  contradiction
                | pub hconst =>
                  exfalso
                  simp at hq
                  rw [← hq] at hconst
                  apply fresh_const_distinct hfr hconst
                  rfl
                | gen_fresh =>
                  contradiction
                | @isend t =>
                  contradiction
                | irecv =>
                  contradiction
                | iequality =>
                  contradiction
              | registerPsk _ _ _ =>
                contradiction
              | revealPsk =>
                contradiction
            else if hq : (TamarinFact.Fr psk) ∈ P then
              apply Exists.intro i
              apply Or.inr
              apply ruleAppliedAt_factOccursAt r hq at hraa
              apply And.intro hraa houtIdx
            else
              apply

              have hp : (TamarinFact.Out psk) ∈ P ∨ (TamarinFact.Fr psk) ∈ P :=
                by
                  cases r with
                  | builtIn bir =>
                    cases bir with
                    | fr _ =>
                      contradiction
                    | coerce =>
                      contradiction
                    | pub hconst =>
                      exfalso
                      simp at hq
                      rw [← hq] at hconst
                      apply fresh_const_distinct hfr hconst
                      rfl
                    | gen_fresh =>
                      contradiction
                    | @isend t =>
                      contradiction
                    | irecv =>
                      contradiction
                    | iequality =>
                      contradiction
                  | registerPsk _ _ _ =>
                    contradiction
                  | revealPsk =>
                    contradiction
              cases hp with

          | inr hKD =>



        apply And.intro hraa
        exact houtIdx
      else if (TamarinFact.Fr psk) ∈ P then

      else



      have hp : (TamarinFact.Out psk) ∈ P :=
        by
          cases r with
          | builtIn bir =>
            cases bir with
            | fr _ =>
              contradiction
            | coerce =>
              contradiction
            | pub hconst =>
              exfalso
              simp at hq
              rw [← hq] at hconst
              apply fresh_const_distinct hfr hconst
              rfl
            | gen_fresh =>
              contradiction
            | @isend t =>
              contradiction
            | irecv =>
              contradiction
            | iequality =>
              contradiction
          | registerPsk _ _ _ =>
            contradiction
          | revealPsk =>
            contradiction
      apply ruleAppliedAt_factOccursAt r hp at hraa
      apply Exists.intro outIdx
      apply And.intro hraa
      exact houtIdx

lemma psk_secrecy : forallTraces (fun tr => atIdx tr (ActionFact.Register (Term.Const "A") (Term.Const "B") psk) i → atIdx tr (ActionFact.K psk) j → (atIdx tr (ActionFact.Reveal (Term.Const "A")) k ∨ atIdx tr (ActionFact.Reveal (Term.Const "B")) k) ∧ k < j) :=
  by
    unfold forallTraces
    intro tr htr hAtIdxReg hAtIdxK
    have hKU : factOccursAt tr (TamarinFact.KU psk) j :=
      by
        apply atIdx_ruleAppliedAt at hAtIdxK
        obtain ⟨P, L, Q, r, hr, hk⟩ := hAtIdxK
        have hKU : TamarinFact.KU psk ∈ P :=
          by
            cases r with
            | builtIn bir =>
              cases bir with
              | fr _ =>
                contradiction
              | coerce =>
                contradiction
              | pub _ =>
                contradiction
              | gen_fresh =>
                contradiction
              | @isend t =>
                simp at hk
                rw [hk]
                simp
              | irecv =>
                contradiction
              | iequality =>
                contradiction
            | registerPsk _ _ _ =>
              contradiction
            | revealPsk =>
              contradiction
        apply ruleAppliedAt_factOccursAt r hKU at hr
        exact hr
    -- derive from KU fact that Out(psk) or Fr(psk) occurred before j
    have hAtIdxOut : IsFresh psk → ∃ l, factOccursAt tr (TamarinFact.Out psk) l ∨ factOccursAt tr (TamarinFact.Fr psk) l ∧ l < j :=
      by
        intro hfr
        induction j using Nat.strong_induction_on with
        | _ n ih =>


        apply factOccursAt_ruleAppliedAt at hKU
        obtain ⟨P, L, Q, r, outIdx, hraa, hq, houtIdx⟩ := hKU
        have hp : (TamarinFact.Out psk) ∈ P :=
          by
            cases r with
            | builtIn bir =>
              cases bir with
              | fr _ =>
                contradiction
              | coerce =>
                contradiction
              | pub hconst =>
                exfalso
                simp at hq
                rw [← hq] at hconst
                apply fresh_const_distinct hfr hconst
                rfl
              | gen_fresh =>
                contradiction
              | @isend t =>
                contradiction
              | irecv =>
                contradiction
              | iequality =>
                contradiction
            | registerPsk _ _ _ =>
              contradiction
            | revealPsk =>
              contradiction
        apply ruleAppliedAt_factOccursAt r hp at hraa
        apply Exists.intro outIdx
        apply And.intro hraa
        exact houtIdx

        apply atIdx_ruleAppliedAt at hAtIdxK
        obtain ⟨P, L, Q, r, hr, hk⟩ := hAtIdxK

        have hOut : TamarinFact.Out psk ∈ P :=
          by
            cases r with
            | builtIn bir =>
              cases bir with
              | fr _ =>
                contradiction
              | coerce =>
                contradiction
              | pub _ =>
                contradiction
              | gen_fresh =>
                contradiction
              | isend =>

        apply ruleAppliedAt_factOccursAt r at hr
