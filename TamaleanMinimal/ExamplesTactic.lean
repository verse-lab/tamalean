import TamaleanMinimal.TamarinDSL
import TamaleanMinimal.Tactic

theorem fresh_self_surface :
    tamarinProperty
      All n #i.
      Fresh(n) @ #i ==>
      Ex #j. Fresh(n) @ #j := by
  intro _ i tr htraces hvalid hn
  exact ⟨i, hn⟩

theorem running_implies_fresh_theorem :
    tamarinProperty
        All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
            ==> Ex #j. Fresh(n) @ #j :=
  -- tamarin_backward
  sorry

theorem running_implies_fresh_theorem_manual :
    tamarinProperty
        All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
            ==> Ex #j. Fresh(n) @ #j := by
    intro I R n i
    let initState := runningImpliesFreshState_ag I R n i
    have hcontradicts : ∀ dt, initState.contradicts dt := by
      simpa [initState, runningImpliesFreshState_ag, BackwardSearchState.contradicts]
        using runningImpliesFresh_ag_contradicted I R n i
    apply standard_lemma_soundness
        (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n))
        (ActionFact.Fresh n)
        i
        (ActionFactPattern.Running (TermVar.concrete (Term.Const "R")) (TermVar.concrete (Term.Const "I")) (TermVar.concrete (Term.Pair (Term.Pair I R) n)))
        initState
    {
        -- h_afp
        intro tv
        unfold ActionFactPattern.eval
        simp
        unfold TermVar.eval
        simp
    }
    {
        -- h_constraints
        unfold initState runningImpliesFreshState_ag
        simp
    }
    {
        -- h_goals
        unfold initState runningImpliesFreshState_ag
        simp
    }
    {
        -- h_ic
        unfold initState runningImpliesFreshState_ag
        simp
    }
    {
        -- hcontradicts
        exact hcontradicts
    }
