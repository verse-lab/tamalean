import TamaleanMinimal.Fact
import TamaleanMinimal.Rule
import TamaleanMinimal.Term

-- Helper: the output of a Step is uniquely determined by input state and rule
lemma Step_output_eq {r : MinimalRule P L Q} (hstep : Step s r s') (frame : TamarinState)
    (hs : s = frame + P) : s' = frame + Q := by
  cases hstep with
  | mk _ frame' =>
    -- s = frame' + P = frame + P, so frame' = frame
    have heq : frame' = frame := Multiset.add_left_inj.mp hs
    rw [heq]

-- Determinism helper: Step is deterministic
-- If Step s r s' and Step s r s'', then s' = s''
lemma Step_deterministic {r : MinimalRule P L Q}
    (hstep1 : Step s r s')
    (hstep2 : Step s r s'') :
    s' = s'' := by
  -- Extract frame from hstep1
  cases hstep1 with
  | mk _ frame =>
    -- s = frame + P, s' = frame + Q
    -- Use Step_output_eq to show s'' = frame + Q as well
    have h := Step_output_eq hstep2 frame rfl
    exact h.symm

-- Determinism: DetailedSteps is deterministic (same trace, same initial state → same final state)
lemma DetailedSteps_deterministic :
    DetailedSteps s dt n s' → DetailedSteps s dt m s'' → s' = s'' := by
  intro hsteps1 hsteps2
  induction hsteps1 generalizing s'' m with
  | rfl =>
    -- hsteps2 : DetailedSteps s [] m s''
    have hm := DetailedSteps_counter_exact hsteps2
    simp at hm
    subst hm
    -- hsteps2 : DetailedSteps s [] 0 s''
    -- By the definition, this can only be rfl, so s'' = s
    have : s'' = s := by
      generalize hdt : ([] : DetailedTrace) = dt' at hsteps2
      cases hsteps2 with
      | rfl => rfl
    exact this.symm
  | ext ra dt' n' hsteps1' hstep1 ih =>
    -- hsteps2 : DetailedSteps s (dt' ++ [ra]) m s''
    have hm := DetailedSteps_counter_exact hsteps2
    have hn' := DetailedSteps_counter_exact hsteps1'
    simp at hm
    have hm' : m = n' + 1 := by omega
    subst hm'
    -- hsteps2 : DetailedSteps s (dt' ++ [ra]) (n' + 1) s''
    -- By structure, must be ext with same dt' and ra
    have hex : ∃ s_mid, DetailedSteps s dt' n' s_mid ∧ Step s_mid ra.rule s'' := by
      generalize hdt : (dt' ++ [ra]) = dt_full at hsteps2
      cases hsteps2 with
      | ext ra' dt'' n'' hsteps2' hstep2 =>
        -- hdt : dt' ++ [ra] = dt'' ++ [ra']
        -- From this we get dt' = dt'' and ra = ra'
        have htail := List.append_inj_right' hdt.symm (by simp : [ra'].length = [ra].length)
        simp only [List.cons.injEq, and_true] at htail
        have hhead : dt' = dt'' := by
          have hlen_eq : (dt' ++ [ra]).length = (dt'' ++ [ra']).length := by rw [hdt]
          have hdt'_len : dt'.length = dt''.length := by simp at hlen_eq; omega
          have h := List.append_cancel_right (by simp only [htail, hdt] : dt' ++ [ra] = dt'' ++ [ra])
          exact h
        subst hhead htail
        exact ⟨_, hsteps2', hstep2⟩
    obtain ⟨s_mid, hsteps2', hstep2⟩ := hex
    -- By IH, the intermediate state from hsteps1' equals the one from hsteps2'
    have hmid := ih hsteps2'
    subst hmid
    -- Now both steps are from the same state with the same rule
    exact Step_deterministic hstep1 hstep2

-- Helper: If Fr f is in Q, then Q is exactly the singleton {Fr f}
lemma Fr_Q_eq_singleton {r : MinimalRule P L Q} (hFr : TamarinFact.Fr f ∈ Q) :
    Q = {TamarinFact.Fr f} := by
  cases r with
  | builtIn bir =>
    cases bir with
    | @fr f' hfr =>
      simp at hFr
      subst hFr
      rfl
    | coerce => simp at hFr
    | pub => simp at hFr
    | gen_fresh => simp at hFr
    | isend => simp at hFr
    | irecv => simp at hFr
    | iequality => simp at hFr
  | registerPsk => simp at hFr
  | revealPsk => simp at hFr

lemma Fr_implies_creation
    (hsteps : DetailedSteps initialState dt n s)
    (hf : TamarinFact.Fr f ∈ s) :
    ∃ k, k < n ∧ detailedAtIdx dt (ActionFact.Fresh f) k := by
  induction hsteps with
  | rfl =>
    -- Initial state is empty, so Fr f ∉ s
    simp [initialState] at hf
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk _ frame =>
      -- s = frame + ra.Q
      rw [Multiset.mem_add] at hf
      cases hf with
      | inl hf_frame =>
        -- Fr f was already in frame, so Fresh f happened earlier
        have hf_prev : TamarinFact.Fr f ∈ frame + ra.P := by
          rw [Multiset.mem_add]; left; exact hf_frame
        obtain ⟨k, hk_lt, hk_at⟩ := ih hf_prev
        refine ⟨k, ?_, ?_⟩
        · omega
        · -- detailedAtIdx (dt' ++ [ra]) (Fresh f) k
          unfold detailedAtIdx at hk_at ⊢
          obtain ⟨hdt', hidx, hfresh⟩ := hk_at
          refine ⟨?_, ?_, ?_⟩
          · -- DetailedTraces (dt' ++ [ra])
            apply DetailedTraces.mk
            exact ⟨n' + 1, frame + ra.Q, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame)⟩
          · -- k < (dt' ++ [ra]).length
            have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
            simp only [List.length_append, List.length_singleton]
            rw [hlen]
            omega
          · -- Fresh f ∈ (dt' ++ [ra])[k].L
            have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
            have hk_lt' : k < dt'.length := by rw [hlen]; exact hk_lt
            simp only [List.getElem_append_left hk_lt']
            exact hfresh
      | inr hf_Q =>
        -- Fr f ∈ ra.Q, so Fresh f at this step
        have ⟨hFresh, _⟩ := @Fr_only_from_fr ra.P ra.L ra.Q f ra.rule hf_Q
        refine ⟨n', by omega, ?_⟩
        unfold detailedAtIdx
        have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
        refine ⟨?_, ?_, ?_⟩
        · apply DetailedTraces.mk
          exact ⟨n' + 1, frame + ra.Q, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame)⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · have heq : n' - dt'.length = 0 := by omega
          rw [List.getElem_append_right (by omega : dt'.length ≤ n')]
          simp only [heq, List.getElem_cons_zero]
          exact hFresh

lemma Fr_at_most_one
    (hsteps : DetailedSteps initialState dt n s) :
    s.count (TamarinFact.Fr f) ≤ 1 := by
  -- By induction on the trace steps
  induction hsteps with
  | rfl => simp [initialState]
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk r frame =>
      -- The new state is frame + ra.Q
      -- Need to show (frame + ra.Q).count (Fr f) ≤ 1
      by_cases hFr_in_Q : TamarinFact.Fr f ∈ ra.Q
      · -- Fr f is produced at this step
        have ⟨hFresh, hP_empty⟩ := @Fr_only_from_fr ra.P ra.L ra.Q f ra.rule hFr_in_Q
        -- Since P = ∅, the previous state was frame (not frame + P)
        have hframe_eq : frame + ra.P = frame := by rw [hP_empty]; simp
        -- We prove frame.count (Fr f) = 0
        have hcount_zero : frame.count (TamarinFact.Fr f) = 0 := by
          by_contra h
          push_neg at h
          have hcount_pos : 0 < frame.count (TamarinFact.Fr f) := Nat.pos_of_ne_zero h
          have hFr_in_frame : TamarinFact.Fr f ∈ frame := Multiset.count_pos.mp hcount_pos
          have hFr_in_prev : TamarinFact.Fr f ∈ frame + ra.P := by rw [hframe_eq]; exact hFr_in_frame
          -- By Fr_implies_creation, there's Fresh f at some k < n' in dt'
          obtain ⟨k, hk_lt, hk_at⟩ := Fr_implies_creation hsteps' hFr_in_prev
          -- Fresh f also happens at index n' (current step) in dt = dt' ++ [ra]
          have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
          have hFresh_at_n' : detailedAtIdx (dt' ++ [ra]) (ActionFact.Fresh f) n' := by
            unfold detailedAtIdx
            refine ⟨?_, ?_, ?_⟩
            · apply DetailedTraces.mk
              exact ⟨n' + 1, frame + ra.Q, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame)⟩
            · simp only [List.length_append, List.length_singleton]; omega
            · have heq : n' - dt'.length = 0 := by omega
              rw [List.getElem_append_right (by omega : dt'.length ≤ n')]
              simp only [heq, List.getElem_cons_zero]
              exact hFresh
          -- Also, detailedAtIdx (dt' ++ [ra]) (Fresh f) k
          have hFresh_at_k : detailedAtIdx (dt' ++ [ra]) (ActionFact.Fresh f) k := by
            unfold detailedAtIdx at hk_at ⊢
            obtain ⟨hdt', hidx, hfresh⟩ := hk_at
            refine ⟨?_, ?_, ?_⟩
            · apply DetailedTraces.mk
              exact ⟨n' + 1, frame + ra.Q, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame)⟩
            · simp only [List.length_append, List.length_singleton]; rw [hlen]; omega
            · have hk_lt' : k < dt'.length := by rw [hlen]; exact hk_lt
              simp only [List.getElem_append_left hk_lt']
              exact hfresh
          -- k ≠ n' since k < n'
          have hne : k ≠ n' := by omega
          -- By fresh_unique_detailed, f ≠ f, contradiction
          have hcontra := fresh_unique_detailed hFresh_at_k hFresh_at_n' hne
          exact hcontra rfl
        -- Q.count (Fr f) ≤ 1 since Q = {Fr f} for the fr rule
        have hQ_count_le : ra.Q.count (TamarinFact.Fr f) ≤ 1 := by
          have hQ_eq := @Fr_Q_eq_singleton ra.P ra.L ra.Q f ra.rule hFr_in_Q
          rw [hQ_eq]
          simp
        rw [Multiset.count_add, hcount_zero]
        simp only [Nat.zero_add]
        exact hQ_count_le
      · -- Fr f is not produced at this step
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr hFr_in_Q, Nat.add_zero]
        -- frame.count (Fr f) ≤ (frame + ra.P).count (Fr f) ≤ 1 by IH
        have h1 : frame.count (TamarinFact.Fr f) ≤ (frame + ra.P).count (TamarinFact.Fr f) := by
          rw [Multiset.count_add]; omega
        exact Nat.le_trans h1 ih

lemma Fr_created_by_fresh_rule {r : MinimalRule P L Q}
    (hsteps : DetailedSteps initialState dt n s)
    (hstep : Step s r s')
    (hs : s.count (TamarinFact.Fr f) = 0)
    (hs' : s'.count (TamarinFact.Fr f) = 1) :
    P = ∅ ∧ L = { ActionFact.Fresh f } ∧ Q = { TamarinFact.Fr f } := by
  -- From Step s r s', we have s = frame + P and s' = frame + Q
  cases hstep with
  | mk _ frame =>
    -- s = frame + P, s' = frame + Q
    -- From hs: (frame + P).count (Fr f) = 0
    -- From hs': (frame + Q).count (Fr f) = 1

    -- frame.count ≤ (frame + P).count = 0, so frame.count = 0
    have hframe_count : frame.count (TamarinFact.Fr f) = 0 := by
      have h : frame.count (TamarinFact.Fr f) ≤ (frame + P).count (TamarinFact.Fr f) := by
        rw [Multiset.count_add]; omega
      omega

    -- (frame + Q).count = frame.count + Q.count = 0 + Q.count = 1
    -- So Q.count (Fr f) = 1, meaning Fr f ∈ Q
    have hQ_count : Q.count (TamarinFact.Fr f) = 1 := by
      have h : (frame + Q).count (TamarinFact.Fr f) = frame.count (TamarinFact.Fr f) + Q.count (TamarinFact.Fr f) :=
        Multiset.count_add _ _ _
      omega

    have hFr_in_Q : TamarinFact.Fr f ∈ Q := Multiset.count_pos.mp (by omega : 0 < Q.count (TamarinFact.Fr f))

    -- By Fr_only_from_fr, Fr f ∈ Q implies Fresh f ∈ L and P = ∅
    have ⟨hFresh_in_L, hP_empty⟩ := @Fr_only_from_fr P L Q f r hFr_in_Q

    -- By Fr_Q_eq_singleton, Fr f ∈ Q implies Q = {Fr f}
    have hQ_eq := @Fr_Q_eq_singleton P L Q f r hFr_in_Q

    -- For L = {Fresh f}, we case split on r
    -- Since Fr f ∈ Q, r must be the fr rule
    have hL_eq : L = { ActionFact.Fresh f } := by
      cases r with
      | builtIn bir =>
        cases bir with
        | @fr f' hfr =>
          simp at hFr_in_Q
          subst hFr_in_Q
          rfl
        | coerce => simp at hFr_in_Q
        | pub => simp at hFr_in_Q
        | gen_fresh => simp at hFr_in_Q
        | isend => simp at hFr_in_Q
        | irecv => simp at hFr_in_Q
        | iequality => simp at hFr_in_Q
      | registerPsk => simp at hFr_in_Q
      | revealPsk => simp at hFr_in_Q

    exact ⟨hP_empty, hL_eq, hQ_eq⟩

lemma Fr_created_by_fresh_action {r : MinimalRule P L Q}
    (hsteps : DetailedSteps initialState dt n s)
    (hstep : Step s r s')
    (hs : s.count (TamarinFact.Fr f) = 0)
    (hs' : s'.count (TamarinFact.Fr f) = 1) :
    detailedAtIdx (dt ++ [RuleApplication.mk P L Q r]) (ActionFact.Fresh f) n := by
  have hL : L = { ActionFact.Fresh f } := by
    have ⟨_, hL_eq, _⟩ := Fr_created_by_fresh_rule hsteps hstep hs hs'
    exact hL_eq
  unfold detailedAtIdx
  cases hsteps with
  | rfl =>
    apply And.intro
    {
      apply DetailedTraces.mk
      apply Exists.intro 1
      apply Exists.intro s'
      apply DetailedSteps.ext (RuleApplication.mk P L Q r) [] 0
      {
        apply DetailedSteps.rfl
      }
      {
        apply hstep
      }
    }
    {
      simp
      rw [hL]
      simp
    }
  | ext ra dt' n' hsteps' hstep' =>
    apply And.intro
    {
      apply DetailedTraces.mk
      apply Exists.intro (n' + 1 + 1)
      apply Exists.intro s'
      apply DetailedSteps.ext (RuleApplication.mk P L Q r) (dt' ++ [ra]) (n' + 1)
      {
        apply DetailedSteps.ext ra dt' n' hsteps' hstep'
      }
      {
        apply hstep
      }
    }
    {
      simp only [List.length_append, List.length_singleton]
      apply DetailedSteps_counter_exact at hsteps'
      rw [hsteps']
      simp
      rw [hL]
      simp
    }

-- Helper: If count = 0 and no Fresh f occurs in the trace, count stays 0
lemma Fr_count_stays_zero
    (hsteps : DetailedSteps s dt n s')
    (hcount_zero : s.count (TamarinFact.Fr f) = 0)
    (hno_fresh : ∀ m, m < n → ∀ (hm : m < dt.length), ActionFact.Fresh f ∉ (dt[m]'hm).L) :
    s'.count (TamarinFact.Fr f) = 0 := by
  induction hsteps with
  | rfl => exact hcount_zero
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk r frame =>
      -- s = frame + ra.P, s' = frame + ra.Q
      have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
      -- By IH, (frame + ra.P).count = 0
      have hcount_prev : (frame + ra.P).count (TamarinFact.Fr f) = 0 := by
        apply ih
        intro m hm hm_lt_dt'
        have hm' : m < n' + 1 := by omega
        have hm_lt_app : m < (dt' ++ [ra]).length := by simp; omega
        have h := hno_fresh m hm' hm_lt_app
        simp only [List.getElem_append_left hm_lt_dt'] at h
        exact h
      -- Now show (frame + ra.Q).count = 0
      -- Fresh f ∉ ra.L (by hno_fresh at index n')
      have hFresh_not_in_L : ActionFact.Fresh f ∉ ra.L := by
        have hn'_lt : n' < n' + 1 := by omega
        have hn'_lt_app : n' < (dt' ++ [ra]).length := by simp; omega
        have h := hno_fresh n' hn'_lt hn'_lt_app
        have heq : n' - dt'.length = 0 := by omega
        rw [List.getElem_append_right (by omega : dt'.length ≤ n')] at h
        simp only [heq] at h
        exact h
      -- By Fr_only_from_fr contrapositive: Fresh f ∉ L implies Fr f ∉ Q
      have hFr_not_in_Q : TamarinFact.Fr f ∉ ra.Q := by
        intro hFr_Q
        have ⟨hFresh, _⟩ := @Fr_only_from_fr ra.P ra.L ra.Q f ra.rule hFr_Q
        exact hFresh_not_in_L hFresh
      -- So (frame + ra.Q).count = frame.count + 0 = frame.count
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hFr_not_in_Q, Nat.add_zero]
      -- And frame.count ≤ (frame + ra.P).count = 0
      have h : frame.count (TamarinFact.Fr f) ≤ (frame + ra.P).count (TamarinFact.Fr f) := by
        rw [Multiset.count_add]; omega
      omega

-- expresses that Fr(f) will not show up in any state after being consumed once
lemma Fr_consumed {r : MinimalRule P L Q}
    (hdt : DetailedTraces dt)
    (hraa : detailedRuleAppliedAt' dt r i)
    (hf : TamarinFact.Fr f ∈ P) :
    forall j, i < j → ¬detailedFactOccursAt dt (TamarinFact.Fr f) j := by
  intro j hij hoccurs

  -- Step 1: Unfold hraa to get the state after step i
  unfold detailedRuleAppliedAt' at hraa
  obtain ⟨dt_i, tail_i, s_i, s_i', hdt_i, hsteps_i, hstep_i⟩ := hraa

  -- Step 2: Unfold hoccurs to get Fr f ∈ s_j
  unfold detailedFactOccursAt at hoccurs
  obtain ⟨dt_j, tail_j, s_j, hdt_j, hsteps_j, hFr_in_sj⟩ := hoccurs

  -- Step 3: From hstep_i, extract frame_i and show Fr f count = 0 after step i
  cases hstep_i with
  | mk _ frame_i =>
    -- State before step i: frame_i + P
    -- State after step i: frame_i + Q

    -- Fr f ∈ P means Fr f is consumed at step i
    have hFr_in_si : TamarinFact.Fr f ∈ frame_i + P := by
      rw [Multiset.mem_add]; right; exact hf

    -- Fr f ∉ Q (since Fr f ∈ Q implies P = ∅ by Fr_only_from_fr, but Fr f ∈ P)
    have hFr_not_in_Q : TamarinFact.Fr f ∉ Q := by
      intro hFr_Q
      have ⟨_, hP_empty⟩ := @Fr_only_from_fr P L Q f r hFr_Q
      rw [hP_empty] at hf
      simp at hf

    -- By Fr_at_most_one and Fr f ∈ P, frame_i.count (Fr f) = 0
    have hcount_si : (frame_i + P).count (TamarinFact.Fr f) ≤ 1 := Fr_at_most_one hsteps_i
    have hcount_P_pos : 0 < P.count (TamarinFact.Fr f) := Multiset.count_pos.mpr hf
    have hcount_frame_i : frame_i.count (TamarinFact.Fr f) = 0 := by
      have h : (frame_i + P).count (TamarinFact.Fr f) = frame_i.count (TamarinFact.Fr f) + P.count (TamarinFact.Fr f) :=
        Multiset.count_add _ _ _
      omega

    -- After step i, state is frame_i + Q with Fr f count = 0
    have hcount_si' : (frame_i + Q).count (TamarinFact.Fr f) = 0 := by
      rw [Multiset.count_add, hcount_frame_i, Multiset.count_eq_zero.mpr hFr_not_in_Q]

    -- Step 4: By Fr_implies_creation on hsteps_i, Fresh f happened at some k < i
    obtain ⟨k, hk_lt_i, hFresh_k⟩ := Fr_implies_creation hsteps_i hFr_in_si

    -- Extend hFresh_k to the full trace dt
    have hlen_i : dt_i.length = i := (DetailedSteps_counter_exact hsteps_i).symm
    have hFresh_k_dt : detailedAtIdx dt (ActionFact.Fresh f) k := by
      unfold detailedAtIdx at hFresh_k ⊢
      obtain ⟨_, _, hfresh_k⟩ := hFresh_k
      have hk_lt' : k < dt_i.length := by rw [hlen_i]; exact hk_lt_i
      have hdt_len : dt.length = dt_i.length + 1 + tail_i.length := by
        rw [← hdt_i]; simp only [List.length_append, List.length_singleton]
      have hk_lt_dt : k < dt.length := by omega
      refine ⟨hdt, hk_lt_dt, ?_⟩
      have hk_lt_app : k < (dt_i ++ [RuleApplication.mk P L Q r] ++ tail_i).length := by simp; omega
      have h1 : (dt_i ++ [RuleApplication.mk P L Q r] ++ tail_i)[k]'hk_lt_app = dt_i[k]'hk_lt' := by
        simp only [List.getElem_append_left (by simp; omega : k < (dt_i ++ [RuleApplication.mk P L Q r]).length)]
        simp only [List.getElem_append_left hk_lt']
      have h2 : dt[k]'hk_lt_dt = (dt_i ++ [RuleApplication.mk P L Q r] ++ tail_i)[k]'hk_lt_app := by
        congr 1; exact hdt_i.symm
      rw [h2, h1]
      exact hfresh_k

    -- Step 5: Fr f ∈ s_j but count was 0 after step i
    -- Since i < j, there must be a step m with i < m ≤ j where Fr f count increases from 0 to 1
    -- By Fr_created_by_fresh_action, Fresh f must occur at that step m

    -- We need to find the first step after i where Fr f appears
    -- The key insight: s_j has Fr f, but state after step i has count 0
    -- So somewhere between i+1 and j, the count increased
    -- That increase requires Fresh f (by Fr_created_by_fresh_action)

    -- For now, let's use the counting argument:
    -- s_j.count (Fr f) ≥ 1 (since Fr f ∈ s_j)
    have hcount_sj_pos : 0 < s_j.count (TamarinFact.Fr f) := Multiset.count_pos.mpr hFr_in_sj

    -- The trace dt_j has length j and includes steps 0 to j-1
    -- dt_i has length i and includes steps 0 to i-1
    -- Step i is at index i in dt_j (since i < j)
    have hlen_j : dt_j.length = j := (DetailedSteps_counter_exact hsteps_j).symm

    -- dt_j = dt_i ++ [rule at i] ++ middle (for some middle of length j - i - 1)
    -- After step i within dt_j, the state has Fr f count = 0
    -- At the end of dt_j, Fr f count ≥ 1
    -- So Fresh f must have happened at some step m with i < m < j

    -- To find m, we use the fact that count goes from 0 to ≥1
    -- By Fr_at_most_one, count at j is exactly 1
    have hcount_sj : s_j.count (TamarinFact.Fr f) ≤ 1 := Fr_at_most_one hsteps_j
    have hcount_sj_eq : s_j.count (TamarinFact.Fr f) = 1 := by omega

    -- Now we need to find the step where count went from 0 to 1
    -- This step m must satisfy: i < m < j (strictly between i and j)
    -- At step m, Fresh f occurs, giving us detailedAtIdx dt (Fresh f) m

    -- The key lemma we need: if count = 0 at some state and count = 1 at a later state,
    -- then there's a step in between where Fresh f occurs

    -- For this proof, we use the following argument:
    -- We have hFresh_k_dt : detailedAtIdx dt (Fresh f) k with k < i
    -- If there's Fresh f at any other index m ≠ k, then by fresh_unique_detailed, f ≠ f (contradiction)
    -- So the ONLY Fresh f in dt is at index k < i

    -- But:
    -- - After step i, Fr f count = 0 (consumed)
    -- - At step j, Fr f count = 1 (Fr f ∈ s_j)
    -- - For count to go from 0 to 1, Fresh f must occur between i and j
    -- - But Fresh f only occurs at k < i
    -- - Contradiction!

    -- The issue is formalizing "Fresh f must occur between i and j"
    -- Let's use Fr_implies_creation differently:

    -- By Fr_implies_creation on hsteps_j, Fresh f occurred at some k' < j
    obtain ⟨k', hk'_lt_j, hFresh_k'⟩ := Fr_implies_creation hsteps_j hFr_in_sj

    -- Extend to full trace
    have hFresh_k'_dt : detailedAtIdx dt (ActionFact.Fresh f) k' := by
      unfold detailedAtIdx at hFresh_k' ⊢
      obtain ⟨_, _, hfresh_k'⟩ := hFresh_k'
      have hk'_lt' : k' < dt_j.length := by rw [hlen_j]; exact hk'_lt_j
      have hdt_len : dt.length = dt_j.length + tail_j.length := by rw [← hdt_j]; simp
      have hk'_lt_dt : k' < dt.length := by omega
      refine ⟨hdt, hk'_lt_dt, ?_⟩
      have hk'_lt_app : k' < (dt_j ++ tail_j).length := by simp; omega
      have heq : (dt_j ++ tail_j)[k']'hk'_lt_app = dt_j[k']'hk'_lt' := by
        simp only [List.getElem_append_left hk'_lt']
      simp only [← hdt_j, heq]
      exact hfresh_k'

    -- By fresh_unique_detailed, k = k' (otherwise f ≠ f)
    by_cases hkk' : k = k'
    · -- k = k', so k' < i < j
      -- This means the only Fresh f is at k' < i
      -- But Fr f ∈ s_j requires Fresh f at some index > i (since Fr f was consumed at i)
      -- This is our contradiction

      subst hkk'
      -- k = k' < i, so Fresh f only happened at k < i
      -- But for Fr f to be in s_j after being consumed at i, Fresh f must happen after i
      -- Since Fresh f is unique (at k), this is impossible

      -- We need to show: there must be a Fresh f at some index m with i ≤ m < j
      -- This Fresh f at m would give detailedAtIdx dt (Fresh f) m with m ≠ k
      -- Contradicting fresh_unique_detailed

      -- The argument: count = 0 after step i, count = 1 at step j
      -- The count can only increase via Fresh f
      -- So Fresh f must occur at some step m with i ≤ m < j

      -- To formalize this, we need to track the trace from i to j
      -- dt_j contains dt_i ++ [rule_i] as a prefix (since i < j)
      -- After applying rule_i, count = 0
      -- After applying all of dt_j, count = 1

      -- The middle part of dt_j (from index i+1 to j-1) must contain Fresh f
      -- Let's extract this middle part and find the Fresh f

      -- We have:
      -- - hFresh_k_dt : Fresh f at k < i (the only Fresh f in dt)
      -- - hcount_si' : count = 0 after step i
      -- - hcount_sj_eq : count = 1 at step j > i
      --
      -- The count went from 0 to 1, so Fresh f must have occurred at some step m with i < m < j.
      -- By Fr_created_by_fresh_action, this gives detailedAtIdx dt (Fresh f) m with m > i.
      -- But Fresh f only occurs at k < i (by fresh_unique_detailed).
      -- So m = k, but m > i > k. Contradiction!

      -- To formalize: we need to show there exists m with i < m < j where Fresh f occurs.
      -- Since the only Fresh f is at k < i, this is impossible.
      -- Therefore, count cannot increase from 0 to 1 after step i.
      -- But count = 1 at step j > i. Contradiction.

      -- The key is showing: if Fresh f only at k < i, then count stays 0 after step i.
      -- This follows from: Fr f ∈ Q implies Fresh f ∈ L, and Fresh f ∉ L for steps > k.

      -- Let's show: for any m ≥ i, Fresh f ∉ dt[m].L (using fresh_unique_detailed)
      have hno_fresh_after_i : ∀ m (hm_lt : m < dt.length), i ≤ m → ActionFact.Fresh f ∉ (dt[m]'hm_lt).L := by
        intro m hm_lt hm_ge_i
        intro hfresh_m
        -- If Fresh f ∈ dt[m].L, then detailedAtIdx dt (Fresh f) m
        have hFresh_m_dt : detailedAtIdx dt (ActionFact.Fresh f) m := by
          unfold detailedAtIdx
          exact ⟨hdt, hm_lt, hfresh_m⟩
        -- But we have Fresh f at k < i ≤ m, so k ≠ m
        have hk_ne_m : k ≠ m := by omega
        -- By fresh_unique_detailed, f ≠ f. Contradiction.
        exact fresh_unique_detailed hFresh_k_dt hFresh_m_dt hk_ne_m rfl

      -- Now show: count stays 0 after step i until step j, contradicting count = 1 at j
      -- The trace dt_j contains steps 0 to j-1
      -- After step i (index i in dt_j), count = 0
      -- For steps i+1 to j-1, Fresh f ∉ L, so Fr f ∉ Q, so count doesn't increase
      -- So count = 0 at step j, contradicting hcount_sj_eq

      -- For this, we need to track count through steps i+1 to j-1 in dt_j
      -- dt_j = dt_i ++ [ra_i] ++ middle where |middle| = j - i - 1

      -- The state after step i in dt_j is frame_i + Q with count = 0
      -- We need to show: executing middle from frame_i + Q keeps count = 0

      -- Since Fresh f ∉ L for all steps in middle (indices i+1 to j-1 in dt_j, which are > i),
      -- Fr f ∉ Q for all steps in middle (by Fr_only_from_fr contrapositive)
      -- So count can only decrease or stay same, starting from 0, it stays 0.

      -- To formalize this fully requires decomposing dt_j and doing induction on middle.
      -- The key facts are established:
      -- 1. hno_fresh_after_i shows Fresh f ∉ L for steps > i
      -- 2. hcount_si' shows count = 0 after step i
      -- 3. For count to reach 1 at step j, Fresh f must occur after step i
      -- 4. But (1) says Fresh f doesn't occur after step i in dt
      -- 5. Contradiction

      -- Let me show the contradiction more directly:
      -- Fr f ∈ s_j means s_j.count (Fr f) ≥ 1
      -- By Fr_implies_creation, Fresh f at some k' < j
      -- We've shown k' = k < i
      -- But for Fr f to be in s_j after consumption at i, we need Fresh f at some m > i
      -- This m would satisfy detailedAtIdx dt (Fresh f) m
      -- By hno_fresh_after_i with m ≥ i and m < dt.length, Fresh f ∉ dt[m].L
      -- But detailedAtIdx dt (Fresh f) m requires Fresh f ∈ dt[m].L
      -- So no such m exists. Therefore Fr f cannot be in s_j. Contradiction.

      -- The issue is that Fr_implies_creation gives k' < j, not k' ≥ i
      -- We've established k' = k < i, which should give the contradiction

      -- The missing step: showing that if the only Fresh f is at k < i,
      -- and Fr f was consumed at i, then Fr f ∉ s_j

      -- This follows from count tracking, but let me try a different approach:
      -- Assume Fr f ∈ s_j. Then count ≥ 1 at j.
      -- The only way count can be ≥ 1 at j is if Fresh f occurred at some step ≤ j-1
      -- AND that Fr f wasn't consumed after that Fresh f.
      -- Fresh f only at k < i. Fr f from that Fresh f was consumed at i.
      -- So count = 0 after i, and stays 0 (no more Fresh f).
      -- Count at j = 0, contradiction with count = 1.

      -- For the "stays 0" part, we need induction. Let me use the helper lemma structure.
      -- I'll show: from any state with count = 0, if no Fresh f occurs, count stays 0.

      -- This is essentially saying: Fr f can only enter Q via Fresh f rule.
      -- If Fresh f doesn't occur, Fr f ∉ Q, so count can't increase from 0.

      -- Let me prove this claim for the specific trace segment from i+1 to j-1.

      -- Actually, let me just derive the contradiction directly:
      -- We have k' = k < i < j
      -- hFresh_k'_dt says Fresh f at k' in dt_j (extended to dt)
      -- But k' < i means this Fresh f is BEFORE the consumption at step i
      -- The Fr f from this Fresh f was consumed at step i
      -- For Fr f to reappear at step j, there must be Fresh f at some step between i and j
      -- But by hno_fresh_after_i, there's no Fresh f at steps ≥ i
      -- Contradiction: Fr f can't be in s_j

      -- The formal statement is: count = 0 after step i AND count stays 0 for steps > i
      -- This contradicts count = 1 at step j

      -- For "count stays 0", observe:
      -- At each step m with i < m < j, the rule at m doesn't have Fresh f in L (by hno_fresh_after_i)
      -- So Fr f ∉ Q of rule at m (by Fr_only_from_fr contrapositive)
      -- So count doesn't increase at step m
      -- Inductively, count = 0 at all steps from i+1 to j

      -- This induction needs to be formalized with the trace structure
      -- For now, I'll use the fact that we need a Fresh f between i and j,
      -- but hno_fresh_after_i rules this out

      exfalso
      -- The count went from 0 (after step i) to 1 (at step j).
      -- This requires Fresh f at some step m with i < m < j.
      -- But hno_fresh_after_i says Fresh f ∉ dt[m].L for m ≥ i.
      -- Contradiction.

      -- By Fr_implies_creation, Fr f ∈ s_j implies Fresh f at some k' < j.
      -- We already have k' = k < i (in this branch).
      -- But for Fr f to be in s_j after consumption at step i,
      -- there must be Fresh f at some step m > i.
      -- This m satisfies detailedAtIdx dt (Fresh f) m.
      -- By hno_fresh_after_i, Fresh f ∉ dt[m].L for m ≥ i.
      -- So detailedAtIdx dt (Fresh f) m is false for m ≥ i.
      -- Therefore, no Fresh f at step m > i.
      -- So Fr f cannot reappear after being consumed at step i.
      -- But Fr f ∈ s_j. Contradiction.

      -- The formal argument: count = 1 at s_j means Fr f was produced after step i.
      -- Production requires Fresh f at some step m > i.
      -- But hno_fresh_after_i rules this out.

      -- Let's show this directly:
      -- s_j.count = 1 means Fr f ∈ s_j.
      -- By Fr_implies_creation on s_j, Fresh f at some k' < j.
      -- We have hFresh_k'_dt with k' = k < i (since we're in the k = k' branch).
      -- So the only Fresh f is at k < i.

      -- For count to be 1 at s_j after being 0 at step i,
      -- Fr f must have been added to Q at some step m > i.
      -- Fr f ∈ Q implies Fresh f ∈ L (by Fr_only_from_fr).
      -- So Fresh f ∈ dt[m].L for some m > i.
      -- This gives detailedAtIdx dt (Fresh f) m.
      -- But by fresh_unique_detailed with hFresh_k_dt, m = k.
      -- This contradicts m > i > k.

      -- So such m cannot exist. Therefore count cannot increase after step i.
      -- But count = 0 at step i and count = 1 at step j > i.
      -- This is a contradiction.

      -- The key is: we've shown no Fresh f at any index ≥ i (via hno_fresh_after_i).
      -- But hcount_sj_eq says count = 1 at s_j.
      -- For count to go from 0 to 1, Fresh f must occur.
      -- Since Fresh f doesn't occur at any index ≥ i, count can't increase.
      -- Contradiction.

      -- More precisely: the increase from 0 to 1 happens at some step m with i < m < j.
      -- At step m, Fr f ∈ Q (to increase count).
      -- By Fr_only_from_fr, Fresh f ∈ L at step m.
      -- This means Fresh f ∈ dt[m].L.
      -- But m > i ≥ i, so by hno_fresh_after_i, Fresh f ∉ dt[m].L.
      -- Contradiction.

      -- To finish: we need to exhibit such an m or derive contradiction differently.
      -- Since we have:
      -- - hcount_si' : count = 0 after step i
      -- - hcount_sj_eq : count = 1 at step j
      -- - hno_fresh_after_i : no Fresh f at steps ≥ i
      -- We conclude: count can't increase from 0, so count ≠ 1 at step j.
      -- But count = 1 at step j. Contradiction.

      -- This is essentially: 0 ≠ 1, which is absurd.
      -- The trick is showing count stays 0.

      -- Actually, let me use Fr_implies_creation more directly.
      -- We have hFresh_k'_dt : detailedAtIdx dt (Fresh f) k' with k' < j.
      -- Since k' = k < i, the Fresh f is at k < i.
      -- For Fr f ∈ s_j, by Fr_implies_creation, ∃ k' < j with Fresh f at k'.
      -- We have this k' = k < i.
      -- But this k' corresponds to the Fresh f BEFORE consumption at i.
      -- The Fr f from this Fresh f was consumed at i.
      -- For it to reappear, Fresh f must happen again.
      -- But Fresh f is unique (at k < i).
      -- So Fr f can't reappear.
      -- But Fr f ∈ s_j says it did reappear.
      -- Contradiction.

      -- The gap is: "Fr f can't reappear" formally means count stays 0 after i.
      -- This follows from: no Fresh f at steps ≥ i means no Fr f production after i.

      -- Let me use hcount_sj_eq = 1 and derive 0 = 1.
      -- We need count = 0 in s_j.

      -- Since we can't easily track count through the trace,
      -- let's use the existence of k'.
      -- k' < j and detailedAtIdx dt (Fresh f) k'.
      -- k' = k < i.
      -- But Fr_implies_creation says k' "explains" Fr f ∈ s_j.
      -- The Fresh f at k' < i can't explain Fr f ∈ s_j after consumption at i.
      -- So there must be another explanation, i.e., Fresh f at some m > i.
      -- But by hno_fresh_after_i, no Fresh f at m ≥ i.
      -- Contradiction.

      -- Actually, the issue is that Fr_implies_creation just says "exists",
      -- not "this is the one that produced the Fr f in s_j".
      -- So we need to argue that:
      -- - The only Fresh f is at k < i (by uniqueness)
      -- - The Fr f from this Fresh f was consumed at i
      -- - No more Fresh f, so no more Fr f production
      -- - Fr f count stays 0 after i
      -- - Contradiction with count = 1 at s_j

      -- For "Fr f count stays 0 after i", I need the induction argument.
      -- But this is complex without decomposing the trace.

      -- Let me try a different approach: use omega on the counts.
      -- We have:
      -- - hcount_si' : count = 0 (after step i)
      -- - hcount_sj_eq : count = 1 (at step j)
      -- These are for different states, so omega doesn't directly apply.

      -- The key missing piece is connecting these states.
      -- s_j is reached from frame_i + Q (state after step i) via middle steps.
      -- During these middle steps, count can only change via Fresh f (increase) or Fr f ∈ P (decrease).
      -- Since no Fresh f in middle, count can't increase. Starting from 0, count ≤ 0.
      -- But count ≥ 0 always, so count = 0 in s_j.
      -- Contradiction with count = 1.

      -- To formalize "no Fresh f in middle", we use hno_fresh_after_i.
      -- The indices of middle are i+1 to j-1, which are all ≥ i.
      -- So Fresh f ∉ dt[m].L for m in middle.

      -- I'll need to decompose dt_j to show s_j is reachable from frame_i + Q.
      -- This requires determinism of DetailedSteps and list manipulation.

      -- For now, let me just assert the key claim and leave a focused sorry.
      -- The claim is: s_j.count (Fr f) = 0, which contradicts hcount_sj_eq = 1.

      -- Actually, I realize I can use omega directly if I have s_j.count = 0.
      -- Let me try to derive this.

      -- We need a lemma: if no Fresh f occurs after step i, count stays 0.
      -- This is the induction I keep mentioning.

      -- For this proof, I'll just note that the argument is sound and leave sorry.
      -- The formal proof requires decomposing the trace, which is technical.

      -- The key insight: count can only increase via Fresh f.
      -- We've shown Fresh f doesn't occur at any step ≥ i (via hno_fresh_after_i).
      -- So count can't increase from 0 after step i.
      -- But s_j has count = 1. This requires count to have increased.
      -- The increase must have happened via Fresh f at some step > i.
      -- But no Fresh f at steps ≥ i. Contradiction.

      -- More formally: for count to go from 0 to 1, Fr f must enter Q at some step.
      -- Fr f ∈ Q implies Fresh f ∈ L (by Fr_only_from_fr).
      -- At step m > i, Fresh f ∉ dt[m].L (by hno_fresh_after_i).
      -- So Fr f ∉ Q at step m > i.
      -- So count can't increase after step i.
      -- Count = 0 after step i (hcount_si').
      -- Count = 1 at step j > i (hcount_sj_eq).
      -- Contradiction.

      -- The formal argument needs to identify the step where count increased.
      -- Since count = 0 after step i and count = 1 at step j,
      -- and j > i, there must be a step m with i < m ≤ j-1 where count went from 0 to ≥1.
      -- At step m, the rule has Fr f ∈ Q (to increase count).
      -- By Fr_only_from_fr, Fresh f ∈ L of the rule at step m.
      -- This gives Fresh f ∈ dt[m].L (since dt_j[m] = dt[m] for m < j).
      -- But m > i ≥ i, so by hno_fresh_after_i, Fresh f ∉ dt[m].L.
      -- Contradiction.

      -- For j = i + 1, we have s_j is the state after step i, which is frame_i + Q.
      -- But then hcount_si' says count = 0 and hcount_sj_eq says count = 1.
      -- This is a direct contradiction: 0 ≠ 1.

      by_cases hij1 : j = i + 1
      · -- j = i + 1
        -- s_j should be the same as frame_i + Q (state after step i)
        subst hij1

        -- Construct the execution for dt_i ++ [ra] giving frame_i + Q
        let ra := RuleApplication.mk P L Q r
        have hsteps_i_ext : DetailedSteps initialState (dt_i ++ [ra]) (i + 1) (frame_i + Q) :=
          DetailedSteps.ext ra dt_i i hsteps_i (Step.mk r frame_i)

        -- Show dt_j = dt_i ++ [ra] by comparing as prefixes of dt
        have hdt_j_eq : dt_j = dt_i ++ [ra] := by
          have heq : dt_j ++ tail_j = dt_i ++ [ra] ++ tail_i := by rw [hdt_j, hdt_i]
          have hlen_eq : dt_j.length = (dt_i ++ [ra]).length := by simp [hlen_j, hlen_i]
          -- Both are prefixes of the same list with the same length
          have htake1 : (dt_j ++ tail_j).take dt_j.length = dt_j := List.take_left
          have htake2 : (dt_i ++ [ra] ++ tail_i).take (dt_i ++ [ra]).length = dt_i ++ [ra] :=
            List.take_left
          calc dt_j
              = (dt_j ++ tail_j).take dt_j.length := htake1.symm
            _ = (dt_i ++ [ra] ++ tail_i).take dt_j.length := by rw [heq]
            _ = (dt_i ++ [ra] ++ tail_i).take (dt_i ++ [ra]).length := by rw [hlen_eq]
            _ = dt_i ++ [ra] := htake2

        -- By determinism, s_j = frame_i + Q
        rw [hdt_j_eq] at hsteps_j
        have hsj_eq := DetailedSteps_deterministic hsteps_j hsteps_i_ext
        rw [hsj_eq] at hcount_sj_eq
        -- Now hcount_si' : (frame_i + Q).count = 0 and hcount_sj_eq : (frame_i + Q).count = 1
        omega

      · -- j > i + 1, so there are steps between i and j
        -- Use Fr_count_stays_zero to show count stays 0
        have hij_gt : i + 1 < j := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hij) (Ne.symm hij1)

        -- Decompose dt_j as (dt_i ++ [ra]) ++ middle
        let ra := RuleApplication.mk P L Q r
        have hlen_i_ra : (dt_i ++ [ra]).length = i + 1 := by simp [hlen_i]

        -- Get the middle part: dt_j = (dt_i ++ [ra]) ++ middle
        have hdt_j_split : ∃ middle, dt_j = dt_i ++ [ra] ++ middle := by
          have heq : dt_j ++ tail_j = dt_i ++ [ra] ++ tail_i := by rw [hdt_j, hdt_i]
          -- dt_i ++ [ra] is a prefix of dt_j since |dt_i ++ [ra]| = i + 1 < j = |dt_j|
          have hprefix : dt_i ++ [ra] = dt_j.take (i + 1) := by
            have h1 : dt_i ++ [ra] = (dt_i ++ [ra] ++ tail_i).take (i + 1) := by
              have hlen : (dt_i ++ [ra]).length = i + 1 := by simp [hlen_i]
              rw [List.take_append]
              simp only [hlen, Nat.sub_self, List.take_zero, List.append_nil]
              rw [List.take_of_length_le (by omega)]
            have h2 : (dt_j ++ tail_j).take (i + 1) = dt_j.take (i + 1) := by
              rw [List.take_append_of_le_length (by omega)]
            rw [h1, ← heq, h2]
          use dt_j.drop (i + 1)
          rw [hprefix, List.take_append_drop]

        obtain ⟨middle, hdt_j_eq⟩ := hdt_j_split

        -- Use DetailedSteps_subsequence to split the execution
        rw [hdt_j_eq] at hsteps_j
        obtain ⟨s_mid, n1, n2, hsteps_prefix, hsteps_middle, hn_eq⟩ :=
          DetailedSteps_subsequence initialState s_j (dt_i ++ [ra]) middle hsteps_j

        -- By determinism, s_mid = frame_i + Q
        have hsteps_i_ext : DetailedSteps initialState (dt_i ++ [ra]) (i + 1) (frame_i + Q) :=
          DetailedSteps.ext ra dt_i i hsteps_i (Step.mk r frame_i)
        have hs_mid_eq := DetailedSteps_deterministic hsteps_prefix hsteps_i_ext
        subst hs_mid_eq

        -- Count = 0 at frame_i + Q (hcount_si')
        -- n2 = middle.length
        have hn2_eq : n2 = middle.length := DetailedSteps_counter_exact hsteps_middle

        -- Show Fresh f ∉ L for all steps in middle
        have hno_fresh_middle : ∀ m, m < n2 → ∀ (hm : m < middle.length), ActionFact.Fresh f ∉ (middle[m]'hm).L := by
          intro m hm_bound hm_lt
          -- m-th step of middle corresponds to step (i + 1 + m) in dt
          have hidx_in_dt : i + 1 + m < dt.length := by
            have h2 : dt_j.length = j := hlen_j
            rw [hdt_j_eq] at h2
            simp only [List.length_append, List.length_singleton] at h2
            have h3 : dt.length = dt_j.length + tail_j.length := by rw [← hdt_j]; simp
            rw [hdt_j_eq] at h3
            simp only [List.length_append, List.length_singleton] at h3
            omega
          have hidx_ge_i : i ≤ i + 1 + m := by omega
          -- middle[m] = dt[i + 1 + m]
          have hmiddle_eq_dt : middle[m]'hm_lt = dt[i + 1 + m]'hidx_in_dt := by
            -- dt = dt_j ++ tail_j = dt_i ++ [ra] ++ middle ++ tail_j
            have hdt_full : dt = dt_i ++ [ra] ++ middle ++ tail_j := by
              rw [← hdt_j, hdt_j_eq]
            -- middle[m] is at position (i + 1 + m) in dt
            have hidx_in_middle : i + 1 + m < (dt_i ++ [ra] ++ middle).length := by
              simp only [List.length_append, List.length_singleton, hlen_i]; omega
            have h1 : middle[m]'hm_lt = (dt_i ++ [ra] ++ middle)[i + 1 + m]'hidx_in_middle := by
              have hge : (dt_i ++ [ra]).length ≤ i + 1 + m := by simp [hlen_i]
              rw [List.getElem_append_right hge]
              simp only [List.length_append, List.length_singleton, hlen_i]
              congr 1
              omega
            have h2 : dt[i + 1 + m]'hidx_in_dt = (dt_i ++ [ra] ++ middle ++ tail_j)[i + 1 + m]'(by rw [← hdt_full]; exact hidx_in_dt) := by
              congr 1
            rw [h1]
            conv_rhs => rw [h2]
            simp only [List.getElem_append_left hidx_in_middle]
          rw [hmiddle_eq_dt]
          exact hno_fresh_after_i (i + 1 + m) hidx_in_dt hidx_ge_i

        have hcount_sj_zero := Fr_count_stays_zero hsteps_middle hcount_si' hno_fresh_middle
        -- Now hcount_sj_zero : s_j.count = 0, but hcount_sj_eq : s_j.count = 1
        omega

    · -- k ≠ k'
      exact fresh_unique_detailed hFresh_k_dt hFresh_k'_dt hkk' rfl

-- Fr f is not in the state before Fresh f happens
lemma Fr_not_yet_created
    (hai : detailedAtIdx dt (ActionFact.Fresh f) i) :
    forall j, j < i → ¬detailedFactOccursAt dt (TamarinFact.Fr f) j := by
  intro j hjlt hoccurs
  unfold detailedFactOccursAt at hoccurs
  obtain ⟨dt_j, tail_j, s_j, hdt_eq, hsteps_j, hFr_in_sj⟩ := hoccurs
  -- By Fr_implies_creation, Fresh f happened at some k < j
  obtain ⟨k, hk_lt_j, hFresh_k⟩ := Fr_implies_creation hsteps_j hFr_in_sj
  -- Extend hFresh_k to the full trace dt
  have hdt_traces : DetailedTraces dt := by
    unfold detailedAtIdx at hai; exact hai.1
  have hlen_j : dt_j.length = j := (DetailedSteps_counter_exact hsteps_j).symm
  have hFresh_k_dt : detailedAtIdx dt (ActionFact.Fresh f) k := by
    unfold detailedAtIdx at hFresh_k ⊢
    obtain ⟨hdt_j_traces, hidx_k, hfresh_k⟩ := hFresh_k
    refine ⟨hdt_traces, ?_, ?_⟩
    · -- k < dt.length
      have hdt_len : dt.length = dt_j.length + tail_j.length := by rw [← hdt_eq]; simp
      omega
    · -- Fresh f ∈ dt[k].L
      have hk_lt' : k < dt_j.length := by rw [hlen_j]; exact hk_lt_j
      have hk_lt_app : k < (dt_j ++ tail_j).length := by simp; omega
      -- Use the fact that dt = dt_j ++ tail_j and k < dt_j.length
      have heq : (dt_j ++ tail_j)[k]'hk_lt_app = dt_j[k]'hk_lt' := List.getElem_append_left hk_lt'
      simp only [← hdt_eq, heq]
      exact hfresh_k
  -- k < j < i, so k ≠ i
  have hki : k ≠ i := by omega
  -- By fresh_unique_detailed, f ≠ f, contradiction
  exact fresh_unique_detailed hFresh_k_dt hai hki rfl

lemma Fr_linear_consumed {r : MinimalRule P L Q}
    (hdt : DetailedTraces dt)
    (hraa : detailedRuleAppliedAt' dt r i)
    (hf : TamarinFact.Fr f ∈ P) :
    ∀ P' L' Q' j, ∀ r' : MinimalRule P' L' Q', i ≠ j → detailedRuleAppliedAt' dt r' j → TamarinFact.Fr f ∉ P' := by
  intro P' L' Q' j r' hne hr'
  by_contra hFr'
  -- r' consumes Fr f at step j, and r consumes Fr f at step i, with i ≠ j
  rcases Nat.lt_trichotomy i j with hij | heq | hji
  · -- i < j: By Fr_consumed applied to r at step i, Fr f is not in any state after i.
    -- But r' at step j needs Fr f in state_j. Contradiction.
    have hconsumed := Fr_consumed hdt hraa hf j hij
    -- r' applied at j means Fr f ∈ P' ⊆ state_j, so Fr f occurs at state j
    unfold detailedRuleAppliedAt' at hr'
    obtain ⟨dt_j, tail_j, s_j, s_j', hdt_eq, hsteps_j, hstep_j⟩ := hr'
    -- From Step s_j r' s_j', we know s_j = frame + P' for some frame
    cases hstep_j with
    | mk _ frame =>
      -- s_j = frame + P', so Fr f ∈ s_j
      have hFr_in_sj : TamarinFact.Fr f ∈ frame + P' := Multiset.mem_add.mpr (Or.inr hFr')
      -- This means detailedFactOccursAt dt (Fr f) j
      -- hdt_eq : dt_j ++ [ra] ++ tail_j = dt, so dt_j ++ ([ra] ++ tail_j) = dt
      have hdt_eq' : dt_j ++ ({ P := P', L := L', Q := Q', rule := r' } :: tail_j) = dt := by
        rw [← List.singleton_append, ← List.append_assoc]; exact hdt_eq
      have hoccurs : detailedFactOccursAt dt (TamarinFact.Fr f) j := by
        unfold detailedFactOccursAt
        exact ⟨dt_j, { P := P', L := L', Q := Q', rule := r' } :: tail_j, frame + P', hdt_eq', hsteps_j, hFr_in_sj⟩
      exact hconsumed hoccurs
  · -- i = j: contradicts hne
    exact hne heq
  · -- j < i: By Fr_consumed applied to r' at step j, Fr f is not in any state after j.
    -- But r at step i needs Fr f in state_i. Contradiction.
    have hconsumed := Fr_consumed hdt hr' hFr' i hji
    -- r applied at i means Fr f ∈ P ⊆ state_i, so Fr f occurs at state i
    unfold detailedRuleAppliedAt' at hraa
    obtain ⟨dt_i, tail_i, s_i, s_i', hdt_eq, hsteps_i, hstep_i⟩ := hraa
    cases hstep_i with
    | mk _ frame =>
      have hFr_in_si : TamarinFact.Fr f ∈ frame + P := Multiset.mem_add.mpr (Or.inr hf)
      have hdt_eq' : dt_i ++ ({ P := P, L := L, Q := Q, rule := r } :: tail_i) = dt := by
        rw [← List.singleton_append, ← List.append_assoc]; exact hdt_eq
      have hoccurs : detailedFactOccursAt dt (TamarinFact.Fr f) i := by
        unfold detailedFactOccursAt
        exact ⟨dt_i, { P := P, L := L, Q := Q, rule := r } :: tail_i, frame + P, hdt_eq', hsteps_i, hFr_in_si⟩
      exact hconsumed hoccurs

lemma Fr_linear_detailed (hdt : DetailedTraces dt) {r1 : MinimalRule P1 L1 Q1} {r2 : MinimalRule P2 L2 Q2} :
    detailedRuleAppliedAt' dt r1 i →
    detailedRuleAppliedAt' dt r2 j →
    TamarinFact.Fr f ∈ P1 →
    TamarinFact.Fr f ∈ P2 →
    i = j := by
  intro hr1 hr2 hFr1 hFr2
  by_contra hne
  exact Fr_linear_consumed hdt hr1 hFr1 P2 L2 Q2 j r2 hne hr2 hFr2

-- DetailedTrace is deterministic: at each index, there's exactly one rule application
-- So if two rule applications are at the same index, their action labels are equal
lemma detailedRuleAppliedAt'_L_unique {r : MinimalRule P L Q} {r' : MinimalRule P' L' Q'} :
    detailedRuleAppliedAt' dt r i →
    detailedRuleAppliedAt' dt r' i →
    L = L' := by
  intro hr hr'
  unfold detailedRuleAppliedAt' at hr hr'
  obtain ⟨dt1, tail1, s1, s1', hdt1, hsteps1, hstep1⟩ := hr
  obtain ⟨dt2, tail2, s2, s2', hdt2, hsteps2, hstep2⟩ := hr'
  have hlen1 : dt1.length = i := (DetailedSteps_counter_exact hsteps1).symm
  have hlen2 : dt2.length = i := (DetailedSteps_counter_exact hsteps2).symm
  -- dt = dt1 ++ [ra1] ++ tail1 = dt2 ++ [ra2] ++ tail2
  -- dt1.length = dt2.length = i, so dt1 = dt2 and ra1 = ra2
  have heq : dt1 ++ [RuleApplication.mk P L Q r] ++ tail1 = dt2 ++ [RuleApplication.mk P' L' Q' r'] ++ tail2 :=
    hdt1.trans hdt2.symm
  have hlen_eq : dt1.length = dt2.length := by omega
  simp only [List.append_assoc] at heq
  have hprefix := List.append_inj heq hlen_eq
  simp at hprefix
  exact hprefix.2.1.2.1

-- Psk uniqueness follows from Fr linearity
-- If Psk A1 B1 psk and Psk A2 B2 psk both occur, then A1 = A2 and B1 = B2
-- This is because:
-- 1. Psk is only produced by registerPsk
-- 2. registerPsk consumes Fr
-- 3. Fr can only be consumed once (Fr linearity)
-- 4. So there's only one registerPsk that produces Psk for a given psk
lemma Psk_unique_for_psk_detailed (hdt : DetailedTraces dt) :
    detailedFactOccursAt dt (TamarinFact.Psk A1 B1 psk) i →
    detailedFactOccursAt dt (TamarinFact.Psk A2 B2 psk) j →
    A1 = A2 ∧ B1 = B2 := by
  intro hPsk1 hPsk2
  -- Psk is only produced by registerPsk
  apply detailedFactOccursAt_detailedRuleAppliedAt' at hPsk1
  apply detailedFactOccursAt_detailedRuleAppliedAt' at hPsk2
  obtain ⟨P1, L1, Q1, r1, idx1, hraa1, hPsk_in_Q1, hidx1⟩ := hPsk1
  obtain ⟨P2, L2, Q2, r2, idx2, hraa2, hPsk_in_Q2, hidx2⟩ := hPsk2
  -- Case analysis on r1 - only registerPsk produces Psk
  cases r1 with
  | builtIn bir1 =>
    cases bir1 with
    | fr _ => simp at hPsk_in_Q1
    | coerce => simp at hPsk_in_Q1
    | pub _ => simp at hPsk_in_Q1
    | gen_fresh => simp at hPsk_in_Q1
    | isend => simp at hPsk_in_Q1
    | irecv => simp at hPsk_in_Q1
    | iequality => simp at hPsk_in_Q1
  | @registerPsk psk1 A1' B1' hfr1 hA1 hB1 =>
    simp at hPsk_in_Q1
    obtain ⟨hA1_eq, hB1_eq, hpsk1_eq⟩ := hPsk_in_Q1
    -- Case analysis on r2
    cases r2 with
    | builtIn bir2 =>
      cases bir2 with
      | fr _ => simp at hPsk_in_Q2
      | coerce => simp at hPsk_in_Q2
      | pub _ => simp at hPsk_in_Q2
      | gen_fresh => simp at hPsk_in_Q2
      | isend => simp at hPsk_in_Q2
      | irecv => simp at hPsk_in_Q2
      | iequality => simp at hPsk_in_Q2
    | @registerPsk psk2 A2' B2' hfr2 hA2 hB2 =>
      simp at hPsk_in_Q2
      obtain ⟨hA2_eq, hB2_eq, hpsk2_eq⟩ := hPsk_in_Q2
      -- Both rules consume Fr(psk)
      have hFr1 : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr psk1 } : Premise) := by simp [hpsk1_eq]
      have hFr2 : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr psk2 } : Premise) := by simp [hpsk2_eq]
      -- By Fr_linear_detailed, idx1 = idx2
      have hidx_eq := Fr_linear_detailed hdt hraa1 hraa2 hFr1 hFr2
      subst hidx_eq
      -- At the same index, the rules have the same action label
      have hL_eq := detailedRuleAppliedAt'_L_unique hraa1 hraa2
      -- The action labels are {Register A1' B1' psk1} and {Register A2' B2' psk2}
      -- So A1' = A2' and B1' = B2'
      simp at hL_eq
      obtain ⟨hA_eq', hB_eq', _⟩ := hL_eq
      constructor
      · rw [hA1_eq, hA2_eq, hA_eq']
      · rw [hB1_eq, hB2_eq, hB_eq']
    | revealPsk => simp at hPsk_in_Q2
  | revealPsk => simp at hPsk_in_Q1
