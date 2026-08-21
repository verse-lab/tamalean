import TamaleanMinimal.BackwardSolverGeneric
import TamaleanMinimal.Rule

/-!
# Backward Solver — MinimalPSK Protocol

Protocol-specific backward search components for the MinimalPSK protocol.
Contains `FactSourceEnumeration` instances for each fact produced by protocol rules
(`frSourceEnumeration`, `setupISourceEnumeration`, `pskSourceEnumeration`),
the FSE lookup function (`minimalPSKFseLookup`), and a worked example proving
the "Running implies Fresh" property via `replayToProof`.

Protocol-independent infrastructure is in `BackwardSolverGeneric.lean`.
-/

-- ============================================================================
-- MinimalPSK FactSourceEnumeration Instances (Framework Usage Example)
-- ============================================================================

/-- FactSourceEnumeration for Fr(t): the only rule producing Fr is the built-in fr rule.
    When Fr(t.eval tv) is in the state, Fr_implies_creation gives us ∃ k, Fresh (t.eval tv) at k. -/
def frSourceEnumeration (t : TermPattern) : @FactSourceEnumeration MinimalProtocol (.Fr t) where
  sources := [{ name := "fr"
                newConstraints := fun dt tv => ∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh (t.eval tv)) k
                premises := []
                actionFacts := match t with
                  | .var tv => [.Fresh tv]
                  | _ => []
                actionFactsSound := by
                  intro afp hmem dt tv hnew
                  cases t with
                  | var tv' =>
                    simp at hmem
                    subst hmem
                    simpa [ActionExistenceConstraint.semanticMeaning, ActionFactPattern.eval,
                      TermPattern.eval] using hnew
                  | concrete _ => simp at hmem
                  | hash _ => simp at hmem
                  | senc _ _ => simp at hmem
                  | pair _ _ => simp at hmem
                actionFactsCompat := by intro h; omega }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by
            intro tv htv
            cases t with
            | var tv' =>
              simpa [ActionFactPattern.termVars, FactPattern.termVars, TermPattern.termVars] using htv
            | concrete _ => simp at htv
            | hash _ => simp at htv
            | senc _ _ => simp at htv
            | pair _ _ => simp at htv,
           by intro tv htv; simp at htv⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem
    intro dt tv_a tv_b _ hfp_eq ⟨k, hk⟩
    simp [FactPattern.eval] at hfp_eq
    exact ⟨k, by rwa [← hfp_eq]⟩
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, ?_⟩
    -- Fr was produced by the built-in fr rule at some step idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    refine ⟨idx', hidx, ?_, by intro p hp; simp at hp⟩
    -- newConstraints: ∃ k, Fresh n at k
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
       - `premises`: the TamarinFacts consumed by the rule. The framework handles
         introducing a fresh index meta variable j for the rule step and creating
         `factGoal p j` subgoals for each premise p.

    3. **Prove completeness**: Use `factOccursAt_ruleAppliedAt` to get the producing
       rule and its step `idx'`, then case-split on rules (`cases r`). For each case:
       - Built-in rules: `simp at hq` to eliminate non-producing rules
       - Protocol rules: `cases pr` to match the specific rule constructor
       - For the matching rule: provide `idx'` as the witness for `j`, `hidx` for
         `j < i`, and use `ruleAppliedAt_factOccursAt` to show premises occur at `idx'`. -/
def setupISourceEnumeration (a b c d : TermPattern) :
    @FactSourceEnumeration MinimalProtocol (.Setup_I a b c d) where
  sources := [{ name := "initA"
                newConstraints := fun _ _ => True
                premises := [.Fr b, .Psk a c d]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem
                actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; simp [FactPattern.termVars, TermPattern.termVars] at htv ⊢; tauto⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem; intros; trivial
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    -- Setup_I was produced by some rule at idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    -- Case split: only initA produces Setup_I
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @initA sid' I' R' psk' hid hI hR =>
        simp at hq
        obtain ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩ := hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        cases hp with
        | inl hfr =>
          subst hfr; simp [FactPattern.eval]
          rw [hb_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
        | inr hpsk =>
          subst hpsk; simp [FactPattern.eval]
          rw [ha_eq, hc_eq, hd_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

/-- FactSourceEnumeration for Psk(a, b, c): the only rule producing Psk is registerPsk.
    registerPsk consumes Fr(psk) and produces Psk(A, B, psk). -/
def pskSourceEnumeration (a b c : TermPattern) :
    @FactSourceEnumeration MinimalProtocol (.Psk a b c) where
  sources := [{ name := "registerPsk"
                newConstraints := fun _ _ => True
                premises := [.Fr c]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem
                actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; simp [FactPattern.termVars] at htv ⊢; tauto⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem; intros; trivial
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @registerPsk psk' A' B' hfr hA hB =>
        simp at hq
        obtain ⟨ha_eq, hb_eq, hc_eq⟩ := hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp [FactPattern.eval]
        rw [hc_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

/-- FSE for St_I_1: produced only by i1Send.
    Premises: Setup_I(I, sid, R, psk) and Fr(n). -/
def stI1SourceEnumeration (a b c d e : TermPattern) :
    @FactSourceEnumeration MinimalProtocol (.St_I_1 a b c d e) where
  sources := [{ name := "i1Send"
                newConstraints := fun _ _ => True
                premises := [.Setup_I a b c d, .Fr e]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem
                actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; simp [FactPattern.termVars] at htv ⊢; tauto⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem; intros; trivial
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | i1Send _ =>
        simp at hq
        obtain ⟨ha, hb, hc, hd, he⟩ := hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        cases hp with
        | inl hsetup =>
          subst hsetup; simp [FactPattern.eval]
          rw [ha, hb, hc, hd]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
        | inr hfr =>
          subst hfr; simp [FactPattern.eval]
          rw [he]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

/-- FSE for St_R_1: produced only by r1Receive.
    Premises: Setup_R(R, sid, I, psk) and In(senc(<"1",n>,psk)). -/
def stR1SourceEnumeration (a b c d e : TermPattern) :
    @FactSourceEnumeration MinimalProtocol (.St_R_1 a b c d e) where
  sources := [{ name := "r1Receive"
                newConstraints := fun _ _ => True
                premises := [.Setup_R a b c d,
                  .In (.senc (.pair (.concrete (Term.Const "1")) e) d)]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem
                actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by
             intro tv htv
             simp [FactPattern.termVars] at htv ⊢
             rcases htv with htv | htv | htv | htv | htv
             · exact Or.inl htv
             · exact Or.inr (Or.inl htv)
             · exact Or.inr (Or.inr (Or.inl htv))
             · exact Or.inr (Or.inr (Or.inr (Or.inl htv)))
             · simp [TermPattern.termVars] at htv
               rcases htv with htv | htv
               · exact Or.inr (Or.inr (Or.inr (Or.inr htv)))
               · exact Or.inr (Or.inr (Or.inr (Or.inl htv)))⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem; intros; trivial
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | r1Receive =>
        simp at hq
        obtain ⟨ha, hb, hc, hd, he⟩ := hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        cases hp with
        | inl hsetup =>
          subst hsetup
          simp [FactPattern.eval]
          rw [ha, hb, hc, hd]
          exact ruleAppliedAt_factOccursAt _ (by simp) hraa
        | inr hin =>
          subst hin
          simpa [FactPattern.eval, TermPattern.eval, he, hd] using
            (ruleAppliedAt_factOccursAt _ (by simp) hraa)
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

/-- FSE for Setup_R: produced only by initB.
    Premises: Fr(sid) and Psk(I, R, psk). -/
def setupRSourceEnumeration (a b c d : TermPattern) :
    @FactSourceEnumeration MinimalProtocol (.Setup_R a b c d) where
  sources := [{ name := "initB"
                newConstraints := fun _ _ => True
                premises := [.Fr b, .Psk c a d]
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem
                actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem; simp at hmem; subst hmem
    exact ⟨by intro tv htv; simp at htv,
           by intro tv htv; simp [FactPattern.termVars] at htv ⊢; tauto⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem; subst hmem
    intros; trivial
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | initB _ _ _ =>
        simp at hq
        obtain ⟨ha, hb, hc, hd⟩ := hq
        refine ⟨_, List.Mem.head _, tv, fun _ _ => rfl, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        cases hp with
        | inl hfr =>
          subst hfr; simp [FactPattern.eval]
          rw [hb]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
        | inr hpsk =>
          subst hpsk; simp [FactPattern.eval]
          rw [hc, ha, hd]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

private lemma minimalProtocol_no_In :
    ∀ P L Q x, MinimalProtocol.ProtocolRule P L Q → TamarinFact.In x ∉ Q := by
  intro P L Q x hRule
  cases hRule <;> simp

private lemma minimalProtocol_no_KU :
    ∀ P L Q t, MinimalProtocol.ProtocolRule P L Q → TamarinFact.KU t ∉ Q := by
  intro P L Q t hRule
  cases hRule <;> simp

private lemma minimalProtocol_no_KD :
    ∀ P L Q t, MinimalProtocol.ProtocolRule P L Q → TamarinFact.KD t ∉ Q := by
  intro P L Q t hRule
  cases hRule <;> simp

-- ============================================================================
-- Out FSE (protocol-specific)
-- ============================================================================

/-- FSE for Out(t): produced by revealPsk, i1Send, b2Send.
    Uses new metas for parameters not in the Out term pattern. -/
def outSourceEnumeration (t : TermPattern) :
    @FactSourceEnumeration MinimalProtocol (.Out t) where
  sources :=
    let nfm := t.nextFreeMeta
    [{ name := MinimalProtocolRule.revealPskName
       newConstraints := fun _ _ => True
       premises := [.Psk (TermPattern.metaVar ⟨nfm⟩) (TermPattern.metaVar ⟨nfm + 1⟩) t]
       newTermMetaCount := nfm + 2
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := MinimalProtocolRule.i1SendName
       newConstraints := fun _ tv =>
         t.eval tv = Term.SEnc (Term.Pair (Term.Const "1") (tv ⟨nfm + 4⟩)) (tv ⟨nfm + 3⟩)
       premises := [.Setup_I (TermPattern.metaVar ⟨nfm⟩) (TermPattern.metaVar ⟨nfm + 1⟩)
                              (TermPattern.metaVar ⟨nfm + 2⟩) (TermPattern.metaVar ⟨nfm + 3⟩),
                    .Fr (TermPattern.metaVar ⟨nfm + 4⟩)]
       newTermMetaCount := nfm + 5
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp },
     { name := MinimalProtocolRule.b2SendName
       newConstraints := fun _ tv =>
         t.eval tv = Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash (tv ⟨nfm + 4⟩))) (tv ⟨nfm + 3⟩)
       premises := [.St_R_1 (TermPattern.metaVar ⟨nfm⟩) (TermPattern.metaVar ⟨nfm + 1⟩)
                             (TermPattern.metaVar ⟨nfm + 2⟩) (TermPattern.metaVar ⟨nfm + 3⟩)
                             (TermPattern.metaVar ⟨nfm + 4⟩)]
       newTermMetaCount := nfm + 5
       actionFacts := []
       actionFactsSound := by intro afp hmem; simp at hmem
       actionFactsCompat := by intro; simp }]
  sourceTermVarsFromFP := by
    intro src hmem
    simp at hmem
    rcases hmem with rfl | rfl | rfl
    · -- revealPsk
      exact ⟨by intro tv htv; simp at htv, by
        intro tv htv
        simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
        rcases htv with h | h | h
        · right; exact ⟨⟨t.nextFreeMeta⟩, by dsimp; omega, h⟩
        · right; exact ⟨⟨t.nextFreeMeta + 1⟩, by dsimp; omega, h⟩
        · left; simpa [FactPattern.termVars] using h⟩
    · -- i1Send
      exact ⟨by intro tv htv; simp at htv, by
        intro tv htv
        simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
        rcases htv with rfl | rfl | rfl | rfl | rfl
        all_goals right
        · exact ⟨⟨t.nextFreeMeta⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 1⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 2⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 3⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 4⟩, by dsimp; omega, rfl⟩⟩
    · -- b2Send
      exact ⟨by intro tv htv; simp at htv, by
        intro tv htv
        simp [FactPattern.termVars, TermPattern.termVars, TermPattern.metaVar] at htv
        rcases htv with rfl | rfl | rfl | rfl | rfl
        all_goals right
        · exact ⟨⟨t.nextFreeMeta⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 1⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 2⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 3⟩, by dsimp; omega, rfl⟩
        · exact ⟨⟨t.nextFreeMeta + 4⟩, by dsimp; omega, rfl⟩⟩
  newConstraintsInvariance := by
    intro src hmem; simp at hmem
    rcases hmem with rfl | rfl | rfl
    · intros; trivial  -- revealPsk: True
    · -- i1Send: structural constraint
      intro dt tv tv' hmetas hfp hnc
      show t.eval tv' = Term.SEnc (Term.Pair (Term.Const "1") (tv' ⟨t.nextFreeMeta + 4⟩)) (tv' ⟨t.nextFreeMeta + 3⟩)
      have hfp' : t.eval tv = t.eval tv' := by simpa [FactPattern.eval] using hfp
      rw [← hfp', hnc, hmetas ⟨t.nextFreeMeta + 3⟩ (by dsimp; omega), hmetas ⟨t.nextFreeMeta + 4⟩ (by dsimp; omega)]
    · -- b2Send: structural constraint
      intro dt tv tv' hmetas hfp hnc
      show t.eval tv' = Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash (tv' ⟨t.nextFreeMeta + 4⟩))) (tv' ⟨t.nextFreeMeta + 3⟩)
      have hfp' : t.eval tv = t.eval tv' := by simpa [FactPattern.eval] using hfp
      rw [← hfp', hnc, hmetas ⟨t.nextFreeMeta + 3⟩ (by dsimp; omega), hmetas ⟨t.nextFreeMeta + 4⟩ (by dsimp; omega)]
  complete := by
    intro dt i tv htraces hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @revealPsk A B psk =>
        simp at hq
        let tv' : TermValuation := fun id =>
          if id = ⟨t.nextFreeMeta⟩ then A
          else if id = ⟨t.nextFreeMeta + 1⟩ then B else tv id
        refine ⟨_, List.Mem.head _, tv', ?_, idx', hidx, trivial, ?_⟩
        · intro id hid; simp only [tv']
          have h1 : id ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; dsimp at hid; omega
          have h2 : id ≠ ⟨t.nextFreeMeta + 1⟩ := fun h => by subst h; dsimp at hid; omega
          simp only [if_neg h1, if_neg h2]
        · intro p hp; simp at hp; subst hp
          have hne : (⟨t.nextFreeMeta + 1⟩ : TermMetaId) ≠ ⟨t.nextFreeMeta⟩ :=
            fun h => by simp only [TermMetaId.mk.injEq] at h; omega
          simp only [FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval,
                      tv', if_neg hne]
          rw [TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun x hx => by
              have hxv : x.val < t.nextFreeMeta := hx
              have h1 : x ≠ ⟨t.nextFreeMeta⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hxv
              have h2 : x ≠ ⟨t.nextFreeMeta + 1⟩ := fun h => by subst h; dsimp at hxv; omega
              show tv' x = tv x; simp only [tv', if_neg h1, if_neg h2]), hq]
          exact ruleAppliedAt_factOccursAt
            (r := Rule.protocol MinimalProtocolRule.revealPsk) (by simp) hraa
      | @i1Send n I sid R psk hn =>
        simp at hq
        let nfm := t.nextFreeMeta
        let tv' : TermValuation := fun id =>
          if id = ⟨nfm⟩ then I
          else if id = ⟨nfm + 1⟩ then sid
          else if id = ⟨nfm + 2⟩ then R
          else if id = ⟨nfm + 3⟩ then psk
          else if id = ⟨nfm + 4⟩ then n
          else tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.head _), tv', ?_, idx', hidx, ?_, ?_⟩
        · -- agreement: tv' agrees with tv outside new metas
          intro id hid; simp only [tv']
          have h0 : id ≠ ⟨nfm⟩ := fun h => by subst h; dsimp at hid; omega
          have h1 : id ≠ ⟨nfm + 1⟩ := fun h => by subst h; dsimp at hid; omega
          have h2 : id ≠ ⟨nfm + 2⟩ := fun h => by subst h; dsimp at hid; omega
          have h3 : id ≠ ⟨nfm + 3⟩ := fun h => by subst h; dsimp at hid; omega
          have h4 : id ≠ ⟨nfm + 4⟩ := fun h => by subst h; dsimp at hid; omega
          simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        · -- newConstraints: t.eval tv' = SEnc (Pair (Const "1") n) psk
          show t.eval tv' = Term.SEnc (Term.Pair (Term.Const "1") (tv' ⟨nfm + 4⟩)) (tv' ⟨nfm + 3⟩)
          -- Evaluate tv' at the specific meta positions
          have htv3 : tv' ⟨nfm + 3⟩ = psk := by simp [tv', nfm, TermMetaId.mk.injEq]
          have htv4 : tv' ⟨nfm + 4⟩ = n := by simp [tv', nfm, TermMetaId.mk.injEq]
          rw [htv3, htv4, TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun x hx => by
              have hxv : x.val < nfm := hx
              have h0 : x ≠ ⟨nfm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hxv
              have h1 : x ≠ ⟨nfm + 1⟩ := fun h => by subst h; dsimp at hxv; omega
              have h2 : x ≠ ⟨nfm + 2⟩ := fun h => by subst h; dsimp at hxv; omega
              have h3 : x ≠ ⟨nfm + 3⟩ := fun h => by subst h; dsimp at hxv; omega
              have h4 : x ≠ ⟨nfm + 4⟩ := fun h => by subst h; dsimp at hxv; omega
              show tv' x = tv x; simp only [tv', if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]), hq]
        · -- premises
          intro p hp; simp at hp
          rcases hp with rfl | rfl
          · -- Setup_I premise
            simp only [tv', nfm, FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval,
                        TermMetaId.mk.injEq, if_pos rfl, ite_false, ite_true]
            exact ruleAppliedAt_factOccursAt
              (r := Rule.protocol (MinimalProtocolRule.i1Send hn)) (by simp) hraa
          · -- Fr premise
            simp only [tv', nfm, FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval,
                        TermMetaId.mk.injEq, if_pos rfl, ite_false, ite_true]
            exact ruleAppliedAt_factOccursAt
              (r := Rule.protocol (MinimalProtocolRule.i1Send hn)) (by simp) hraa
      | @b2Send R sid I psk n =>
        simp at hq
        let nfm := t.nextFreeMeta
        let tv' : TermValuation := fun id =>
          if id = ⟨nfm⟩ then R
          else if id = ⟨nfm + 1⟩ then sid
          else if id = ⟨nfm + 2⟩ then I
          else if id = ⟨nfm + 3⟩ then psk
          else if id = ⟨nfm + 4⟩ then n
          else tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), tv', ?_, idx', hidx, ?_, ?_⟩
        · -- agreement: tv' agrees with tv outside new metas
          intro id hid; simp only [tv']
          have h0 : id ≠ ⟨nfm⟩ := fun h => by subst h; dsimp at hid; omega
          have h1 : id ≠ ⟨nfm + 1⟩ := fun h => by subst h; dsimp at hid; omega
          have h2 : id ≠ ⟨nfm + 2⟩ := fun h => by subst h; dsimp at hid; omega
          have h3 : id ≠ ⟨nfm + 3⟩ := fun h => by subst h; dsimp at hid; omega
          have h4 : id ≠ ⟨nfm + 4⟩ := fun h => by subst h; dsimp at hid; omega
          simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        · -- newConstraints: t.eval tv' = SEnc (Pair (Const "2") (Hash n)) psk
          show t.eval tv' = Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash (tv' ⟨nfm + 4⟩))) (tv' ⟨nfm + 3⟩)
          have htv3 : tv' ⟨nfm + 3⟩ = psk := by simp [tv', nfm, TermMetaId.mk.injEq]
          have htv4 : tv' ⟨nfm + 4⟩ = n := by simp [tv', nfm, TermMetaId.mk.injEq]
          rw [htv3, htv4, TermPattern.eval_eq_of_metaLt t.metaLt_nextFreeMeta _ tv
            (fun x hx => by
              have hxv : x.val < nfm := hx
              have h0 : x ≠ ⟨nfm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hxv
              have h1 : x ≠ ⟨nfm + 1⟩ := fun h => by subst h; dsimp at hxv; omega
              have h2 : x ≠ ⟨nfm + 2⟩ := fun h => by subst h; dsimp at hxv; omega
              have h3 : x ≠ ⟨nfm + 3⟩ := fun h => by subst h; dsimp at hxv; omega
              have h4 : x ≠ ⟨nfm + 4⟩ := fun h => by subst h; dsimp at hxv; omega
              show tv' x = tv x; simp only [tv', if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]), hq]
        · -- premises: single St_R_1 premise
          intro p hp; simp at hp; subst hp
          simp only [tv', nfm, FactPattern.eval, TermPattern.eval, TermPattern.metaVar, TermVar.eval,
                      TermMetaId.mk.injEq, if_pos rfl, ite_false, ite_true]
          exact ruleAppliedAt_factOccursAt
            (r := Rule.protocol MinimalProtocolRule.b2Send) (by simp) hraa
      | registerPsk _ _ _ => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | r1Receive => simp at hq
      | a2Receive _ => simp at hq

-- ============================================================================
-- FSE Lookup
-- ============================================================================

/-- FSE lookup for MinimalPSK protocol.
    Maps each fact pattern to its FactSourceEnumeration (if available). -/
def minimalPSKFseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration MinimalProtocol fp)
  | .In t => some (builtInInSourceEnumeration minimalProtocol_no_In t)
  | .Fr t => some (frSourceEnumeration t)
  | .Setup_I a b c d => some (setupISourceEnumeration a b c d)
  | .Setup_R a b c d => some (setupRSourceEnumeration a b c d)
  | .Psk a b c => some (pskSourceEnumeration a b c)
  | .St_I_1 a b c d e => some (stI1SourceEnumeration a b c d e)
  | .St_R_1 a b c d e => some (stR1SourceEnumeration a b c d e)
  | .KU t => some (builtInKUSourceEnumeration minimalProtocol_no_KU t)
  | .KD t => some (builtInKDSourceEnumeration minimalProtocol_no_KD t)
  | .Out t => some (outSourceEnumeration t)
  | _ => none

-- ============================================================================
-- MinimalPSK ActionFactSourceEnumeration Instances
-- ============================================================================

/-- AFSE for Running(a, b, c): produced by i1Send and b2Send.
    Decomposes c = Pair(Pair(I,R),n) to reuse bound variables I, R, n in premises.
    Only sid and psk get fresh metavars. -/
def runningAFSE (a b c : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Running a b c) where
  sources :=
    let i1Send : @ActionFactSource MinimalProtocol :=
      { name := "i1Send"
        newConstraints := fun _dt _tv => True
        premises := [.Setup_I (c.pairFst.pairFst) (.metaVar ⟨0⟩) (c.pairFst.pairSnd) (.metaVar ⟨1⟩),
                     .Fr (c.pairSnd)]
        newTermMetaCount := 2
        actionFacts := []
        actionFactsSound := by intro afp hmem; simp at hmem }
    let b2Send : @ActionFactSource MinimalProtocol :=
      { name := "b2Send"
        newConstraints := fun _dt _tv => True
        premises := [.St_R_1 (c.pairFst.pairSnd) (.metaVar ⟨0⟩) (c.pairFst.pairFst) (.metaVar ⟨1⟩) (c.pairSnd)]
        newTermMetaCount := 2
        actionFacts := []
        actionFactsSound := by intro afp hmem; simp at hmem }
    -- i1Send produces Running(Const "R", Const "I", ...), b2Send produces Running(Const "I", Const "R", ...)
    (if a.canMatch (.concrete (Term.Const "R")) && b.canMatch (.concrete (Term.Const "I"))
     then [i1Send] else []) ++
    (if a.canMatch (.concrete (Term.Const "I")) && b.canMatch (.concrete (Term.Const "R"))
     then [b2Send] else [])
  sourceActionTermVarsFromAFP := by
    intro src hmem tv htv
    simp only [List.mem_append] at hmem
    rcases hmem with hmem | hmem <;> (split at hmem <;> simp at hmem) <;> subst hmem <;> simp at htv
  complete := by
    intro dt i tv htraces hvalid hconc hfact
    obtain ⟨ta, rfl⟩ := TermVar.isConcrete_exists (hconc a (by simp [ActionFactPattern.termVars]))
    obtain ⟨tb, rfl⟩ := TermVar.isConcrete_exists (hconc b (by simp [ActionFactPattern.termVars]))
    obtain ⟨tc, rfl⟩ := TermVar.isConcrete_exists (hconc c (by simp [ActionFactPattern.termVars]))
    simp [ActionFactPattern.eval, TermVar.eval] at hfact
    have ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hfact
    match r with
    | .builtIn bir => cases bir <;> simp [ActionFactPattern.eval] at hL
    | .protocol pr =>
      cases pr with
      | @i1Send n I sid R psk _ =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        let src : @ActionFactSource MinimalProtocol :=
          { name := "i1Send"
            newConstraints := fun _dt _tv => True
            premises := [.Setup_I (.concrete I) (.metaVar ⟨0⟩) (.concrete R) (.metaVar ⟨1⟩),
                         .Fr (.concrete n)]
            newTermMetaCount := 2
            actionFacts := []
            actionFactsSound := by intro afp hmem; simp at hmem }
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => sid | 1 => psk | _ => tv id
        refine ⟨src, ?_, tv', ?_, trivial, ?_⟩
        · simp [src, TermVar.canMatch, TermVar.pairFst, TermVar.pairSnd]
        · intro id hid; simp [src, tv'] at hid ⊢
          split <;> first | rfl | omega
        · intro p hp; simp [src] at hp
          rcases hp with rfl | rfl
          · simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
          · simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | @b2Send R sid I psk n =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        let src : @ActionFactSource MinimalProtocol :=
          { name := "b2Send"
            newConstraints := fun _dt _tv => True
            premises := [.St_R_1 (.concrete R) (.metaVar ⟨0⟩) (.concrete I) (.metaVar ⟨1⟩) (.concrete n)]
            newTermMetaCount := 2
            actionFacts := []
            actionFactsSound := by intro afp hmem; simp at hmem }
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => sid | 1 => psk | _ => tv id
        refine ⟨src, ?_, tv', ?_, trivial, ?_⟩
        · simp [src, TermVar.canMatch, TermVar.pairFst, TermVar.pairSnd]
        · intro id hid; simp [src, tv'] at hid ⊢
          split <;> first | rfl | omega
        · intro p hp
          simp [src] at hp
          subst hp
          simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
          exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp [ActionFactPattern.eval] at hL
      | revealPsk => simp [ActionFactPattern.eval] at hL
      | initA _ _ _ => simp [ActionFactPattern.eval] at hL
      | initB _ _ _ => simp [ActionFactPattern.eval] at hL
      | r1Receive => simp [ActionFactPattern.eval] at hL
      | a2Receive _ => simp [ActionFactPattern.eval] at hL

/-- AFSE for Commit(a, b, c): produced by b2Send and a2Receive.
    Decomposes c = Pair(Pair(I,R),n) to reuse bound variables. -/
def commitAFSE (a b c : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Commit a b c) where
  sources :=
    let b2Send : @ActionFactSource MinimalProtocol :=
      { name := "b2Send"
        newConstraints := fun _dt _tv => True
        premises := [.St_R_1 (c.pairFst.pairSnd) (.metaVar ⟨0⟩) (c.pairFst.pairFst) (.metaVar ⟨1⟩) (c.pairSnd)]
        newTermMetaCount := 2
        actionFacts := []
        actionFactsSound := by intro afp hmem; simp at hmem }
    let a2Receive : @ActionFactSource MinimalProtocol :=
      { name := "a2Receive"
        newConstraints := fun _dt _tv => True
        premises := [.St_I_1 (c.pairFst.pairFst) (.metaVar ⟨0⟩) (c.pairFst.pairSnd) (.metaVar ⟨1⟩) (c.pairSnd),
                     .In (.senc (.pair (.concrete (Term.Const "2")) (.hash c.pairSnd)) (.metaVar ⟨1⟩))]
        newTermMetaCount := 2
        actionFacts := []
        actionFactsSound := by intro afp hmem; simp at hmem }
    -- b2Send produces Commit(Const "R", Const "I", ...), a2Receive produces Commit(Const "I", Const "R", ...)
    (if a.canMatch (.concrete (Term.Const "R")) && b.canMatch (.concrete (Term.Const "I"))
     then [b2Send] else []) ++
    (if a.canMatch (.concrete (Term.Const "I")) && b.canMatch (.concrete (Term.Const "R"))
     then [a2Receive] else [])
  sourceActionTermVarsFromAFP := by
    intro src hmem tv htv
    simp only [List.mem_append] at hmem
    rcases hmem with hmem | hmem <;> (split at hmem <;> simp at hmem) <;> subst hmem <;> simp at htv
  complete := by
    intro dt i tv htraces hvalid hconc hfact
    obtain ⟨ta, rfl⟩ := TermVar.isConcrete_exists (hconc a (by simp [ActionFactPattern.termVars]))
    obtain ⟨tb, rfl⟩ := TermVar.isConcrete_exists (hconc b (by simp [ActionFactPattern.termVars]))
    obtain ⟨tc, rfl⟩ := TermVar.isConcrete_exists (hconc c (by simp [ActionFactPattern.termVars]))
    simp [ActionFactPattern.eval, TermVar.eval] at hfact
    have ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hfact
    match r with
    | .builtIn bir => cases bir <;> simp [ActionFactPattern.eval] at hL
    | .protocol pr =>
      cases pr with
      | @b2Send R sid I psk n =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        let src : @ActionFactSource MinimalProtocol :=
          { name := "b2Send"
            newConstraints := fun _dt _tv => True
            premises := [.St_R_1 (.concrete R) (.metaVar ⟨0⟩) (.concrete I) (.metaVar ⟨1⟩) (.concrete n)]
            newTermMetaCount := 2
            actionFacts := []
            actionFactsSound := by intro afp hmem; simp at hmem }
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => sid | 1 => psk | _ => tv id
        refine ⟨src, ?_, tv', ?_, trivial, ?_⟩
        · simp [src, TermVar.canMatch, TermVar.pairFst, TermVar.pairSnd]
        · intro id hid; simp [src, tv'] at hid ⊢
          split <;> first | rfl | omega
        · intro p hp
          simp [src] at hp
          subst hp
          simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
          exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | @a2Receive n' I' sid' R' psk' _ =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        let src : @ActionFactSource MinimalProtocol :=
          { name := "a2Receive"
            newConstraints := fun _dt _tv => True
            premises := [.St_I_1 (.concrete I') (.metaVar ⟨0⟩) (.concrete R') (.metaVar ⟨1⟩) (.concrete n'),
                         .In (.senc (.pair (.concrete (Term.Const "2")) (.hash (.concrete n'))) (.metaVar ⟨1⟩))]
            newTermMetaCount := 2
            actionFacts := []
            actionFactsSound := by intro afp hmem; simp at hmem }
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => sid'
          | 1 => psk'
          | _ => tv id
        refine ⟨src, ?_, tv', ?_, trivial, ?_⟩
        · simp [src, TermVar.canMatch, TermVar.pairFst, TermVar.pairSnd]
        · intro id hid; simp [src, tv'] at hid ⊢
          split <;> first | rfl | omega
        · intro p hp; simp [src] at hp
          rcases hp with rfl | rfl
          · simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
          · simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp [ActionFactPattern.eval] at hL
      | revealPsk => simp [ActionFactPattern.eval] at hL
      | initA _ _ _ => simp [ActionFactPattern.eval] at hL
      | initB _ _ _ => simp [ActionFactPattern.eval] at hL
      | i1Send _ => simp [ActionFactPattern.eval] at hL
      | r1Receive => simp [ActionFactPattern.eval] at hL

/-- AFSE for Secret(a, b, c): produced by b2Send and a2Receive.
    a, b, c are already the individual variables (R/I, I/R, n). -/
def secretAFSE (a b c : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Secret a b c) where
  sources := [
    { name := "b2Send"
      newConstraints := fun _dt _tv => True
      premises := [.St_R_1 a (.metaVar ⟨0⟩) b (.metaVar ⟨1⟩) c]
      newTermMetaCount := 2
      actionFacts := []
      actionFactsSound := by intro afp hmem; simp at hmem },
    { name := "a2Receive"
      newConstraints := fun _dt _tv => True
      premises := [.St_I_1 a (.metaVar ⟨0⟩) b (.metaVar ⟨1⟩) c,
                   .In (.senc (.pair (.concrete (Term.Const "2")) (.hash c)) (.metaVar ⟨1⟩))]
      newTermMetaCount := 2
      actionFacts := []
      actionFactsSound := by intro afp hmem; simp at hmem }
  ]
  sourceActionTermVarsFromAFP := by
    intro src hmem; simp at hmem
    rcases hmem with rfl | rfl <;> intro tv htv <;> simp at htv
  complete := by
    intro dt i tv htraces hvalid hconc hfact
    obtain ⟨ta, rfl⟩ := TermVar.isConcrete_exists (hconc a (by simp [ActionFactPattern.termVars]))
    obtain ⟨tb, rfl⟩ := TermVar.isConcrete_exists (hconc b (by simp [ActionFactPattern.termVars]))
    obtain ⟨tc, rfl⟩ := TermVar.isConcrete_exists (hconc c (by simp [ActionFactPattern.termVars]))
    simp [ActionFactPattern.eval, TermVar.eval] at hfact
    have ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hfact
    match r with
    | .builtIn bir => cases bir <;> simp [ActionFactPattern.eval] at hL
    | .protocol pr =>
      cases pr with
      | @b2Send R sid I psk n =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => sid | 1 => psk | _ => tv id
        refine ⟨_, List.Mem.head _, tv', ?_, trivial, ?_⟩
        · intro id hid; simp [tv'] at hid ⊢
          split <;> first | rfl | omega
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
          simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
          exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | @a2Receive n' I' sid' R' psk' _ =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨rfl, rfl, rfl⟩ := hL
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => sid'
          | 1 => psk'
          | _ => tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.head _), tv', ?_, trivial, ?_⟩
        · intro id hid; simp [tv'] at hid ⊢
          split <;> first | rfl | omega
        · intro p hp; simp at hp
          rcases hp with rfl | rfl
          · simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
          · simp [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp [ActionFactPattern.eval] at hL
      | revealPsk => simp [ActionFactPattern.eval] at hL
      | initA _ _ _ => simp [ActionFactPattern.eval] at hL
      | initB _ _ _ => simp [ActionFactPattern.eval] at hL
      | i1Send _ => simp [ActionFactPattern.eval] at hL
      | r1Receive => simp [ActionFactPattern.eval] at hL

/-- AFSE for Honest(t): produced by b2Send and a2Receive. -/
def honestAFSE (t : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Honest t) where
  sources := [
    { name := "b2Send"
      newConstraints := fun _dt _tv => True
      premises := [.St_R_1 (.metaVar ⟨0⟩) (.metaVar ⟨1⟩) (.metaVar ⟨2⟩) (.metaVar ⟨3⟩) (.metaVar ⟨4⟩)]
      newTermMetaCount := 5
      actionFacts := []
      actionFactsSound := by intro afp hmem; simp at hmem },
    { name := "a2Receive"
      newConstraints := fun _dt _tv => True
      premises := [.St_I_1 (.metaVar ⟨0⟩) (.metaVar ⟨1⟩) (.metaVar ⟨2⟩) (.metaVar ⟨3⟩) (.metaVar ⟨4⟩),
                   .In (.senc (.pair (.concrete (Term.Const "2")) (.hash (.metaVar ⟨4⟩))) (.metaVar ⟨3⟩))]
      newTermMetaCount := 5
      actionFacts := []
      actionFactsSound := by intro afp hmem; simp at hmem }
  ]
  sourceActionTermVarsFromAFP := by
    intro src hmem; simp at hmem
    rcases hmem with rfl | rfl <;> intro tv htv <;> simp at htv
  complete := by
    intro dt i tv htraces hvalid _hconc hfact
    have ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hfact
    match r with
    | .builtIn bir => cases bir <;> simp [ActionFactPattern.eval] at hL
    | .protocol pr =>
      cases pr with
      | @b2Send R sid I psk n =>
        -- b2Send: P = {St_R_1 R sid I psk n}; pick source 0 (b2Send)
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => R | 1 => sid | 2 => I | 3 => psk | 4 => n | _ => tv id
        refine ⟨_, List.Mem.head _, tv', ?_, trivial, ?_⟩
        · intro id hid; dsimp only at hid; simp only [tv']
          split <;> first | rfl | omega
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
          simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
          exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | @a2Receive n' I' sid' R' psk' _ =>
        -- a2Receive: implicits are {n, I, sid, R, psk}
        -- P = {St_I_1 I' sid' R' psk' n', In(SEnc(Pair("2", Hash n'), psk'))}
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => I' | 1 => sid' | 2 => R' | 3 => psk' | 4 => n'
          | _ => tv id
        refine ⟨_, List.Mem.tail _ (List.Mem.head _), tv', ?_, trivial, ?_⟩
        · intro id hid; dsimp only at hid; simp only [tv']
          split <;> first | rfl | omega
        · intro p hp; simp at hp
          rcases hp with rfl | rfl
          · simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
          · simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
            exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp [ActionFactPattern.eval] at hL
      | revealPsk => simp [ActionFactPattern.eval] at hL
      | initA _ _ _ => simp [ActionFactPattern.eval] at hL
      | initB _ _ _ => simp [ActionFactPattern.eval] at hL
      | i1Send _ => simp [ActionFactPattern.eval] at hL
      | r1Receive => simp [ActionFactPattern.eval] at hL

/-- AFSE for Fresh(t): produced by the built-in fr rule.
    The fr rule is `∅ → {Fresh f} → {Fr f}` — it has NO premises (Fr is created, not consumed).
    We record the Fresh existence in actionFacts for contradiction detection. -/
def freshAFSE (t : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Fresh t) where
  sources := [{ name := "fr"
                newConstraints := fun dt tv =>
                  ∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh (t.eval tv)) k
                premises := []
                newTermMetaCount := 0
                actionFacts := [.Fresh t]
                actionFactsSound := by
                  intro afp hmem dt tv hnew
                  simp at hmem; subst hmem
                  simp [ActionExistenceConstraint.semanticMeaning, ActionFactPattern.eval]
                  exact hnew }]
  sourceActionTermVarsFromAFP := by
    intro src hmem; simp at hmem; subst hmem
    intro tv htv; simp [ActionFactPattern.termVars] at htv ⊢; exact htv
  complete := by
    intro dt i tv htraces _hvalid _hconc hfact
    refine ⟨_, List.Mem.head _, tv, ?_, ⟨i, hfact⟩, ?_⟩
    · intro id _; rfl
    · intro p hp; simp at hp

/-- AFSE for Register(a, b, c): produced by registerPsk. -/
def registerAFSE (a b c : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Register a b c) where
  sources := [{ name := "registerPsk"
                newConstraints := fun _dt _tv => True
                premises := [.Fr c]
                newTermMetaCount := 0
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem }]
  sourceActionTermVarsFromAFP := by
    intro src hmem; simp at hmem; subst hmem; intro tv htv; simp at htv
  complete := by
    intro dt i tv htraces hvalid _hconc hfact
    refine ⟨_, List.Mem.head _, tv, fun id _ => rfl, trivial, ?_⟩
    intro p hp; simp at hp; subst hp
    simp [FactPattern.eval]
    -- Register(a.eval tv, b.eval tv, c.eval tv) is at step i
    -- Only registerPsk produces Register; it has Fr(psk) as a premise
    have ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hfact
    match r with
    | .builtIn bir => cases bir <;> simp [ActionFactPattern.eval] at hL
    | .protocol pr =>
      cases pr with
      | registerPsk hfr hA hB =>
        simp [ActionFactPattern.eval] at hL
        obtain ⟨ha, hb, hc⟩ := hL
        rw [hc]
        exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | revealPsk => simp [ActionFactPattern.eval] at hL
      | initA _ _ _ => simp [ActionFactPattern.eval] at hL
      | initB _ _ _ => simp [ActionFactPattern.eval] at hL
      | i1Send _ => simp [ActionFactPattern.eval] at hL
      | r1Receive => simp [ActionFactPattern.eval] at hL
      | b2Send => simp [ActionFactPattern.eval] at hL
      | a2Receive _ => simp [ActionFactPattern.eval] at hL

/-- AFSE for Reveal(t): produced by revealPsk.
    Meta vars: 0=A, 1=B, 2=psk (t may be either A or B). -/
def revealAFSE (t : TermVar) : @ActionFactSourceEnumeration MinimalProtocol (.Reveal t) where
  sources := [{ name := "revealPsk"
                newConstraints := fun _dt _tv => True
                premises := [.Psk (.metaVar ⟨0⟩) (.metaVar ⟨1⟩) (.metaVar ⟨2⟩)]
                newTermMetaCount := 3
                actionFacts := []
                actionFactsSound := by intro afp hmem; simp at hmem }]
  sourceActionTermVarsFromAFP := by
    intro src hmem; simp at hmem; subst hmem; intro tv htv; simp at htv
  complete := by
    intro dt i tv htraces hvalid _hconc hfact
    have ⟨P, L, Q, r, hraa, hL⟩ := detailedAtIdx_ruleAppliedAt hfact
    match r with
    | .builtIn bir => cases bir <;> simp [ActionFactPattern.eval] at hL
    | .protocol pr =>
      cases pr with
      | @revealPsk A B psk =>
        -- Only revealPsk produces Reveal; P = {Psk A B psk}
        let tv' : TermValuation := fun id =>
          match id.val with
          | 0 => A | 1 => B | 2 => psk | _ => tv id
        refine ⟨_, List.Mem.head _, tv', ?_, trivial, ?_⟩
        · intro id hid; dsimp only at hid; simp only [tv']
          split <;> first | rfl | omega
        · intro p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
          simp only [FactPattern.eval, TermPattern.metaVar, TermPattern.eval, TermVar.eval, tv']
          exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp [ActionFactPattern.eval] at hL
      | initA _ _ _ => simp [ActionFactPattern.eval] at hL
      | initB _ _ _ => simp [ActionFactPattern.eval] at hL
      | i1Send _ => simp [ActionFactPattern.eval] at hL
      | r1Receive => simp [ActionFactPattern.eval] at hL
      | b2Send => simp [ActionFactPattern.eval] at hL
      | a2Receive _ => simp [ActionFactPattern.eval] at hL

-- ============================================================================
-- AFSE Lookup
-- ============================================================================

/-- AFSE lookup for MinimalPSK protocol.
    Maps each action fact pattern to its ActionFactSourceEnumeration. -/
def minimalPSKAfseLookup : (afp : ActionFactPattern) → Option (@ActionFactSourceEnumeration MinimalProtocol afp)
  | .Running a b c => some (runningAFSE a b c)
  | .Commit a b c => some (commitAFSE a b c)
  | .Secret a b c => some (secretAFSE a b c)
  | .Honest t => some (honestAFSE t)
  | .Fresh t => some (freshAFSE t)
  | .Register a b c => some (registerAFSE a b c)
  | .Reveal t => some (revealAFSE t)
  | _ => none

-- ============================================================================
-- Example: Proving Running → Fresh for MinimalPSK
-- ============================================================================

/-- The initial backward search state for: "Running at step i implies Fresh exists."
    Encodes the negation: assumes ¬∃ j, Fresh(n) @ j, and that Running(...) @ i holds,
    then searches for sources of Setup_I(I, ?sid, R, ?psk) and Fr(n) to derive
    a contradiction. -/
def runningImpliesFreshState (I R n : Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol
  (fun dt _tv => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i)
  [.factGoal (.Setup_I (.skolem "I" I) (.metaVar ⟨0⟩) (.skolem "R" R) (.metaVar ⟨1⟩)) (.skolem "i" i),
   .factGoal (.Fr (.skolem "n" n)) (.skolem "i" i)]
  [] [.notExists (.Fresh (.skolem "n" n))] ⟨0⟩ ⟨2⟩

-- ============================================================================
-- Supporting Lemmas
-- ============================================================================

private lemma runningImpliesFresh_actionConstraintInvariant (I R n : Term) (i : Nat) :
    ActionConstraintInvariant (runningImpliesFreshState I R n i) := by
  intro ac hac dt tv htraces hvalid hconst
  simp only [runningImpliesFreshState] at hac hconst
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hac
  subst hac
  simp only [ActionExistenceConstraint.semanticMeaning, ActionFactPattern.eval, TermVar.eval]
  exact hconst.1

private lemma runningImpliesFresh_skolemConsistentAll (I R n : Term) (i : Nat) :
    (runningImpliesFreshState I R n i).skolemConsistentAll := by
  unfold BackwardSearchState.skolemConsistentAll SkolemConsistent runningImpliesFreshState
  intro name t1 t2 h1 h2
  simp [ActionExistenceConstraint.termVars, ActionFactPattern.termVars,
    BackwardSearchGoal.termVars, FactPattern.termVars, TermPattern.termVars]
    at h1 h2 ⊢
  rcases h1 with h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 <;>
    rcases h1 with ⟨hn1, ht1⟩ <;>
    rcases h2 with ⟨hn2, ht2⟩ <;>
    subst hn1 <;> simp at hn2 <;> subst ht1 ht2 <;> rfl

private lemma runningImpliesFresh_wf (I R n : Term) (i : Nat) : (runningImpliesFreshState I R n i).wf := by
  refine ⟨?_, ?_, ?_⟩
  · -- indexConstraints = []
    simp [runningImpliesFreshState]
  · -- goals
    intro g hg
    simp [runningImpliesFreshState] at hg
    rcases hg with rfl | rfl
    · simp [IndexVar.metaLt, FactPattern.metaLt, TermPattern.metaLt,
        TermPattern.skolem, TermPattern.metaVar, TermVar.metaLt, runningImpliesFreshState]
      decide
    · simp [IndexVar.metaLt, FactPattern.metaLt, TermPattern.metaLt,
        TermPattern.skolem, TermPattern.metaVar, TermVar.metaLt, runningImpliesFreshState]
  · -- constraints invariance
    simp [runningImpliesFreshState]

-- ============================================================================
-- Proof Replay and Main Theorem
-- ============================================================================

def runningImpliesFreshReplay1 : ProofReplay :=
  .step 1 <| -- Fr(n) at i → fr
  .contradiction

/-- The proof replay tree for Running → Fresh.
    Each `.step goalIdx` resolves the first open goal with its unique source:
    - Step 0: Setup_I(I, ?t0, R, ?t1) at i → initA (produces Fr(?t0) and Psk(I, R, ?t1) subgoals)
    - Step 0: Fr(?t0) at ?i0 → fr
    - Step 0: Psk(I, R, ?t1) at ?i0 → registerPsk (produces Fr(?t1) subgoal)
    - Step 0: Fr(?t1) at ?i2 → fr
    - Step 0: Fr(n) at i → fr (produces Fresh(n) ∃-constraint, contradicting ¬∃ j, Fresh(n))
    - contradiction: hasActionContradiction detects Fresh(n) ∃ vs ¬∃ -/
def runningImpliesFreshReplay2 : ProofReplay :=
  .step 0 <| -- Setup_I(I, ?t0, R, ?t1) at i → initA
  .step 0 <| -- Fr(?t0) at ?i0 → fr
  .step 0 <| -- Psk(I, R, ?t1) at ?i0 → registerPsk
  .step 0 <| -- Fr(?t1) at ?i2 → fr
  .step 0 <| -- Fr(n) at i → fr
  .contradiction

set_option maxHeartbeats 1000000

/-- The replay validates (checked by kernel reduction). -/
theorem runningImpliesFresh_replay_valid1 (I R n : Term) (i : Nat) :
    validateReplay (runningImpliesFreshState I R n i) minimalPSKFseLookup
      (runningImpliesFresh_wf I R n i) runningImpliesFreshReplay1 = true := by
  dsimp [validateReplay, runningImpliesFreshReplay1, performStep,
    runningImpliesFreshState, minimalPSKFseLookup, factResolutionStep,
    goalResolution, frSourceEnumeration,
    BackwardSearchState.hasActionContradiction]
  rfl

theorem runningImpliesFresh_replay_valid2 (I R n : Term) (i : Nat) :
    validateReplay (runningImpliesFreshState I R n i) minimalPSKFseLookup
      (runningImpliesFresh_wf I R n i) runningImpliesFreshReplay2 = true := by
  dsimp [validateReplay, runningImpliesFreshReplay2, performStep,
    runningImpliesFreshState, minimalPSKFseLookup, factResolutionStep,
    goalResolution, frSourceEnumeration, setupISourceEnumeration,
    pskSourceEnumeration, BackwardSearchState.hasActionContradiction]
  rfl

/-- Main theorem: Running(R, I, ⟨⟨I, R⟩, n⟩) at step i implies ∃ j, Fresh(n) at j.
    Proved by contradiction: the negation state `runningImpliesFreshState` contradicts
    all valid detailed traces, established via `replayToProof`. -/
theorem runningImpliesFresh_contradicted (I R n : Term) (i : Nat) :
    ∀ dt, (runningImpliesFreshState I R n i).contradicts dt :=
  replayToProof (runningImpliesFreshState I R n i) minimalPSKFseLookup
    runningImpliesFreshReplay1
    (runningImpliesFresh_actionConstraintInvariant I R n i)
    (runningImpliesFresh_skolemConsistentAll I R n i)
    (runningImpliesFresh_wf I R n i)
    (runningImpliesFresh_replay_valid1 I R n i)

set_option maxHeartbeats 200000

-- ============================================================================
-- Bridge: From Backward Search to Security Property (actionGoal pattern)
-- ============================================================================

/-- Backward search state for "Running → Fresh" using an actionGoal.
    Unlike `runningImpliesFreshState` (which uses factGoals), this version
    has a single actionGoal that directly matches the constraint, enabling a
    trivial soundness bridge to the trace-level security property. -/
def runningImpliesFreshState_ag (I R n : Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol
  (fun dt _tv =>
    (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧
    @detailedAtIdx MinimalProtocol dt
      (ActionFact.Running (Term.Const "R") (Term.Const "I")
        (Term.Pair (Term.Pair I R) n)) i)
  [.actionGoal
    (.Running (.concrete (Term.Const "R")) (.concrete (Term.Const "I"))
      (.concrete (Term.Pair (Term.Pair I R) n)))
    (.concrete i)]
  [] [.notExists (.Fresh (.concrete n))] ⟨0⟩ ⟨0⟩

/-- Bridge the initial action goal to the existing fact-goal replay proof.

This is the proof-bearing counterpart of the first operational move made by
`performActionStep` for the concrete `Running("R", "I", <<I, R>, n>)` goal:
the only matching source is `i1Send`, whose premises are `Setup_I(I, sid, R, psk)`
and `Fr(n)` at the same index. Once those fact goals are established, the
existing replay proof closes the branch. -/
theorem runningImpliesFresh_ag_contradicted (I R n : Term) (i : Nat) :
    ∀ dt, (runningImpliesFreshState_ag I R n i).contradicts dt := by
  intro dt htraces hvalid tv hconst v hic
  by_contra hnotContra
  push_neg at hnotContra
  have haction :
      @detailedAtIdx MinimalProtocol dt
        (ActionFact.Running (Term.Const "R") (Term.Const "I")
          (Term.Pair (Term.Pair I R) n)) i := hconst.2
  let afp : ActionFactPattern :=
    .Running (.concrete (Term.Const "R")) (.concrete (Term.Const "I"))
      (.concrete (Term.Pair (Term.Pair I R) n))
  have hconc : ∀ x ∈ afp.termVars, x.isConcrete := by
    intro x hx
    simp [afp, ActionFactPattern.termVars] at hx
    rcases hx with rfl | rfl | rfl <;> simp [TermVar.isConcrete]
  obtain ⟨src, hsrc, tv', _htv', _hnew, hprems⟩ :=
    (runningAFSE (.concrete (Term.Const "R")) (.concrete (Term.Const "I"))
      (.concrete (Term.Pair (Term.Pair I R) n))).complete
      dt i tv htraces hvalid hconc haction
  simp [runningAFSE, TermVar.canMatch, TermVar.pairFst, TermVar.pairSnd] at hsrc
  subst src
  have hSetup :
      factOccursAt dt
        ((FactPattern.Setup_I (.skolem "I" I) (.metaVar ⟨0⟩)
          (.skolem "R" R) (.metaVar ⟨1⟩)).eval tv') i := by
    have h :=
      hprems
        (.Setup_I (.concrete I) (.metaVar ⟨0⟩)
          (.concrete R) (.metaVar ⟨1⟩))
        (by simp)
    simpa [FactPattern.eval, TermPattern.eval, TermVar.eval] using h
  have hFr :
      factOccursAt dt
        ((FactPattern.Fr (.skolem "n" n)).eval tv') i := by
    have h :=
      hprems (.Fr (.concrete n))
        (by simp)
    simpa [FactPattern.eval, TermPattern.eval, TermVar.eval] using h
  have hcontra :=
    runningImpliesFresh_contradicted I R n i dt htraces hvalid tv'
      ⟨hconst.1, haction⟩ (fun _ => 0) (by simp [runningImpliesFreshState])
  obtain ⟨g, hg, hgneg⟩ := hcontra
  simp [runningImpliesFreshState] at hg
  rcases hg with rfl | rfl
  · exact hgneg hSetup
  · exact hgneg hFr
