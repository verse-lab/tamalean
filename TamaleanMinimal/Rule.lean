import TamaleanMinimal.BuiltIn

-- ============================================================================
-- Protocol-Specific Rules for the Minimal PSK Protocol
-- ============================================================================

/-- Protocol-specific rules for the minimal PSK example protocol -/
inductive MinimalProtocolRule : Premise → ActionLabel → Conclusion → Prop where
  -- Environment rules
  | registerPsk (hpsk : IsFresh psk) (hA : IsConst A) (hB : IsConst B) :
      MinimalProtocolRule { TamarinFact.Fr psk } { ActionFact.Register A B psk } { TamarinFact.Psk A B psk }
  | revealPsk :
      MinimalProtocolRule { TamarinFact.Psk A B psk } { ActionFact.Reveal A, ActionFact.Reveal B } { TamarinFact.Out psk }

  -- Setup rules (duplicate Psk to model persistence)
  | initA (hid : IsFresh sid) (hI : IsConst I) (hR : IsConst R) :
      MinimalProtocolRule
        { TamarinFact.Fr sid, TamarinFact.Psk I R psk }
        ∅
        { TamarinFact.Setup_I I sid R psk, TamarinFact.Psk I R psk }
  | initB (hid : IsFresh sid) (hI : IsConst I) (hR : IsConst R) :
      MinimalProtocolRule
        { TamarinFact.Fr sid, TamarinFact.Psk I R psk }
        ∅
        { TamarinFact.Setup_R R sid I psk, TamarinFact.Psk I R psk }

  -- Protocol step 1: Initiator sends
  | i1Send (hn : IsFresh n) :
      MinimalProtocolRule
        { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n }
        { ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n) }
        { TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out (Term.SEnc (Term.Pair (Term.Const "1") n) psk) }

  -- Protocol step 1: Responder receives
  | r1Receive :
      MinimalProtocolRule
        { TamarinFact.Setup_R R sid I psk, TamarinFact.In (Term.SEnc (Term.Pair (Term.Const "1") n) psk) }
        ∅
        { TamarinFact.St_R_1 R sid I psk n }

  -- Protocol step 2: Responder sends
  | b2Send :
      MinimalProtocolRule
        { TamarinFact.St_R_1 R sid I psk n }
        { ActionFact.Secret R I n,
          ActionFact.Running (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
          ActionFact.Commit (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n),
          ActionFact.Honest R, ActionFact.Honest I }
        { TamarinFact.St_R_2 R sid I psk n, TamarinFact.Out (Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk) }

  -- Protocol step 2: Initiator receives
  | a2Receive (hn : IsFresh n) :
      MinimalProtocolRule
        { TamarinFact.St_I_1 I sid R psk n, TamarinFact.In (Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk) }
        { ActionFact.Finish,
          ActionFact.Secret I R n,
          ActionFact.Commit (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
          ActionFact.Honest I, ActionFact.Honest R }
        { TamarinFact.St_I_2 I sid R psk n }

-- ============================================================================
-- Protocol Instance: Proving MinimalProtocolRule satisfies the Protocol assumptions
-- ============================================================================

/-- MinimalProtocolRule satisfies the Protocol assumptions:
    - No protocol rule produces Fr facts (only the built-in fr rule can) -/
instance MinimalProtocol : Protocol where
  ProtocolRule := MinimalProtocolRule
  protocol_no_Fr := by
    intro P L Q f hRule
    cases hRule <;> simp

-- ============================================================================
-- Type Aliases for Convenience
-- ============================================================================

/-- MinimalRule combines built-in rules with MinimalProtocolRule -/
abbrev MinimalRule := Rule MinimalProtocol

/-- Convenience abbreviations using the MinimalProtocol instance -/
abbrev MinimalDetailedTrace := DetailedTrace MinimalProtocol
abbrev MinimalRuleApplication := RuleApplication MinimalProtocol

-- ============================================================================
-- Protocol-Specific Fact Production Lemmas
-- ============================================================================

-- Psk is only originally created by registerPsk (with Register action and Fr premise)
-- or passed through by initA/initB (where Psk is also in the premise)
lemma Psk_only_from_registerPsk_or_passthrough {r : MinimalRule P L Q} :
    TamarinFact.Psk A B psk ∈ Q →
    (ActionFact.Register A B psk ∈ L ∧ TamarinFact.Fr psk ∈ P) ∨
    (TamarinFact.Psk A B psk ∈ P) := by
  intro hPsk
  cases r with
  | builtIn bir => cases bir <;> simp at hPsk
  | protocol pr => cases pr <;> simp_all

-- These helper lemmas are simplified for the extended protocol
-- The key insight is that simp can handle most cases automatically

-- Register action only comes from registerPsk
lemma Register_only_from_registerPsk {r : MinimalRule P L Q} :
    ActionFact.Register A B psk ∈ L →
    TamarinFact.Fr psk ∈ P ∧ TamarinFact.Psk A B psk ∈ Q := by
  intro hReg
  cases r with
  | builtIn bir => cases bir <;> simp at hReg
  | protocol pr =>
    cases pr with
    | @registerPsk psk' A' B' hfr hA hB =>
      simp at hReg
      obtain ⟨hA', hB', hpsk'⟩ := hReg
      subst hA' hB' hpsk'
      simp
    | revealPsk => simp at hReg
    | initA _ _ _ => simp at hReg
    | initB _ _ _ => simp at hReg
    | i1Send _ => simp at hReg
    | r1Receive => simp at hReg
    | b2Send => simp at hReg
    | a2Receive _ => simp at hReg

-- Reveal action only comes from revealPsk
lemma Reveal_only_from_revealPsk {r : MinimalRule P L Q} :
    ActionFact.Reveal t ∈ L →
    ∃ A B psk, (t = A ∨ t = B) ∧ TamarinFact.Psk A B psk ∈ P ∧ TamarinFact.Out psk ∈ Q := by
  intro hReveal
  cases r with
  | builtIn bir => cases bir <;> simp at hReveal
  | protocol pr =>
    cases pr with
    | registerPsk _ _ _ => simp at hReveal
    | @revealPsk A' B' psk' =>
      simp at hReveal
      cases hReveal with
      | inl h => exact ⟨A', B', psk', Or.inl h, by simp, by simp⟩
      | inr h => exact ⟨A', B', psk', Or.inr h, by simp, by simp⟩
    | initA _ _ _ => simp at hReveal
    | initB _ _ _ => simp at hReveal
    | i1Send _ => simp at hReveal
    | r1Receive => simp at hReveal
    | b2Send => simp at hReveal
    | a2Receive _ => simp at hReveal

-- ============================================================================
-- Protocol-Specific Uniqueness Lemmas
-- ============================================================================

-- Psk uniqueness follows from Fr linearity
-- If Psk A1 B1 psk and Psk A2 B2 psk both occur, then A1 = A2 and B1 = B2
-- This is because:
-- 1. Psk is originally produced only by registerPsk (initA/initB just pass through)
-- 2. registerPsk consumes Fr
-- 3. Fr can only be consumed once (Fr linearity)
-- 4. So there's only one registerPsk that produces Psk for a given psk

-- Helper: trace Psk back to registerPsk (uses strong induction on trace index)
-- The key insight is that Psk with a given psk value can only originate from
-- registerPsk (initA/initB just pass through with same A,B,psk).
lemma Psk_traceback (hdt : DetailedTraces (Proto := MinimalProtocol) dt)
    (hPsk : factOccursAt dt (TamarinFact.Psk A B psk) i) :
    ∃ j, j < i ∧ ∃ (hfr : IsFresh psk) (hA : IsConst A) (hB : IsConst B),
      ruleAppliedAt dt (Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)) j := by
  induction i using Nat.strong_induction_on with
  | _ n ih =>
    apply factOccursAt_ruleAppliedAt at hPsk
    obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hPsk
    -- Psk A B psk ∈ Q means r produced this Psk
    -- The only rules that produce Psk are: registerPsk, initA, initB
    match r with
    | Rule.builtIn bir =>
      cases bir <;> simp at hq
    | Rule.protocol pr =>
      match pr with
      | MinimalProtocolRule.registerPsk hfr' hA' hB' =>
        -- registerPsk: produces Psk A' B' psk'
        simp at hq
        obtain ⟨hA_eq, hB_eq, hpsk_eq⟩ := hq
        subst hA_eq hB_eq hpsk_eq
        exact ⟨idx, hidx, hfr', hA', hB', hraa⟩
      | MinimalProtocolRule.revealPsk => simp at hq
      | MinimalProtocolRule.initA hid hI hR =>
        -- initA: premise = { Fr sid, Psk I R psk' }, conclusion = { Setup_I ..., Psk I R psk' }
        simp at hq
        obtain ⟨hA_eq, hB_eq, hpsk_eq⟩ := hq
        -- Substitute first so A, B, psk are unified with the rule's params
        subst hA_eq hB_eq hpsk_eq
        -- Now A, B, psk refer to the rule's implicit I, R, psk params
        have hraa' := ruleAppliedAt_factOccursAt (Rule.protocol (MinimalProtocolRule.initA hid hI hR))
          (by simp : TamarinFact.Psk A B psk ∈ _) hraa
        have hih := ih idx hidx hraa'
        obtain ⟨j, hj_lt, hfr, hA', hB', hraa''⟩ := hih
        exact ⟨j, Nat.lt_trans hj_lt hidx, hfr, hA', hB', hraa''⟩
      | MinimalProtocolRule.initB hid hI hR =>
        -- initB: premise = { Fr sid, Psk I R psk' }, conclusion = { Setup_R ..., Psk I R psk' }
        simp at hq
        obtain ⟨hA_eq, hB_eq, hpsk_eq⟩ := hq
        -- Substitute first so A, B, psk are unified with the rule's params
        subst hA_eq hB_eq hpsk_eq
        have hraa' := ruleAppliedAt_factOccursAt (Rule.protocol (MinimalProtocolRule.initB hid hI hR))
          (by simp : TamarinFact.Psk A B psk ∈ _) hraa
        have hih := ih idx hidx hraa'
        obtain ⟨j, hj_lt, hfr, hA', hB', hraa''⟩ := hih
        exact ⟨j, Nat.lt_trans hj_lt hidx, hfr, hA', hB', hraa''⟩
      | MinimalProtocolRule.i1Send _ => simp at hq
      | MinimalProtocolRule.r1Receive => simp at hq
      | MinimalProtocolRule.b2Send => simp at hq
      | MinimalProtocolRule.a2Receive _ => simp at hq

-- Main uniqueness lemma: Psk facts with the same psk have the same A, B
-- This follows from the fact that registerPsk is the only original source of Psk,
-- and Fr linearity ensures there's only one registerPsk for each psk value.
lemma Psk_unique_for_psk_detailed (hdt : DetailedTraces (Proto := MinimalProtocol) dt) :
    factOccursAt dt (TamarinFact.Psk A1 B1 psk) i →
    factOccursAt dt (TamarinFact.Psk A2 B2 psk) j →
    A1 = A2 ∧ B1 = B2 := by
  intro hPsk1 hPsk2
  -- Trace both Psk facts back to their origin registerPsk
  have htrace1 := Psk_traceback hdt hPsk1
  have htrace2 := Psk_traceback hdt hPsk2
  obtain ⟨j1, _, hfr1, hA1, hB1, hraa1⟩ := htrace1
  obtain ⟨j2, _, hfr2, hA2, hB2, hraa2⟩ := htrace2
  -- Both registerPsk rules consume Fr psk
  have hFr1 : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr psk } : Premise) := by simp
  have hFr2 : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr psk } : Premise) := by simp
  -- By Fr linearity, they occur at the same index
  have hj_eq := Fr_linear_detailed hdt hraa1 hraa2 hFr1 hFr2
  subst hj_eq
  -- By Q uniqueness, the conclusions are equal
  have hQ_eq := ruleAppliedAt_Q_unique hraa1 hraa2
  -- Conclusions are {Psk A1 B1 psk} and {Psk A2 B2 psk}
  -- From {Psk A1 B1 psk} = {Psk A2 B2 psk}, derive element equality
  have h1 : TamarinFact.Psk A1 B1 psk ∈ ({TamarinFact.Psk A1 B1 psk} : Conclusion) := by simp
  rw [hQ_eq] at h1
  simp at h1
  exact h1
