import TamaleanMinimal.BuiltIn

-- ============================================================================
-- Protocol-Specific Rules for the Minimal PSK Protocol
-- ============================================================================

/-- Protocol-specific rules for the minimal PSK example protocol -/
inductive MinimalProtocolRule : Premise → ActionLabel → Conclusion → Prop where
  | registerPsk (hpsk : IsFresh psk) (hA : IsConst A) (hB : IsConst B) :
      MinimalProtocolRule { TamarinFact.Fr psk } { ActionFact.Register A B psk } { TamarinFact.Psk A B psk }
  | revealPsk :
      MinimalProtocolRule { TamarinFact.Psk A B psk } { ActionFact.Reveal A, ActionFact.Reveal B } { TamarinFact.Out psk }

-- ============================================================================
-- Protocol Instance: Proving MinimalProtocolRule satisfies the Protocol assumptions
-- ============================================================================

/-- MinimalProtocolRule satisfies the Protocol assumptions:
    - No protocol rule produces Fr facts (only the built-in fr rule can) -/
instance MinimalProtocol : Protocol where
  ProtocolRule := MinimalProtocolRule
  protocol_no_Fr := by
    intro P L Q f hRule
    cases hRule with
    | registerPsk _ _ _ => simp
    | revealPsk => simp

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
  | protocol pr =>
    cases pr with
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
  | protocol pr =>
    cases pr with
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
  | protocol pr =>
    cases pr with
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
  | protocol pr =>
    cases pr with
    | registerPsk _ _ _ => simp at hReveal
    | @revealPsk A' B' psk' =>
      simp at hReveal
      cases hReveal with
      | inl h => exact ⟨A', B', psk', Or.inl h, by simp, by simp⟩
      | inr h => exact ⟨A', B', psk', Or.inr h, by simp, by simp⟩

-- ============================================================================
-- Protocol-Specific Uniqueness Lemmas
-- ============================================================================

-- Psk uniqueness follows from Fr linearity
-- If Psk A1 B1 psk and Psk A2 B2 psk both occur, then A1 = A2 and B1 = B2
-- This is because:
-- 1. Psk is only produced by registerPsk
-- 2. registerPsk consumes Fr
-- 3. Fr can only be consumed once (Fr linearity)
-- 4. So there's only one registerPsk that produces Psk for a given psk
lemma Psk_unique_for_psk_detailed (hdt : DetailedTraces (Proto := MinimalProtocol) dt)
    (hvalid : DetailedValid dt) :
    factOccursAt dt (TamarinFact.Psk A1 B1 psk) i →
    factOccursAt dt (TamarinFact.Psk A2 B2 psk) j →
    A1 = A2 ∧ B1 = B2 := by
  intro hPsk1 hPsk2
  -- Psk is only produced by registerPsk
  apply factOccursAt_ruleAppliedAt at hPsk1
  apply factOccursAt_ruleAppliedAt at hPsk2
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
  | protocol pr1 =>
    cases pr1 with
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
      | protocol pr2 =>
        cases pr2 with
        | @registerPsk psk2 A2' B2' hfr2 hA2 hB2 =>
          simp at hPsk_in_Q2
          obtain ⟨hA2_eq, hB2_eq, hpsk2_eq⟩ := hPsk_in_Q2
          -- Both rules consume Fr(psk)
          have hFr1 : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr psk1 } : Premise) := by simp [hpsk1_eq]
          have hFr2 : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr psk2 } : Premise) := by simp [hpsk2_eq]
          -- By Fr_linear_detailed, idx1 = idx2
          have hidx_eq := Fr_linear_detailed hdt hvalid hraa1 hraa2 hFr1 hFr2
          subst hidx_eq
          -- At the same index, the rules have the same action label
          have hL_eq := ruleAppliedAt_L_unique hraa1 hraa2
          -- The action labels are {Register A1' B1' psk1} and {Register A2' B2' psk2}
          -- So A1' = A2' and B1' = B2'
          simp at hL_eq
          obtain ⟨hA_eq', hB_eq', _⟩ := hL_eq
          constructor
          · rw [hA1_eq, hA2_eq, hA_eq']
          · rw [hB1_eq, hB2_eq, hB_eq']
        | revealPsk => simp at hPsk_in_Q2
    | revealPsk => simp at hPsk_in_Q1
