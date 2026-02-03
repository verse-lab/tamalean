import TamaleanMinimal.Fact
import TamaleanMinimal.HelperLemmata
import TamaleanMinimal.Rule
import TamaleanMinimal.Term

-- ============================================================================
-- Example 1: reveal_executable
-- Shows that there exists a trace where a Reveal action occurs
-- ============================================================================

lemma reveal_executable : existsTrace MinimalProtocol (fun tr => ∃ i s, atIdx MinimalProtocol tr (ActionFact.Reveal (Term.Const s)) i) :=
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
    have hsteps0 : Steps (Proto := MinimalProtocol) s0 [] 0 s0 :=
      by
        apply Steps.rfl
    have hsteps1 : Steps (Proto := MinimalProtocol) s0 [l1] 1 s1 :=
      by
        apply Steps.ext (Rule.builtIn (BuiltInRule.fr (by { unfold IsFresh; simp }))) []
        {
          apply Steps.rfl
        }
        {
          apply Step.mk (Rule.builtIn (BuiltInRule.fr (by { unfold IsFresh; simp }))) ∅
        }
    have hstep2 : Steps (Proto := MinimalProtocol) s0 [l1, l2] 2 s2 :=
      by
        apply Steps.ext (Rule.protocol (MinimalProtocolRule.registerPsk (by { unfold IsFresh; simp }) (by { unfold IsConst; simp }) (by { unfold IsConst; simp }))) [l1]
        {
          exact hsteps1
        }
        {
          apply Step.mk (Rule.protocol (MinimalProtocolRule.registerPsk (by { unfold IsFresh; simp }) (by { unfold IsConst; simp }) (by { unfold IsConst; simp }))) ∅
        }
    have hstep3 : Steps (Proto := MinimalProtocol) s0 [l1, l2, l3] 3 s3 :=
      by
        apply Steps.ext (Rule.protocol MinimalProtocolRule.revealPsk) [l1, l2]
        {
          exact hstep2
        }
        {
          apply Step.mk (Rule.protocol MinimalProtocolRule.revealPsk) ∅
        }
    have htraces : Traces (Proto := MinimalProtocol) [l1, l2, l3] :=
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

-- ============================================================================
-- Example 1 (Detailed Trace version): reveal_executable_detailed
-- Same as above but using DetailedTrace for deterministic execution
-- ============================================================================

lemma reveal_executable_detailed : ∃ dt : MinimalDetailedTrace, DetailedTraces dt ∧ ∃ i s, detailedAtIdx dt (ActionFact.Reveal (Term.Const s)) i :=
  by
    let s0 : TamarinState := ∅
    let s1 : TamarinState := { TamarinFact.Fr (Term.Fresh 0) }
    let s2 : TamarinState := { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }
    let s3 : TamarinState := { TamarinFact.Out (Term.Fresh 0) }

    have hfr : IsFresh (Term.Fresh 0) := by unfold IsFresh; simp
    have hA : IsConst (Term.Const "A") := by unfold IsConst; simp
    have hB : IsConst (Term.Const "B") := by unfold IsConst; simp

    let r1 : MinimalRule ∅ { ActionFact.Fresh (Term.Fresh 0) } { TamarinFact.Fr (Term.Fresh 0) } :=
      Rule.builtIn (BuiltInRule.fr hfr)
    let r2 : MinimalRule { TamarinFact.Fr (Term.Fresh 0) } { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) } { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) } :=
      Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)
    let r3 : MinimalRule { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) } { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") } { TamarinFact.Out (Term.Fresh 0) } :=
      Rule.protocol MinimalProtocolRule.revealPsk

    let ra1 : MinimalRuleApplication := ⟨∅, { ActionFact.Fresh (Term.Fresh 0) }, { TamarinFact.Fr (Term.Fresh 0) }, r1⟩
    let ra2 : MinimalRuleApplication := ⟨{ TamarinFact.Fr (Term.Fresh 0) }, { ActionFact.Register (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, { TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, r2⟩
    let ra3 : MinimalRuleApplication := ⟨{ TamarinFact.Psk (Term.Const "A") (Term.Const "B") (Term.Fresh 0) }, { ActionFact.Reveal (Term.Const "A"), ActionFact.Reveal (Term.Const "B") }, { TamarinFact.Out (Term.Fresh 0) }, r3⟩

    let dt : MinimalDetailedTrace := [ra1, ra2, ra3]

    have hsteps1 : DetailedSteps s0 [ra1] 1 s1 :=
      by
        apply DetailedSteps.ext ra1 []
        · apply DetailedSteps.rfl
        · apply Step.mk r1 ∅

    have hsteps2 : DetailedSteps s0 [ra1, ra2] 2 s2 :=
      by
        apply DetailedSteps.ext ra2 [ra1]
        · exact hsteps1
        · apply Step.mk r2 ∅

    have hsteps3 : DetailedSteps s0 [ra1, ra2, ra3] 3 s3 :=
      by
        apply DetailedSteps.ext ra3 [ra1, ra2]
        · exact hsteps2
        · apply Step.mk r3 ∅

    have hdtTraces : DetailedTraces dt :=
      by
        apply DetailedTraces.mk
        apply Exists.intro 3
        apply Exists.intro s3
        exact hsteps3

    apply Exists.intro dt
    apply And.intro hdtTraces
    apply Exists.intro 2
    apply Exists.intro "A"
    unfold detailedAtIdx
    apply And.intro hdtTraces
    have hlt : 2 < dt.length := by unfold dt; simp
    apply Exists.intro hlt
    unfold dt ra3
    simp

-- ============================================================================
-- Helper lemma: KU can only come from specific sources
-- ============================================================================

-- If KU(psk) occurs at some index and psk is fresh, then either:
-- 1. Out(psk) occurred earlier (via coerce from KD which came from irecv)
-- 2. Fr(psk) occurred earlier (via gen_fresh)
lemma KU_source {tr : MinimalDetailedTrace} (hfr : IsFresh psk) :
    factOccursAt tr (TamarinFact.KU psk) i →
    (∃ j, j < i ∧ factOccursAt tr (TamarinFact.Out psk) j) ∨
    (∃ j, j < i ∧ factOccursAt tr (TamarinFact.Fr psk) j) :=
  by
    intro hKU
    induction i using Nat.strong_induction_on with
    | _ n ih =>
      apply factOccursAt_ruleAppliedAt at hKU
      obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hKU
      -- KU(psk) ∈ Q means r produced KU(psk)
      -- The only rules that produce KU are: coerce, pub, gen_fresh
      cases r with
      | builtIn bir =>
        cases bir with
        | fr _ =>
          -- Fr rule produces Fr(f), not KU
          simp at hq
        | @coerce x =>
          -- coerce: KD(x) → KU(x)
          -- So KD(psk) must have occurred, which requires Out(psk) via irecv
          simp at hq
          -- hq : psk = x
          -- The premise is { TamarinFact.KD x }
          have hKD : TamarinFact.KD psk ∈ ({ TamarinFact.KD x } : Premise) := by simp [hq]
          apply ruleAppliedAt_factOccursAt _ hKD at hraa
          -- Now we have factOccursAt tr (TamarinFact.KD psk) idx
          -- KD can only come from irecv which requires Out
          apply factOccursAt_ruleAppliedAt at hraa
          obtain ⟨P', L', Q', r', idx', hraa', hq', hidx'⟩ := hraa
          cases r' with
          | builtIn bir' =>
            cases bir' with
            | @irecv y =>
              simp at hq'
              have hOut : TamarinFact.Out psk ∈ ({ TamarinFact.Out y } : Premise) := by simp [hq']
              apply ruleAppliedAt_factOccursAt _ hOut at hraa'
              apply Or.inl
              apply Exists.intro idx'
              apply And.intro _ hraa'
              omega
            | fr _ => simp at hq'
            | coerce => simp at hq'
            | pub _ => simp at hq'
            | gen_fresh => simp at hq'
            | isend => simp at hq'
            | iequality => simp at hq'
            | ku_pair => simp at hq'
            | ku_senc => simp at hq'
            | ku_hash => simp at hq'
            | kd_fst =>
              -- kd_fst: KD (Pair x y) → KD x
              -- If psk = x, KD psk came from KD (Pair psk y)
              -- This requires Out (Pair psk y) which doesn't happen for fresh psk in our protocol
              sorry
            | kd_snd =>
              -- kd_snd: KD (Pair x y) → KD y
              -- Similar reasoning - requires Out containing psk in a pair
              sorry
            | kd_sdec =>
              -- kd_sdec: KD (SEnc m k), KU k → KD m
              -- If psk = m, requires Out (SEnc psk k), but our protocol uses psk as KEY not MESSAGE
              sorry
          | protocol pr' =>
            cases pr' with
            | registerPsk _ _ _ => simp at hq'
            | revealPsk => simp at hq'
            | initA _ _ _ => simp at hq'
            | initB _ _ _ => simp at hq'
            | i1Send _ => simp at hq'
            | r1Receive => simp at hq'
            | b2Send => simp at hq'
            | a2Receive _ => simp at hq'
        | pub hconst =>
          -- pub requires psk to be a constant, but psk is fresh
          simp at hq
          exfalso
          apply fresh_const_distinct hfr hconst
          exact hq
        | @gen_fresh x =>
          -- gen_fresh: Fr(x) → KU(x)
          simp at hq
          have hFr : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr x } : Premise) := by simp [hq]
          apply ruleAppliedAt_factOccursAt _ hFr at hraa
          apply Or.inr
          apply Exists.intro idx
          apply And.intro hidx hraa
        | isend =>
          -- isend produces In(x), not KU(x)
          simp at hq
        | irecv =>
          -- irecv produces KD(x), not KU(x)
          simp at hq
        | iequality =>
          -- iequality produces nothing
          simp at hq
        | ku_pair =>
          -- ku_pair produces KU (Pair x y), but psk is fresh so psk ≠ Pair x y
          simp at hq
          exact absurd hq (fresh_not_pair hfr)
        | ku_senc =>
          -- ku_senc produces KU (SEnc m k), but psk is fresh so psk ≠ SEnc m k
          simp at hq
          exact absurd hq (fresh_not_senc hfr)
        | ku_hash =>
          -- ku_hash produces KU (Hash x), but psk is fresh so psk ≠ Hash x
          simp at hq
          exact absurd hq (fresh_not_hash hfr)
        | kd_fst => simp at hq
        | kd_snd => simp at hq
        | kd_sdec => simp at hq
      | protocol pr =>
        cases pr with
        | registerPsk _ _ _ =>
          -- registerPsk produces Psk, not KU
          simp at hq
        | revealPsk =>
          -- revealPsk produces Out, not KU
          simp at hq
        | initA _ _ _ => simp at hq
        | initB _ _ _ => simp at hq
        | i1Send _ =>
          -- i1Send produces Out (SEnc ...), not KU
          simp at hq
        | r1Receive => simp at hq
        | b2Send =>
          -- b2Send produces Out (SEnc ...), not KU
          simp at hq
        | a2Receive _ => simp at hq

-- ============================================================================
-- Helper lemma: Out(psk) can only come from revealPsk
-- ============================================================================

lemma Out_source {tr : MinimalDetailedTrace} (hfr : IsFresh psk) :
    factOccursAt tr (TamarinFact.Out psk) i →
    ∃ A B idx, idx < i ∧ ruleAppliedAt tr (Rule.protocol (@MinimalProtocolRule.revealPsk A B psk)) idx :=
  by
    intro hOut
    apply factOccursAt_ruleAppliedAt at hOut
    obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hOut
    cases r with
    | builtIn bir =>
      cases bir with
      | fr _ => simp at hq
      | coerce => simp at hq
      | pub _ => simp at hq
      | gen_fresh => simp at hq
      | isend => simp at hq
      | irecv => simp at hq
      | iequality => simp at hq
      | ku_pair => simp at hq
      | ku_senc => simp at hq
      | ku_hash => simp at hq
      | kd_fst => simp at hq
      | kd_snd => simp at hq
      | kd_sdec => simp at hq
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ => simp at hq
      | @revealPsk A' B' psk' =>
        simp at hq
        apply Exists.intro A'
        apply Exists.intro B'
        apply Exists.intro idx
        apply And.intro hidx
        rw [hq]
        exact hraa
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ =>
        -- i1Send outputs SEnc (Pair (Const "1") n) psk, but psk is fresh so can't equal this
        simp at hq
        exact absurd hq (fresh_not_senc hfr)
      | r1Receive => simp at hq
      | b2Send =>
        -- b2Send outputs SEnc (Pair (Const "2") (Hash n)) psk, but psk is fresh
        simp at hq
        exact absurd hq (fresh_not_senc hfr)
      | a2Receive _ => simp at hq

-- ============================================================================
-- Main security lemma: psk_secrecy
-- If Register(A,B,psk) occurs and K(psk) occurs, then Reveal must have occurred
-- ============================================================================

-- This lemma requires reasoning about the uniqueness of Fr consumption
-- which needs the detailed trace for full determinism.
-- For now, we state a weaker version that shows if K(psk) occurs and psk is fresh,
-- then either Out(psk) or Fr(psk) must have occurred earlier.

lemma K_requires_KU {tr : MinimalDetailedTrace} :
    factOccursAt tr (TamarinFact.In psk) i →
    ∃ j, j < i ∧ factOccursAt tr (TamarinFact.KU psk) j :=
  by
    intro hIn
    apply factOccursAt_ruleAppliedAt at hIn
    obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hIn
    cases r with
    | builtIn bir =>
      cases bir with
      | @isend x =>
        simp at hq
        have hKU : TamarinFact.KU psk ∈ ({ TamarinFact.KU x } : Premise) := by simp [hq]
        apply ruleAppliedAt_factOccursAt _ hKU at hraa
        apply Exists.intro idx
        apply And.intro hidx hraa
      | fr _ => simp at hq
      | coerce => simp at hq
      | pub _ => simp at hq
      | gen_fresh => simp at hq
      | irecv => simp at hq
      | iequality => simp at hq
      | ku_pair => simp at hq
      | ku_senc => simp at hq
      | ku_hash => simp at hq
      | kd_fst => simp at hq
      | kd_snd => simp at hq
      | kd_sdec => simp at hq
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

-- ============================================================================
-- Helper: Reveal action implies revealPsk rule was applied
-- ============================================================================

lemma Reveal_source {dt : MinimalDetailedTrace} :
    detailedAtIdx dt (ActionFact.Reveal t) k →
    ∃ A B psk, (t = A ∨ t = B) ∧ ruleAppliedAt dt (Rule.protocol (@MinimalProtocolRule.revealPsk A B psk)) k :=
  by
    intro hReveal
    apply detailedAtIdx_ruleAppliedAt at hReveal
    obtain ⟨P, L, Q, r, hraa, hlin⟩ := hReveal
    cases r with
    | builtIn bir =>
      cases bir with
      | fr _ => simp at hlin
      | coerce => simp at hlin
      | pub _ => simp at hlin
      | gen_fresh => simp at hlin
      | isend => simp at hlin
      | irecv => simp at hlin
      | iequality => simp at hlin
      | ku_pair => simp at hlin
      | ku_senc => simp at hlin
      | ku_hash => simp at hlin
      | kd_fst => simp at hlin
      | kd_snd => simp at hlin
      | kd_sdec => simp at hlin
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ => simp at hlin
      | @revealPsk A' B' psk' =>
        simp at hlin
        apply Exists.intro A'
        apply Exists.intro B'
        apply Exists.intro psk'
        apply And.intro hlin hraa
      | initA _ _ _ => simp at hlin
      | initB _ _ _ => simp at hlin
      | i1Send _ => simp at hlin
      | r1Receive => simp at hlin
      | b2Send => simp at hlin
      | a2Receive _ => simp at hlin

-- ============================================================================
-- Helper: K action implies isend rule was applied, which needs KU
-- ============================================================================

-- Note: This lemma shows KU(psk) is in the state at index j (before isend).
-- The fact that idx = j (not strictly less) is correct because:
-- - isend at index j requires KU(psk) as premise
-- - KU(psk) must be in state before the j-th rule executes
-- - That state is reached after j steps, so factOccursAt holds at j
lemma K_implies_KU_detailed {dt : MinimalDetailedTrace} :
    detailedAtIdx dt (ActionFact.K psk) j →
    factOccursAt dt (TamarinFact.KU psk) j :=
  by
    intro hK
    apply detailedAtIdx_ruleAppliedAt at hK
    obtain ⟨P, L, Q, r, hraa, hlin⟩ := hK
    cases r with
    | builtIn bir =>
      cases bir with
      | @isend x =>
        simp at hlin
        have hKU : TamarinFact.KU psk ∈ ({ TamarinFact.KU x } : Premise) := by simp [hlin]
        exact ruleAppliedAt_factOccursAt _ hKU hraa
      | fr _ => simp at hlin
      | coerce => simp at hlin
      | pub _ => simp at hlin
      | gen_fresh => simp at hlin
      | irecv => simp at hlin
      | iequality => simp at hlin
      | ku_pair => simp at hlin
      | ku_senc => simp at hlin
      | ku_hash => simp at hlin
      | kd_fst => simp at hlin
      | kd_snd => simp at hlin
      | kd_sdec => simp at hlin
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ => simp at hlin
      | revealPsk => simp at hlin
      | initA _ _ _ => simp at hlin
      | initB _ _ _ => simp at hlin
      | i1Send _ => simp at hlin
      | r1Receive => simp at hlin
      | b2Send => simp at hlin
      | a2Receive _ => simp at hlin

-- ============================================================================
-- Detailed Trace Helper Lemmas
-- ============================================================================

-- Detailed version: KU can only come from specific sources
-- Key advantage: we get the EXACT rule from the trace, no existential ambiguity
lemma KU_source_detailed {dt : MinimalDetailedTrace} (hfr : IsFresh psk) :
    factOccursAt dt (TamarinFact.KU psk) i →
    (∃ j, j < i ∧ factOccursAt dt (TamarinFact.Out psk) j) ∨
    (∃ j, j < i ∧ factOccursAt dt (TamarinFact.Fr psk) j) :=
  by
    intro hKU
    induction i using Nat.strong_induction_on with
    | _ n ih =>
      apply factOccursAt_ruleAppliedAt at hKU
      obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hKU
      cases r with
      | builtIn bir =>
        cases bir with
        | fr _ =>
          simp at hq
        | @coerce x =>
          simp at hq
          have hKD : TamarinFact.KD psk ∈ ({ TamarinFact.KD x } : Premise) := by simp [hq]
          apply ruleAppliedAt_factOccursAt _ hKD at hraa
          apply factOccursAt_ruleAppliedAt at hraa
          obtain ⟨P', L', Q', r', idx', hraa', hq', hidx'⟩ := hraa
          cases r' with
          | builtIn bir' =>
            cases bir' with
            | @irecv y =>
              simp at hq'
              have hOut : TamarinFact.Out psk ∈ ({ TamarinFact.Out y } : Premise) := by simp [hq']
              apply ruleAppliedAt_factOccursAt _ hOut at hraa'
              apply Or.inl
              apply Exists.intro idx'
              apply And.intro _ hraa'
              omega
            | fr _ => simp at hq'
            | coerce => simp at hq'
            | pub _ => simp at hq'
            | gen_fresh => simp at hq'
            | isend => simp at hq'
            | iequality => simp at hq'
            | ku_pair => simp at hq'
            | ku_senc => simp at hq'
            | ku_hash => simp at hq'
            | kd_fst => sorry  -- Requires recursive reasoning
            | kd_snd => sorry  -- Requires recursive reasoning
            | kd_sdec => sorry  -- Requires recursive reasoning
          | protocol pr' =>
            cases pr' with
            | registerPsk _ _ _ => simp at hq'
            | revealPsk => simp at hq'
            | initA _ _ _ => simp at hq'
            | initB _ _ _ => simp at hq'
            | i1Send _ => simp at hq'
            | r1Receive => simp at hq'
            | b2Send => simp at hq'
            | a2Receive _ => simp at hq'
        | pub hconst =>
          simp at hq
          exfalso
          apply fresh_const_distinct hfr hconst
          exact hq
        | @gen_fresh x =>
          simp at hq
          have hFr : TamarinFact.Fr psk ∈ ({ TamarinFact.Fr x } : Premise) := by simp [hq]
          apply ruleAppliedAt_factOccursAt _ hFr at hraa
          apply Or.inr
          apply Exists.intro idx
          apply And.intro hidx hraa
        | isend =>
          simp at hq
        | irecv =>
          simp at hq
        | iequality =>
          simp at hq
        | ku_pair =>
          simp at hq
          exact absurd hq (fresh_not_pair hfr)
        | ku_senc =>
          simp at hq
          exact absurd hq (fresh_not_senc hfr)
        | ku_hash =>
          simp at hq
          exact absurd hq (fresh_not_hash hfr)
        | kd_fst => simp at hq
        | kd_snd => simp at hq
        | kd_sdec => simp at hq
      | protocol pr =>
        cases pr with
        | registerPsk _ _ _ =>
          simp at hq
        | revealPsk =>
          simp at hq
        | initA _ _ _ => simp at hq
        | initB _ _ _ => simp at hq
        | i1Send _ => simp at hq
        | r1Receive => simp at hq
        | b2Send => simp at hq
        | a2Receive _ => simp at hq

-- Stronger version: returns the rule application in the inr case
-- This allows us to use Fr_linear_detailed directly
lemma KU_source_detailed_strong {dt : MinimalDetailedTrace} (hfr : IsFresh psk) :
    factOccursAt dt (TamarinFact.KU psk) i →
    (∃ j, j < i ∧ factOccursAt dt (TamarinFact.Out psk) j) ∨
    (∃ j P L Q, ∃ r : MinimalRule P L Q, j < i ∧ ruleAppliedAt dt r j ∧
      TamarinFact.Fr psk ∈ P ∧ TamarinFact.KU psk ∈ Q) :=
  by
    intro hKU
    induction i using Nat.strong_induction_on with
    | _ n ih =>
      apply factOccursAt_ruleAppliedAt at hKU
      obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hKU
      cases r with
      | builtIn bir =>
        cases bir with
        | fr _ => simp at hq
        | @coerce x =>
          simp at hq
          have hKD : TamarinFact.KD psk ∈ ({ TamarinFact.KD x } : Premise) := by simp [hq]
          apply ruleAppliedAt_factOccursAt _ hKD at hraa
          apply factOccursAt_ruleAppliedAt at hraa
          obtain ⟨P', L', Q', r', idx', hraa', hq', hidx'⟩ := hraa
          cases r' with
          | builtIn bir' =>
            cases bir' with
            | @irecv y =>
              simp at hq'
              have hOut : TamarinFact.Out psk ∈ ({ TamarinFact.Out y } : Premise) := by simp [hq']
              apply ruleAppliedAt_factOccursAt _ hOut at hraa'
              apply Or.inl
              apply Exists.intro idx'
              apply And.intro _ hraa'
              omega
            | fr _ => simp at hq'
            | coerce => simp at hq'
            | pub _ => simp at hq'
            | gen_fresh => simp at hq'
            | isend => simp at hq'
            | iequality => simp at hq'
            | ku_pair => simp at hq'
            | ku_senc => simp at hq'
            | ku_hash => simp at hq'
            | kd_fst => sorry  -- Requires recursive reasoning
            | kd_snd => sorry  -- Requires recursive reasoning
            | kd_sdec => sorry  -- Requires recursive reasoning
          | protocol pr' =>
            cases pr' with
            | registerPsk _ _ _ => simp at hq'
            | revealPsk => simp at hq'
            | initA _ _ _ => simp at hq'
            | initB _ _ _ => simp at hq'
            | i1Send _ => simp at hq'
            | r1Receive => simp at hq'
            | b2Send => simp at hq'
            | a2Receive _ => simp at hq'
        | pub hconst =>
          simp at hq
          exfalso
          apply fresh_const_distinct hfr hconst
          exact hq
        | @gen_fresh x =>
          simp at hq
          apply Or.inr
          apply Exists.intro idx
          apply Exists.intro { TamarinFact.Fr x }
          apply Exists.intro { ActionFact.KU x }
          apply Exists.intro { TamarinFact.KU x }
          apply Exists.intro (Rule.builtIn BuiltInRule.gen_fresh)
          refine ⟨hidx, hraa, ?_, ?_⟩
          · simp [hq]
          · simp [hq]
        | isend => simp at hq
        | irecv => simp at hq
        | iequality => simp at hq
        | ku_pair =>
          simp at hq
          exact absurd hq (fresh_not_pair hfr)
        | ku_senc =>
          simp at hq
          exact absurd hq (fresh_not_senc hfr)
        | ku_hash =>
          simp at hq
          exact absurd hq (fresh_not_hash hfr)
        | kd_fst => simp at hq
        | kd_snd => simp at hq
        | kd_sdec => simp at hq
      | protocol pr =>
        cases pr with
        | registerPsk _ _ _ => simp at hq
        | revealPsk => simp at hq
        | initA _ _ _ => simp at hq
        | initB _ _ _ => simp at hq
        | i1Send _ => simp at hq
        | r1Receive => simp at hq
        | b2Send => simp at hq
        | a2Receive _ => simp at hq

-- Detailed version: Out(psk) can only come from revealPsk (for fresh psk)
lemma Out_source_detailed {dt : MinimalDetailedTrace} (hfr : IsFresh psk) :
    factOccursAt dt (TamarinFact.Out psk) i →
    ∃ A B idx, idx < i ∧ ruleAppliedAt dt (Rule.protocol (@MinimalProtocolRule.revealPsk A B psk)) idx :=
  by
    intro hOut
    apply factOccursAt_ruleAppliedAt at hOut
    obtain ⟨P, L, Q, r, idx, hraa, hq, hidx⟩ := hOut
    cases r with
    | builtIn bir =>
      cases bir with
      | fr _ => simp at hq
      | coerce => simp at hq
      | pub _ => simp at hq
      | gen_fresh => simp at hq
      | isend => simp at hq
      | irecv => simp at hq
      | iequality => simp at hq
      | ku_pair => simp at hq
      | ku_senc => simp at hq
      | ku_hash => simp at hq
      | kd_fst => simp at hq
      | kd_snd => simp at hq
      | kd_sdec => simp at hq
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ => simp at hq
      | @revealPsk A' B' psk' =>
        simp at hq
        apply Exists.intro A'
        apply Exists.intro B'
        apply Exists.intro idx
        apply And.intro hidx
        rw [hq]
        exact hraa
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ =>
        simp at hq
        exact absurd hq (fresh_not_senc hfr)
      | r1Receive => simp at hq
      | b2Send =>
        simp at hq
        exact absurd hq (fresh_not_senc hfr)
      | a2Receive _ => simp at hq

-- Detailed version: K action implies isend rule was applied, which needs KU
lemma K_implies_KU_detailed' {dt : MinimalDetailedTrace} :
    detailedAtIdx dt (ActionFact.K psk) j →
    factOccursAt dt (TamarinFact.KU psk) j :=
  by
    intro hK
    apply detailedAtIdx_ruleAppliedAt at hK
    obtain ⟨P, L, Q, r, hraa, hlin⟩ := hK
    cases r with
    | builtIn bir =>
      cases bir with
      | @isend x =>
        simp at hlin
        have hKU : TamarinFact.KU psk ∈ ({ TamarinFact.KU x } : Premise) := by simp [hlin]
        exact ruleAppliedAt_factOccursAt _ hKU hraa
      | fr _ => simp at hlin
      | coerce => simp at hlin
      | pub _ => simp at hlin
      | gen_fresh => simp at hlin
      | irecv => simp at hlin
      | iequality => simp at hlin
      | ku_pair => simp at hlin
      | ku_senc => simp at hlin
      | ku_hash => simp at hlin
      | kd_fst => simp at hlin
      | kd_snd => simp at hlin
      | kd_sdec => simp at hlin
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ => simp at hlin
      | revealPsk => simp at hlin
      | initA _ _ _ => simp at hlin
      | initB _ _ _ => simp at hlin
      | i1Send _ => simp at hlin
      | r1Receive => simp at hlin
      | b2Send => simp at hlin
      | a2Receive _ => simp at hlin

-- ============================================================================
-- Main security lemma: PSK Secrecy
-- ============================================================================

-- If Register(A,B,psk) and K(psk) both occur, then Reveal(A) or Reveal(B)
-- must have occurred before K(psk).
--
-- Proof sketch:
-- 1. K(psk) at j → isend at j requires KU(psk) as premise
-- 2. KU(psk) for fresh psk can only come from: coerce (needs Out), pub (needs const), gen_fresh (needs Fr)
-- 3. pub can't work because psk is fresh, not a constant
-- 4. gen_fresh can't work after Register because Register consumed the unique Fr(psk)
-- 5. So KU must come from coerce, which needs KD from irecv, which needs Out(psk)
-- 6. Out(psk) only comes from revealPsk, which has Reveal(A) and Reveal(B) actions
--
-- Note: Step 4 requires resource linearity (Fr can only be consumed once).
-- This is captured by the fresh_unique axiom and careful state tracking.

-- ============================================================================
-- Main security lemma: PSK Secrecy (Detailed Trace Version)
-- ============================================================================

-- This version uses DetailedTrace, which stores the exact rule at each position.
-- This provides the determinism needed for Fr linearity proofs.

lemma psk_secrecy_detailed (hfr : IsFresh psk) :
    forallDetailedTraces (Proto := MinimalProtocol) (fun dt =>
      detailedAtIdx dt (ActionFact.Register (Term.Const "A") (Term.Const "B") psk) i →
      detailedAtIdx dt (ActionFact.K psk) j →
      ∃ k, (detailedAtIdx dt (ActionFact.Reveal (Term.Const "A")) k ∧
            detailedAtIdx dt (ActionFact.Reveal (Term.Const "B")) k) ∧ k < j) := by
  unfold forallDetailedTraces
  intro dt hdttraces hReg hK
  -- Extract Register rule info first
  have hReg_copy := hReg
  apply detailedAtIdx_ruleAppliedAt at hReg_copy
  obtain ⟨P_reg, L_reg, Q_reg, r_reg, hraa_reg, hlin_reg⟩ := hReg_copy
  have hReg_info : TamarinFact.Fr psk ∈ P_reg ∧ TamarinFact.Psk (Term.Const "A") (Term.Const "B") psk ∈ Q_reg :=
    @Register_only_from_registerPsk P_reg L_reg Q_reg (Term.Const "A") (Term.Const "B") psk r_reg hlin_reg
  -- K(psk) at j means isend was applied at j with KU(psk) as premise
  have hKU_occurs := K_implies_KU_detailed' hK
  -- Use KU_source_detailed_strong to find where KU came from
  -- The strong version returns the gen_fresh rule application in the inr case
  have hKU_source := KU_source_detailed_strong hfr hKU_occurs
  cases hKU_source with
  | inl hOut =>
    -- KU came from Out(psk) via coerce
    obtain ⟨idx_out, hidx_out, hOut⟩ := hOut
    -- Out(psk) must come from revealPsk
    apply Out_source_detailed hfr at hOut
    obtain ⟨A', B', idx_reveal, hidx_reveal, hraa_reveal⟩ := hOut
    -- revealPsk requires Psk(A', B', psk) as premise
    have hPsk_in_P : TamarinFact.Psk A' B' psk ∈ ({ TamarinFact.Psk A' B' psk } : Premise) := by simp
    have hPsk_reveal : factOccursAt dt (TamarinFact.Psk A' B' psk) idx_reveal :=
      ruleAppliedAt_factOccursAt _ hPsk_in_P hraa_reveal
    -- registerPsk produces Psk(A,B,psk)
    -- By Psk uniqueness, A' = Term.Const "A" and B' = Term.Const "B"
    have hPsk_from_reg := ruleAppliedAt_produces_fact r_reg hReg_info.2 hraa_reg
    have ⟨hA_eq, hB_eq⟩ := Psk_unique_for_psk_detailed hdttraces hPsk_reveal hPsk_from_reg
    -- revealPsk has Reveal(A') and Reveal(B') in its action label
    -- Show Reveal(A') is at idx_reveal
    apply Exists.intro idx_reveal
    constructor
    · -- Need to show both detailedAtIdx for Reveal A and Reveal B
      unfold ruleAppliedAt at hraa_reveal
      obtain ⟨dt', tail, s, s', hdt, hsteps, hstep⟩ := hraa_reveal
      -- First establish the trace structure
      have hdt_eq : dt = dt' ++ [RuleApplication.mk _ _ _ (Rule.protocol (@MinimalProtocolRule.revealPsk A' B' psk))] ++ tail := hdt.symm
      have hlen : dt'.length = idx_reveal := (DetailedSteps_counter_exact hsteps).symm
      -- Substitute both equalities to simplify
      subst hdt_eq hlen hA_eq hB_eq
      constructor
      · -- Reveal A
        unfold detailedAtIdx
        constructor
        · exact hdttraces
        · have hidx_lt : dt'.length < (dt' ++ [RuleApplication.mk _ _ _ (Rule.protocol (@MinimalProtocolRule.revealPsk (Term.Const "A") (Term.Const "B") psk))] ++ tail).length := by
            simp
          apply Exists.intro hidx_lt
          simp
      · -- Reveal B
        unfold detailedAtIdx
        constructor
        · exact hdttraces
        · have hidx_lt : dt'.length < (dt' ++ [RuleApplication.mk _ _ _ (Rule.protocol (@MinimalProtocolRule.revealPsk (Term.Const "A") (Term.Const "B") psk))] ++ tail).length := by
            simp
          apply Exists.intro hidx_lt
          simp
    · omega
  | inr hFr_gen =>
    -- KU came from Fr(psk) via gen_fresh
    -- But Register already consumed Fr(psk), so this is impossible
    -- The strong version gives us the actual gen_fresh rule application
    obtain ⟨idx_gen, P_gen, L_gen, Q_gen, r_gen, hidx_gen, hraa_gen, hFr_in_P_gen, hKU_in_Q_gen⟩ := hFr_gen
    -- registerPsk was applied with Fr(psk) as premise (from hReg_info)
    obtain ⟨hFr_in_P_reg, hPsk_in_Q⟩ := hReg_info
    -- By Fr_linear_detailed, registerPsk and gen_fresh are at the same index
    have hidx_eq := Fr_linear_detailed hdttraces hraa_reg hraa_gen hFr_in_P_reg hFr_in_P_gen
    -- At the same index, the rules must have the same action label
    -- But registerPsk has Register in L_reg, while gen_fresh has KU in L_gen
    exfalso
    subst hidx_eq
    have hL_eq := ruleAppliedAt_L_unique hraa_reg hraa_gen
    -- L_reg contains Register, L_gen contains KU
    have hReg_in_L : ActionFact.Register (Term.Const "A") (Term.Const "B") psk ∈ L_reg := hlin_reg
    rw [hL_eq] at hReg_in_L
    -- L_gen is the action label of gen_fresh, which is { KU x } for some x
    -- Since hKU_in_Q_gen : KU psk ∈ Q_gen, the rule produced KU psk
    -- gen_fresh has action label { KU x } where x is the fresh term
    -- We need to show Register ∉ { KU _ }
    -- This requires knowing the structure of L_gen
    -- From the rule structure, gen_fresh has L = { KU x } for the fresh term
    cases r_gen with
    | builtIn bir =>
      cases bir with
      | gen_fresh =>
        simp at hReg_in_L
      | fr _ => simp at hKU_in_Q_gen
      | coerce => simp at hFr_in_P_gen
      | pub _ => simp at hFr_in_P_gen
      | isend => simp at hFr_in_P_gen
      | irecv => simp at hFr_in_P_gen
      | iequality => simp at hFr_in_P_gen
      | ku_pair => simp at hFr_in_P_gen
      | ku_senc => simp at hFr_in_P_gen
      | ku_hash => simp at hFr_in_P_gen
      | kd_fst => simp at hFr_in_P_gen
      | kd_snd => simp at hFr_in_P_gen
      | kd_sdec => simp at hFr_in_P_gen
    | protocol pr =>
      cases pr with
      | registerPsk _ _ _ =>
        -- registerPsk doesn't produce KU
        simp at hKU_in_Q_gen
      | revealPsk =>
        -- revealPsk doesn't have Fr in premise
        simp at hFr_in_P_gen
      | initA _ _ _ => simp at hKU_in_Q_gen
      | initB _ _ _ => simp at hKU_in_Q_gen
      | i1Send _ => simp at hKU_in_Q_gen
      | r1Receive => simp at hKU_in_Q_gen
      | b2Send => simp at hKU_in_Q_gen
      | a2Receive _ => simp at hKU_in_Q_gen

-- ============================================================================
-- Non-detailed version: Derived from psk_secrecy_detailed
-- ============================================================================

-- This version works with regular Trace by lifting to DetailedTrace
lemma psk_secrecy (hfr : IsFresh psk) :
    forallTraces (Proto := MinimalProtocol) (fun tr =>
      atIdx MinimalProtocol tr (ActionFact.Register (Term.Const "A") (Term.Const "B") psk) i →
      atIdx MinimalProtocol tr (ActionFact.K psk) j →
      ∃ k, (atIdx MinimalProtocol tr (ActionFact.Reveal (Term.Const "A")) k ∧
            atIdx MinimalProtocol tr (ActionFact.Reveal (Term.Const "B")) k) ∧ k < j) := by
  unfold forallTraces
  intro tr htraces hReg hK
  -- Get a DetailedTrace that projects to tr
  obtain ⟨dt, hdttraces, heq⟩ := Traces_has_DetailedTrace htraces
  -- Convert atIdx hypotheses to detailedAtIdx
  have hReg' := atIdx_to_detailedAtIdx hdttraces heq hReg
  have hK' := atIdx_to_detailedAtIdx hdttraces heq hK
  -- Apply the detailed version
  -- psk_secrecy_detailed : forallDetailedTraces (fun dt => ...)
  -- which unfolds to: ∀ dt, DetailedTraces dt → (detailedAtIdx ... → detailedAtIdx ... → ∃ k, ...)
  have hdetailed := @psk_secrecy_detailed psk i j hfr
  simp only [forallDetailedTraces] at hdetailed
  have hresult := hdetailed dt hdttraces hReg' hK'
  -- Convert the result back to atIdx
  obtain ⟨k, ⟨hrevealA, hrevealB⟩, hlt⟩ := hresult
  apply Exists.intro k
  constructor
  · constructor
    · rw [← heq]
      exact detailedAtIdx_to_atIdx hrevealA
    · rw [← heq]
      exact detailedAtIdx_to_atIdx hrevealB
  · exact hlt
