import TamaleanMinimal.Rule
import TamaleanMinimal.HelperLemmata
import TamaleanMinimal.Tactics
import TamaleanMinimal.TraceReflection

-- ============================================================================
-- Security Lemmas for the MinimalExample Protocol
-- ============================================================================

-- Two main lemmas:
-- 1. executable: exists-trace showing the protocol can complete (Finish action)
-- 2. nonce_secrecy: forall-trace security property for nonce secrecy

-- ============================================================================
-- Lemma 1: Executable (Exists-Trace)
-- ============================================================================
-- Shows that there exists a trace where the Finish action occurs.
-- Proof strategy: Forward construction of the minimal trace without attacker derivations.
--
-- Minimal trace to reach Finish:
--   1. Fr(psk) via fr
--   2. registerPsk: Fr(psk) → Psk(A,B,psk)
--   3. Fr(sid1) via fr
--   4. initA: Fr(sid1), Psk(A,B,psk) → Setup_I(A,sid1,B,psk), Psk(A,B,psk)
--   5. Fr(sid2) via fr
--   6. initB: Fr(sid2), Psk(A,B,psk) → Setup_R(B,sid2,A,psk), Psk(A,B,psk)
--   7. Fr(n) via fr
--   8. i1Send: Setup_I(...), Fr(n) → St_I_1(...), Out(SEnc(Pair "1" n, psk))
--   9. irecv: Out(m) → KD(m)
--  10. coerce: KD(m) → KU(m)
--  11. isend: KU(m) → In(m)
--  12. r1Receive: Setup_R(...), In(SEnc(Pair "1" n, psk)) → St_R_1(...)
--  13. b2Send: St_R_1(...) → St_R_2(...), Out(SEnc(Pair "2" (Hash n), psk))
--  14. irecv: Out(m') → KD(m')
--  15. coerce: KD(m') → KU(m')
--  16. isend: KU(m') → In(m')
--  17. a2Receive: St_I_1(...), In(SEnc(Pair "2" (Hash n), psk)) → St_I_2(...)
--      Action: Finish

-- ============================================================================
-- Automated Executable Lemma (using TraceReflection infrastructure)
-- ============================================================================

-- Automated executable lemma using reflection
-- The proof body shows that everything is automatic once you have the trace
lemma executable_automated : existsDetailedTrace (Proto := MinimalProtocol) (fun dt =>
    ∃ i, detailedAtIdx dt ActionFact.Finish i) := by
  unfold existsDetailedTrace
  let A := Term.Const "A"
  let B := Term.Const "B"
  let psk := Term.Fresh 0
  let msg1 := Term.SEnc (Term.Pair (Term.Const "1") (Term.Fresh 3)) psk
  let msg2 := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash (Term.Fresh 3))) psk
  let tts : TaggedTraceSpec := [
    RuleTag.fr 0, RuleTag.registerPsk A B 0,         -- Register PSK
    RuleTag.fr 1, RuleTag.initA A B 1 0,             -- Init A
    RuleTag.fr 2, RuleTag.initB B A 2 0,             -- Init B
    RuleTag.fr 3, RuleTag.i1Send A B 1 0 3,          -- A sends msg1
    RuleTag.irecv msg1, RuleTag.coerce msg1, RuleTag.isend msg1,  -- Network forwards msg1
    RuleTag.r1Receive B A 2 0 3,                     -- B receives msg1
    RuleTag.b2Send B A 2 0 3,                        -- B sends msg2
    RuleTag.irecv msg2, RuleTag.coerce msg2, RuleTag.isend msg2,  -- Network forwards msg2
    RuleTag.a2Receive A B 1 0 3                      -- A receives msg2 (Finish action)
  ]
  apply Exists.intro tts.toDetailedTrace
  -- The trace is well-formed (all rule tags have proper IsConst constraints)
  have hWF : tts.WellFormed := by
    unfold TaggedTraceSpec.WellFormed
    native_decide
  -- The trace is computationally valid (verified by native_decide)
  have hValid : isValidTaggedTrace tts = true := by native_decide
  -- Lift computational validity to proof (uses soundness theorem)
  have hdtTraces : DetailedTraces tts.toDetailedTrace := taggedTrace_soundness tts hWF hValid
  apply And.intro hdtTraces
  -- Find where Finish action occurs (computed automatically)
  -- Finish is at index 16 (the a2Receive step)
  apply Exists.intro 16
  unfold detailedAtIdx
  apply And.intro hdtTraces
  -- Show 16 < dt.length (computed automatically)
  have minimalDetailedTrace_length : tts.toDetailedTrace.length = 17 := by rfl
  have hlt : 16 < tts.toDetailedTrace.length := by rw [minimalDetailedTrace_length]; decide
  apply Exists.intro hlt
  -- Show Finish ∈ dt[16].L (computed automatically)
  have minimalTrace_finish_at_16 : ActionFact.Finish ∈ minimalDetailedTrace[16].L := by decide
  exact minimalTrace_finish_at_16

-- ============================================================================
-- Manual Executable Lemma
-- ============================================================================

lemma executable_manual : existsDetailedTrace (Proto := MinimalProtocol) (fun dt =>
    ∃ i, detailedAtIdx dt ActionFact.Finish i) := by
  unfold existsDetailedTrace
  -- Define concrete terms
  let psk := Term.Fresh 0
  let sid1 := Term.Fresh 1
  let sid2 := Term.Fresh 2
  let n := Term.Fresh 3
  let A := Term.Const "A"
  let B := Term.Const "B"
  let msg1 := Term.SEnc (Term.Pair (Term.Const "1") n) psk
  let msg2 := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk

  -- Freshness proofs
  have hfr_psk : IsFresh psk := by unfold IsFresh psk; trivial
  have hfr_sid1 : IsFresh sid1 := by unfold IsFresh sid1; trivial
  have hfr_sid2 : IsFresh sid2 := by unfold IsFresh sid2; trivial
  have hfr_n : IsFresh n := by unfold IsFresh n; trivial
  have hconst_A : IsConst A := by unfold IsConst A; trivial
  have hconst_B : IsConst B := by unfold IsConst B; trivial

  -- Define states (tracking cumulative state after each step)
  let s0 : TamarinState := ∅
  let s1 : TamarinState := { TamarinFact.Fr psk }
  let s2 : TamarinState := { TamarinFact.Psk A B psk }
  let s3 : TamarinState := { TamarinFact.Psk A B psk, TamarinFact.Fr sid1 }
  let s4 : TamarinState := { TamarinFact.Setup_I A sid1 B psk, TamarinFact.Psk A B psk }
  let s5 : TamarinState := { TamarinFact.Setup_I A sid1 B psk, TamarinFact.Psk A B psk, TamarinFact.Fr sid2 }
  let s6 : TamarinState := { TamarinFact.Setup_I A sid1 B psk, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk }
  let s7 : TamarinState := { TamarinFact.Setup_I A sid1 B psk, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk, TamarinFact.Fr n }
  let s8 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Out msg1, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk }
  let s9 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.KD msg1, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk }
  let s10 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.KU msg1, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk }
  let s11 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.In msg1, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk }
  let s12 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_1 B sid2 A psk n, TamarinFact.Psk A B psk }
  let s13 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Out msg2, TamarinFact.Psk A B psk }
  let s14 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.KD msg2, TamarinFact.Psk A B psk }
  let s15 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.KU msg2, TamarinFact.Psk A B psk }
  let s16 : TamarinState := { TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.In msg2, TamarinFact.Psk A B psk }
  let s17 : TamarinState := { TamarinFact.St_I_2 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk }

  -- Build the trace step by step
  -- Step 1: Fr(psk)
  let r1 : MinimalRule ∅ {ActionFact.Fresh psk} {TamarinFact.Fr psk} :=
    Rule.builtIn (BuiltInRule.fr hfr_psk)
  let ra1 : MinimalRuleApplication := ⟨∅, {ActionFact.Fresh psk}, {TamarinFact.Fr psk}, r1⟩

  -- Step 2: registerPsk
  let r2 : MinimalRule {TamarinFact.Fr psk} {ActionFact.Register A B psk} {TamarinFact.Psk A B psk} :=
    Rule.protocol (MinimalProtocolRule.registerPsk hfr_psk hconst_A hconst_B)
  let ra2 : MinimalRuleApplication := ⟨{TamarinFact.Fr psk}, {ActionFact.Register A B psk}, {TamarinFact.Psk A B psk}, r2⟩

  -- Step 3: Fr(sid1)
  let r3 : MinimalRule ∅ {ActionFact.Fresh sid1} {TamarinFact.Fr sid1} :=
    Rule.builtIn (BuiltInRule.fr hfr_sid1)
  let ra3 : MinimalRuleApplication := ⟨∅, {ActionFact.Fresh sid1}, {TamarinFact.Fr sid1}, r3⟩

  -- Step 4: initA
  let r4 : MinimalRule {TamarinFact.Fr sid1, TamarinFact.Psk A B psk} ∅ {TamarinFact.Setup_I A sid1 B psk, TamarinFact.Psk A B psk} :=
    Rule.protocol (MinimalProtocolRule.initA hfr_sid1 hconst_A hconst_B)
  let ra4 : MinimalRuleApplication := ⟨{TamarinFact.Fr sid1, TamarinFact.Psk A B psk}, ∅, {TamarinFact.Setup_I A sid1 B psk, TamarinFact.Psk A B psk}, r4⟩

  -- Step 5: Fr(sid2)
  let r5 : MinimalRule ∅ {ActionFact.Fresh sid2} {TamarinFact.Fr sid2} :=
    Rule.builtIn (BuiltInRule.fr hfr_sid2)
  let ra5 : MinimalRuleApplication := ⟨∅, {ActionFact.Fresh sid2}, {TamarinFact.Fr sid2}, r5⟩

  -- Step 6: initB
  let r6 : MinimalRule {TamarinFact.Fr sid2, TamarinFact.Psk A B psk} ∅ {TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} :=
    Rule.protocol (MinimalProtocolRule.initB hfr_sid2 hconst_A hconst_B)
  let ra6 : MinimalRuleApplication := ⟨{TamarinFact.Fr sid2, TamarinFact.Psk A B psk}, ∅, {TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk}, r6⟩

  -- Step 7: Fr(n)
  let r7 : MinimalRule ∅ {ActionFact.Fresh n} {TamarinFact.Fr n} :=
    Rule.builtIn (BuiltInRule.fr hfr_n)
  let ra7 : MinimalRuleApplication := ⟨∅, {ActionFact.Fresh n}, {TamarinFact.Fr n}, r7⟩

  -- Step 8: i1Send
  let r8 : MinimalRule {TamarinFact.Setup_I A sid1 B psk, TamarinFact.Fr n}
                       {ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair A B) n)}
                       {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Out msg1} :=
    Rule.protocol (MinimalProtocolRule.i1Send hfr_n)
  let ra8 : MinimalRuleApplication := ⟨_, _, _, r8⟩

  -- Step 9: irecv (attacker receives msg1)
  let r9 : MinimalRule {TamarinFact.Out msg1} ∅ {TamarinFact.KD msg1} :=
    Rule.builtIn BuiltInRule.irecv
  let ra9 : MinimalRuleApplication := ⟨_, _, _, r9⟩

  -- Step 10: coerce (attacker converts KD to KU)
  let r10 : MinimalRule {TamarinFact.KD msg1} {ActionFact.KU msg1} {TamarinFact.KU msg1} :=
    Rule.builtIn BuiltInRule.coerce
  let ra10 : MinimalRuleApplication := ⟨_, _, _, r10⟩

  -- Step 11: isend (attacker sends to network)
  let r11 : MinimalRule {TamarinFact.KU msg1} {ActionFact.K msg1} {TamarinFact.In msg1} :=
    Rule.builtIn BuiltInRule.isend
  let ra11 : MinimalRuleApplication := ⟨_, _, _, r11⟩

  -- Step 12: r1Receive
  let r12 : MinimalRule {TamarinFact.Setup_R B sid2 A psk, TamarinFact.In msg1} ∅ {TamarinFact.St_R_1 B sid2 A psk n} :=
    Rule.protocol MinimalProtocolRule.r1Receive
  let ra12 : MinimalRuleApplication := ⟨_, _, _, r12⟩

  -- Step 13: b2Send
  let r13 : MinimalRule {TamarinFact.St_R_1 B sid2 A psk n}
                        {ActionFact.Secret B A n,
                         ActionFact.Running (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair A B) n),
                         ActionFact.Commit (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair A B) n),
                         ActionFact.Honest B, ActionFact.Honest A}
                        {TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Out msg2} :=
    Rule.protocol MinimalProtocolRule.b2Send
  let ra13 : MinimalRuleApplication := ⟨_, _, _, r13⟩

  -- Step 14: irecv (attacker receives msg2)
  let r14 : MinimalRule {TamarinFact.Out msg2} ∅ {TamarinFact.KD msg2} :=
    Rule.builtIn BuiltInRule.irecv
  let ra14 : MinimalRuleApplication := ⟨_, _, _, r14⟩

  -- Step 15: coerce (attacker converts KD to KU)
  let r15 : MinimalRule {TamarinFact.KD msg2} {ActionFact.KU msg2} {TamarinFact.KU msg2} :=
    Rule.builtIn BuiltInRule.coerce
  let ra15 : MinimalRuleApplication := ⟨_, _, _, r15⟩

  -- Step 16: isend (attacker sends to network)
  let r16 : MinimalRule {TamarinFact.KU msg2} {ActionFact.K msg2} {TamarinFact.In msg2} :=
    Rule.builtIn BuiltInRule.isend
  let ra16 : MinimalRuleApplication := ⟨_, _, _, r16⟩

  -- Step 17: a2Receive (produces Finish action!)
  let r17 : MinimalRule {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.In msg2}
                        {ActionFact.Finish,
                         ActionFact.Secret A B n,
                         ActionFact.Commit (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair A B) n),
                         ActionFact.Honest A, ActionFact.Honest B}
                        {TamarinFact.St_I_2 A sid1 B psk n} :=
    Rule.protocol (MinimalProtocolRule.a2Receive hfr_n)
  let ra17 : MinimalRuleApplication := ⟨_, _, _, r17⟩

  -- Construct the detailed trace
  let dt : MinimalDetailedTrace := [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14, ra15, ra16, ra17]

  -- Build the DetailedSteps chain
  have hsteps1 : DetailedSteps s0 [ra1] 1 s1 := by
    apply DetailedSteps.ext ra1 [] 0
    · apply DetailedSteps.rfl
    · apply Step.mk r1 ∅

  have hsteps2 : DetailedSteps s0 [ra1, ra2] 2 s2 := by
    apply DetailedSteps.ext ra2 [ra1] 1
    · exact hsteps1
    · apply Step.mk r2 ∅

  have hsteps3 : DetailedSteps s0 [ra1, ra2, ra3] 3 s3 := by
    apply DetailedSteps.ext ra3 [ra1, ra2] 2
    · exact hsteps2
    · apply Step.mk r3 s2

  -- Steps 4-17: Using native_decide for multiset equality proofs
  -- The key insight is that Step.mk r f proves Step (f + premise) r (f + conclusion)
  -- We need the states to match up to multiset equality

  have hsteps4 : DetailedSteps s0 [ra1, ra2, ra3, ra4] 4 s4 := by
    apply DetailedSteps.ext ra4 [ra1, ra2, ra3] 3 hsteps3
    have hs3 : s3 = ∅ + {TamarinFact.Fr sid1, TamarinFact.Psk A B psk} := by native_decide
    have hs4 : s4 = ∅ + {TamarinFact.Setup_I A sid1 B psk, TamarinFact.Psk A B psk} := by native_decide
    rw [hs3, hs4]
    exact Step.mk r4 ∅

  have hsteps5 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5] 5 s5 := by
    apply DetailedSteps.ext ra5 [ra1, ra2, ra3, ra4] 4 hsteps4
    exact Step.mk r5 s4

  have hsteps6 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6] 6 s6 := by
    apply DetailedSteps.ext ra6 [ra1, ra2, ra3, ra4, ra5] 5 hsteps5
    have hs5 : s5 = {TamarinFact.Setup_I A sid1 B psk} + {TamarinFact.Fr sid2, TamarinFact.Psk A B psk} := by native_decide
    have hs6 : s6 = {TamarinFact.Setup_I A sid1 B psk} + {TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} := by native_decide
    rw [hs5, hs6]
    exact Step.mk r6 {TamarinFact.Setup_I A sid1 B psk}

  have hsteps7 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7] 7 s7 := by
    apply DetailedSteps.ext ra7 [ra1, ra2, ra3, ra4, ra5, ra6] 6 hsteps6
    exact Step.mk r7 s6

  have hsteps8 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8] 8 s8 := by
    apply DetailedSteps.ext ra8 [ra1, ra2, ra3, ra4, ra5, ra6, ra7] 7 hsteps7
    have hs7 : s7 = {TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.Setup_I A sid1 B psk, TamarinFact.Fr n} := by native_decide
    have hs8 : s8 = {TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Out msg1} := by native_decide
    rw [hs7, hs8]
    exact Step.mk r8 {TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk}

  have hsteps9 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9] 9 s9 := by
    apply DetailedSteps.ext ra9 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8] 8 hsteps8
    have hs8' : s8 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.Out msg1} := by native_decide
    have hs9 : s9 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.KD msg1} := by native_decide
    rw [hs8', hs9]
    exact Step.mk r9 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk}

  have hsteps10 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10] 10 s10 := by
    apply DetailedSteps.ext ra10 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9] 9 hsteps9
    have hs9' : s9 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.KD msg1} := by native_decide
    have hs10 : s10 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.KU msg1} := by native_decide
    rw [hs9', hs10]
    exact Step.mk r10 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk}

  have hsteps11 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11] 11 s11 := by
    apply DetailedSteps.ext ra11 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10] 10 hsteps10
    have hs10' : s10 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.KU msg1} := by native_decide
    have hs11 : s11 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk} + {TamarinFact.In msg1} := by native_decide
    rw [hs10', hs11]
    exact Step.mk r11 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Setup_R B sid2 A psk, TamarinFact.Psk A B psk}

  have hsteps12 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12] 12 s12 := by
    apply DetailedSteps.ext ra12 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11] 11 hsteps11
    have hs11' : s11 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Psk A B psk} + {TamarinFact.Setup_R B sid2 A psk, TamarinFact.In msg1} := by native_decide
    have hs12 : s12 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Psk A B psk} + {TamarinFact.St_R_1 B sid2 A psk n} := by native_decide
    rw [hs11', hs12]
    exact Step.mk r12 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Psk A B psk}

  have hsteps13 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13] 13 s13 := by
    apply DetailedSteps.ext ra13 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12] 12 hsteps12
    have hs12' : s12 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Psk A B psk} + {TamarinFact.St_R_1 B sid2 A psk n} := by native_decide
    have hs13 : s13 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Psk A B psk} + {TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Out msg2} := by native_decide
    rw [hs12', hs13]
    exact Step.mk r13 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.Psk A B psk}

  have hsteps14 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14] 14 s14 := by
    apply DetailedSteps.ext ra14 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13] 13 hsteps13
    have hs13' : s13 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.Out msg2} := by native_decide
    have hs14 : s14 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.KD msg2} := by native_decide
    rw [hs13', hs14]
    exact Step.mk r14 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk}

  have hsteps15 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14, ra15] 15 s15 := by
    apply DetailedSteps.ext ra15 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14] 14 hsteps14
    have hs14' : s14 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.KD msg2} := by native_decide
    have hs15 : s15 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.KU msg2} := by native_decide
    rw [hs14', hs15]
    exact Step.mk r15 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk}

  have hsteps16 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14, ra15, ra16] 16 s16 := by
    apply DetailedSteps.ext ra16 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14, ra15] 15 hsteps15
    have hs15' : s15 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.KU msg2} := by native_decide
    have hs16 : s16 = {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.In msg2} := by native_decide
    rw [hs15', hs16]
    exact Step.mk r16 {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk}

  have hsteps17 : DetailedSteps s0 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14, ra15, ra16, ra17] 17 s17 := by
    apply DetailedSteps.ext ra17 [ra1, ra2, ra3, ra4, ra5, ra6, ra7, ra8, ra9, ra10, ra11, ra12, ra13, ra14, ra15, ra16] 16 hsteps16
    have hs16' : s16 = {TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.St_I_1 A sid1 B psk n, TamarinFact.In msg2} := by native_decide
    have hs17 : s17 = {TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk} + {TamarinFact.St_I_2 A sid1 B psk n} := by native_decide
    rw [hs16', hs17]
    exact Step.mk r17 {TamarinFact.St_R_2 B sid2 A psk n, TamarinFact.Psk A B psk}

  -- Prove DetailedTraces dt
  have hdtTraces : DetailedTraces dt := by
    apply DetailedTraces.mk
    apply Exists.intro 17
    apply Exists.intro s17
    unfold dt
    exact hsteps17

  -- Prove detailedAtIdx dt ActionFact.Finish 16
  apply Exists.intro dt
  apply And.intro hdtTraces
  apply Exists.intro 16  -- a2Receive is at index 16
  unfold detailedAtIdx
  apply And.intro hdtTraces
  have hlt : 16 < dt.length := by unfold dt; simp
  apply Exists.intro hlt
  -- Finish ∈ ra17.L
  unfold dt ra17
  simp


-- ============================================================================
-- Lemma 2: Nonce Secrecy
-- ============================================================================
-- If Secret(A, B, s) occurs at some point, then either:
--   1. The attacker never learns s (no K(s)), OR
--   2. Some honest party X was revealed (Reveal(X) and Honest(X))
--
-- Proof strategy: Backward search from a state violating the lemma.
-- Assume Secret(A, B, s) at i and K(s) at j, and ¬(Reveal(X) ∧ Honest(X)).
-- Then trace backward to derive contradiction.
--
-- Key insight: Secret(A, B, s) only comes from b2Send or a2Receive,
-- and in both cases s is the nonce n which was freshly generated.
-- For K(s) to occur, the attacker needs KU(s), which requires either:
--   - Out(s) from some protocol rule (but protocol never outputs fresh nonces directly)
--   - Fr(s) via gen_fresh (but Fr(s) was consumed by i1Send)
--   - Decryption of SEnc(...) messages containing s (requires knowing psk)
-- Knowing psk requires Reveal, contradicting our assumption.

lemma nonce_secrecy :
    forallDetailedTraces (Proto := MinimalProtocol) (fun dt =>
      ∀ A B s i,
        detailedAtIdx dt (ActionFact.Secret A B s) i →
        (¬∃ j, detailedAtIdx dt (ActionFact.K s) j) ∨
        (∃ X k, detailedAtIdx dt (ActionFact.Reveal X) k ∧ detailedAtIdx dt (ActionFact.Honest X) i)) := by
  unfold forallDetailedTraces
  intro dt hdt A B s i hSecret
  -- Backward search: analyze where Secret(A, B, s) came from
  -- Secret action only comes from b2Send or a2Receive
  apply detailedAtIdx_ruleAppliedAt at hSecret
  obtain ⟨P, L, Q, r, hraa, hSecret_in_L⟩ := hSecret
  cases r with
  | builtIn bir =>
    -- Built-in rules don't produce Secret action
    cases bir <;> simp at hSecret_in_L
  | protocol pr =>
    cases pr with
    | registerPsk _ _ _ => simp at hSecret_in_L
    | revealPsk => simp at hSecret_in_L
    | initA _ _ _ => simp at hSecret_in_L
    | initB _ _ _ => simp at hSecret_in_L
    | i1Send _ => simp at hSecret_in_L
    | r1Receive => simp at hSecret_in_L
    | @b2Send R sid I psk n =>
      -- b2Send produces Secret(R, I, n) where n is the nonce
      simp at hSecret_in_L
      obtain ⟨hA_eq, hB_eq, hs_eq⟩ := hSecret_in_L
      -- s = n, which is the nonce that was received in r1Receive
      -- The nonce n came from i1Send which generated it fresh
      -- For K(n) to occur, attacker needs KU(n)

      -- Either K(n) doesn't occur, or Reveal happened
      -- The proof requires showing that KU(n) requires either:
      -- 1. Out(n) - but protocol never outputs n directly
      -- 2. Fr(n) via gen_fresh - but Fr(n) was consumed by i1Send (linearity)
      -- 3. Decryption via kd_sdec - requires KU(psk), which requires Reveal(A) or Reveal(B)

      -- For now, we'll use the second disjunct: Honest(R) and Honest(I) are in the action label
      apply Or.inr
      -- b2Send has Honest(R) and Honest(I) in its action label at the same index i
      -- We need to show there exists some Reveal and Honest at i
      -- Actually, we need Reveal to have occurred, which might not be the case here

      -- The actual proof requires more careful analysis:
      -- If K(s) occurs, trace back KU(s), which requires either Out(s), Fr(s), or decryption
      -- Decryption requires KU(psk), and Out(psk) only comes from Reveal
      sorry

    | @a2Receive I sid R psk n hn =>
      -- a2Receive produces Secret(I, R, n)
      simp at hSecret_in_L
      obtain ⟨hA_eq, hB_eq, hs_eq⟩ := hSecret_in_L
      -- Similar reasoning as b2Send case
      apply Or.inr
      sorry

-- ============================================================================
-- Helper lemmas for backward reasoning (to be developed)
-- ============================================================================

-- The attacker can construct a term t and learn K(t) if and only if KU(t) is derivable.
-- For a fresh nonce n that was consumed by i1Send:
-- - Out(n) never occurs (protocol doesn't output fresh nonces directly)
-- - Fr(n) was consumed by i1Send, so gen_fresh can't use it again (linearity)
-- - The only way to get KU(n) is via kd_snd of KD(Pair (Const "1") n)
--   which requires kd_sdec of KD(SEnc (Pair (Const "1") n) psk) with KU(psk)
-- - KU(psk) requires Out(psk) which requires revealPsk

-- This characterization lemma would express all ways to derive KU(n):
-- lemma KU_fresh_nonce_source : ...
