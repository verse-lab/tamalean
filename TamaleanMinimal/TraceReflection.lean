import TamaleanMinimal.TraceReflectionCore
import TamaleanMinimal.Rule

-- ============================================================================
-- MinimalProtocol-Specific Reflection-based Trace Verification
-- ============================================================================
--
-- This file contains protocol-specific definitions for MinimalProtocol.
-- It builds on the generic infrastructure in TraceReflectionCore.lean.
--
-- Design: RuleTag is the authoritative specification for each rule.
-- RuleTag.toRuleApplication produces the proof-carrying structure.
-- RuleTag.toStepSpec is derived from toRuleApplication for computational checks.

-- ============================================================================
-- Rule Tags for MinimalProtocol
-- ============================================================================

-- Rule tags: explicitly encode which rule and its parameters
inductive RuleTag where
  -- Built-in rules
  | fr (n : Nat)                                    -- Fr rule with fresh index n
  | irecv (m : Term)                                -- Out(m) → KD(m)
  | coerce (m : Term)                               -- KD(m) → KU(m)
  | isend (m : Term)                                -- KU(m) → In(m)
  -- Protocol rules
  | registerPsk (A B : Term) (pskIdx : Nat)         -- Register PSK
  | initA (I R : Term) (sidIdx pskIdx : Nat)        -- Init initiator
  | initB (R I : Term) (sidIdx pskIdx : Nat)        -- Init responder
  | i1Send (I R : Term) (sidIdx pskIdx nIdx : Nat)  -- Initiator sends msg1
  | r1Receive (R I : Term) (sidIdx pskIdx nIdx : Nat) -- Responder receives msg1
  | b2Send (R I : Term) (sidIdx pskIdx nIdx : Nat)  -- Responder sends msg2
  | a2Receive (I R : Term) (sidIdx pskIdx nIdx : Nat) -- Initiator receives msg2
  deriving DecidableEq

-- Convert a RuleTag to its StepSpec (derived from toRuleApplication)
-- This is declared after toRuleApplication below but we forward-declare the signature
-- Note: We need to define this inline since toRuleApplication is defined later
def RuleTag.toStepSpec : RuleTag → StepSpec
  | fr n => frStep n
  | irecv m => irecvStep m
  | coerce m => coerceStep m
  | isend m => isendStep m
  | registerPsk A B pskIdx =>
      { premise := [TamarinFact.Fr (Term.Fresh pskIdx)]
      , action := [ActionFact.Register A B (Term.Fresh pskIdx)]
      , conclusion := [TamarinFact.Psk A B (Term.Fresh pskIdx)] }
  | initA I R sidIdx pskIdx =>
      { premise := [TamarinFact.Fr (Term.Fresh sidIdx), TamarinFact.Psk I R (Term.Fresh pskIdx)]
      , action := []
      , conclusion := [TamarinFact.Setup_I I (Term.Fresh sidIdx) R (Term.Fresh pskIdx),
                       TamarinFact.Psk I R (Term.Fresh pskIdx)] }
  | initB R I sidIdx pskIdx =>
      { premise := [TamarinFact.Fr (Term.Fresh sidIdx), TamarinFact.Psk I R (Term.Fresh pskIdx)]
      , action := []
      , conclusion := [TamarinFact.Setup_R R (Term.Fresh sidIdx) I (Term.Fresh pskIdx),
                       TamarinFact.Psk I R (Term.Fresh pskIdx)] }
  | i1Send I R sidIdx pskIdx nIdx =>
      let sid := Term.Fresh sidIdx
      let psk := Term.Fresh pskIdx
      let n := Term.Fresh nIdx
      let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
      { premise := [TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n]
      , action := [ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)]
      , conclusion := [TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out msg] }
  | r1Receive R I sidIdx pskIdx nIdx =>
      let sid := Term.Fresh sidIdx
      let psk := Term.Fresh pskIdx
      let n := Term.Fresh nIdx
      let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
      { premise := [TamarinFact.Setup_R R sid I psk, TamarinFact.In msg]
      , action := []
      , conclusion := [TamarinFact.St_R_1 R sid I psk n] }
  | b2Send R I sidIdx pskIdx nIdx =>
      let sid := Term.Fresh sidIdx
      let psk := Term.Fresh pskIdx
      let n := Term.Fresh nIdx
      let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
      { premise := [TamarinFact.St_R_1 R sid I psk n]
      , action := [ActionFact.Secret R I n,
                   ActionFact.Running (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
                   ActionFact.Commit (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n),
                   ActionFact.Honest R, ActionFact.Honest I]
      , conclusion := [TamarinFact.St_R_2 R sid I psk n, TamarinFact.Out msg] }
  | a2Receive I R sidIdx pskIdx nIdx =>
      let sid := Term.Fresh sidIdx
      let psk := Term.Fresh pskIdx
      let n := Term.Fresh nIdx
      let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
      { premise := [TamarinFact.St_I_1 I sid R psk n, TamarinFact.In msg]
      , action := [ActionFact.Finish,
                   ActionFact.Secret I R n,
                   ActionFact.Commit (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
                   ActionFact.Honest I, ActionFact.Honest R]
      , conclusion := [TamarinFact.St_I_2 I sid R psk n] }

-- ============================================================================
-- Tagged Trace Infrastructure
-- ============================================================================

-- A tagged trace specification
abbrev TaggedTraceSpec := List RuleTag

-- Convert tagged trace to step specs
def TaggedTraceSpec.toTraceSpec (ts : TaggedTraceSpec) : TraceSpec :=
  ts.map RuleTag.toStepSpec

-- Execute a tagged trace
def executeTaggedTrace (ts : TaggedTraceSpec) : Option (List TamarinFact) :=
  executeTrace ts.toTraceSpec

-- Check if a tagged trace is valid
def isValidTaggedTrace (ts : TaggedTraceSpec) : Bool :=
  isValidTrace ts.toTraceSpec

-- Helper: Extract the premise/action/conclusion multisets from a RuleTag
def RuleTag.premise (t : RuleTag) : Multiset TamarinFact :=
  Multiset.ofList t.toStepSpec.premise

def RuleTag.action (t : RuleTag) : Multiset ActionFact :=
  Multiset.ofList t.toStepSpec.action

def RuleTag.conclusion (t : RuleTag) : Multiset TamarinFact :=
  Multiset.ofList t.toStepSpec.conclusion

-- ============================================================================
-- Protocol-Specific Rule Constructors
-- ============================================================================

-- For registerPsk:
def registerPskRuleFromTag (A B : Term) (hA : IsConst A) (hB : IsConst B) (pskIdx : Nat) :
    Rule (Proto := MinimalProtocol)
      {TamarinFact.Fr (Term.Fresh pskIdx)}
      {ActionFact.Register A B (Term.Fresh pskIdx)}
      {TamarinFact.Psk A B (Term.Fresh pskIdx)} :=
  Rule.protocol (MinimalProtocolRule.registerPsk trivial hA hB)

-- For initA:
def initARuleFromTag (I R : Term) (hI : IsConst I) (hR : IsConst R) (sidIdx pskIdx : Nat) :
    Rule (Proto := MinimalProtocol)
      {TamarinFact.Fr (Term.Fresh sidIdx), TamarinFact.Psk I R (Term.Fresh pskIdx)}
      ∅
      {TamarinFact.Setup_I I (Term.Fresh sidIdx) R (Term.Fresh pskIdx),
       TamarinFact.Psk I R (Term.Fresh pskIdx)} :=
  Rule.protocol (MinimalProtocolRule.initA trivial hI hR)

-- For initB:
def initBRuleFromTag (R I : Term) (hI : IsConst I) (hR : IsConst R) (sidIdx pskIdx : Nat) :
    Rule (Proto := MinimalProtocol)
      {TamarinFact.Fr (Term.Fresh sidIdx), TamarinFact.Psk I R (Term.Fresh pskIdx)}
      ∅
      {TamarinFact.Setup_R R (Term.Fresh sidIdx) I (Term.Fresh pskIdx),
       TamarinFact.Psk I R (Term.Fresh pskIdx)} :=
  Rule.protocol (MinimalProtocolRule.initB trivial hI hR)

-- For i1Send:
def i1SendRuleFromTag (I R : Term) (sidIdx pskIdx nIdx : Nat) :
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
    Rule (Proto := MinimalProtocol)
      {TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n}
      {ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)}
      {TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out msg} :=
  Rule.protocol (MinimalProtocolRule.i1Send trivial)

-- For r1Receive:
def r1ReceiveRuleFromTag (R I : Term) (sidIdx pskIdx nIdx : Nat) :
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
    Rule (Proto := MinimalProtocol)
      {TamarinFact.Setup_R R sid I psk, TamarinFact.In msg}
      ∅
      {TamarinFact.St_R_1 R sid I psk n} :=
  Rule.protocol MinimalProtocolRule.r1Receive

-- For b2Send:
def b2SendRuleFromTag (R I : Term) (sidIdx pskIdx nIdx : Nat) :
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
    Rule (Proto := MinimalProtocol)
      {TamarinFact.St_R_1 R sid I psk n}
      {ActionFact.Secret R I n,
       ActionFact.Running (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
       ActionFact.Commit (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n),
       ActionFact.Honest R, ActionFact.Honest I}
      {TamarinFact.St_R_2 R sid I psk n, TamarinFact.Out msg} :=
  Rule.protocol MinimalProtocolRule.b2Send

-- For a2Receive:
def a2ReceiveRuleFromTag (I R : Term) (sidIdx pskIdx nIdx : Nat) :
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
    Rule (Proto := MinimalProtocol)
      {TamarinFact.St_I_1 I sid R psk n, TamarinFact.In msg}
      {ActionFact.Finish, ActionFact.Secret I R n,
       ActionFact.Commit (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
       ActionFact.Honest I, ActionFact.Honest R}
      {TamarinFact.St_I_2 I sid R psk n} :=
  Rule.protocol (MinimalProtocolRule.a2Receive trivial)

-- ============================================================================
-- Converting RuleTag to RuleApplication
-- ============================================================================

-- Helper: Build RuleApplication from RuleTag
-- For protocol rules that require IsConst proofs, we pattern match to extract proofs
def RuleTag.toRuleApplication : RuleTag → RuleApplication MinimalProtocol
  | fr n =>
    let r := frRuleFromTag MinimalProtocol n
    ⟨∅, {ActionFact.Fresh (Term.Fresh n)}, {TamarinFact.Fr (Term.Fresh n)}, r⟩
  | irecv m =>
    let r := irecvRuleFromTag MinimalProtocol m
    ⟨{TamarinFact.Out m}, ∅, {TamarinFact.KD m}, r⟩
  | coerce m =>
    let r := coerceRuleFromTag MinimalProtocol m
    ⟨{TamarinFact.KD m}, {ActionFact.KU m}, {TamarinFact.KU m}, r⟩
  | isend m =>
    let r := isendRuleFromTag MinimalProtocol m
    ⟨{TamarinFact.KU m}, {ActionFact.K m}, {TamarinFact.In m}, r⟩
  | registerPsk A B pskIdx =>
    -- Pattern match to get concrete Const terms, proving IsConst
    match A, B with
    | Term.Const sA, Term.Const sB =>
      let r := registerPskRuleFromTag (Term.Const sA) (Term.Const sB) trivial trivial pskIdx
      ⟨{TamarinFact.Fr (Term.Fresh pskIdx)},
       {ActionFact.Register (Term.Const sA) (Term.Const sB) (Term.Fresh pskIdx)},
       {TamarinFact.Psk (Term.Const sA) (Term.Const sB) (Term.Fresh pskIdx)}, r⟩
    | _, _ =>
      -- Fallback: use Fr rule as dummy (shouldn't happen in well-formed traces)
      let r := frRuleFromTag MinimalProtocol 0
      ⟨∅, {ActionFact.Fresh (Term.Fresh 0)}, {TamarinFact.Fr (Term.Fresh 0)}, r⟩
  | initA I R sidIdx pskIdx =>
    match I, R with
    | Term.Const sI, Term.Const sR =>
      let r := initARuleFromTag (Term.Const sI) (Term.Const sR) trivial trivial sidIdx pskIdx
      ⟨{TamarinFact.Fr (Term.Fresh sidIdx), TamarinFact.Psk (Term.Const sI) (Term.Const sR) (Term.Fresh pskIdx)},
       ∅,
       {TamarinFact.Setup_I (Term.Const sI) (Term.Fresh sidIdx) (Term.Const sR) (Term.Fresh pskIdx),
        TamarinFact.Psk (Term.Const sI) (Term.Const sR) (Term.Fresh pskIdx)}, r⟩
    | _, _ =>
      let r := frRuleFromTag MinimalProtocol 0
      ⟨∅, {ActionFact.Fresh (Term.Fresh 0)}, {TamarinFact.Fr (Term.Fresh 0)}, r⟩
  | initB R I sidIdx pskIdx =>
    match I, R with
    | Term.Const sI, Term.Const sR =>
      let r := initBRuleFromTag (Term.Const sR) (Term.Const sI) trivial trivial sidIdx pskIdx
      ⟨{TamarinFact.Fr (Term.Fresh sidIdx), TamarinFact.Psk (Term.Const sI) (Term.Const sR) (Term.Fresh pskIdx)},
       ∅,
       {TamarinFact.Setup_R (Term.Const sR) (Term.Fresh sidIdx) (Term.Const sI) (Term.Fresh pskIdx),
        TamarinFact.Psk (Term.Const sI) (Term.Const sR) (Term.Fresh pskIdx)}, r⟩
    | _, _ =>
      let r := frRuleFromTag MinimalProtocol 0
      ⟨∅, {ActionFact.Fresh (Term.Fresh 0)}, {TamarinFact.Fr (Term.Fresh 0)}, r⟩
  | i1Send I R sidIdx pskIdx nIdx =>
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
    let r := i1SendRuleFromTag I R sidIdx pskIdx nIdx
    ⟨{TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n},
     {ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)},
     {TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out msg}, r⟩
  | r1Receive R I sidIdx pskIdx nIdx =>
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "1") n) psk
    let r := r1ReceiveRuleFromTag R I sidIdx pskIdx nIdx
    ⟨{TamarinFact.Setup_R R sid I psk, TamarinFact.In msg},
     ∅,
     {TamarinFact.St_R_1 R sid I psk n}, r⟩
  | b2Send R I sidIdx pskIdx nIdx =>
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
    let r := b2SendRuleFromTag R I sidIdx pskIdx nIdx
    ⟨{TamarinFact.St_R_1 R sid I psk n},
     {ActionFact.Secret R I n,
      ActionFact.Running (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
      ActionFact.Commit (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n),
      ActionFact.Honest R, ActionFact.Honest I},
     {TamarinFact.St_R_2 R sid I psk n, TamarinFact.Out msg}, r⟩
  | a2Receive I R sidIdx pskIdx nIdx =>
    let sid := Term.Fresh sidIdx
    let psk := Term.Fresh pskIdx
    let n := Term.Fresh nIdx
    let msg := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash n)) psk
    let r := a2ReceiveRuleFromTag I R sidIdx pskIdx nIdx
    ⟨{TamarinFact.St_I_1 I sid R psk n, TamarinFact.In msg},
     {ActionFact.Finish, ActionFact.Secret I R n,
      ActionFact.Commit (Term.Const "I") (Term.Const "R") (Term.Pair (Term.Pair I R) n),
      ActionFact.Honest I, ActionFact.Honest R},
     {TamarinFact.St_I_2 I sid R psk n}, r⟩

-- Convert TaggedTraceSpec to DetailedTrace
def TaggedTraceSpec.toDetailedTrace (ts : TaggedTraceSpec) : DetailedTrace MinimalProtocol :=
  ts.map RuleTag.toRuleApplication

-- ============================================================================
-- Soundness Theorem: Computational Validity → Proof Validity
-- ============================================================================
-- This is the key theorem that bridges the computational validity check
-- (isValidTaggedTrace) with the proof-carrying DetailedTraces type.

-- Well-formedness predicate for RuleTags
-- A RuleTag is well-formed if protocol rules use Term.Const for party identifiers
def RuleTag.WellFormed : RuleTag → Prop
  | fr _ => True
  | irecv _ => True
  | coerce _ => True
  | isend _ => True
  | registerPsk A B _ => IsConst A ∧ IsConst B
  | initA I R _ _ => IsConst I ∧ IsConst R
  | initB R I _ _ => IsConst I ∧ IsConst R
  | i1Send _ _ _ _ _ => True
  | r1Receive _ _ _ _ _ => True
  | b2Send _ _ _ _ _ => True
  | a2Receive _ _ _ _ _ => True

-- Decidable instance for WellFormed
instance : DecidablePred RuleTag.WellFormed := fun tag =>
  match tag with
  | .fr _ => isTrue trivial
  | .irecv _ => isTrue trivial
  | .coerce _ => isTrue trivial
  | .isend _ => isTrue trivial
  | .registerPsk A B _ =>
    match A, B with
    | Term.Const _, Term.Const _ => isTrue ⟨trivial, trivial⟩
    | Term.Fresh _, _ => isFalse (fun h => h.1)
    | Term.Hash _, _ => isFalse (fun h => h.1)
    | Term.SEnc _ _, _ => isFalse (fun h => h.1)
    | Term.Pair _ _, _ => isFalse (fun h => h.1)
    | Term.Const _, Term.Fresh _ => isFalse (fun h => h.2)
    | Term.Const _, Term.Hash _ => isFalse (fun h => h.2)
    | Term.Const _, Term.SEnc _ _ => isFalse (fun h => h.2)
    | Term.Const _, Term.Pair _ _ => isFalse (fun h => h.2)
  | .initA I R _ _ =>
    match I, R with
    | Term.Const _, Term.Const _ => isTrue ⟨trivial, trivial⟩
    | Term.Fresh _, _ => isFalse (fun h => h.1)
    | Term.Hash _, _ => isFalse (fun h => h.1)
    | Term.SEnc _ _, _ => isFalse (fun h => h.1)
    | Term.Pair _ _, _ => isFalse (fun h => h.1)
    | Term.Const _, Term.Fresh _ => isFalse (fun h => h.2)
    | Term.Const _, Term.Hash _ => isFalse (fun h => h.2)
    | Term.Const _, Term.SEnc _ _ => isFalse (fun h => h.2)
    | Term.Const _, Term.Pair _ _ => isFalse (fun h => h.2)
  | .initB R I _ _ =>
    match I, R with
    | Term.Const _, Term.Const _ => isTrue ⟨trivial, trivial⟩
    | Term.Fresh _, _ => isFalse (fun h => h.1)
    | Term.Hash _, _ => isFalse (fun h => h.1)
    | Term.SEnc _ _, _ => isFalse (fun h => h.1)
    | Term.Pair _ _, _ => isFalse (fun h => h.1)
    | Term.Const _, Term.Fresh _ => isFalse (fun h => h.2)
    | Term.Const _, Term.Hash _ => isFalse (fun h => h.2)
    | Term.Const _, Term.SEnc _ _ => isFalse (fun h => h.2)
    | Term.Const _, Term.Pair _ _ => isFalse (fun h => h.2)
  | .i1Send _ _ _ _ _ => isTrue trivial
  | .r1Receive _ _ _ _ _ => isTrue trivial
  | .b2Send _ _ _ _ _ => isTrue trivial
  | .a2Receive _ _ _ _ _ => isTrue trivial

-- A TaggedTraceSpec is well-formed if all its tags are well-formed
def TaggedTraceSpec.WellFormed (ts : TaggedTraceSpec) : Prop :=
  ts.all (fun tag => decide tag.WellFormed) = true

-- Key lemma: RuleTag.toStepSpec matches RuleTag.toRuleApplication for well-formed tags
-- The premise/action/conclusion of toStepSpec, when converted to multisets,
-- equals the P/L/Q of toRuleApplication.
lemma RuleTag.toStepSpec_matches_toRuleApplication (tag : RuleTag) (hwf : tag.WellFormed) :
    (tag.toStepSpec.premise : Multiset TamarinFact) = tag.toRuleApplication.P ∧
    (tag.toStepSpec.action : Multiset ActionFact) = tag.toRuleApplication.L ∧
    (tag.toStepSpec.conclusion : Multiset TamarinFact) = tag.toRuleApplication.Q := by
  cases tag with
  | fr n => exact ⟨rfl, rfl, rfl⟩
  | irecv m => exact ⟨rfl, rfl, rfl⟩
  | coerce m => exact ⟨rfl, rfl, rfl⟩
  | isend m => exact ⟨rfl, rfl, rfl⟩
  | registerPsk A B pskIdx =>
    simp only [RuleTag.WellFormed] at hwf
    obtain ⟨hA, hB⟩ := hwf
    match A, B with
    | Term.Const _, Term.Const _ => exact ⟨rfl, rfl, rfl⟩
    | Term.Fresh _, _ => simp [IsConst] at hA
    | Term.Hash _, _ => simp [IsConst] at hA
    | Term.SEnc _ _, _ => simp [IsConst] at hA
    | Term.Pair _ _, _ => simp [IsConst] at hA
    | _, Term.Fresh _ => simp [IsConst] at hB
    | _, Term.Hash _ => simp [IsConst] at hB
    | _, Term.SEnc _ _ => simp [IsConst] at hB
    | _, Term.Pair _ _ => simp [IsConst] at hB
  | initA I R sidIdx pskIdx =>
    simp only [RuleTag.WellFormed] at hwf
    obtain ⟨hI, hR⟩ := hwf
    match I, R with
    | Term.Const _, Term.Const _ => exact ⟨rfl, rfl, rfl⟩
    | Term.Fresh _, _ => simp [IsConst] at hI
    | Term.Hash _, _ => simp [IsConst] at hI
    | Term.SEnc _ _, _ => simp [IsConst] at hI
    | Term.Pair _ _, _ => simp [IsConst] at hI
    | _, Term.Fresh _ => simp [IsConst] at hR
    | _, Term.Hash _ => simp [IsConst] at hR
    | _, Term.SEnc _ _ => simp [IsConst] at hR
    | _, Term.Pair _ _ => simp [IsConst] at hR
  | initB R I sidIdx pskIdx =>
    simp only [RuleTag.WellFormed] at hwf
    obtain ⟨hI, hR⟩ := hwf
    match I, R with
    | Term.Const _, Term.Const _ => exact ⟨rfl, rfl, rfl⟩
    | Term.Fresh _, _ => simp [IsConst] at hI
    | Term.Hash _, _ => simp [IsConst] at hI
    | Term.SEnc _ _, _ => simp [IsConst] at hI
    | Term.Pair _ _, _ => simp [IsConst] at hI
    | _, Term.Fresh _ => simp [IsConst] at hR
    | _, Term.Hash _ => simp [IsConst] at hR
    | _, Term.SEnc _ _ => simp [IsConst] at hR
    | _, Term.Pair _ _ => simp [IsConst] at hR
  | i1Send I R sidIdx pskIdx nIdx => exact ⟨rfl, rfl, rfl⟩
  | r1Receive R I sidIdx pskIdx nIdx => exact ⟨rfl, rfl, rfl⟩
  | b2Send R I sidIdx pskIdx nIdx => exact ⟨rfl, rfl, rfl⟩
  | a2Receive I R sidIdx pskIdx nIdx => exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- Helper Lemmas for Soundness
-- ============================================================================

-- Helper: executeTrace on init ++ [tag] = applyStepSpec on result of init
lemma executeTrace_snoc (init : TraceSpec) (step : StepSpec) :
    executeTrace (init ++ [step]) =
    match executeTrace init with
    | none => none
    | some state => applyStepSpec state step := by
  unfold executeTrace
  simp only [List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
  cases h : List.foldlM (fun state step => applyStepSpec state step) [] init with
  | none => simp
  | some state => simp

-- Helper: if executeTrace succeeds on ts ++ [tag], it succeeds on ts
lemma executeTrace_snoc_valid (ts : TraceSpec) (step : StepSpec)
    (hValid : isValidTrace (ts ++ [step]) = true) :
    isValidTrace ts = true := by
  unfold isValidTrace at hValid ⊢
  rw [executeTrace_snoc] at hValid
  cases h : executeTrace ts with
  | none => simp [h] at hValid
  | some _ => rfl

-- Helper: if isValidTrace (ts ++ [step]) and executeTrace ts = some state,
-- then applyStepSpec state step succeeds
lemma executeTrace_snoc_step_valid (ts : TraceSpec) (step : StepSpec) (state : List TamarinFact)
    (hValid : isValidTrace (ts ++ [step]) = true)
    (hExec : executeTrace ts = some state) :
    ∃ newState, applyStepSpec state step = some newState := by
  unfold isValidTrace at hValid
  rw [executeTrace_snoc, hExec] at hValid
  cases h : applyStepSpec state step with
  | none => simp [h] at hValid
  | some newState => exact ⟨newState, rfl⟩

-- Helper: Convert TaggedTraceSpec operations to TraceSpec operations
lemma TaggedTraceSpec.toTraceSpec_snoc (ts : TaggedTraceSpec) (tag : RuleTag) :
    (ts ++ [tag]).toTraceSpec = ts.toTraceSpec ++ [tag.toStepSpec] := by
  unfold TaggedTraceSpec.toTraceSpec
  simp

lemma TaggedTraceSpec.toDetailedTrace_snoc (ts : TaggedTraceSpec) (tag : RuleTag) :
    (ts ++ [tag]).toDetailedTrace = ts.toDetailedTrace ++ [tag.toRuleApplication] := by
  unfold TaggedTraceSpec.toDetailedTrace
  simp

-- Helper: premiseSubset implies premise ≤ state as multisets
lemma premiseSubset_to_multiset_le (state premise : List TamarinFact)
    (h : premiseSubset state premise = true) :
    (↑premise : Multiset TamarinFact) ≤ ↑state := by
  exact premiseSubset_implies_le state premise h

-- ============================================================================
-- State Correspondence: executeTrace ↔ DetailedSteps
-- ============================================================================

-- The key insight: executeTrace and DetailedSteps compute the same state.
-- executeTrace works with lists, DetailedSteps with multisets.
-- We prove they correspond via: sInit = ↑stateInit (as multisets)

-- Helper lemma: DetailedSteps with empty trace implies identity
lemma DetailedSteps_nil {Proto : Protocol} {s s' : TamarinState} {n : Nat}
    (h : DetailedSteps (Proto := Proto) s [] n s') : n = 0 ∧ s' = s := by
  have hn := DetailedSteps_counter_exact h
  simp at hn
  constructor
  · exact hn
  · -- Generalize the empty list to use induction
    generalize hdt : ([] : DetailedTrace Proto) = dt at h
    induction h with
    | rfl => rfl
    | ext ra dt' n' hPrev hStep ih =>
      -- dt' ++ [ra] = [], but this is impossible
      simp at hdt

-- Helper: A single-element DetailedSteps decomposes into a single Step
-- We prove this by showing the step exists and extracting the frame.
lemma DetailedSteps_singleton {Proto : Protocol}
    (ra : RuleApplication Proto) (s s' : TamarinState) (n : Nat)
    (hSteps : DetailedSteps s [ra] n s') :
    n = 1 ∧ ∃ frame, s = frame + ra.P ∧ s' = frame + ra.Q ∧ Step s ra.rule s' := by
  have hLen : n = 1 := by
    have := DetailedSteps_counter_exact hSteps
    simp at this
    exact this
  refine ⟨hLen, ?_⟩
  -- Generalize [ra] and do everything in one induction
  generalize hdt : ([ra] : DetailedTrace Proto) = dt at hSteps
  generalize hn : n = m at hSteps hLen
  induction hSteps with
  | rfl =>
    -- m = 0 but hLen says m = 1
    simp at hLen
  | ext ra' dt' n' hPrev hStep ih =>
    -- dt' ++ [ra'] = [ra]
    have hEq : dt' ++ [ra'] = [ra] := by rw [← hdt]
    have hDtEmpty : dt' = [] := by
      cases dt' with
      | nil => rfl
      | cons _ _ => simp at hEq
    have hRaEq : ra' = ra := by simp [hDtEmpty] at hEq; exact hEq
    rw [hDtEmpty] at hPrev
    -- hPrev : DetailedSteps s [] n' sMid
    have ⟨_, hs_eq⟩ := DetailedSteps_nil hPrev
    subst hs_eq
    -- hStep : Step s ra'.rule s'
    -- But ra' = ra, so this is Step s ra.rule s'
    -- Extract frame from the step
    cases hStep with
    | mk _ frame =>
      -- s = frame + ra'.P and s' = frame + ra'.Q
      -- Since ra' = ra, these equal ra.P and ra.Q
      rw [hRaEq]
      exact ⟨frame, rfl, rfl, Step.mk ra.rule frame⟩

-- State correspondence lemma: DetailedSteps produces the same state as executeTrace
lemma DetailedSteps_state_correspondence
    (ts : TaggedTraceSpec)
    (hWF : ts.WellFormed)
    (hValid : isValidTaggedTrace ts = true)
    (stateList : List TamarinFact)
    (hExec : executeTrace (TaggedTraceSpec.toTraceSpec ts) = some stateList)
    (n : Nat) (stateMultiset : TamarinState)
    (hSteps : DetailedSteps initialState (TaggedTraceSpec.toDetailedTrace ts) n stateMultiset) :
    stateMultiset = ↑stateList := by
  -- Proof by induction on ts
  induction ts using List.reverseRecOn generalizing stateList stateMultiset n with
  | nil =>
    -- Empty trace: both states are empty
    unfold executeTrace at hExec
    injection hExec with hExec
    subst hExec
    -- hSteps : DetailedSteps initialState [] n stateMultiset
    have ⟨_, hs_eq⟩ := DetailedSteps_nil hSteps
    subst hs_eq
    simp [initialState]
  | append_singleton init tag ih =>
    -- ts = init ++ [tag]
    unfold isValidTaggedTrace at hValid
    rw [TaggedTraceSpec.toTraceSpec_snoc] at hValid hExec

    -- Well-formedness of init and tag
    have hWFInit : TaggedTraceSpec.WellFormed init := by
      unfold TaggedTraceSpec.WellFormed at hWF ⊢
      simp only [List.all_append, Bool.and_eq_true] at hWF
      exact hWF.1
    have hWFTag : tag.WellFormed := by
      unfold TaggedTraceSpec.WellFormed at hWF
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hWF
      exact of_decide_eq_true hWF.2

    -- Get state after executing init
    have hValidInit : isValidTaggedTrace init = true := by
      unfold isValidTaggedTrace
      exact executeTrace_snoc_valid (TaggedTraceSpec.toTraceSpec init) tag.toStepSpec hValid

    rw [executeTrace_snoc] at hExec
    cases hExecInit : executeTrace (TaggedTraceSpec.toTraceSpec init) with
    | none =>
      -- Can't happen since init is valid
      unfold isValidTaggedTrace isValidTrace at hValidInit
      simp [hExecInit] at hValidInit
    | some stateInit =>
      simp only [hExecInit] at hExec
      -- hExec : applyStepSpec stateInit tag.toStepSpec = some stateList

      -- Decompose hSteps for init ++ [tag]
      rw [TaggedTraceSpec.toDetailedTrace_snoc] at hSteps

      -- Use DetailedSteps_subsequence to split the trace
      have ⟨sMid, n1, n2, hStepsInit, hStepsLast, _⟩ :=
        DetailedSteps_subsequence initialState stateMultiset
          (TaggedTraceSpec.toDetailedTrace init) [tag.toRuleApplication] hSteps

      -- The last step is a single step - use helper lemma
      have ⟨_, frame, hsMid, hsMultiset, _⟩ := DetailedSteps_singleton tag.toRuleApplication sMid stateMultiset n2 hStepsLast

      -- By IH, the state after init matches
      rw [hsMid] at hStepsInit
      have hCorr := ih hWFInit hValidInit stateInit hExecInit n1 (frame + tag.toRuleApplication.P) hStepsInit

      -- From applyStepSpec success, get the multiset computation
      have hMultiset := applyStepSpec_multiset stateInit tag.toStepSpec stateList hExec

      -- Goal: stateMultiset = ↑stateList
      -- We have: stateMultiset = frame + tag.toRuleApplication.Q (from hsMultiset)
      -- We have: frame + tag.toRuleApplication.P = ↑stateInit (from hCorr)
      have ⟨hP, _, hQ⟩ := RuleTag.toStepSpec_matches_toRuleApplication tag hWFTag

      -- frame + P = ↑stateInit, so frame = ↑stateInit - P
      have hFrame : frame = ↑stateInit - tag.toRuleApplication.P := by
        have hPremLe : tag.toRuleApplication.P ≤ ↑stateInit := by
          rw [← hCorr]
          exact Multiset.le_add_left _ _
        calc frame = (frame + tag.toRuleApplication.P) - tag.toRuleApplication.P := by
              rw [Multiset.add_sub_cancel_right]
          _ = ↑stateInit - tag.toRuleApplication.P := by rw [hCorr]

      -- Now compute the result
      calc stateMultiset
          = frame + tag.toRuleApplication.Q := hsMultiset
        _ = (↑stateInit - tag.toRuleApplication.P) + tag.toRuleApplication.Q := by rw [hFrame]
        _ = (↑stateInit - ↑tag.toStepSpec.premise) + ↑tag.toStepSpec.conclusion := by rw [← hP, ← hQ]
        _ = ↑stateList := by rw [← hMultiset]

-- Helper: Build a Step from applyStepSpec success, given state correspondence
lemma applyStepSpec_to_Step_with_correspondence (tag : RuleTag)
    (hWF : tag.WellFormed)
    (stateList newStateList : List TamarinFact)
    (stateMultiset : TamarinState)
    (hApply : applyStepSpec stateList tag.toStepSpec = some newStateList)
    (hCorr : stateMultiset = ↑stateList) :
    ∃ newStateMultiset,
      Step (Proto := MinimalProtocol) stateMultiset tag.toRuleApplication.rule newStateMultiset ∧
      newStateMultiset = ↑newStateList := by
  -- Get the multiset arithmetic from applyStepSpec
  have hMultiset := applyStepSpec_multiset stateList tag.toStepSpec newStateList hApply
  have ⟨hP, _, hQ⟩ := RuleTag.toStepSpec_matches_toRuleApplication tag hWF

  -- Get premiseSubset from applyStepSpec success
  have hPrem : premiseSubset stateList tag.toStepSpec.premise = true := by
    unfold applyStepSpec at hApply
    split at hApply
    case isTrue h => exact h
    case isFalse => contradiction

  -- The premise is a subset of stateMultiset
  have hPremLe : tag.toRuleApplication.P ≤ stateMultiset := by
    rw [hCorr, ← hP]
    exact premiseSubset_implies_le stateList tag.toStepSpec.premise hPrem

  -- The frame is state - premise
  let frame : Multiset TamarinFact := stateMultiset - tag.toRuleApplication.P

  -- Show stateMultiset = frame + P
  have hStateEq : stateMultiset = frame + tag.toRuleApplication.P := by
    simp only [frame]
    rw [Multiset.sub_add_cancel hPremLe]

  -- The new state
  let newStateMultiset : Multiset TamarinFact := frame + tag.toRuleApplication.Q

  use newStateMultiset
  constructor
  · -- Show Step stateMultiset tag.toRuleApplication.rule newStateMultiset
    rw [hStateEq]
    exact Step.mk tag.toRuleApplication.rule frame
  · -- Show newStateMultiset = ↑newStateList
    simp only [newStateMultiset, frame]
    rw [hCorr, hMultiset, ← hP, ← hQ]

-- The soundness theorem: if a tagged trace is computationally valid and well-formed,
-- then it corresponds to a valid DetailedTraces
theorem taggedTrace_soundness (ts : TaggedTraceSpec)
    (hWF : ts.WellFormed)
    (hValid : isValidTaggedTrace ts = true) :
    DetailedTraces (ts.toDetailedTrace) := by
  -- Proof by induction on the trace length, going from the end
  induction ts using List.reverseRecOn with
  | nil =>
    -- Empty trace is trivially valid
    apply DetailedTraces.mk
    exact ⟨0, ∅, DetailedSteps.rfl ∅⟩
  | append_singleton init tag ih =>
    -- ts = init ++ [tag]
    -- hValid : isValidTaggedTrace (init ++ [tag]) = true
    unfold isValidTaggedTrace at hValid
    rw [TaggedTraceSpec.toTraceSpec_snoc] at hValid

    -- Well-formedness of init and tag
    have hWFInit : TaggedTraceSpec.WellFormed init := by
      unfold TaggedTraceSpec.WellFormed at hWF ⊢
      simp only [List.all_append, Bool.and_eq_true] at hWF
      exact hWF.1
    have hWFTag : tag.WellFormed := by
      unfold TaggedTraceSpec.WellFormed at hWF
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hWF
      exact of_decide_eq_true hWF.2

    -- Show init is valid
    have hValidInit : isValidTaggedTrace init = true := by
      unfold isValidTaggedTrace
      exact executeTrace_snoc_valid (TaggedTraceSpec.toTraceSpec init) tag.toStepSpec hValid

    -- Get DetailedTraces for init by IH
    have hDTInit := ih hWFInit hValidInit
    cases hDTInit with
    | mk hStepsInit =>
      obtain ⟨nInit, sInit, hStepsInit⟩ := hStepsInit

      -- Get the computational state after executing init
      unfold isValidTaggedTrace isValidTrace at hValidInit
      cases hExecInit : executeTrace (TaggedTraceSpec.toTraceSpec init) with
      | none => simp [hExecInit] at hValidInit
      | some stateInit =>
        -- Get state correspondence for init
        have hCorr := DetailedSteps_state_correspondence init hWFInit
          (by unfold isValidTaggedTrace isValidTrace; simp [hExecInit])
          stateInit hExecInit nInit sInit hStepsInit

        -- applyStepSpec succeeds for tag
        have ⟨stateNew, hApply⟩ := executeTrace_snoc_step_valid
          (TaggedTraceSpec.toTraceSpec init) tag.toStepSpec stateInit hValid hExecInit

        -- Build the Step using correspondence
        have ⟨newStateMultiset, hStep, hCorrNew⟩ :=
          applyStepSpec_to_Step_with_correspondence tag hWFTag stateInit stateNew sInit hApply hCorr

        -- Build DetailedTraces for init ++ [tag]
        apply DetailedTraces.mk
        rw [TaggedTraceSpec.toDetailedTrace_snoc]
        exact ⟨nInit + 1, newStateMultiset,
          DetailedSteps.ext tag.toRuleApplication
            (TaggedTraceSpec.toDetailedTrace init) nInit hStepsInit hStep⟩

-- ============================================================================
-- Example Traces (for testing/verification only)
-- ============================================================================
-- The authoritative trace definition for the executable lemma is in Lemmata.lean
-- as `minimalExecutableTrace`. These definitions exist for testing purposes.

-- Example tagged trace (for verification)
def executableTaggedTrace : TaggedTraceSpec :=
  let A := Term.Const "A"
  let B := Term.Const "B"
  let psk := Term.Fresh 0
  let msg1 := Term.SEnc (Term.Pair (Term.Const "1") (Term.Fresh 3)) psk
  let msg2 := Term.SEnc (Term.Pair (Term.Const "2") (Term.Hash (Term.Fresh 3))) psk
  [
    RuleTag.fr 0, RuleTag.registerPsk A B 0,
    RuleTag.fr 1, RuleTag.initA A B 1 0,
    RuleTag.fr 2, RuleTag.initB B A 2 0,
    RuleTag.fr 3, RuleTag.i1Send A B 1 0 3,
    RuleTag.irecv msg1, RuleTag.coerce msg1, RuleTag.isend msg1,
    RuleTag.r1Receive B A 2 0 3,
    RuleTag.b2Send B A 2 0 3,
    RuleTag.irecv msg2, RuleTag.coerce msg2, RuleTag.isend msg2,
    RuleTag.a2Receive A B 1 0 3
  ]

-- ============================================================================
-- Verification
-- ============================================================================

#eval isValidTaggedTrace executableTaggedTrace   -- true

-- Convert to DetailedTrace and verify
def exampleDetailedTrace : DetailedTrace MinimalProtocol :=
  executableTaggedTrace.toDetailedTrace

def exampleTrace : Trace :=
  exampleDetailedTrace.toTrace

#eval exampleTrace.any (fun L => ActionFact.Finish ∈ L)  -- true
#eval exampleTrace.length                                 -- 17
