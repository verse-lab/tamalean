import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.List.Induction
import TamaleanMinimal.Fact
import TamaleanMinimal.Term

-- ============================================================================
-- Basic Type Definitions
-- ============================================================================

abbrev Premise := Multiset TamarinFact
abbrev Conclusion := Multiset TamarinFact
abbrev ActionLabel := Multiset ActionFact
abbrev Trace := List ActionLabel
abbrev TamarinState := Multiset TamarinFact
@[simp] def initialState : TamarinState := ∅

-- ============================================================================
-- Built-in Rules (common to all Tamarin protocols)
-- ============================================================================

-- TODO: why are they not persistent
inductive BuiltInRule : Premise → ActionLabel → Conclusion → Prop where
  -- [] ---> [ Fr(f) ]
  | fr (hf : IsFresh f) : BuiltInRule ∅ { ActionFact.Fresh f } { TamarinFact.Fr f }
  -- rule coerce: [ KD( x ) ] --[ KU( x ) ]-> [ KU( x ) ]
  | coerce : BuiltInRule { TamarinFact.KD x } { ActionFact.KU x } { TamarinFact.KU x }
  -- rule pub: [ ] --[ KU( $x ) ]-> [ KU( $x ) ]
  | pub (hconst : IsConst x) : BuiltInRule ∅ { ActionFact.KU x } { TamarinFact.KU x }
  -- rule gen_fresh: [ Fr( x ) ] --[ KU( x ) ]-> [ KU( x ) ]
  | gen_fresh : BuiltInRule { TamarinFact.Fr x } { ActionFact.KU x } { TamarinFact.KU x }
  -- rule isend: [ KU( x) ] --[ K( x ) ]-> [ In( x ) ]
  | isend : BuiltInRule { TamarinFact.KU x } { ActionFact.K x } { TamarinFact.In x }
  -- rule irecv: [ Out( x) ] --> [ KD( x ) ]
  | irecv : BuiltInRule { TamarinFact.Out x } ∅ { TamarinFact.KD x }
  -- rule iequality: [ KU( x ) , KD( x ) ] --> []
  | iequality : BuiltInRule { TamarinFact.KU x, TamarinFact.KD x } ∅ ∅
  -- Adversary rules for term construction and destruction
  -- rule ku_pair: [ KU(x), KU(y) ] --> [ KU(<x,y>) ]
  | ku_pair : BuiltInRule { TamarinFact.KU x, TamarinFact.KU y } ∅ { TamarinFact.KU (Term.Pair x y) }
  -- rule ku_senc: [ KU(m), KU(k) ] --> [ KU(senc(m,k)) ]
  | ku_senc : BuiltInRule { TamarinFact.KU m, TamarinFact.KU k } ∅ { TamarinFact.KU (Term.SEnc m k) }
  -- rule ku_hash: [ KU(x) ] --> [ KU(h(x)) ]
  | ku_hash : BuiltInRule { TamarinFact.KU x } ∅ { TamarinFact.KU (Term.Hash x) }
  -- rule kd_fst: [ KD(<x,y>) ] --> [ KD(x) ]
  | kd_fst : BuiltInRule { TamarinFact.KD (Term.Pair x y) } ∅ { TamarinFact.KD x }
  -- rule kd_snd: [ KD(<x,y>) ] --> [ KD(y) ]
  | kd_snd : BuiltInRule { TamarinFact.KD (Term.Pair x y) } ∅ { TamarinFact.KD y }
  -- rule kd_sdec: [ KD(senc(m,k)), KU(k) ] --> [ KD(m) ]
  | kd_sdec : BuiltInRule { TamarinFact.KD (Term.SEnc m k), TamarinFact.KU k } ∅ { TamarinFact.KD m }

-- Human-readable names for built-in rules (for debug output).
-- Since BuiltInRule is a Prop, we define names as companion constants.
namespace BuiltInRule
@[inline] def frName : String := "fr"
@[inline] def coerceName : String := "coerce"
@[inline] def pubName : String := "pub"
@[inline] def genFreshName : String := "gen_fresh"
@[inline] def isendName : String := "isend"
@[inline] def irecvName : String := "irecv"
@[inline] def iequalityName : String := "iequality"
@[inline] def kuPairName : String := "ku_pair"
@[inline] def kuSencName : String := "ku_senc"
@[inline] def kuHashName : String := "ku_hash"
@[inline] def kdFstName : String := "kd_fst"
@[inline] def kdSndName : String := "kd_snd"
@[inline] def kdSdecName : String := "kd_sdec"
end BuiltInRule

-- ============================================================================
-- Protocol Class: Syntactic assumptions for protocol-specific rules
-- ============================================================================

/-- A protocol provides protocol-specific rules with certain syntactic guarantees.
    The key assumption is that protocol rules do not produce Fr facts -
    only the built-in `fr` rule can produce Fr facts. -/
class Protocol where
  /-- Protocol-specific rule relation -/
  ProtocolRule : Premise → ActionLabel → Conclusion → Prop
  /-- Protocol rules do not produce Fr facts -/
  protocol_no_Fr : ∀ P L Q f, ProtocolRule P L Q → TamarinFact.Fr f ∉ Q

-- ============================================================================
-- Generic Rule: Combines built-in and protocol rules
-- ============================================================================

/-- A rule is either a built-in rule or a protocol-specific rule -/
inductive Rule (Proto : Protocol) : Premise → ActionLabel → Conclusion → Prop where
  | builtIn (r : BuiltInRule P L Q) : Rule Proto P L Q
  | protocol (r : Proto.ProtocolRule P L Q) : Rule Proto P L Q

-- ============================================================================
-- Step and Traces (generic over protocol)
-- ============================================================================

variable {Proto : Protocol}

inductive Step : TamarinState → Rule Proto P L Q → TamarinState → Prop where
  | mk (r : Rule Proto p l q) (f : TamarinState) : Step (f + p) r (f + q)

inductive Steps : TamarinState → Trace → Nat → TamarinState → Prop where
  | rfl (s : TamarinState) : Steps s [] 0 s
  | ext (r : Rule Proto p l q) (l1 : Trace) (n : Nat) : Steps s l1 n s' → Step s' r s'' → Steps s (l1 ++ [l]) (n+1) s''

inductive Traces : Trace → Prop where
  | mk (htr : ∃ n s', Steps (Proto := Proto) initialState tr n s') : Traces tr

def atIdx (Proto : Protocol) (tr : Trace) (f : ActionFact) (idx : Nat) : Prop :=
  Traces (Proto := Proto) tr ∧ ∃ h : idx < tr.length, f ∈ tr[idx]
-- Syntax for "f @ i" meaning "action fact f occurs at index i on the trace"
-- The @ operator is NOT a macro by itself; its semantics are provided by
-- existsTrace/forallTraces which substitute the protocol and trace.
-- A fallback macro_rules handles @ outside those contexts.
syntax:50 (name := atIdx_at) term:51 " @ " term:51 : term

-- Helper: walk syntax tree and replace (f @ i) with (atIdx proto tr f i)
open Lean in
private partial def substAtIdx (proto tr : Syntax) : Syntax → MacroM Syntax
  | .node info kind args => do
    if kind == ``atIdx_at then
      let f ← substAtIdx proto tr args[0]!
      let i ← substAtIdx proto tr args[2]!
      let protoT : TSyntax `term := ⟨proto⟩
      let trT : TSyntax `term := ⟨tr⟩
      let fT : TSyntax `term := ⟨f⟩
      let iT : TSyntax `term := ⟨i⟩
      `(atIdx $protoT $trT $fT $iT)
    else
      let args' ← args.mapM (substAtIdx proto tr)
      return .node info kind args'
  | other => return other

-- Fallback: @ outside existsTrace/forallTraces expands with holes
macro_rules (kind := atIdx_at)
  | `($f:term @ $i:term) => `(atIdx _ _ $f $i)

-- ============================================================================
-- Trace Validity: Fresh values generated at different points are distinct
-- ============================================================================

def Valid (tr : Trace) : Prop :=
  ∀ f1 f2 i j,
  atIdx Proto tr (ActionFact.Fresh f1) i →
  atIdx Proto tr (ActionFact.Fresh f2) j →
  i ≠ j →
  f1 ≠ f2

open Lean in
macro "forallTraces" proto:term:max body:term : term => do
  let tr := mkIdent `tr
  let body' ← substAtIdx proto.raw tr.raw body.raw
  let bodyT : TSyntax `term := ⟨body'⟩
  `(∀ $tr:ident, @Traces $proto $tr → @Valid $proto $tr → $bodyT)

open Lean in
macro "existsTrace" proto:term:max body:term : term => do
  let tr := mkIdent `tr
  let body' ← substAtIdx proto.raw tr.raw body.raw
  let bodyT : TSyntax `term := ⟨body'⟩
  `(∃ $tr:ident, @Traces $proto $tr ∧ @Valid $proto $tr ∧ $bodyT)

-- ============================================================================
-- DetailedTrace
-- ============================================================================

-- A RuleApplication captures all information about a single rule application
structure RuleApplication (Proto : Protocol) where
  P : Premise
  L : ActionLabel
  Q : Conclusion
  rule : Rule Proto P L Q

-- A DetailedTrace is a sequence of rule applications
abbrev DetailedTrace (Proto : Protocol) := List (RuleApplication Proto)

-- Project a DetailedTrace to a regular Trace (just the action labels)
def DetailedTrace.toTrace (dt : DetailedTrace Proto) : Trace :=
  dt.map (·.L)

-- DetailedSteps: Like Steps, but uses DetailedTrace for full determinism
inductive DetailedSteps : TamarinState → DetailedTrace Proto → Nat → TamarinState → Prop where
  | rfl (s : TamarinState) : DetailedSteps s [] 0 s
  | ext (ra : RuleApplication Proto) (dt : DetailedTrace Proto) (n : Nat) :
      DetailedSteps s dt n s' →
      Step s' ra.rule s'' →
      DetailedSteps s (dt ++ [ra]) (n+1) s''

-- A valid detailed trace
inductive DetailedTraces : DetailedTrace Proto → Prop where
  | mk (htr : ∃ n s', DetailedSteps initialState dt n s') : DetailedTraces dt

def detailedAtIdx (dt : DetailedTrace Proto) (f : ActionFact) (idx : Nat) : Prop :=
  DetailedTraces dt ∧ ∃ h : idx < dt.length, f ∈ dt[idx].L

-- Predicate: fact occurs at a given index in a detailed trace
def factOccursAt (dt : DetailedTrace Proto) (f : TamarinFact) (idx : Nat) : Prop :=
  ∃ dt' tail s', dt' ++ tail = dt ∧ DetailedSteps initialState dt' idx s' ∧ f ∈ s'

-- Predicate: a specific rule application occurs at a given index
def detailedRuleAppliedAt (dt : DetailedTrace Proto) (ra : RuleApplication Proto) (idx : Nat) : Prop :=
  idx < dt.length ∧ dt[idx]? = some ra

-- Predicate: rule with given properties applied at index
def ruleAppliedAt (dt : DetailedTrace Proto) (r : Rule Proto P L Q) (idx : Nat) : Prop :=
  ∃ dt' tail s s', dt' ++ [RuleApplication.mk P L Q r] ++ tail = dt ∧ DetailedSteps initialState dt' idx s ∧ Step s r s'

def DetailedValid (dt : DetailedTrace Proto) : Prop :=
  ∀ f1 f2 i j,
  detailedAtIdx dt (ActionFact.Fresh f1) i →
  detailedAtIdx dt (ActionFact.Fresh f2) j →
  i ≠ j →
  f1 ≠ f2

def forallDetailedTraces (P : DetailedTrace Proto → Prop) : Prop :=
  ∀ dt, DetailedTraces dt → DetailedValid dt → P dt

def existsDetailedTrace (P : DetailedTrace Proto → Prop) : Prop :=
  ∃ dt, DetailedTraces dt ∧ DetailedValid dt ∧ P dt

-- ============================================================================
-- Conversion Lemmas: Between DetailedTrace and Trace
-- ============================================================================

-- Helper: DetailedSteps implies Steps on the projected trace
lemma DetailedSteps_to_Steps : DetailedSteps (Proto := Proto) s dt n s' → Steps (Proto := Proto) s (dt.toTrace) n s' := by
  intro hsteps
  induction hsteps with
  | rfl => exact Steps.rfl _
  | ext ra dt' n' _ hstep ih =>
    unfold DetailedTrace.toTrace
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact Steps.ext ra.rule (dt'.map (·.L)) n' ih hstep

-- Helper: DetailedTraces implies Traces on the projected trace
lemma DetailedTraces_to_Traces : DetailedTraces (Proto := Proto) dt → Traces (Proto := Proto) (dt.toTrace) := by
  intro hdt
  cases hdt with
  | mk hsteps =>
    obtain ⟨n, s', hsteps⟩ := hsteps
    apply Traces.mk
    apply Exists.intro n
    apply Exists.intro s'
    exact DetailedSteps_to_Steps hsteps

-- Helper: detailedAtIdx implies atIdx on the projected trace
lemma detailedAtIdx_to_atIdx : detailedAtIdx (Proto := Proto) dt f i → atIdx Proto (dt.toTrace) f i := by
  intro hdat
  unfold detailedAtIdx at hdat
  obtain ⟨hdt, hidx, hf⟩ := hdat
  unfold atIdx
  constructor
  · exact DetailedTraces_to_Traces hdt
  · have hlen : (dt.toTrace).length = dt.length := by unfold DetailedTrace.toTrace; simp
    have hidx' : i < (dt.toTrace).length := by rw [hlen]; exact hidx
    apply Exists.intro hidx'
    unfold DetailedTrace.toTrace
    rw [List.getElem_map]
    exact hf

-- Helper: Valid on projected trace implies DetailedValid
lemma Valid_to_DetailedValid (_hdt : DetailedTraces (Proto := Proto) dt) (heq : dt.toTrace = tr)
    (hvalid : Valid (Proto := Proto) tr) : DetailedValid dt := by
  intro f1 f2 i j h1 h2 hne
  have h1' := detailedAtIdx_to_atIdx h1
  have h2' := detailedAtIdx_to_atIdx h2
  rw [heq] at h1' h2'
  exact hvalid f1 f2 i j h1' h2' hne

-- Helper: Steps implies there exists a DetailedSteps with the same effect
lemma Steps_has_DetailedSteps {s : TamarinState} {tr : Trace} {n : Nat} {s' : TamarinState} :
    Steps (Proto := Proto) s tr n s' → ∃ dt : DetailedTrace Proto, DetailedSteps s dt n s' ∧ dt.toTrace = tr := by
  intro hsteps
  induction hsteps with
  | rfl s0 =>
    exact ⟨[], DetailedSteps.rfl s0, rfl⟩
  | ext r tr' n' hsteps' hstep ih =>
    obtain ⟨dt', hdt'_steps, hdt'_eq⟩ := ih
    let ra : RuleApplication Proto := ⟨_, _, _, r⟩
    refine ⟨dt' ++ [ra], DetailedSteps.ext ra dt' n' hdt'_steps hstep, ?_⟩
    unfold DetailedTrace.toTrace
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact congrArg (· ++ [_]) hdt'_eq

-- For any Trace, there exists a DetailedTrace that projects to it
lemma Traces_has_DetailedTrace : Traces (Proto := Proto) tr → ∃ dt : DetailedTrace Proto, DetailedTraces dt ∧ dt.toTrace = tr := by
  intro htr
  cases htr with
  | mk hexists =>
    obtain ⟨n, s', hsteps⟩ := hexists
    obtain ⟨dt, hdt_steps, hdt_eq⟩ := Steps_has_DetailedSteps hsteps
    apply Exists.intro dt
    constructor
    · apply DetailedTraces.mk
      apply Exists.intro n
      apply Exists.intro s'
      exact hdt_steps
    · exact hdt_eq

-- If atIdx on the projected trace, then detailedAtIdx on the original
lemma atIdx_to_detailedAtIdx (hdt : DetailedTraces (Proto := Proto) dt) (heq : dt.toTrace = tr) :
    atIdx Proto tr f i → detailedAtIdx dt f i := by
  intro hatIdx
  unfold atIdx at hatIdx
  obtain ⟨_, hlt, hf⟩ := hatIdx
  unfold detailedAtIdx
  constructor
  · exact hdt
  · have hlen : dt.toTrace.length = dt.length := by unfold DetailedTrace.toTrace; simp
    have hlt' : i < dt.length := by rw [← hlen, heq]; exact hlt
    apply Exists.intro hlt'
    unfold DetailedTrace.toTrace at heq
    have hget : tr[i] = dt[i].L := by
      have h : tr[i]'hlt = (dt.map (·.L))[i]'(by simp; exact hlt') := by
        congr 1
        exact heq.symm
      simp [List.getElem_map] at h
      exact h
    rw [hget] at hf
    exact hf

-- ============================================================================
-- Fact Production Lemmas for Built-in Rules
-- ============================================================================

-- Fr is only produced by the fr rule (with Fresh action)
-- This is the key lemma that uses the Protocol assumption
lemma Fr_only_from_fr {r : Rule Proto P L Q} :
    TamarinFact.Fr f ∈ Q → ActionFact.Fresh f ∈ L ∧ P = ∅ := by
  intro hFr
  cases r with
  | builtIn bir =>
    cases bir with
    | @fr f' hfr =>
      simp at hFr
      subst hFr
      simp
    | coerce => simp at hFr
    | pub _ => simp at hFr
    | gen_fresh => simp at hFr
    | isend => simp at hFr
    | irecv => simp at hFr
    | iequality => simp at hFr
    | ku_pair => simp at hFr
    | ku_senc => simp at hFr
    | ku_hash => simp at hFr
    | kd_fst => simp at hFr
    | kd_snd => simp at hFr
    | kd_sdec => simp at hFr
  | protocol pr =>
    -- Protocol rules don't produce Fr by assumption
    exact absurd hFr (Protocol.protocol_no_Fr P L Q f pr)

-- ============================================================================
-- Counter and Subsequence Lemmas
-- ============================================================================

lemma Steps_counter_upperbound : Steps (Proto := Proto) s tr n s' → n ≤ tr.length := by
  intro hsteps
  induction hsteps with
  | rfl s => simp
  | ext _ _ _ _ _ ih => simp; exact ih

lemma Steps_counter_exact : Steps (Proto := Proto) s tr n s' → n = tr.length := by
  intro hsteps
  induction hsteps with
  | rfl s => simp
  | ext _ _ _ _ _ ih => simp [ih]

lemma DetailedSteps_counter_exact : DetailedSteps (Proto := Proto) s dt n s' → n = dt.length := by
  intro hsteps
  induction hsteps with
  | rfl => simp
  | ext _ _ _ _ _ ih => simp [ih]

lemma Steps_subsequence (s s' : TamarinState) (tr1 tr2 : Trace) :
    Steps (Proto := Proto) s (tr1 ++ tr2) n s' →
    ∃ s'' n1 n2, Steps (Proto := Proto) s tr1 n1 s'' ∧ Steps (Proto := Proto) s'' tr2 n2 s' ∧ n = n1 + n2 := by
  intro hsteps
  induction tr2 using List.reverseRecOn generalizing s' n with
  | nil =>
    simp at hsteps
    apply Exists.intro s'
    apply Exists.intro n
    apply Exists.intro 0
    apply And.intro hsteps
    simp
    apply Steps.rfl
  | append_singleton tr2' e ih =>
    generalize htr : tr1 ++ (tr2' ++ [e]) = trace at hsteps
    cases hsteps with
    | rfl s => simp at htr
    | ext r tr' n' hsteps' hstep =>
      rw [← List.append_assoc] at htr
      apply List.append_singleton_inj.mp at htr
      obtain ⟨htr1, htr2⟩ := htr
      rw [← htr1] at hsteps'
      apply ih at hsteps'
      obtain ⟨s'', n1, n2, hsteps'1, hsteps'2⟩ := hsteps'
      apply Exists.intro s''
      apply Exists.intro n1
      apply Exists.intro (n2 + 1)
      apply And.intro hsteps'1
      rw [htr2]
      apply And.intro
      · apply Steps.ext r tr2' n2 hsteps'2.left hstep
      · rw [hsteps'2.right]; aesop

lemma DetailedSteps_subsequence (s s' : TamarinState) (dt1 dt2 : DetailedTrace Proto) :
    DetailedSteps s (dt1 ++ dt2) n s' →
    ∃ s'' n1 n2, DetailedSteps s dt1 n1 s'' ∧ DetailedSteps s'' dt2 n2 s' ∧ n = n1 + n2 := by
  intro hsteps
  induction dt2 using List.reverseRecOn generalizing s' n with
  | nil =>
    simp at hsteps
    apply Exists.intro s'
    apply Exists.intro n
    apply Exists.intro 0
    apply And.intro hsteps
    simp
    apply DetailedSteps.rfl
  | append_singleton dt2' e ih =>
    generalize htr : dt1 ++ (dt2' ++ [e]) = dtrace at hsteps
    cases hsteps with
    | rfl => simp at htr
    | ext ra dt' n' hsteps' hstep =>
      rw [← List.append_assoc] at htr
      apply List.append_singleton_inj.mp at htr
      obtain ⟨htr1, htr2⟩ := htr
      rw [← htr1] at hsteps'
      apply ih at hsteps'
      obtain ⟨s'', n1, n2, hsteps'1, hsteps'2⟩ := hsteps'
      apply Exists.intro s''
      apply Exists.intro n1
      apply Exists.intro (n2 + 1)
      apply And.intro hsteps'1
      rw [htr2]
      apply And.intro
      · apply DetailedSteps.ext ra dt2' n2 hsteps'2.left hstep
      · rw [hsteps'2.right]; aesop

lemma Traces_subsequence : Traces (Proto := Proto) (tr1 ++ tr2) → Traces (Proto := Proto) tr1 := by
  intro htr
  apply Traces.mk
  cases htr with
  | mk hsteps =>
    obtain ⟨n, s', hsteps⟩ := hsteps
    apply Steps_subsequence initialState s' tr1 tr2 at hsteps
    obtain ⟨s'', n1, n2, hsteps⟩ := hsteps
    apply Exists.intro n1
    apply Exists.intro s''
    exact hsteps.left

lemma DetailedTraces_subsequence : DetailedTraces (Proto := Proto) (dt1 ++ dt2) → DetailedTraces dt1 := by
  intro htr
  apply DetailedTraces.mk
  cases htr with
  | mk hsteps =>
    obtain ⟨n, s', hsteps⟩ := hsteps
    apply DetailedSteps_subsequence initialState s' dt1 dt2 at hsteps
    obtain ⟨s'', n1, n2, hsteps⟩ := hsteps
    apply Exists.intro n1
    apply Exists.intro s''
    exact hsteps.left

-- ============================================================================
-- Transitivity Lemmas
-- ============================================================================

lemma atIdx_transitive : atIdx Proto tr1 f idx → Traces (Proto := Proto) (tr1 ++ tr2) → atIdx Proto (tr1 ++ tr2) f idx := by
  intro hai htr
  unfold atIdx
  apply And.intro htr
  unfold atIdx at hai
  obtain ⟨hidx, hin⟩ := hai.right
  have h : idx < (tr1 ++ tr2).length := by
    rw [List.length_append]
    have h : 0 ≤ tr2.length := by simp
    apply Nat.add_lt_add_of_lt_of_le hidx h
  apply Exists.intro h
  rw [← List.getElem_append_left' hidx]
  exact hin

lemma detailedAtIdx_transitive : detailedAtIdx (Proto := Proto) dt1 f idx → DetailedTraces (dt1 ++ dt2) → detailedAtIdx (dt1 ++ dt2) f idx := by
  intro hai htr
  unfold detailedAtIdx
  apply And.intro htr
  unfold detailedAtIdx at hai
  obtain ⟨hidx, hin⟩ := hai.right
  have h : idx < (dt1 ++ dt2).length := by
    rw [List.length_append]
    have h : 0 ≤ dt2.length := by simp
    apply Nat.add_lt_add_of_lt_of_le hidx h
  apply Exists.intro h
  rw [← List.getElem_append_left' hidx]
  exact hin

lemma atIdx_transitive_rev : atIdx Proto (tr1 ++ tr2) f idx → idx < tr1.length → atIdx Proto tr1 f idx := by
  induction tr2 using List.reverseRecOn with
  | nil =>
    intro hai hlt
    simp at hai
    exact hai
  | append_singleton tr' e ih =>
    intro hai hlt
    have hai' : atIdx Proto (tr1 ++ tr') f idx := by
      unfold atIdx at hai
      obtain ⟨htr, hlt', hin⟩ := hai
      rw [← List.append_assoc] at htr
      apply Traces_subsequence at htr
      unfold atIdx
      apply And.intro htr
      have hlt'' : idx < (tr1 ++ tr').length := by
        rw [List.length_append]
        have h : 0 ≤ tr'.length := by simp
        apply Nat.add_lt_add_of_lt_of_le hlt h
      apply Exists.intro hlt''
      rw [← List.getElem_append_left' hlt]
      rw [← List.getElem_append_left' hlt] at hin
      exact hin
    apply ih at hai'
    apply hai'
    exact hlt

lemma detailedAtIdx_transitive_rev : detailedAtIdx (Proto := Proto) (dt1 ++ dt2) f idx → idx < dt1.length → detailedAtIdx dt1 f idx := by
  induction dt2 using List.reverseRecOn with
  | nil =>
    intro hai hlt
    simp at hai
    exact hai
  | append_singleton dt' e ih =>
    intro hai hlt
    have hai' : detailedAtIdx (dt1 ++ dt') f idx := by
      unfold detailedAtIdx at hai
      obtain ⟨htr, hlt', hin⟩ := hai
      rw [← List.append_assoc] at htr
      apply DetailedTraces_subsequence at htr
      unfold detailedAtIdx
      apply And.intro htr
      have hlt'' : idx < (dt1 ++ dt').length := by
        rw [List.length_append]
        have h : 0 ≤ dt'.length := by simp
        apply Nat.add_lt_add_of_lt_of_le hlt h
      apply Exists.intro hlt''
      rw [← List.getElem_append_left' hlt]
      rw [← List.getElem_append_left' hlt] at hin
      exact hin
    apply ih at hai'
    apply hai'
    exact hlt

lemma ruleAppliedAt_transitive : ruleAppliedAt (Proto := Proto) tr1 r idx → ruleAppliedAt (tr1 ++ tr2) r idx := by
  induction tr2 using List.reverseRecOn with
  | nil => grind
  | append_singleton tr' e ih =>
    intro hraa
    apply ih at hraa
    unfold ruleAppliedAt
    unfold ruleAppliedAt at hraa
    obtain ⟨dt'', tail, s, s', hdt'', hsteps, hstep⟩ := hraa
    apply Exists.intro dt''
    apply Exists.intro (tail ++ [e])
    apply Exists.intro s
    apply Exists.intro s'
    apply And.intro _ (And.intro hsteps hstep)
    rw [← List.append_assoc]
    rw [hdt'']
    simp

lemma ruleAppliedAt_subtrace {r : Rule Proto P L Q} (hidx : idx < tr1.length) :
    ruleAppliedAt (tr1 ++ tr2) r idx → ruleAppliedAt tr1 r idx := by
  induction tr2 using List.reverseRecOn with
  | nil => grind
  | append_singleton tr' e ih =>
    intro hraa
    have hraa' : ruleAppliedAt (tr1 ++ tr') r idx := by
      unfold ruleAppliedAt at hraa
      obtain ⟨dt', tail, s, s', hdt, hsteps, hstep⟩ := hraa
      have hdt'_len : dt'.length = idx := by
        apply DetailedSteps_counter_exact at hsteps
        grind
      unfold ruleAppliedAt
      have htr1_decomp : ∃ a b, tr1 = a ++ b ∧ a.length = idx := by
        apply Exists.intro (tr1.take idx)
        apply Exists.intro (tr1.drop idx)
        simp
        apply min_eq_left
        grind
      obtain ⟨tr_a, tr_b, htr1, ha⟩ := htr1_decomp
      have htr_a_eq_dt' : tr_a = dt' := by
        have h1 : dt' ++ ([RuleApplication.mk P L Q r] ++ tail) = tr1 ++ (tr' ++ [e]) := by
          simp only [← List.append_assoc] at hdt ⊢
          exact hdt
        rw [htr1] at h1
        have h2 : dt' ++ ([RuleApplication.mk P L Q r] ++ tail) = tr_a ++ (tr_b ++ (tr' ++ [e])) := by
          simp only [← List.append_assoc] at h1 ⊢
          exact h1
        have hlen_eq : dt'.length = tr_a.length := by rw [hdt'_len, ha]
        exact (List.append_inj h2 hlen_eq).1.symm
      have htr1' : tr1 = dt' ++ tr_b := by rw [htr1, htr_a_eq_dt']
      have htail_decomp : ∃ rest, tr_b = [RuleApplication.mk P L Q r] ++ rest ∧ tail = rest ++ tr' ++ [e] := by
        have h1 : dt' ++ ([RuleApplication.mk P L Q r] ++ tail) = dt' ++ (tr_b ++ (tr' ++ [e])) := by
          rw [htr1'] at hdt
          simp only [List.append_assoc] at hdt ⊢
          exact hdt
        have h2 : [RuleApplication.mk P L Q r] ++ tail = tr_b ++ (tr' ++ [e]) :=
          (List.append_inj h1 rfl).2
        have htr_b_nonempty : tr_b.length > 0 := by
          have h : tr1.length = dt'.length + tr_b.length := by rw [htr1']; simp
          rw [hdt'_len] at h
          omega
        match htr_b : tr_b with
        | [] => simp at htr_b_nonempty
        | b :: bs =>
          have hb_eq : b = RuleApplication.mk P L Q r := by
            have h3 : [RuleApplication.mk P L Q r] ++ tail = [b] ++ (bs ++ (tr' ++ [e])) := by
              simp only [List.cons_append] at h2
              simp only [List.cons_append]
              exact h2
            simp at h3
            exact h3.1.symm
          apply Exists.intro bs
          constructor
          · rw [hb_eq]; rfl
          · have h3 : [RuleApplication.mk P L Q r] ++ tail = [b] ++ (bs ++ (tr' ++ [e])) := by
              simp only [List.cons_append] at h2
              simp only [List.cons_append]
              exact h2
            simp at h3
            simp only [List.append_assoc]
            exact h3.2
      obtain ⟨rest, htr_b_eq, htail_eq⟩ := htail_decomp
      apply Exists.intro dt'
      apply Exists.intro (rest ++ tr')
      apply Exists.intro s
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hstep)
      rw [htr1', htr_b_eq]
      simp only [List.append_assoc]
    apply ih at hraa'
    exact hraa'

lemma factOccursAt_transitive : factOccursAt (Proto := Proto) tr1 f idx → factOccursAt (tr1 ++ tr2) f idx := by
  induction tr2 using List.reverseRecOn with
  | nil => grind
  | append_singleton tr' e ih =>
    intro hfoa
    apply ih at hfoa
    unfold factOccursAt
    unfold factOccursAt at hfoa
    obtain ⟨dt'', tail, s', hdt'', hsteps, hf⟩ := hfoa
    apply Exists.intro dt''
    apply Exists.intro (tail ++ [e])
    apply Exists.intro s'
    apply And.intro _ (And.intro hsteps hf)
    rw [← List.append_assoc]
    rw [hdt'']
    simp

lemma factOccursAt_subtrace (hidx : idx ≤ tr1.length) :
    factOccursAt (Proto := Proto) (tr1 ++ tr2) f idx → factOccursAt tr1 f idx := by
  induction tr2 using List.reverseRecOn with
  | nil => grind
  | append_singleton tr' e ih =>
    intro hfoa
    have hfoa' : factOccursAt (tr1 ++ tr') f idx := by
      unfold factOccursAt at hfoa
      obtain ⟨dt'_1, tail, s', hdt, hsteps, hf⟩ := hfoa
      have hdt'_1 : dt'_1.length = idx := by
        apply DetailedSteps_counter_exact at hsteps
        grind
      have htr1 : ∃ a b, tr1 = a ++ b ∧ a.length = idx := by
        apply Exists.intro (tr1.take idx)
        apply Exists.intro (tr1.drop idx)
        simp
        apply min_eq_left
        grind
      obtain ⟨tr_a, tr_b, htr1, ha⟩ := htr1
      unfold factOccursAt
      apply Exists.intro dt'_1
      apply Exists.intro (tr_b ++ tr')
      apply Exists.intro s'
      apply And.intro _ (And.intro hsteps hf)
      rw [htr1]
      have htra : tr_a = dt'_1 := by
        rw [htr1] at hdt
        rw [List.append_assoc] at hdt
        apply List.append_inj at hdt
        rw [ha] at hdt
        rw [hdt'_1] at hdt
        grind
      grind
    apply ih at hfoa'
    exact hfoa'

-- ============================================================================
-- Rule Application Lemmas
-- ============================================================================

lemma detailedAtIdx_ruleAppliedAt : detailedAtIdx (Proto := Proto) dt l idx →
    ∃ P L Q, ∃ (r : Rule Proto P L Q), ruleAppliedAt dt r idx ∧ l ∈ L := by
  induction dt using List.reverseRecOn with
  | nil =>
    intro hai
    unfold detailedAtIdx at hai
    obtain ⟨htr, hlt, hin⟩ := hai
    exfalso
    simp at hlt
  | append_singleton dt' e ih =>
    intro hai
    have hdt' : DetailedTraces (dt' ++ [e]) := by
      unfold detailedAtIdx at hai
      exact hai.left
    if h : idx < dt'.length then
      have hai' : detailedAtIdx dt' l idx := by
        apply detailedAtIdx_transitive_rev hai h
      apply ih at hai'
      obtain ⟨P, L, Q, r, hraa, hlin⟩ := hai'
      apply Exists.intro P
      apply Exists.intro L
      apply Exists.intro Q
      apply Exists.intro r
      apply And.intro _ hlin
      apply ruleAppliedAt_transitive hraa
    else
      unfold detailedAtIdx at hai
      obtain ⟨htr, hlt, hin⟩ := hai
      have hin' : l ∈ e.L := by
        have hidx : dt'.length ≤ idx := by grind
        rw [List.getElem_append_right hidx] at hin
        simp at hin
        exact hin
      cases htr with
      | mk hsteps' =>
        obtain ⟨n, s', hsteps'⟩ := hsteps'
        generalize hdt : dt' ++ [e] = dtrace at hsteps'
        cases hsteps' with
        | rfl =>
          exfalso
          simp at hdt
        | ext ra dt_inner n_inner hsteps_inner hstep_inner =>
          simp at hdt
          obtain ⟨hdt1, hdt2⟩ := hdt
          rw [hdt2] at hin'
          have hidx_eq : n_inner = idx := by
            have h1 : n_inner = dt_inner.length := DetailedSteps_counter_exact hsteps_inner
            have h2 : dt'.length = dt_inner.length := by rw [hdt1]
            have h3 : idx = dt'.length := by
              have hle : dt'.length ≤ idx := Nat.not_lt.mp h
              have hlt' : idx < dt'.length + 1 := by simp at hlt; exact hlt
              omega
            omega
          unfold ruleAppliedAt
          apply Exists.intro ra.P
          apply Exists.intro ra.L
          apply Exists.intro ra.Q
          apply Exists.intro ra.rule
          constructor
          · apply Exists.intro dt_inner
            apply Exists.intro []
            apply Exists.intro _
            apply Exists.intro _
            constructor
            · simp only [List.append_nil]
            · constructor
              · rw [← hidx_eq]; exact hsteps_inner
              · exact hstep_inner
          · exact hin'

-- Helper: if a rule was applied at idx with action a in its label, then a occurs at idx
lemma ruleAppliedAt_to_detailedAtIdx {r : Rule Proto P L Q} :
    DetailedTraces dt →
    ruleAppliedAt dt r idx →
    a ∈ L →
    detailedAtIdx dt a idx := by
  intro hDt hraa haL
  unfold ruleAppliedAt at hraa
  obtain ⟨dt', tail, s, s', hdt, hsteps, hstep⟩ := hraa
  unfold detailedAtIdx
  constructor
  · exact hDt
  · have h1 : idx = dt'.length := DetailedSteps_counter_exact hsteps
    subst hdt
    have hidx : idx < (dt' ++ [RuleApplication.mk P L Q r] ++ tail).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    refine ⟨hidx, ?_⟩
    -- The element at idx is the rule application
    have hget : (dt' ++ [RuleApplication.mk P L Q r] ++ tail)[idx]'hidx =
                RuleApplication.mk P L Q r := by
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega : dt'.length ≤ idx)]
      simp only [h1, Nat.sub_self]
      rfl
    -- Now use this to show a ∈ L
    have hL : ((dt' ++ [RuleApplication.mk P L Q r] ++ tail)[idx]'hidx).L = L := by
      rw [hget]
    rw [hL]
    exact haL

-- Helper: if a rule produces a fact in Q, that fact occurs in the trace after the rule
lemma ruleAppliedAt_produces_fact (r : Rule Proto P L Q) (hq : q ∈ Q) :
    ruleAppliedAt dt r idx →
    factOccursAt dt q (idx + 1) := by
  intro hraa
  unfold ruleAppliedAt at hraa
  obtain ⟨dt', tail, s, s', hdt, hsteps, hstep⟩ := hraa
  unfold factOccursAt
  apply Exists.intro (dt' ++ [RuleApplication.mk P L Q r])
  apply Exists.intro tail
  apply Exists.intro s'
  apply And.intro hdt
  apply And.intro
  apply DetailedSteps.ext ⟨P, L, Q, r⟩ dt' idx hsteps hstep
  cases hstep with
  | mk _ f => grind

lemma ruleAppliedAt_factOccursAt (r : Rule Proto P L Q) (hp : p ∈ P) :
    ruleAppliedAt dt r idx → factOccursAt dt p idx := by
  intro hraa
  unfold ruleAppliedAt at hraa
  obtain ⟨dt', dt'', s, s', hdt, hsteps, hstep⟩ := hraa
  unfold factOccursAt
  apply Exists.intro dt'
  apply Exists.intro ([RuleApplication.mk P L Q r] ++ dt'')
  apply Exists.intro s
  apply And.intro
  · simp only [← List.append_assoc]
    exact hdt
  apply And.intro hsteps
  cases hstep with
  | mk r' f =>
    rw [Multiset.mem_add]
    apply Or.inr
    exact hp

lemma factOccursAt_ruleAppliedAt : factOccursAt (Proto := Proto) dt p idx →
    ∃ P L Q, ∃ r : Rule Proto P L Q, ∃ idx', ruleAppliedAt dt r idx' ∧ p ∈ Q ∧ idx' < idx := by
  intro hfoa
  induction idx using Nat.strong_induction_on with
  | _ n ih =>
    unfold factOccursAt at hfoa
    obtain ⟨dt', tail, s', hdt, hsteps, hp⟩ := hfoa
    cases hsteps with
    | rfl => contradiction
    | ext ra dt_inner n_inner hsteps_inner hstep_inner =>
      have hraa : ruleAppliedAt dt ra.rule n_inner := by
        unfold ruleAppliedAt
        apply Exists.intro dt_inner
        apply Exists.intro tail
        apply Exists.intro _
        apply Exists.intro s'
        apply And.intro hdt
        apply And.intro hsteps_inner
        exact hstep_inner
      if hq : p ∈ ra.Q then
        grind
      else
        have hfoa' : factOccursAt dt p n_inner := by
          unfold factOccursAt
          apply Exists.intro dt_inner
          apply Exists.intro ([ra] ++ tail)
          apply Exists.intro _
          simp only [List.append_assoc] at hdt
          apply And.intro hdt
          apply And.intro hsteps_inner
          cases hstep_inner with
          | mk r' f =>
            rw [Multiset.mem_add] at hp
            cases hp with
            | inl hf =>
              rw [Multiset.mem_add]
              apply Or.inl
              exact hf
            | inr hq' => contradiction
        apply ih at hfoa'
        · grind
        · grind

-- ============================================================================
-- Step Determinism Lemmas
-- ============================================================================

-- Helper: the output of a Step is uniquely determined by input state and rule
lemma Step_output_eq {r : Rule Proto P L Q} (hstep : Step s r s') (frame : TamarinState)
    (hs : s = frame + P) : s' = frame + Q := by
  cases hstep with
  | mk _ frame' =>
    have heq : frame' = frame := Multiset.add_left_inj.mp hs
    rw [heq]

-- Determinism helper: Step is deterministic
lemma Step_deterministic {r : Rule Proto P L Q}
    (hstep1 : Step s r s')
    (hstep2 : Step s r s'') :
    s' = s'' := by
  cases hstep1 with
  | mk _ frame =>
    have h := Step_output_eq hstep2 frame rfl
    exact h.symm

-- Determinism: DetailedSteps is deterministic (same trace, same initial state → same final state)
lemma DetailedSteps_deterministic :
    DetailedSteps (Proto := Proto) s dt n s' → DetailedSteps s dt m s'' → s' = s'' := by
  intro hsteps1 hsteps2
  induction hsteps1 generalizing s'' m with
  | rfl =>
    have hm := DetailedSteps_counter_exact hsteps2
    simp at hm
    subst hm
    have : s'' = s := by
      generalize hdt : ([] : DetailedTrace Proto) = dt' at hsteps2
      cases hsteps2 with
      | rfl => rfl
    exact this.symm
  | ext ra dt' n' hsteps1' hstep1 ih =>
    have hm := DetailedSteps_counter_exact hsteps2
    have hn' := DetailedSteps_counter_exact hsteps1'
    simp at hm
    have hm' : m = n' + 1 := by omega
    subst hm'
    have hex : ∃ s_mid, DetailedSteps s dt' n' s_mid ∧ Step s_mid ra.rule s'' := by
      generalize hdt : (dt' ++ [ra]) = dt_full at hsteps2
      cases hsteps2 with
      | ext ra' dt'' n'' hsteps2' hstep2 =>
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
    have hmid := ih hsteps2'
    subst hmid
    exact Step_deterministic hstep1 hstep2

-- ============================================================================
-- Fr Linearity Lemmas
-- ============================================================================

lemma DetailedValid_subsequence (hvalid : DetailedValid (Proto := Proto) (dt1 ++ dt2))
    (htr : DetailedTraces (dt1 ++ dt2)) : DetailedValid dt1 := by
  intro f1 f2 i j h1 h2 hne
  exact hvalid f1 f2 i j (detailedAtIdx_transitive h1 htr) (detailedAtIdx_transitive h2 htr) hne

-- Helper: If Fr f is in Q, then Q is exactly the singleton {Fr f}
lemma Fr_Q_eq_singleton {r : Rule Proto P L Q} (hFr : TamarinFact.Fr f ∈ Q) :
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
    | ku_pair => simp at hFr
    | ku_senc => simp at hFr
    | ku_hash => simp at hFr
    | kd_fst => simp at hFr
    | kd_snd => simp at hFr
    | kd_sdec => simp at hFr
  | protocol pr =>
    exact absurd hFr (Protocol.protocol_no_Fr P L Q f pr)

lemma Fr_implies_creation
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
    (hf : TamarinFact.Fr f ∈ s) :
    ∃ k, k < n ∧ detailedAtIdx dt (ActionFact.Fresh f) k := by
  induction hsteps with
  | rfl =>
    simp [initialState] at hf
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk _ frame =>
      rw [Multiset.mem_add] at hf
      cases hf with
      | inl hf_frame =>
        have hf_prev : TamarinFact.Fr f ∈ frame + ra.P := by
          rw [Multiset.mem_add]; left; exact hf_frame
        obtain ⟨k, hk_lt, hk_at⟩ := ih hf_prev
        refine ⟨k, ?_, ?_⟩
        · omega
        · unfold detailedAtIdx at hk_at ⊢
          obtain ⟨hdt', hidx, hfresh⟩ := hk_at
          refine ⟨?_, ?_, ?_⟩
          · apply DetailedTraces.mk
            exact ⟨n' + 1, frame + ra.Q, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame)⟩
          · have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
            simp only [List.length_append, List.length_singleton]
            rw [hlen]
            omega
          · have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
            have hk_lt' : k < dt'.length := by rw [hlen]; exact hk_lt
            simp only [List.getElem_append_left hk_lt']
            exact hfresh
      | inr hf_Q =>
        have ⟨hFresh, _⟩ := @Fr_only_from_fr Proto ra.P ra.L ra.Q f ra.rule hf_Q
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
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
    (hvalid : DetailedValid dt) :
    s.count (TamarinFact.Fr f) ≤ 1 := by
  induction hsteps with
  | rfl => simp [initialState]
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk r frame =>
      by_cases hFr_in_Q : TamarinFact.Fr f ∈ ra.Q
      · have ⟨hFresh, hP_empty⟩ := @Fr_only_from_fr Proto ra.P ra.L ra.Q f ra.rule hFr_in_Q
        have hframe_eq : frame + ra.P = frame := by rw [hP_empty]; simp
        have hcount_zero : frame.count (TamarinFact.Fr f) = 0 := by
          by_contra h
          push_neg at h
          have hcount_pos : 0 < frame.count (TamarinFact.Fr f) := Nat.pos_of_ne_zero h
          have hFr_in_frame : TamarinFact.Fr f ∈ frame := Multiset.count_pos.mp hcount_pos
          have hFr_in_prev : TamarinFact.Fr f ∈ frame + ra.P := by rw [hframe_eq]; exact hFr_in_frame
          obtain ⟨k, hk_lt, hk_at⟩ := Fr_implies_creation hsteps' hFr_in_prev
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
          have hne : k ≠ n' := by omega
          have hcontra := hvalid _ _ _ _ hFresh_at_k hFresh_at_n' hne
          exact hcontra rfl
        have hQ_count_le : ra.Q.count (TamarinFact.Fr f) ≤ 1 := by
          have hQ_eq := @Fr_Q_eq_singleton Proto ra.P ra.L ra.Q f ra.rule hFr_in_Q
          rw [hQ_eq]
          simp
        rw [Multiset.count_add, hcount_zero]
        simp only [Nat.zero_add]
        exact hQ_count_le
      · rw [Multiset.count_add, Multiset.count_eq_zero.mpr hFr_in_Q, Nat.add_zero]
        have h1 : frame.count (TamarinFact.Fr f) ≤ (frame + ra.P).count (TamarinFact.Fr f) := by
          rw [Multiset.count_add]; omega
        have hvalid' : DetailedValid dt' :=
          DetailedValid_subsequence hvalid
            (DetailedTraces.mk ⟨n' + 1, frame + ra.Q, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame)⟩)
        exact Nat.le_trans h1 (ih hvalid')

lemma Fr_created_by_fresh_rule {r : Rule Proto P L Q}
    (hsteps : DetailedSteps initialState dt n s)
    (hstep : Step s r s')
    (hs : s.count (TamarinFact.Fr f) = 0)
    (hs' : s'.count (TamarinFact.Fr f) = 1) :
    P = ∅ ∧ L = { ActionFact.Fresh f } ∧ Q = { TamarinFact.Fr f } := by
  cases hstep with
  | mk _ frame =>
    have hframe_count : frame.count (TamarinFact.Fr f) = 0 := by
      have h : frame.count (TamarinFact.Fr f) ≤ (frame + P).count (TamarinFact.Fr f) := by
        rw [Multiset.count_add]; omega
      omega
    have hQ_count : Q.count (TamarinFact.Fr f) = 1 := by
      have h : (frame + Q).count (TamarinFact.Fr f) = frame.count (TamarinFact.Fr f) + Q.count (TamarinFact.Fr f) :=
        Multiset.count_add _ _ _
      omega
    have hFr_in_Q : TamarinFact.Fr f ∈ Q := Multiset.count_pos.mp (by omega : 0 < Q.count (TamarinFact.Fr f))
    have ⟨hFresh_in_L, hP_empty⟩ := @Fr_only_from_fr Proto P L Q f r hFr_in_Q
    have hQ_eq := @Fr_Q_eq_singleton Proto P L Q f r hFr_in_Q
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
        | ku_pair => simp at hFr_in_Q
        | ku_senc => simp at hFr_in_Q
        | ku_hash => simp at hFr_in_Q
        | kd_fst => simp at hFr_in_Q
        | kd_snd => simp at hFr_in_Q
        | kd_sdec => simp at hFr_in_Q
      | protocol pr =>
        exact absurd hFr_in_Q (Proto.protocol_no_Fr P L Q f pr)
    exact ⟨hP_empty, hL_eq, hQ_eq⟩

lemma Fr_created_by_fresh_action {r : Rule Proto P L Q}
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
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
    · apply DetailedTraces.mk
      apply Exists.intro 1
      apply Exists.intro s'
      apply DetailedSteps.ext (RuleApplication.mk P L Q r) [] 0
      · apply DetailedSteps.rfl
      · apply hstep
    · simp; rw [hL]; simp
  | ext ra dt' n' hsteps' hstep' =>
    apply And.intro
    · apply DetailedTraces.mk
      apply Exists.intro (n' + 1 + 1)
      apply Exists.intro s'
      apply DetailedSteps.ext (RuleApplication.mk P L Q r) (dt' ++ [ra]) (n' + 1)
      · apply DetailedSteps.ext ra dt' n' hsteps' hstep'
      · apply hstep
    · simp only [List.length_append, List.length_singleton]
      apply DetailedSteps_counter_exact at hsteps'
      rw [hsteps']
      simp; rw [hL]; simp

-- Helper: If count = 0 and no Fresh f occurs in the trace, count stays 0
lemma Fr_count_stays_zero
    (hsteps : DetailedSteps (Proto := Proto) s dt n s')
    (hcount_zero : s.count (TamarinFact.Fr f) = 0)
    (hno_fresh : ∀ m, m < n → ∀ (hm : m < dt.length), ActionFact.Fresh f ∉ (dt[m]'hm).L) :
    s'.count (TamarinFact.Fr f) = 0 := by
  induction hsteps with
  | rfl => exact hcount_zero
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk r frame =>
      have hlen : dt'.length = n' := (DetailedSteps_counter_exact hsteps').symm
      have hcount_prev : (frame + ra.P).count (TamarinFact.Fr f) = 0 := by
        apply ih
        intro m hm hm_lt_dt'
        have hm' : m < n' + 1 := by omega
        have hm_lt_app : m < (dt' ++ [ra]).length := by simp; omega
        have h := hno_fresh m hm' hm_lt_app
        simp only [List.getElem_append_left hm_lt_dt'] at h
        exact h
      have hFresh_not_in_L : ActionFact.Fresh f ∉ ra.L := by
        have hn'_lt : n' < n' + 1 := by omega
        have hn'_lt_app : n' < (dt' ++ [ra]).length := by simp; omega
        have h := hno_fresh n' hn'_lt hn'_lt_app
        have heq : n' - dt'.length = 0 := by omega
        rw [List.getElem_append_right (by omega : dt'.length ≤ n')] at h
        simp only [heq] at h
        exact h
      have hFr_not_in_Q : TamarinFact.Fr f ∉ ra.Q := by
        intro hFr_Q
        have ⟨hFresh, _⟩ := @Fr_only_from_fr Proto ra.P ra.L ra.Q f ra.rule hFr_Q
        exact hFresh_not_in_L hFresh
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hFr_not_in_Q, Nat.add_zero]
      have h : frame.count (TamarinFact.Fr f) ≤ (frame + ra.P).count (TamarinFact.Fr f) := by
        rw [Multiset.count_add]; omega
      omega

-- expresses that Fr(f) will not show up in any state after being consumed once
lemma Fr_consumed {r : Rule Proto P L Q}
    (hdt : DetailedTraces dt)
    (hvalid : DetailedValid dt)
    (hraa : ruleAppliedAt dt r i)
    (hf : TamarinFact.Fr f ∈ P) :
    ∀ j, i < j → ¬factOccursAt dt (TamarinFact.Fr f) j := by
  intro j hij hoccurs
  unfold ruleAppliedAt at hraa
  obtain ⟨dt_i, tail_i, s_i, s_i', hdt_i, hsteps_i, hstep_i⟩ := hraa
  unfold factOccursAt at hoccurs
  obtain ⟨dt_j, tail_j, s_j, hdt_j, hsteps_j, hFr_in_sj⟩ := hoccurs
  cases hstep_i with
  | mk _ frame_i =>
    have hFr_in_si : TamarinFact.Fr f ∈ frame_i + P := by
      rw [Multiset.mem_add]; right; exact hf
    have hFr_not_in_Q : TamarinFact.Fr f ∉ Q := by
      intro hFr_Q
      have ⟨_, hP_empty⟩ := @Fr_only_from_fr Proto P L Q f r hFr_Q
      rw [hP_empty] at hf
      simp at hf
    have hvalid_i : DetailedValid dt_i := by
      have : dt_i ++ ([RuleApplication.mk P L Q r] ++ tail_i) = dt := by
        rw [← List.append_assoc]; exact hdt_i
      exact DetailedValid_subsequence (this ▸ hvalid) (this ▸ hdt)
    have hcount_si : (frame_i + P).count (TamarinFact.Fr f) ≤ 1 := Fr_at_most_one hsteps_i hvalid_i
    have hcount_P_pos : 0 < P.count (TamarinFact.Fr f) := Multiset.count_pos.mpr hf
    have hcount_frame_i : frame_i.count (TamarinFact.Fr f) = 0 := by
      have h : (frame_i + P).count (TamarinFact.Fr f) = frame_i.count (TamarinFact.Fr f) + P.count (TamarinFact.Fr f) :=
        Multiset.count_add _ _ _
      omega
    have hcount_si' : (frame_i + Q).count (TamarinFact.Fr f) = 0 := by
      rw [Multiset.count_add, hcount_frame_i, Multiset.count_eq_zero.mpr hFr_not_in_Q]
    obtain ⟨k, hk_lt_i, hFresh_k⟩ := Fr_implies_creation hsteps_i hFr_in_si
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
    have hcount_sj_pos : 0 < s_j.count (TamarinFact.Fr f) := Multiset.count_pos.mpr hFr_in_sj
    have hlen_j : dt_j.length = j := (DetailedSteps_counter_exact hsteps_j).symm
    have hvalid_j : DetailedValid dt_j := by
      have : dt_j ++ tail_j = dt := hdt_j
      exact DetailedValid_subsequence (this ▸ hvalid) (this ▸ hdt)
    have hcount_sj : s_j.count (TamarinFact.Fr f) ≤ 1 := Fr_at_most_one hsteps_j hvalid_j
    have hcount_sj_eq : s_j.count (TamarinFact.Fr f) = 1 := by omega
    obtain ⟨k', hk'_lt_j, hFresh_k'⟩ := Fr_implies_creation hsteps_j hFr_in_sj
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
    by_cases hkk' : k = k'
    · subst hkk'
      have hno_fresh_after_i : ∀ m (hm_lt : m < dt.length), i ≤ m → ActionFact.Fresh f ∉ (dt[m]'hm_lt).L := by
        intro m hm_lt hm_ge_i
        intro hfresh_m
        have hFresh_m_dt : detailedAtIdx dt (ActionFact.Fresh f) m := by
          unfold detailedAtIdx
          exact ⟨hdt, hm_lt, hfresh_m⟩
        have hk_ne_m : k ≠ m := by omega
        exact hvalid _ _ _ _ hFresh_k_dt hFresh_m_dt hk_ne_m rfl
      exfalso
      by_cases hij1 : j = i + 1
      · subst hij1
        let ra := RuleApplication.mk P L Q r
        have hsteps_i_ext : DetailedSteps initialState (dt_i ++ [ra]) (i + 1) (frame_i + Q) :=
          DetailedSteps.ext ra dt_i i hsteps_i (Step.mk r frame_i)
        have hdt_j_eq : dt_j = dt_i ++ [ra] := by
          have heq : dt_j ++ tail_j = dt_i ++ [ra] ++ tail_i := by rw [hdt_j, hdt_i]
          have hlen_eq : dt_j.length = (dt_i ++ [ra]).length := by simp [hlen_j, hlen_i]
          have htake1 : (dt_j ++ tail_j).take dt_j.length = dt_j := List.take_left
          have htake2 : (dt_i ++ [ra] ++ tail_i).take (dt_i ++ [ra]).length = dt_i ++ [ra] :=
            List.take_left
          calc dt_j
              = (dt_j ++ tail_j).take dt_j.length := htake1.symm
            _ = (dt_i ++ [ra] ++ tail_i).take dt_j.length := by rw [heq]
            _ = (dt_i ++ [ra] ++ tail_i).take (dt_i ++ [ra]).length := by rw [hlen_eq]
            _ = dt_i ++ [ra] := htake2
        rw [hdt_j_eq] at hsteps_j
        have hsj_eq := DetailedSteps_deterministic hsteps_j hsteps_i_ext
        rw [hsj_eq] at hcount_sj_eq
        omega
      · have hij_gt : i + 1 < j := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hij) (Ne.symm hij1)
        let ra := RuleApplication.mk P L Q r
        have hlen_i_ra : (dt_i ++ [ra]).length = i + 1 := by simp [hlen_i]
        have hdt_j_split : ∃ middle, dt_j = dt_i ++ [ra] ++ middle := by
          have heq : dt_j ++ tail_j = dt_i ++ [ra] ++ tail_i := by rw [hdt_j, hdt_i]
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
        rw [hdt_j_eq] at hsteps_j
        obtain ⟨s_mid, n1, n2, hsteps_prefix, hsteps_middle, hn_eq⟩ :=
          DetailedSteps_subsequence initialState s_j (dt_i ++ [ra]) middle hsteps_j
        have hsteps_i_ext : DetailedSteps initialState (dt_i ++ [ra]) (i + 1) (frame_i + Q) :=
          DetailedSteps.ext ra dt_i i hsteps_i (Step.mk r frame_i)
        have hs_mid_eq := DetailedSteps_deterministic hsteps_prefix hsteps_i_ext
        subst hs_mid_eq
        have hn2_eq : n2 = middle.length := DetailedSteps_counter_exact hsteps_middle
        have hno_fresh_middle : ∀ m, m < n2 → ∀ (hm : m < middle.length), ActionFact.Fresh f ∉ (middle[m]'hm).L := by
          intro m hm_bound hm_lt
          have hidx_in_dt : i + 1 + m < dt.length := by
            have h2 : dt_j.length = j := hlen_j
            rw [hdt_j_eq] at h2
            simp only [List.length_append, List.length_singleton] at h2
            have h3 : dt.length = dt_j.length + tail_j.length := by rw [← hdt_j]; simp
            rw [hdt_j_eq] at h3
            simp only [List.length_append, List.length_singleton] at h3
            omega
          have hidx_ge_i : i ≤ i + 1 + m := by omega
          have hmiddle_eq_dt : middle[m]'hm_lt = dt[i + 1 + m]'hidx_in_dt := by
            have hdt_full : dt = dt_i ++ [ra] ++ middle ++ tail_j := by
              rw [← hdt_j, hdt_j_eq]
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
        omega
    · exact hvalid _ _ _ _ hFresh_k_dt hFresh_k'_dt hkk' rfl

-- Fr f is not in the state before Fresh f happens
lemma Fr_not_yet_created
    (hvalid : DetailedValid dt)
    (hai : detailedAtIdx (Proto := Proto) dt (ActionFact.Fresh f) i) :
    ∀ j, j < i → ¬factOccursAt dt (TamarinFact.Fr f) j := by
  intro j hjlt hoccurs
  unfold factOccursAt at hoccurs
  obtain ⟨dt_j, tail_j, s_j, hdt_eq, hsteps_j, hFr_in_sj⟩ := hoccurs
  obtain ⟨k, hk_lt_j, hFresh_k⟩ := Fr_implies_creation hsteps_j hFr_in_sj
  have hdt_traces : DetailedTraces dt := by
    unfold detailedAtIdx at hai; exact hai.1
  have hlen_j : dt_j.length = j := (DetailedSteps_counter_exact hsteps_j).symm
  have hFresh_k_dt : detailedAtIdx dt (ActionFact.Fresh f) k := by
    unfold detailedAtIdx at hFresh_k ⊢
    obtain ⟨hdt_j_traces, hidx_k, hfresh_k⟩ := hFresh_k
    refine ⟨hdt_traces, ?_, ?_⟩
    · have hdt_len : dt.length = dt_j.length + tail_j.length := by rw [← hdt_eq]; simp
      omega
    · have hk_lt' : k < dt_j.length := by rw [hlen_j]; exact hk_lt_j
      have hk_lt_app : k < (dt_j ++ tail_j).length := by simp; omega
      have heq : (dt_j ++ tail_j)[k]'hk_lt_app = dt_j[k]'hk_lt' := List.getElem_append_left hk_lt'
      simp only [← hdt_eq, heq]
      exact hfresh_k
  have hki : k ≠ i := by omega
  exact hvalid _ _ _ _ hFresh_k_dt hai hki rfl

lemma Fr_linear_consumed {r : Rule Proto P L Q}
    (hdt : DetailedTraces dt)
    (hvalid : DetailedValid dt)
    (hraa : ruleAppliedAt dt r i)
    (hf : TamarinFact.Fr f ∈ P) :
    ∀ P' L' Q' j, ∀ r' : Rule Proto P' L' Q', i ≠ j → ruleAppliedAt dt r' j → TamarinFact.Fr f ∉ P' := by
  intro P' L' Q' j r' hne hr'
  by_contra hFr'
  rcases Nat.lt_trichotomy i j with hij | heq | hji
  · have hconsumed := Fr_consumed hdt hvalid hraa hf j hij
    unfold ruleAppliedAt at hr'
    obtain ⟨dt_j, tail_j, s_j, s_j', hdt_eq, hsteps_j, hstep_j⟩ := hr'
    cases hstep_j with
    | mk _ frame =>
      have hFr_in_sj : TamarinFact.Fr f ∈ frame + P' := Multiset.mem_add.mpr (Or.inr hFr')
      have hdt_eq' : dt_j ++ ({ P := P', L := L', Q := Q', rule := r' } :: tail_j) = dt := by
        rw [← List.singleton_append, ← List.append_assoc]; exact hdt_eq
      have hoccurs : factOccursAt dt (TamarinFact.Fr f) j := by
        unfold factOccursAt
        exact ⟨dt_j, { P := P', L := L', Q := Q', rule := r' } :: tail_j, frame + P', hdt_eq', hsteps_j, hFr_in_sj⟩
      exact hconsumed hoccurs
  · exact hne heq
  · have hconsumed := Fr_consumed hdt hvalid hr' hFr' i hji
    unfold ruleAppliedAt at hraa
    obtain ⟨dt_i, tail_i, s_i, s_i', hdt_eq, hsteps_i, hstep_i⟩ := hraa
    cases hstep_i with
    | mk _ frame =>
      have hFr_in_si : TamarinFact.Fr f ∈ frame + P := Multiset.mem_add.mpr (Or.inr hf)
      have hdt_eq' : dt_i ++ ({ P := P, L := L, Q := Q, rule := r } :: tail_i) = dt := by
        rw [← List.singleton_append, ← List.append_assoc]; exact hdt_eq
      have hoccurs : factOccursAt dt (TamarinFact.Fr f) i := by
        unfold factOccursAt
        exact ⟨dt_i, { P := P, L := L, Q := Q, rule := r } :: tail_i, frame + P, hdt_eq', hsteps_i, hFr_in_si⟩
      exact hconsumed hoccurs

lemma Fr_linear_detailed (hdt : DetailedTraces (Proto := Proto) dt)
    (hvalid : DetailedValid dt)
    {r1 : Rule Proto P1 L1 Q1} {r2 : Rule Proto P2 L2 Q2} :
    ruleAppliedAt dt r1 i →
    ruleAppliedAt dt r2 j →
    TamarinFact.Fr f ∈ P1 →
    TamarinFact.Fr f ∈ P2 →
    i = j := by
  intro hr1 hr2 hFr1 hFr2
  by_contra hne
  exact Fr_linear_consumed hdt hvalid hr1 hFr1 P2 L2 Q2 j r2 hne hr2 hFr2

-- DetailedTrace is deterministic: at each index, there's exactly one rule application
lemma ruleAppliedAt_L_unique {r : Rule Proto P L Q} {r' : Rule Proto P' L' Q'} :
    ruleAppliedAt dt r i →
    ruleAppliedAt dt r' i →
    L = L' := by
  intro hr hr'
  unfold ruleAppliedAt at hr hr'
  obtain ⟨dt1, tail1, s1, s1', hdt1, hsteps1, hstep1⟩ := hr
  obtain ⟨dt2, tail2, s2, s2', hdt2, hsteps2, hstep2⟩ := hr'
  have hlen1 : dt1.length = i := (DetailedSteps_counter_exact hsteps1).symm
  have hlen2 : dt2.length = i := (DetailedSteps_counter_exact hsteps2).symm
  have heq : dt1 ++ [RuleApplication.mk P L Q r] ++ tail1 = dt2 ++ [RuleApplication.mk P' L' Q' r'] ++ tail2 :=
    hdt1.trans hdt2.symm
  have hlen_eq : dt1.length = dt2.length := by omega
  simp only [List.append_assoc] at heq
  have hprefix := List.append_inj heq hlen_eq
  simp at hprefix
  exact hprefix.2.1.2.1

lemma ruleAppliedAt_Q_unique {r : Rule Proto P L Q} {r' : Rule Proto P' L' Q'} :
    ruleAppliedAt dt r i →
    ruleAppliedAt dt r' i →
    Q = Q' := by
  intro hr hr'
  unfold ruleAppliedAt at hr hr'
  obtain ⟨dt1, tail1, s1, s1', hdt1, hsteps1, hstep1⟩ := hr
  obtain ⟨dt2, tail2, s2, s2', hdt2, hsteps2, hstep2⟩ := hr'
  have hlen1 : dt1.length = i := (DetailedSteps_counter_exact hsteps1).symm
  have hlen2 : dt2.length = i := (DetailedSteps_counter_exact hsteps2).symm
  have heq : dt1 ++ [RuleApplication.mk P L Q r] ++ tail1 = dt2 ++ [RuleApplication.mk P' L' Q' r'] ++ tail2 :=
    hdt1.trans hdt2.symm
  have hlen_eq : dt1.length = dt2.length := by omega
  simp only [List.append_assoc] at heq
  have hprefix := List.append_inj heq hlen_eq
  simp at hprefix
  exact hprefix.2.1.2.2
