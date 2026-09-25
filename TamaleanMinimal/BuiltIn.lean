import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Induction
import TamaleanMinimal.Fact
import TamaleanMinimal.Term

/-!
# Built-in Rules and Trace Infrastructure

Core infrastructure for Tamarin-style protocol verification, generic over any `Protocol` instance.

## Sections
1. **Basic Types** -- Premise, Conclusion, ActionLabel, Trace, TamarinState
2. **Linear Fact Helpers** -- filterLinear/filterPersistent lemmas
3. **Built-in Rules** -- BuiltInRule (fr, coerce, pub, gen_fresh, isend, irecv, ku_*, kd_*)
4. **Protocol Class** -- Syntactic assumptions for protocol-specific rules
5. **Generic Rule** -- Combines built-in and protocol rules
6. **Step and Traces** -- Step relation, atIdx, forallTraces/existsTrace macros
7. **Trace Validity** -- Fresh values generated at different points are distinct
8. **DetailedTrace** -- RuleApplication, deterministic traces
9. **Conversion Lemmas** -- Between DetailedTrace and Trace
10. **Fact Production Lemmas** -- Fr only from fr rule, Fr_in_Q_implies_IsFresh
11. **Counter and Subsequence** -- Steps_counter, subsequence lemmas
12. **Transitivity** -- atIdx/detailedAtIdx/ruleAppliedAt/factOccursAt transitivity
13. **Rule Application** -- detailedAtIdx ↔ ruleAppliedAt ↔ factOccursAt conversions
14. **Step Determinism** -- Step/DetailedSteps determinism
15. **Fr Linearity** -- Full proof chain for Fr linear consumption
16. **Fresh Action Lemmas** -- Protocol-independent: Fr_Fact/Action_requires_IsFresh, no_Fr_compound
-/

-- ============================================================================
-- Basic Type Definitions
-- ============================================================================

abbrev Premise := Multiset TamarinFact
abbrev Conclusion := Multiset TamarinFact
abbrev ActionLabel := Multiset ActionFact
abbrev Trace := List ActionLabel
/-- Tamarin state with separated linear and persistent facts.
    Linear facts are a multiset (can have multiplicities > 1).
    Persistent facts are a set (multiplicity is always exactly 1). -/
structure TamarinState where
  linear : Multiset TamarinFact
  persistent : Finset TamarinFact
  deriving DecidableEq

/-- A fact is in a state based on its persistence:
    - Persistent facts are checked in s.persistent
    - Linear facts are checked in s.linear -/
instance : Membership TamarinFact TamarinState where
  mem (s : TamarinState) (f : TamarinFact) :=
    if f.isPersistent then f ∈ s.persistent else f ∈ s.linear

@[simp] def initialState : TamarinState := ⟨∅, ∅⟩

-- ============================================================================
-- Linear Fact Helpers
-- ============================================================================

/-- Fr facts pass through filterLinear unchanged -/
lemma Fr_filterLinear_count (f : Term) (m : Multiset TamarinFact) :
    m.filterLinear.count (TamarinFact.Fr f) = m.count (TamarinFact.Fr f) := by
  unfold Multiset.filterLinear
  exact Multiset.count_filter_of_pos (Fr_isPersistent f)

/-- Linear facts are not in filterPersistent -/
lemma linear_not_in_filterPersistent {fact : TamarinFact} (hlin : fact.isPersistent = false)
    (m : Multiset TamarinFact) : fact ∉ m.filterPersistent := by
  simp [Multiset.filterPersistent, Multiset.mem_toFinset, hlin]

-- ============================================================================
-- Built-in Rules (common to all Tamarin protocols)
-- ============================================================================

-- Taken from https://github.com/tamarin-prover/tamarin-prover/blob/4b6239f1386912a2ae15d71c75bcad1bdcafdce1/lib/theory/src/Theory/Tools/IntruderRules.hs#L59
--
-- Notation: `!` prefix indicates persistent facts (KD, KU):
--   - Persistent premises are checked (not consumed) in the state
--   - Persistent conclusions are added with set-union semantics (at most 1 copy)
-- The Step relation enforces these semantics via `filterPersistent` and `filterLinear`.
inductive BuiltInRule : Premise → ActionLabel → Conclusion → Prop where
  -- [] ---> [ Fr(f) ]
  | fr (hf : IsFresh f) : BuiltInRule ∅ { ActionFact.Fresh f } { TamarinFact.Fr f }
  -- rule coerce: [ !KD( x ) ] --[ KU( x ) ]-> [ !KU( x ) ]
  | coerce : BuiltInRule { TamarinFact.KD x } { ActionFact.KU x } { TamarinFact.KU x }
  -- rule pub: [ ] --[ KU( $x ) ]-> [ !KU( $x ) ]
  | pub (hconst : IsConst x) : BuiltInRule ∅ { ActionFact.KU x } { TamarinFact.KU x }
  -- rule gen_fresh: [ Fr( x ) ] --[ KU( x ) ]-> [ !KU( x ) ]
  | gen_fresh : BuiltInRule { TamarinFact.Fr x } { ActionFact.KU x } { TamarinFact.KU x }
  -- rule isend: [ !KU( x) ] --[ K( x ) ]-> [ In( x ) ]
  | isend : BuiltInRule { TamarinFact.KU x } { ActionFact.K x } { TamarinFact.In x }
  -- rule irecv: [ Out( x) ] --> [ !KD( x ) ]
  | irecv : BuiltInRule { TamarinFact.Out x } ∅ { TamarinFact.KD x }
  -- rule iequality: [ !KU( x ) , !KD( x ) ] --> []
  | iequality : BuiltInRule { TamarinFact.KU x, TamarinFact.KD x } ∅ ∅
  -- Adversary rules for term construction and destruction
  -- rule ku_pair: [ !KU(x), !KU(y) ] --> [ !KU(<x,y>) ]
  | ku_pair : BuiltInRule { TamarinFact.KU x, TamarinFact.KU y } ∅ { TamarinFact.KU (Term.Pair x y) }
  -- rule ku_senc: [ !KU(m), !KU(k) ] --> [ !KU(senc(m,k)) ]
  | ku_senc : BuiltInRule { TamarinFact.KU m, TamarinFact.KU k } ∅ { TamarinFact.KU (Term.SEnc m k) }
  -- rule ku_hash: [ !KU(x) ] --> [ !KU(h(x)) ]
  | ku_hash : BuiltInRule { TamarinFact.KU x } ∅ { TamarinFact.KU (Term.Hash x) }
  -- rule kd_fst: [ !KD(<x,y>) ] --> [ !KD(x) ]
  | kd_fst : BuiltInRule { TamarinFact.KD (Term.Pair x y) } ∅ { TamarinFact.KD x }
  -- rule kd_snd: [ !KD(<x,y>) ] --> [ !KD(y) ]
  | kd_snd : BuiltInRule { TamarinFact.KD (Term.Pair x y) } ∅ { TamarinFact.KD y }
  -- rule kd_sdec: [ !KD(senc(m,k)), !KU(k) ] --> [ !KD(m) ]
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
  /-- Protocol rules do not emit Fresh actions (only the built-in fr rule does) -/
  protocol_no_Fresh : ∀ P L Q f, ProtocolRule P L Q → ActionFact.Fresh f ∉ L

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

/-- Step relation with persistent fact semantics.
    For a rule with premise P and conclusion Q:
    - Persistent premises: checked via set membership (⊆)
    - Linear premises: consumed from state (implicit in pattern match)
    - Persistent conclusions: added via set union (∪)
    - Linear conclusions: added normally (+)
-/
inductive Step : TamarinState → Rule Proto P L Q → TamarinState → Prop where
  | mk (r : Rule Proto p l q)
       (frame : TamarinState)
       (hPersPrem : p.filterPersistent ⊆ frame.persistent)
       : Step ⟨frame.linear + p.filterLinear, frame.persistent⟩ r
              ⟨frame.linear + q.filterLinear, frame.persistent ∪ q.filterPersistent⟩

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

/-- Linear facts never appear in the persistent component of any reachable state.
    This follows because:
    - Initial state has empty persistent set
    - Each step only adds Q.filterPersistent to persistent
    - Linear facts are not persistent, so they never appear in filterPersistent -/
lemma linear_never_persistent {fact : TamarinFact} (hlin : fact.isPersistent = false)
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
    (hfact : fact ∈ s.persistent) : False := by
  induction hsteps with
  | rfl =>
    simp [initialState] at hfact
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk _ frame hPersPrem =>
      -- s.persistent = frame.persistent ∪ ra.Q.filterPersistent
      simp only [Finset.mem_union] at hfact
      cases hfact with
      | inl hframe =>
        -- fact ∈ frame.persistent
        -- The pre-state s' = ⟨frame.linear + ra.P.filterLinear, frame.persistent⟩
        -- So s'.persistent = frame.persistent
        -- ih : fact ∈ s'.persistent → False
        exact ih hframe
      | inr hQ =>
        -- fact ∈ ra.Q.filterPersistent, but fact is not persistent
        exact linear_not_in_filterPersistent hlin ra.Q hQ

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

/-- Two Fresh actions for the same term at different indices contradicts DetailedValid.
    This is the core lemma used to close branches with Fr linearity violations. -/
lemma Fresh_same_term_contradiction
    (hvalid : DetailedValid dt)
    (h1 : detailedAtIdx dt (ActionFact.Fresh f) i)
    (h2 : detailedAtIdx dt (ActionFact.Fresh f) j)
    (hne : i ≠ j) : False :=
  hvalid f f i j h1 h2 hne rfl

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
    simpa only [DetailedTrace.toTrace, List.getElem_map] using hf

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

/-- If Fr(f) is in the conclusion of a rule, then f is fresh.
    This follows because only the built-in `fr` rule produces Fr facts,
    and it requires `IsFresh f`. Protocol rules are excluded by `protocol_no_Fr`. -/
lemma Fr_in_Q_implies_IsFresh {r : Rule Proto P L Q} (hFr : TamarinFact.Fr f ∈ Q) : IsFresh f := by
  cases r with
  | builtIn bir =>
    cases bir with
    | @fr f' hfr =>
      simp at hFr
      subst hFr
      exact hfr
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

/-- DetailedSteps on an empty list means the states are equal -/
lemma DetailedSteps_nil (hsteps : DetailedSteps (Proto := Proto) s [] n s') : n = 0 ∧ s' = s := by
  have hn : n = 0 := DetailedSteps_counter_exact hsteps
  subst hn
  -- Generalize the empty list to match on DetailedSteps
  generalize hdt : ([] : DetailedTrace Proto) = dt at hsteps
  cases hsteps with
  | rfl => exact ⟨rfl, rfl⟩
  -- The ext case (dt' ++ [ra] = []) is automatically ruled out by Lean

/-- DetailedSteps on a singleton list [ra] means there's exactly one step from s to s' -/
lemma DetailedSteps_singleton {ra : RuleApplication Proto}
    (hsteps : DetailedSteps s [ra] n s') :
    n = 1 ∧ Step s ra.rule s' := by
  have hn : n = 1 := by
    have := DetailedSteps_counter_exact hsteps
    simp at this
    exact this
  subst hn
  -- Generalize to match on DetailedSteps
  generalize hdt : [ra] = dt at hsteps
  cases hsteps with
  -- The rfl case ([] = [ra]) is automatically ruled out by Lean
  | ext ra' dt' n' hsteps' hstep =>
    -- hdt : [ra] = dt' ++ [ra']
    have hlen : (dt' ++ [ra']).length = [ra].length := by rw [← hdt]
    simp at hlen
    have hdt'_nil : dt' = [] := by
      cases dt' with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hdt'_nil
    simp at hdt
    subst hdt
    -- hsteps' : DetailedSteps s [] n' s_mid
    have ⟨_, hs_mid⟩ := DetailedSteps_nil hsteps'
    subst hs_mid
    exact ⟨rfl, hstep⟩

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
        simp only [List.take_append_drop, List.length_take, true_and]
        omega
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
        simp only [List.take_append_drop, List.length_take, true_and]
        omega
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
  | mk _ frame _ =>
    -- s' = ⟨frame.linear + Q.filterLinear, frame.persistent ∪ Q.filterPersistent⟩
    -- Need to show q ∈ s'
    by_cases hpers : q.isPersistent = true
    · -- q is persistent, so q ∈ Q.filterPersistent
      simp only [Membership.mem, hpers, ite_true]
      refine Finset.mem_union_right _ ?_
      simp only [Multiset.filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter, hq, hpers,
                 and_self]
    · -- q is linear, so q ∈ Q.filterLinear
      have hpers' : q.isPersistent = false := Bool.eq_false_of_not_eq_true hpers
      simp only [Membership.mem, hpers', Bool.false_eq_true, ↓reduceIte]
      show q ∈ frame.linear + Q.filterLinear
      rw [Multiset.mem_add]
      right
      simp only [Multiset.filterLinear, Multiset.mem_filter]
      exact And.intro hq hpers'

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
  | mk r' frame hPersPrem =>
    -- s = ⟨frame.linear + P.filterLinear, frame.persistent⟩
    -- Need to show p ∈ s given p ∈ P
    by_cases hpers : p.isPersistent = true
    · -- p is persistent, so p ∈ P.filterPersistent ⊆ frame.persistent
      simp only [Membership.mem, hpers, ite_true]
      apply hPersPrem
      simp only [Multiset.filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hp, hpers⟩
    · -- p is linear, so p ∈ P.filterLinear
      have hpers' : p.isPersistent = false := Bool.eq_false_of_not_eq_true hpers
      simp only [Membership.mem, hpers', Bool.false_eq_true, ↓reduceIte]
      show p ∈ frame.linear + P.filterLinear
      rw [Multiset.mem_add]
      right
      simp only [Multiset.filterLinear, Multiset.mem_filter]
      exact And.intro hp hpers'

-- Helper: if a fact is in a state after steps from initial, a rule produced it
lemma fact_produced_by_rule (hsteps : DetailedSteps (Proto := Proto) initialState dt n s) (hf : p ∈ s) :
    ∃ P L Q, ∃ r : Rule Proto P L Q, ∃ idx, ruleAppliedAt dt r idx ∧ p ∈ Q ∧ idx < n := by
  induction hsteps generalizing p with
  | rfl =>
    -- s = initialState = ⟨∅, ∅⟩, so p ∈ s is impossible
    simp only [Membership.mem, initialState] at hf
    split at hf
    · exact absurd hf (Finset.notMem_empty _)
    · exact absurd hf (Multiset.notMem_zero _)
  | ext ra dt' n' hsteps' hstep ih =>
    cases hstep with
    | mk _ frame hPersPrem =>
      -- pre-state: ⟨frame.linear + ra.P.filterLinear, frame.persistent⟩
      -- post-state: ⟨frame.linear + ra.Q.filterLinear, frame.persistent ∪ ra.Q.filterPersistent⟩
      -- Check if p was added by this step or was already in the state
      by_cases hp_new_lin : p ∈ ra.Q.filterLinear
      · -- p was added as linear fact by this step
        refine ⟨ra.P, ra.L, ra.Q, ra.rule, n', ?_, ?_, by omega⟩
        · unfold ruleAppliedAt
          exact ⟨dt', [], _, _, by simp, hsteps', Step.mk ra.rule frame hPersPrem⟩
        · simp only [Multiset.filterLinear, Multiset.mem_filter] at hp_new_lin
          exact hp_new_lin.1
      · by_cases hp_new_pers : p ∈ ra.Q.filterPersistent
        · -- p was added as persistent fact by this step
          refine ⟨ra.P, ra.L, ra.Q, ra.rule, n', ?_, ?_, by omega⟩
          · unfold ruleAppliedAt
            exact ⟨dt', [], _, _, by simp, hsteps', Step.mk ra.rule frame hPersPrem⟩
          · simp only [Multiset.filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hp_new_pers
            exact hp_new_pers.1
        · -- p was already in the state before this step
          have hp_in_pre : p ∈ (⟨frame.linear + ra.P.filterLinear, frame.persistent⟩ : TamarinState) := by
            by_cases hpers : p.isPersistent = true
            · -- p is persistent
              simp only [Membership.mem, hpers, ite_true] at hf ⊢
              have hf' : p ∈ frame.persistent ∪ ra.Q.filterPersistent := hf
              rw [Finset.mem_union] at hf'
              rcases hf' with hframe | hQ
              · exact hframe
              · exfalso
                simp only [Multiset.filterPersistent] at hp_new_pers hQ
                exact hp_new_pers hQ
            · -- p is linear
              have hpers' : p.isPersistent = false := Bool.eq_false_of_not_eq_true hpers
              simp only [Membership.mem, hpers', Bool.false_eq_true, ↓reduceIte] at hf ⊢
              have hf' : p ∈ frame.linear + ra.Q.filterLinear := hf
              rw [Multiset.mem_add] at hf'
              show p ∈ frame.linear + ra.P.filterLinear
              rw [Multiset.mem_add]
              rcases hf' with hframe | hQ
              · left; exact hframe
              · exfalso
                simp only [Multiset.filterLinear, Multiset.mem_filter] at hp_new_lin hQ
                exact hp_new_lin hQ
          -- The pre-state was reached by DetailedSteps s₀ dt' n' frame' for some frame'
          -- But wait, the pre-state structure is ⟨frame.linear + ra.P.filterLinear, frame.persistent⟩
          -- We need to show the intermediate state from hsteps' has p in it
          -- This requires showing DetailedSteps relates to the frame
          have hdt' : DetailedTraces dt' := DetailedTraces.mk ⟨n', _, hsteps'⟩
          -- We need to show that there exists some state s_mid such that
          -- DetailedSteps initialState dt' n' s_mid and p ∈ s_mid
          -- But hsteps' gives us DetailedSteps initialState dt' n' some_state
          -- and the current step's pre-state is built from frame
          -- Actually we need to recover the relationship between hsteps' final state and frame
          -- The frame comes from the Step, which patterns on the pre-state
          -- hsteps' : DetailedSteps initialState dt' n' s'_mid
          -- Step s'_mid ra.rule s''
          -- where s'_mid = ⟨frame.linear + ra.P.filterLinear, frame.persistent⟩
          -- So we need p ∈ s'_mid
          -- s'_mid.linear = frame.linear + ra.P.filterLinear
          -- s'_mid.persistent = frame.persistent
          -- We have hp_in_pre : p ∈ s'_mid
          obtain ⟨P', L', Q', r', idx', hraa', hp_in_Q', hidx'_lt⟩ := ih hp_in_pre
          refine ⟨P', L', Q', r', idx', ?_, hp_in_Q', by omega⟩
          exact ruleAppliedAt_transitive hraa'

lemma factOccursAt_ruleAppliedAt : factOccursAt (Proto := Proto) dt p idx →
    ∃ P L Q, ∃ r : Rule Proto P L Q, ∃ idx', ruleAppliedAt dt r idx' ∧ p ∈ Q ∧ idx' < idx := by
  intro hfoa
  unfold factOccursAt at hfoa
  obtain ⟨dt', tail, s', hdt, hsteps, hf⟩ := hfoa
  have hn := DetailedSteps_counter_exact hsteps
  obtain ⟨P', L', Q', r', idx', hraa', hp_in_Q', hidx'_lt⟩ := fact_produced_by_rule hsteps hf
  refine ⟨P', L', Q', r', idx', ?_, hp_in_Q', by omega⟩
  rw [← hdt]
  exact ruleAppliedAt_transitive hraa'

-- ============================================================================
-- Step Determinism Lemmas
-- ============================================================================

-- Helper: extract frame from Step
lemma Step_frame_unique {r : Rule Proto P L Q}
    (hstep : Step s r s') :
    ∃ (frame : TamarinState) (_ : P.filterPersistent ⊆ frame.persistent),
      s = ⟨frame.linear + P.filterLinear, frame.persistent⟩ ∧
      s' = ⟨frame.linear + Q.filterLinear, frame.persistent ∪ Q.filterPersistent⟩ := by
  cases hstep with
  | mk _ frame hPers => exact ⟨frame, hPers, rfl, rfl⟩

-- Determinism helper: Step is deterministic
-- Given the same pre-state and rule, the post-state is uniquely determined
lemma Step_deterministic {r : Rule Proto P L Q}
    (hstep1 : Step s r s')
    (hstep2 : Step s r s'') :
    s' = s'' := by
  obtain ⟨frame1, hPers1, hs1, hs'1⟩ := Step_frame_unique hstep1
  obtain ⟨frame2, hPers2, hs2, hs'2⟩ := Step_frame_unique hstep2
  -- hs1 : s = ⟨frame1.linear + P.filterLinear, frame1.persistent⟩
  -- hs2 : s = ⟨frame2.linear + P.filterLinear, frame2.persistent⟩
  -- So frame1 = frame2
  have heq : frame1.linear + P.filterLinear = frame2.linear + P.filterLinear ∧
             frame1.persistent = frame2.persistent := by
    rw [hs1] at hs2
    simp only [TamarinState.mk.injEq] at hs2
    exact hs2
  have hlin : frame1.linear = frame2.linear := Multiset.add_left_inj.mp heq.1
  have hpers : frame1.persistent = frame2.persistent := heq.2
  rw [hs'1, hs'2, hlin, hpers]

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
    ∃ k, k < n ∧ detailedAtIdx dt (ActionFact.Fresh f) k ∧ IsFresh f := by
  -- Fr f is in the state, so some rule must have produced it
  obtain ⟨P', L', Q', r', idx', hraa', hFr_in_Q', hidx'_lt⟩ := fact_produced_by_rule hsteps hf
  -- Fr is only produced by the fr rule with Fresh f action
  have hFresh_and_P : ActionFact.Fresh f ∈ L' ∧ P' = ∅ := @Fr_only_from_fr Proto P' L' Q' f r' hFr_in_Q'
  have hIsFresh : IsFresh f := @Fr_in_Q_implies_IsFresh Proto P' L' Q' f r' hFr_in_Q'
  have hdt : DetailedTraces dt := DetailedTraces.mk ⟨n, s, hsteps⟩
  exact ⟨idx', hidx'_lt, ruleAppliedAt_to_detailedAtIdx hdt hraa' hFresh_and_P.1, hIsFresh⟩

-- Note: Fr is a linear fact, so count is on linear component
-- Helper for Fr_at_most_one: by induction on DetailedSteps
lemma Fr_at_most_one_aux
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
    (hvalid : DetailedValid dt) :
    s.linear.count (TamarinFact.Fr f) ≤ 1 := by
  induction hsteps generalizing f with
  | rfl =>
    -- Initial state has empty linear component, count = 0
    simp [initialState]
  | ext ra dt' n' hsteps' hstep ih =>
    have hvalid' : DetailedValid dt' := by
      intro f1 f2 i j h1 h2 hne
      have htr : DetailedTraces (dt' ++ [ra]) := DetailedTraces.mk ⟨n' + 1, _, DetailedSteps.ext ra dt' n' hsteps' hstep⟩
      exact hvalid f1 f2 i j (detailedAtIdx_transitive h1 htr) (detailedAtIdx_transitive h2 htr) hne
    cases hstep with
    | mk _ frame hPersPrem =>
      -- s = ⟨frame.linear + ra.Q.filterLinear, ...⟩
      -- pre-state was ⟨frame.linear + ra.P.filterLinear, ...⟩
      simp only [Multiset.count_add, Fr_filterLinear_count]
      have hpre := @ih f hvalid'
      simp only [Multiset.count_add, Fr_filterLinear_count] at hpre
      by_cases hQ : TamarinFact.Fr f ∈ ra.Q
      · -- Fr f is in Q, so this is the fr rule with P = ∅
        have hFresh_and_P : ActionFact.Fresh f ∈ ra.L ∧ ra.P = ∅ :=
          @Fr_only_from_fr Proto ra.P ra.L ra.Q f ra.rule hQ
        simp only [hFresh_and_P.2] at hpre
        simp at hpre
        -- Q = {Fr f}, so Q.count (Fr f) = 1
        have hQ_eq := @Fr_Q_eq_singleton Proto ra.P ra.L ra.Q f ra.rule hQ
        simp only [hQ_eq, Multiset.count_singleton_self]
        -- We need to show frame.linear.count (Fr f) = 0
        -- Because if it were ≥ 1, there would have been a previous Fresh f action
        -- and creating Fr f again would give a second Fresh f action at a different index
        -- violating validity.
        -- By hpre: frame.linear.count (Fr f) ≤ 1, but we need = 0.
        by_contra hcontra
        push_neg at hcontra
        -- Rewrite hsteps' using ra.P = ∅
        have hsteps'_simp : DetailedSteps initialState dt' n' ⟨frame.linear, frame.persistent⟩ := by
          have hP_empty : ra.P = (∅ : Multiset TamarinFact) := hFresh_and_P.2
          have h : ra.P.filterLinear = (∅ : Multiset TamarinFact) := by
            simp [Multiset.filterLinear, hP_empty]
          have h2 : (⟨frame.linear + ra.P.filterLinear, frame.persistent⟩ : TamarinState) = ⟨frame.linear, frame.persistent⟩ := by
            simp [h]
          rw [h2] at hsteps'
          exact hsteps'
        -- If frame.linear.count (Fr f) ≥ 1, there was a Fresh f earlier
        have hFr_in_pre : TamarinFact.Fr f ∈ (⟨frame.linear, frame.persistent⟩ : TamarinState) := by
          simp only [Membership.mem, Fr_isPersistent, ite_false]
          exact Multiset.count_pos.mp (by omega : frame.linear.count (TamarinFact.Fr f) > 0)
        obtain ⟨k, hk_lt, hFresh_k, _⟩ := Fr_implies_creation hsteps'_simp hFr_in_pre
        -- Fresh f at index k < n', and Fresh f at index n' (from ra.L)
        have hn' : n' = dt'.length := DetailedSteps_counter_exact hsteps'_simp
        have hFresh_n' : detailedAtIdx (dt' ++ [ra]) (ActionFact.Fresh f) n' := by
          unfold detailedAtIdx
          refine ⟨DetailedTraces.mk ⟨n' + 1, _, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame hPersPrem)⟩, ?_, ?_⟩
          · simp [hn']
          · simp only [List.getElem_append_right (by simp [hn'] : dt'.length ≤ n')]
            simp only [hn', Nat.sub_self]
            exact hFresh_and_P.1
        have hFresh_k' : detailedAtIdx (dt' ++ [ra]) (ActionFact.Fresh f) k := by
          have htr : DetailedTraces (dt' ++ [ra]) := DetailedTraces.mk ⟨n' + 1, _, DetailedSteps.ext ra dt' n' hsteps' (Step.mk ra.rule frame hPersPrem)⟩
          exact detailedAtIdx_transitive hFresh_k htr
        have hkn' : k ≠ n' := by omega
        exact hvalid f f k n' hFresh_k' hFresh_n' hkn' rfl
      · -- Fr f is not in Q, so count in Q is 0
        have hQ_count : ra.Q.count (TamarinFact.Fr f) = 0 := Multiset.count_eq_zero.mpr hQ
        rw [hQ_count]
        -- frame.count ≤ frame.count + P.count ≤ 1
        omega

lemma Fr_at_most_one
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
    (hvalid : DetailedValid dt) :
    s.linear.count (TamarinFact.Fr f) ≤ 1 := Fr_at_most_one_aux hsteps hvalid

-- Note: Fr is a linear fact, so count is on linear component
lemma Fr_created_by_fresh_rule {r : Rule Proto P L Q}
    (hsteps : DetailedSteps initialState dt n s)
    (hstep : Step s r s')
    (hs : s.linear.count (TamarinFact.Fr f) = 0)
    (hs' : s'.linear.count (TamarinFact.Fr f) = 1) :
    P = ∅ ∧ L = { ActionFact.Fresh f } ∧ Q = { TamarinFact.Fr f } := by
  cases hstep with
  | mk _ frame _ =>
    -- s = ⟨frame.linear + P.filterLinear, frame.persistent⟩
    -- s' = ⟨frame.linear + Q.filterLinear, frame.persistent ∪ ...⟩
    simp only [Multiset.count_add, Fr_filterLinear_count] at hs hs'
    -- hs : frame.linear.count + P.count = 0
    -- hs' : frame.linear.count + Q.count = 1
    have hframe : frame.linear.count (TamarinFact.Fr f) = 0 := by omega
    have hP : P.count (TamarinFact.Fr f) = 0 := by omega
    have hQ : Q.count (TamarinFact.Fr f) = 1 := by omega
    -- Q has Fr f with count 1, so Fr f ∈ Q
    have hFr_in_Q : TamarinFact.Fr f ∈ Q := Multiset.count_pos.mp (by omega)
    -- Use Fr_only_from_fr
    have ⟨hFresh, hP_empty⟩ := @Fr_only_from_fr Proto P L Q f r hFr_in_Q
    have hQ_eq := @Fr_Q_eq_singleton Proto P L Q f r hFr_in_Q
    -- L = {Fresh f} since fr rule has exactly this action
    have hL_eq : L = { ActionFact.Fresh f } := by
      cases r with
      | builtIn bir =>
        cases bir with
        | @fr f' hfr =>
          simp at hFr_in_Q
          subst hFr_in_Q
          rfl
        | _ => simp at hFr_in_Q
      | protocol pr => exact absurd hFr_in_Q (@Protocol.protocol_no_Fr Proto P L Q f pr)
    exact ⟨hP_empty, hL_eq, hQ_eq⟩

lemma Fr_created_by_fresh_action {r : Rule Proto P L Q}
    (hsteps : DetailedSteps (Proto := Proto) initialState dt n s)
    (hstep : Step s r s')
    (hs : s.linear.count (TamarinFact.Fr f) = 0)
    (hs' : s'.linear.count (TamarinFact.Fr f) = 1) :
    detailedAtIdx (dt ++ [RuleApplication.mk P L Q r]) (ActionFact.Fresh f) n := by
  have ⟨_, hL, _⟩ := Fr_created_by_fresh_rule hsteps hstep hs hs'
  have hn : n = dt.length := DetailedSteps_counter_exact hsteps
  unfold detailedAtIdx
  refine ⟨?_, ?_, ?_⟩
  · exact DetailedTraces.mk ⟨n + 1, s', DetailedSteps.ext ⟨P, L, Q, r⟩ dt n hsteps hstep⟩
  · simp [hn]
  · have hle : dt.length ≤ n := by simp [hn]
    rw [List.getElem_append_right hle]
    simp [hn, hL]

-- Helper: If count = 0 and no Fresh f occurs in the trace, count stays 0
-- Note: Fr is a linear fact, so count is on linear component
lemma Fr_count_stays_zero
    (hsteps : DetailedSteps (Proto := Proto) s dt n s')
    (hcount_zero : s.linear.count (TamarinFact.Fr f) = 0)
    (hno_fresh : ∀ m, m < n → ∀ (hm : m < dt.length), ActionFact.Fresh f ∉ (dt[m]'hm).L) :
    s'.linear.count (TamarinFact.Fr f) = 0 := by
  induction hsteps generalizing f with
  | rfl => exact hcount_zero
  | ext ra dt' n' hsteps' hstep ih =>
    have hlen' : n' = dt'.length := DetailedSteps_counter_exact hsteps'
    have hno_fresh' : ∀ m, m < n' → ∀ (hm : m < dt'.length), ActionFact.Fresh f ∉ (dt'[m]'hm).L := by
      intro m hm_lt hm
      have hm_lt_n : m < n' + 1 := by omega
      have hm_lt_dt : m < (dt' ++ [ra]).length := by simp; omega
      have heq : (dt' ++ [ra])[m]'hm_lt_dt = dt'[m]'hm := by
        simp only [List.getElem_append_left hm]
      have := hno_fresh m hm_lt_n hm_lt_dt
      rw [heq] at this
      exact this
    have hcount_mid : (⟨_, _⟩ : TamarinState).linear.count (TamarinFact.Fr f) = 0 := ih hcount_zero hno_fresh'
    cases hstep with
    | mk _ frame hPersPrem =>
      simp only [Multiset.count_add, Fr_filterLinear_count] at hcount_mid ⊢
      by_cases hQ : TamarinFact.Fr f ∈ ra.Q
      · -- Fr f is in Q, so Fresh f must be in L by Fr_only_from_fr
        have hFresh := (@Fr_only_from_fr Proto ra.P ra.L ra.Q f ra.rule hQ).1
        -- But this contradicts hno_fresh at index n'
        have hn'_lt : n' < n' + 1 := by omega
        have hn'_dt : n' < (dt' ++ [ra]).length := by simp [hlen']
        have heq : (dt' ++ [ra])[n']'hn'_dt = ra := by
          simp only [List.getElem_append_right (by simp [hlen'] : dt'.length ≤ n')]
          simp [hlen']
        have := hno_fresh n' hn'_lt hn'_dt
        rw [heq] at this
        exact absurd hFresh this
      · -- Fr f is not in Q, so count in Q is 0
        have hQ_count : ra.Q.count (TamarinFact.Fr f) = 0 := Multiset.count_eq_zero.mpr hQ
        omega

-- expresses that Fr(f) will not show up in any state after being consumed once
lemma Fr_consumed {r : Rule Proto P L Q}
    (hdt : DetailedTraces dt)
    (hvalid : DetailedValid dt)
    (hraa : ruleAppliedAt dt r i)
    (hf : TamarinFact.Fr f ∈ P) :
    ∀ j, i < j → ¬factOccursAt dt (TamarinFact.Fr f) j := by
  -- Proof strategy:
  -- 1. Fr f is consumed at step i (goes from count ≥ 1 to count = 0)
  -- 2. For Fr f to appear at step j > i, it would need Fresh f action between i and j
  -- 3. But Fresh f already occurred before step i (when Fr f was created)
  -- 4. Two Fresh f actions at different indices violates validity
  intro j hij hoccurs
  unfold ruleAppliedAt at hraa
  obtain ⟨dt1, tail1, s_i, s_i', hdt_eq1, hsteps_i, hstep_i⟩ := hraa
  unfold factOccursAt at hoccurs
  obtain ⟨dt_j, tail_j, s_j, hdt_eq_j, hsteps_j, hFr_in_sj⟩ := hoccurs
  -- dt = dt1 ++ [ra] ++ tail1 and dt = dt_j ++ tail_j
  -- |dt1| = i and |dt_j| = j where j > i
  have hlen_i : dt1.length = i := (DetailedSteps_counter_exact hsteps_i).symm
  have hlen_j : dt_j.length = j := (DetailedSteps_counter_exact hsteps_j).symm
  -- dt_j contains dt1 ++ [ra] as prefix since j > i
  have hdt_j_decomp : ∃ middle, dt_j = dt1 ++ [RuleApplication.mk P L Q r] ++ middle := by
    -- Since dt = dt1 ++ [ra] ++ tail1 and dt = dt_j ++ tail_j
    -- and |dt_j| = j > i = |dt1| + 1, dt_j has dt1 ++ [ra] as prefix
    have hdteq : (dt1 ++ [RuleApplication.mk P L Q r]) ++ tail1 = dt_j ++ tail_j := by
      have h := hdt_eq1.trans hdt_eq_j.symm
      simp only [List.append_assoc] at h ⊢
      exact h
    have hlen_dt1_ra : (dt1 ++ [RuleApplication.mk P L Q r]).length = i + 1 := by simp [hlen_i]
    have hj_gt : i + 1 ≤ j := by omega
    have hlen_prefix_le : (dt1 ++ [RuleApplication.mk P L Q r]).length ≤ dt_j.length := by
      simp [hlen_i, hlen_j]; omega
    -- Extract prefix using List.append_eq_append_iff
    have hprefix := List.append_eq_append_iff.mp hdteq
    cases hprefix with
    | inl hl =>
      -- dt_j = (dt1 ++ [ra]) ++ l for some l
      obtain ⟨l, hl1, _⟩ := hl
      simp only [List.append_assoc] at hl1 ⊢
      exact ⟨l, hl1⟩
    | inr hr =>
      -- (dt1 ++ [ra]) = dt_j ++ l for some l, meaning dt_j is a prefix of (dt1 ++ [ra])
      obtain ⟨l, hl1, _⟩ := hr
      -- |dt_j| + |l| = |dt1 ++ [ra]| = i + 1
      have hlen_eq : dt_j.length + l.length = (dt1 ++ [RuleApplication.mk P L Q r]).length := by
        have h := congrArg List.length hl1
        simp at h ⊢
        omega
      -- But |dt_j| = j > i, so j + |l| = i + 1 implies j ≤ i + 1
      -- Combined with j > i, we get j = i + 1 and |l| = 0
      have hj_bound : j ≤ i + 1 := by rw [hlen_j] at hlen_eq; omega
      have hj_eq : j = i + 1 := by omega
      have hl_empty : l = [] := by
        have hl_len : l.length = 0 := by rw [hlen_j] at hlen_eq; omega
        exact List.eq_nil_of_length_eq_zero hl_len
      subst hl_empty hj_eq
      rw [List.append_nil] at hl1
      -- dt_j = dt1 ++ [ra]
      exact ⟨[], by simp [hl1]⟩
  obtain ⟨middle, hdt_j_eq⟩ := hdt_j_decomp
  -- Get state after step i+1 using DetailedSteps_subsequence
  have hsteps_j_decomp := DetailedSteps_subsequence initialState s_j (dt1 ++ [RuleApplication.mk P L Q r]) middle
    (hdt_j_eq ▸ hsteps_j)
  obtain ⟨s_after_i, n_prefix, n_middle, hsteps_prefix, hsteps_middle, hn_eq⟩ := hsteps_j_decomp
  -- hsteps_prefix : DetailedSteps initialState (dt1 ++ [ra]) n_prefix s_after_i
  -- hsteps_middle : DetailedSteps s_after_i middle n_middle s_j
  have hn_prefix_eq : n_prefix = i + 1 := by
    have h := DetailedSteps_counter_exact hsteps_prefix
    simp [hlen_i] at h
    omega
  -- Decompose hsteps_prefix to get the step at index i
  have hsteps_prefix_decomp := DetailedSteps_subsequence initialState s_after_i dt1 [RuleApplication.mk P L Q r] hsteps_prefix
  obtain ⟨s_before_i, n1, n2, hsteps_dt1, hsteps_ra, hn12_eq⟩ := hsteps_prefix_decomp
  have hn1_eq : n1 = i := by
    have h := DetailedSteps_counter_exact hsteps_dt1
    simp [hlen_i] at h
    omega
  -- Get Step from singleton DetailedSteps
  have ⟨_, hstep_singleton⟩ := DetailedSteps_singleton hsteps_ra
  -- s_before_i = s_i by determinism
  have hs_before_eq : s_before_i = s_i := by
    rw [hn1_eq] at hsteps_dt1
    exact DetailedSteps_deterministic hsteps_dt1 hsteps_i
  -- s_after_i = s_i' by determinism
  have hs_after_eq : s_after_i = s_i' := by
    rw [hs_before_eq] at hstep_singleton
    exact Step_deterministic hstep_singleton hstep_i
  -- Fr f ∈ P means it's consumed: count goes from ≥1 to 0 (or stays 0) in linear part
  -- Since Fr is linear, Fr f is in P.filterLinear
  have hFr_linear : TamarinFact.Fr f ∈ P.filterLinear := by
    simp only [Multiset.filterLinear, Multiset.mem_filter]
    exact ⟨hf, Fr_isPersistent f⟩
  -- After the step at i, Fr f count decreases
  cases hstep_i with
  | mk _ frame_i hPersPrem_i =>
    -- s_i = ⟨frame_i.linear + P.filterLinear, frame_i.persistent⟩
    -- s_i' = ⟨frame_i.linear + Q.filterLinear, frame_i.persistent ∪ ...⟩
    -- Count of Fr f in s_i'.linear = frame_i.linear.count + Q.filterLinear.count
    -- Fr f is not produced by protocol rules unless via Fresh (which requires valid)
    -- We need: s_i'.linear.count (Fr f) = 0
    -- Case 1: Fr f ∉ Q → Q.filterLinear.count = 0, and frame_i.linear.count = 0 (since Fr f was consumed from P)
    -- Case 2: Fr f ∈ Q → this would mean Fresh f ∈ L, but Fresh f already occurred before step i
    -- Check if Fr f is in frame_i.linear
    by_cases hFr_in_frame : TamarinFact.Fr f ∈ frame_i.linear
    · -- Fr f in frame means there was an earlier Fresh f creation, and it wasn't consumed until now
      -- But wait, Fr f is also in P.filterLinear, so it's being consumed from frame + P
      -- Actually this case is impossible if Fr f is in both frame and P
      -- Let's use Fr_at_most_one: in any valid state, count ≤ 1
      -- s_i has Fr f in frame + P, so count ≥ 1 (from P) + count in frame ≥ 1, total ≥ 2
      -- But by Fr_at_most_one, count ≤ 1. Contradiction.
      have hcount_P : P.filterLinear.count (TamarinFact.Fr f) ≥ 1 :=
        Multiset.count_pos.mpr hFr_linear
      have hcount_frame : frame_i.linear.count (TamarinFact.Fr f) ≥ 1 :=
        Multiset.count_pos.mpr hFr_in_frame
      have hcount_s_i : (⟨frame_i.linear + P.filterLinear, frame_i.persistent⟩ : TamarinState).linear.count (TamarinFact.Fr f) ≥ 2 := by
        simp only [Multiset.count_add]
        omega
      have hdt_eq1' : dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1) = dt := by
        simp only [← List.append_assoc]; exact hdt_eq1
      have hdt_full : DetailedTraces (dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1)) := hdt_eq1' ▸ hdt
      have hdt1_traces : DetailedTraces dt1 := DetailedTraces_subsequence hdt_full
      have hvalid1 : DetailedValid dt1 := DetailedValid_subsequence (hdt_eq1' ▸ hvalid) hdt_full
      have hat_most_one := @Fr_at_most_one Proto dt1 i _ f hsteps_i hvalid1
      omega
    · -- Fr f not in frame_i.linear
      have hcount_frame_zero : frame_i.linear.count (TamarinFact.Fr f) = 0 :=
        Multiset.count_eq_zero.mpr hFr_in_frame
      -- After step i: s_i'.linear.count (Fr f) = frame_i.linear.count + Q.filterLinear.count
      -- = 0 + Q.filterLinear.count
      by_cases hFr_in_Q : TamarinFact.Fr f ∈ Q
      · -- Fr f ∈ Q means this is the fresh rule, so Fresh f ∈ L
        have ⟨_, hP_empty⟩ := @Fr_only_from_fr Proto P L Q f r hFr_in_Q
        -- But P = ∅ contradicts hf : Fr f ∈ P
        rw [hP_empty] at hf
        exact Multiset.notMem_zero _ hf
      · -- Fr f ∉ Q
        have hcount_Q_zero : Q.filterLinear.count (TamarinFact.Fr f) = 0 := by
          rw [Multiset.filterLinear, Multiset.count_filter]
          simp only [Fr_isPersistent, decide_true, ite_true]
          exact Multiset.count_eq_zero.mpr hFr_in_Q
        -- The post-state after step i is: ⟨frame_i.linear + Q.filterLinear, ...⟩
        -- s_after_i = s_i' via hs_after_eq
        have hcount_post_zero : (frame_i.linear + Q.filterLinear).count (TamarinFact.Fr f) = 0 := by
          simp only [Multiset.count_add]
          omega
        -- Now use Fr_count_stays_zero for the steps from post-state to s_j via middle
        -- We need: no Fresh f in middle
        -- Show: any Fresh f in middle would be a second Fresh f (violating validity)
        -- First, show there was a Fresh f before step i (to create Fr f in s_i)
        -- Fr f ∈ P means s_i has Fr f, so there was Fresh f at some k < i
        have hFr_in_s_i : TamarinFact.Fr f ∈ (⟨frame_i.linear + P.filterLinear, frame_i.persistent⟩ : TamarinState) := by
          simp only [Membership.mem, Fr_isPersistent, ite_false]
          show TamarinFact.Fr f ∈ frame_i.linear + P.filterLinear
          rw [Multiset.mem_add]
          right
          exact hFr_linear
        have hdt_eq1'' : dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1) = dt := by
          simp only [← List.append_assoc]; exact hdt_eq1
        have hdt_full' : DetailedTraces (dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1)) := hdt_eq1'' ▸ hdt
        have hdt1_traces : DetailedTraces dt1 := DetailedTraces_subsequence hdt_full'
        obtain ⟨k, hk_lt_i, hFresh_at_k, _⟩ := Fr_implies_creation hsteps_i hFr_in_s_i
        -- Convert to detailedAtIdx dt
        have hFresh_at_k_dt : detailedAtIdx dt (ActionFact.Fresh f) k := by
          unfold detailedAtIdx at hFresh_at_k ⊢
          obtain ⟨htr_dt1, hidx_k, hfresh_k⟩ := hFresh_at_k
          constructor
          · exact hdt
          · have hk_lt_dt1 : k < dt1.length := by rw [hlen_i]; exact hk_lt_i
            have hk_lt_dt : k < dt.length := by
              simp only [← hdt_eq1'', List.length_append, List.length_singleton]; omega
            refine ⟨hk_lt_dt, ?_⟩
            -- dt[k] = dt1[k] since k < |dt1|
            have hk_lt_dt1_app : k < (dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1)).length := by simp; omega
            have heq1 : (dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1))[k]'hk_lt_dt1_app = dt1[k]'hk_lt_dt1 :=
              List.getElem_append_left hk_lt_dt1
            have heq2 : dt[k]'hk_lt_dt = (dt1 ++ ([RuleApplication.mk P L Q r] ++ tail1))[k]'hk_lt_dt1_app := by
              congr 1; exact hdt_eq1''.symm
            rw [heq2, heq1]
            exact hfresh_k
        -- Now show: no Fresh f in middle (indices i+1 to j-1)
        have hno_fresh_middle : ∀ m, m < n_middle → ∀ (hm : m < middle.length), ActionFact.Fresh f ∉ (middle[m]'hm).L := by
          intro m hm_lt hm hFresh_m
          -- Fresh f at index i+1+m in dt
          have hlen_middle : middle.length = n_middle := (DetailedSteps_counter_exact hsteps_middle).symm
          -- dt = dt_j ++ tail_j and dt_j = dt1 ++ [ra] ++ middle
          -- So tail1 = middle ++ tail_j (since dt = dt1 ++ [ra] ++ tail1)
          have htail1_ge_middle : tail1.length ≥ middle.length := by
            have hdt_eq : dt1 ++ [RuleApplication.mk P L Q r] ++ tail1 = (dt1 ++ [RuleApplication.mk P L Q r] ++ middle) ++ tail_j := by
              rw [hdt_j_eq] at hdt_eq_j
              exact hdt_eq1.trans hdt_eq_j.symm
            simp only [List.append_assoc] at hdt_eq
            have h := List.append_cancel_left (List.append_cancel_left hdt_eq)
            rw [h]; simp
          have hidx_in_dt : i + 1 + m < dt.length := by
            simp only [← hdt_eq1'', List.length_append, List.length_singleton]
            rw [hlen_middle] at hm
            omega
          have hFresh_at_m : detailedAtIdx dt (ActionFact.Fresh f) (i + 1 + m) := by
            unfold detailedAtIdx
            constructor
            · exact hdt
            · refine ⟨hidx_in_dt, ?_⟩
              -- Show: dt[i + 1 + m] = middle[m]
              -- dt = dt1 ++ [ra] ++ tail1 and dt_j = dt1 ++ [ra] ++ middle
              -- i + 1 + m - (i + 1) = m, and we're indexing into the middle part
              have hidx_in_dtj : i + 1 + m < (dt1 ++ [RuleApplication.mk P L Q r] ++ middle).length := by
                simp; rw [hlen_middle] at hm; omega
              have hidx_in_middle : m < middle.length := hm
              -- Establish: tail1 = middle ++ tail_j
              have htail1_eq : tail1 = middle ++ tail_j := by
                have hdt_eq : dt1 ++ [RuleApplication.mk P L Q r] ++ tail1 = (dt1 ++ [RuleApplication.mk P L Q r] ++ middle) ++ tail_j := by
                  rw [hdt_j_eq] at hdt_eq_j
                  exact hdt_eq1.trans hdt_eq_j.symm
                simp only [List.append_assoc] at hdt_eq
                exact List.append_cancel_left (List.append_cancel_left hdt_eq)
              -- Index into tail1: dt[i + 1 + m] = tail1[m]
              have hidx_in_tail1 : m < tail1.length := by
                rw [htail1_eq]; simp only [List.length_append]; omega
              have hdt_idx_tail1 : dt[i + 1 + m]'hidx_in_dt = tail1[m]'hidx_in_tail1 := by
                have hdt_eq' : dt = dt1 ++ [RuleApplication.mk P L Q r] ++ tail1 := by
                  rw [List.append_assoc]; exact hdt_eq1''.symm
                subst hdt_eq'
                rw [List.getElem_append_right (by simp [hlen_i] : (dt1 ++ [RuleApplication.mk P L Q r]).length ≤ i + 1 + m)]
                congr 1
                simp [hlen_i]
              -- Index into middle: tail1[m] = middle[m]
              have htail1_idx_middle : tail1[m]'hidx_in_tail1 = middle[m]'hidx_in_middle := by
                subst htail1_eq
                rw [List.getElem_append_left hidx_in_middle]
              rw [hdt_idx_tail1, htail1_idx_middle]
              exact hFresh_m
          -- i + 1 + m ≠ k (since k < i and m ≥ 0)
          have hne : i + 1 + m ≠ k := by omega
          exact hvalid f f (i + 1 + m) k hFresh_at_m hFresh_at_k_dt hne rfl
        -- Use Fr_count_stays_zero
        rw [hs_after_eq] at hsteps_middle
        have hcount_s_j_zero : s_j.linear.count (TamarinFact.Fr f) = 0 :=
          Fr_count_stays_zero hsteps_middle hcount_post_zero hno_fresh_middle
        -- But hFr_in_sj says Fr f ∈ s_j
        -- Since Fr is not persistent, hFr_in_sj means Fr f ∈ s_j.linear
        simp only [Membership.mem, Fr_isPersistent, ite_false] at hFr_in_sj
        have hcount_pos : s_j.linear.count (TamarinFact.Fr f) ≥ 1 := Multiset.count_pos.mpr hFr_in_sj
        omega

-- Fr f is not in the state before Fresh f happens
lemma Fr_not_yet_created
    (hvalid : DetailedValid dt)
    (hai : detailedAtIdx (Proto := Proto) dt (ActionFact.Fresh f) i) :
    ∀ j, j < i → ¬factOccursAt dt (TamarinFact.Fr f) j := by
  intro j hjlt hoccurs
  unfold factOccursAt at hoccurs
  obtain ⟨dt_j, tail_j, s_j, hdt_eq, hsteps_j, hFr_in_sj⟩ := hoccurs
  obtain ⟨k, hk_lt_j, hFresh_k, _⟩ := Fr_implies_creation hsteps_j hFr_in_sj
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
  intro P' L' Q' j r' hne hr'aa hf'
  -- Case split on whether j > i or j < i
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  case inl =>
    -- Case j > i: By Fr_consumed, Fr f doesn't occur at index j
    have hno_Fr_at_j := Fr_consumed hdt hvalid hraa hf j hij
    -- But for rule r' at j with Fr f ∈ P', the pre-state at j must contain Fr f
    -- This contradicts hno_Fr_at_j
    apply hno_Fr_at_j
    -- Need to show: factOccursAt dt (TamarinFact.Fr f) j
    unfold factOccursAt
    unfold ruleAppliedAt at hr'aa
    obtain ⟨dt', tail', s', s'', hdt'_eq, hsteps', hstep'⟩ := hr'aa
    -- The pre-state s' must contain Fr f since Fr f ∈ P'
    have hdt'_eq' : dt' ++ ([RuleApplication.mk P' L' Q' r'] ++ tail') = dt := by
      simp only [← List.append_assoc]; exact hdt'_eq
    refine ⟨dt', _, s', hdt'_eq', hsteps', ?_⟩
    -- Fr f ∈ P' and Step s' r' s'' means Fr f ∈ s' (in linear or persistent part)
    cases hstep' with
    | mk _ frame' hPersPrem' =>
      -- s' = ⟨frame'.linear + P'.filterLinear, frame'.persistent⟩
      -- Fr f ∈ P' means Fr f ∈ P'.filterLinear (since Fr is linear)
      have hFr_linear' : TamarinFact.Fr f ∈ P'.filterLinear := by
        simp only [Multiset.filterLinear, Multiset.mem_filter]
        exact ⟨hf', Fr_isPersistent f⟩
      simp only [Membership.mem, Fr_isPersistent, ite_false]
      show TamarinFact.Fr f ∈ frame'.linear + P'.filterLinear
      rw [Multiset.mem_add]
      right
      exact hFr_linear'
  case inr.inl =>
    -- Case i = j: contradicts hne
    exact absurd hij hne
  case inr.inr =>
    -- Case j < i: Apply Fr_consumed to rule r' at j
    -- Then Fr f doesn't occur at index i > j
    have hno_Fr_at_i := Fr_consumed hdt hvalid hr'aa hf' i hij
    -- But for rule r at i with Fr f ∈ P, the pre-state at i must contain Fr f
    apply hno_Fr_at_i
    unfold factOccursAt
    unfold ruleAppliedAt at hraa
    obtain ⟨dt', tail', s', s'', hdt'_eq, hsteps', hstep'⟩ := hraa
    have hdt'_eq' : dt' ++ ([RuleApplication.mk P L Q r] ++ tail') = dt := by
      simp only [← List.append_assoc]; exact hdt'_eq
    refine ⟨dt', _, s', hdt'_eq', hsteps', ?_⟩
    cases hstep' with
    | mk _ frame' hPersPrem' =>
      have hFr_linear' : TamarinFact.Fr f ∈ P.filterLinear := by
        simp only [Multiset.filterLinear, Multiset.mem_filter]
        exact ⟨hf, Fr_isPersistent f⟩
      simp only [Membership.mem, Fr_isPersistent, ite_false]
      show TamarinFact.Fr f ∈ frame'.linear + P.filterLinear
      rw [Multiset.mem_add]
      right
      exact hFr_linear'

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

-- ============================================================================
-- Fresh Action Lemmas (Protocol-Independent)
-- ============================================================================

/-- If Fr(f) occurs in a trace, then IsFresh f.
    This follows from the fact that Fr is only produced by the fr rule which requires IsFresh.
    Uses `protocol_no_Fr` to handle protocol rules generically. -/
lemma Fr_Fact_requires_IsFresh
    (hFr : factOccursAt (Proto := Proto) dt (TamarinFact.Fr f) j) :
    IsFresh f := by
  unfold factOccursAt at hFr
  obtain ⟨dt_j, tail_j, s_j, hdt_eq, hsteps_j, hFr_in_sj⟩ := hFr
  exact (Fr_implies_creation hsteps_j hFr_in_sj).choose_spec.2.2

lemma Fr_Action_requires_IsFresh
    (hFr : detailedAtIdx (Proto := Proto) dt (ActionFact.Fresh f) i) :
    IsFresh f := by
  unfold detailedAtIdx at hFr
  obtain ⟨_, hi_bound, hget⟩ := hFr
  cases t : dt[i] with
  | mk P L Q r =>
    rw [t] at hget
    cases r with
    | builtIn bir =>
      cases bir with
      | @fr f' hfr =>
        simp only [Multiset.mem_singleton] at hget
        injection hget with heq
        subst heq
        exact hfr
      | coerce => simp at hget
      | pub _ => simp at hget
      | gen_fresh => simp at hget
      | irecv => simp at hget
      | isend => simp at hget
      | ku_pair => simp at hget
      | ku_senc => simp at hget
      | ku_hash => simp at hget
      | kd_fst => simp at hget
      | kd_snd => simp at hget
      | kd_sdec => simp at hget
      | iequality => simp at hget
    | protocol pr =>
      exact absurd hget (Protocol.protocol_no_Fresh P L Q f pr)

-- ============================================================================
-- Bridge: From DetailedTrace Properties to Trace Properties
-- ============================================================================

/-- A property that holds on all valid detailed traces also holds on all valid traces.
    This lifts results proved over `DetailedTrace` (used by backward search) to
    results over `Trace` (used by `forallTraces` security properties). -/
theorem forallDetailedTraces_implies_forallTraces {Proto : Protocol}
    (P : Trace → Prop)
    (h : ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → P dt.toTrace) :
    ∀ tr, Traces (Proto := Proto) tr → Valid (Proto := Proto) tr → P tr := by
  intro tr htraces hvalid
  obtain ⟨dt, hdt, heq⟩ := Traces_has_DetailedTrace htraces
  have hdvalid := Valid_to_DetailedValid hdt heq hvalid
  rw [← heq]
  exact h dt hdt hdvalid

/-- Specialization: if `detailedAtIdx dt ante i → ∃ j, detailedAtIdx dt cons j` holds
    on all valid detailed traces, then `atIdx tr ante i → ∃ j, atIdx tr cons j` holds
    on all valid traces. -/
theorem detailed_implication_implies_traces_implication {Proto : Protocol}
    (ante cons : ActionFact) (i : Nat)
    (h : ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt →
      detailedAtIdx dt ante i → ∃ j, detailedAtIdx dt cons j) :
    ∀ tr, Traces (Proto := Proto) tr → Valid (Proto := Proto) tr →
      atIdx Proto tr ante i → ∃ j, atIdx Proto tr cons j := by
  intro tr htraces hvalid hatIdx
  obtain ⟨dt, hdt, heq⟩ := Traces_has_DetailedTrace htraces
  have hdvalid := Valid_to_DetailedValid hdt heq hvalid
  have hdante := atIdx_to_detailedAtIdx hdt heq hatIdx
  obtain ⟨j, hj⟩ := h dt hdt hdvalid hdante
  exact ⟨j, by rw [← heq]; exact detailedAtIdx_to_atIdx hj⟩

/-- No Fr(Pair _ _) can occur in a valid trace because IsFresh (Pair _ _) is false -/
lemma no_Fr_compound :
    ¬ factOccursAt (Proto := Proto) dt (TamarinFact.Fr (Term.Pair a b)) j := by
  intro hFr
  have hIsFresh := Fr_Fact_requires_IsFresh hFr
  unfold IsFresh at hIsFresh
  simp at hIsFresh
