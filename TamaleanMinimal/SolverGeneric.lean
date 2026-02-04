import TamaleanMinimal.Rule

-- ============================================================================
-- Certified Solver for Reachability Queries
-- ============================================================================

-- ============================================================================
-- Section 0: Visited state infrastructure
-- ============================================================================

abbrev VisitedStates := List (List TamarinFact)

def canonicalState (stateList : List TamarinFact) : List TamarinFact :=
  stateList.mergeSort (compare · · != .gt)

def findSomeStateful (xs : List α) (acc : σ) (f : α → σ → Option β × σ)
    : Option β × σ :=
  match xs with
  | [] => (none, acc)
  | x :: rest =>
    match f x acc with
    | (some b, acc') => (some b, acc')
    | (none, acc') => findSomeStateful rest acc' f

-- ============================================================================
-- Section 1: Helper lemma for Step construction
-- ============================================================================

-- Construct a Step when we know premises ≤ state
lemma Step.ofLe (r : Rule Proto P L Q) (h : P ≤ s) :
    Step s r (s - P + Q) := by
  have hsub : (s - P) + P = s := Multiset.sub_add_cancel h
  have hstep : Step ((s - P) + P) r ((s - P) + Q) := Step.mk r (s - P)
  rw [hsub] at hstep
  exact hstep

-- ============================================================================
-- Section 3: SearchState
-- ============================================================================

structure SearchState (Proto : Protocol) where
  state : TamarinState
  stateList : List TamarinFact
  stateEq : state = ↑stateList
  trace : Trace
  traceList : List (List ActionFact)
  traceEq : trace = traceList.map (↑·)
  n : Nat
  freshCounter : Nat
  steps : Steps (Proto := Proto) initialState trace n state
  ruleNames : List String := []

structure SearchConfig where
  maxDepth : Nat
  constants : List String

def SearchState.initial (Proto : Protocol) : SearchState Proto where
  state := initialState
  stateList := []
  stateEq := by simp [initialState]
  trace := []
  traceList := []
  traceEq := rfl
  n := 0
  freshCounter := 0
  steps := Steps.rfl initialState

-- ============================================================================
-- Section 4: Rule Application
-- ============================================================================

-- Apply a rule when premises ≤ state
-- premList/concList must match the rule's P and Q as multisets
def SearchState.applyRule' (ss : SearchState Proto)
    {P : Premise} {L : ActionLabel} {Q : Conclusion}
    (r : Rule Proto P L Q)
    (h : P ≤ ss.state)
    (premList : List TamarinFact) (concList : List TamarinFact)
    (labelList : List ActionFact)
    (hPrem : P = ↑premList) (hConc : Q = ↑concList) (hLabel : L = ↑labelList)
    (ruleName : String)
    : SearchState Proto where
  state := ss.state - P + Q
  stateList := ss.stateList.diff premList ++ concList
  stateEq := by
    rw [ss.stateEq, hPrem, hConc]
    simp [← Multiset.coe_sub, ← Multiset.coe_add]
  trace := ss.trace ++ [L]
  traceList := ss.traceList ++ [labelList]
  traceEq := by simp [ss.traceEq, hLabel]
  n := ss.n + 1
  freshCounter := ss.freshCounter
  steps := Steps.ext r ss.trace ss.n ss.steps (Step.ofLe r h)
  ruleNames := ss.ruleNames ++ [ruleName]

-- Apply the fresh rule (always applicable)
def SearchState.applyFr (ss : SearchState Proto) (t : Term) (hfr : IsFresh t)
    : SearchState Proto where
  state := ss.state + ({TamarinFact.Fr t} : Multiset TamarinFact)
  stateList := ss.stateList ++ [TamarinFact.Fr t]
  stateEq := by
    rw [ss.stateEq]
    show ↑ss.stateList + ({TamarinFact.Fr t} : Multiset TamarinFact) = ↑(ss.stateList ++ [TamarinFact.Fr t])
    rw [← Multiset.coe_add]
    rfl
  trace := ss.trace ++ [{ActionFact.Fresh t}]
  traceList := ss.traceList ++ [[ActionFact.Fresh t]]
  traceEq := by simp [ss.traceEq]
  n := ss.n + 1
  freshCounter := ss.freshCounter + 1
  steps := by
    let r : Rule Proto ∅ {ActionFact.Fresh t} {TamarinFact.Fr t} :=
      Rule.builtIn (BuiltInRule.fr hfr)
    have hstep : Step (ss.state + (∅ : Multiset TamarinFact)) r
        (ss.state + ({TamarinFact.Fr t} : Multiset TamarinFact)) :=
      Step.mk r ss.state
    have : ss.state + (∅ : Multiset TamarinFact) = ss.state := by simp
    rw [this] at hstep
    exact Steps.ext r ss.trace ss.n ss.steps hstep
  ruleNames := ss.ruleNames ++ [BuiltInRule.frName]

-- ============================================================================
-- Section 5: Out(x) → In(x) attacker chain helper
-- ============================================================================

-- Auto-apply the 3-step attacker chain: irecv → coerce → isend
-- Transforms Out(x) in state into In(x), analogous to applyFr for Fr premises.
-- Use this when a protocol rule needs In(x) and Out(x) is available.
def applyOutToIn {Proto : Protocol} (ss : SearchState Proto) (x : Term)
    : Option (SearchState Proto) :=
  -- Step 1: irecv (Out(x) → KD(x), no action label)
  let P1 : Premise := {TamarinFact.Out x}
  if h1 : P1 ≤ ss.state then
    let ss1 := ss.applyRule' (Rule.builtIn (@BuiltInRule.irecv x)) h1
      [TamarinFact.Out x] [TamarinFact.KD x] [] rfl rfl rfl BuiltInRule.irecvName
    -- Step 2: coerce (KD(x) → KU(x), action: KU(x))
    let P2 : Premise := {TamarinFact.KD x}
    if h2 : P2 ≤ ss1.state then
      let ss2 := ss1.applyRule' (Rule.builtIn (@BuiltInRule.coerce x)) h2
        [TamarinFact.KD x] [TamarinFact.KU x] [ActionFact.KU x] rfl rfl rfl BuiltInRule.coerceName
      -- Step 3: isend (KU(x) → In(x), action: K(x))
      let P3 : Premise := {TamarinFact.KU x}
      if h3 : P3 ≤ ss2.state then
        some (ss2.applyRule' (Rule.builtIn (@BuiltInRule.isend x)) h3
          [TamarinFact.KU x] [TamarinFact.In x] [ActionFact.K x] rfl rfl rfl BuiltInRule.isendName)
      else none
    else none
  else none

-- ============================================================================
-- Section 6: Generic Attacker Rule Enumeration
-- ============================================================================

-- Helper: apply a single-premise rule
private def applySinglePremise {Proto : Protocol} (ss : SearchState Proto)
    (prem : TamarinFact) (conc : TamarinFact) (L : ActionLabel)
    (r : Rule Proto {prem} L {conc})
    (labelList : List ActionFact) (hLabel : L = ↑labelList)
    (ruleName : String)
    : Option (SearchState Proto) :=
  if h : ({prem} : Premise) ≤ ss.state then
    some (ss.applyRule' r h [prem] [conc] labelList rfl rfl hLabel ruleName)
  else none

-- Enumerate coerce: for each KD(x) in state
private def enumerateCoerce {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractKD ss.stateList).filterMap fun x =>
    applySinglePremise ss (TamarinFact.KD x) (TamarinFact.KU x)
      {ActionFact.KU x} (Rule.builtIn BuiltInRule.coerce) [ActionFact.KU x] rfl BuiltInRule.coerceName

-- Enumerate gen_fresh: for each Fr(x) in state
private def enumerateGenFresh {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractFr ss.stateList).filterMap fun x =>
    applySinglePremise ss (TamarinFact.Fr x) (TamarinFact.KU x)
      {ActionFact.KU x} (Rule.builtIn BuiltInRule.gen_fresh) [ActionFact.KU x] rfl BuiltInRule.genFreshName

-- Enumerate isend: for each KU(x) in state
private def enumerateIsend {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractKU ss.stateList).filterMap fun x =>
    applySinglePremise ss (TamarinFact.KU x) (TamarinFact.In x)
      {ActionFact.K x} (Rule.builtIn BuiltInRule.isend) [ActionFact.K x] rfl BuiltInRule.isendName

-- Enumerate irecv: for each Out(x) in state
private def enumerateIrecv {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractOut ss.stateList).filterMap fun x =>
    let P : Premise := {TamarinFact.Out x}
    let r := Rule.builtIn (@BuiltInRule.irecv x)
    if h : P ≤ ss.state then
      some (ss.applyRule' r h
        [TamarinFact.Out x] [TamarinFact.KD x] [] rfl rfl rfl BuiltInRule.irecvName)
    else none

-- ============================================================================
-- Section 6b: ProtocolEnumerator typeclass
-- ============================================================================

class ProtocolEnumerator (Proto : Protocol) where
  -- Each element handles one protocol rule constructor.
  -- Position in the list = rule ID for applied-rule tracking.
  -- Ordering determines tie-breaking priority: session-advancing rules
  -- should come before session-creating rules.
  protocolRuleEnumerators :
    List (SearchState Proto → SearchConfig → List (SearchState Proto))

-- Run all protocol rule enumerators and tag results with their index
private def enumerateProtocolTagged {Proto : Protocol} [inst : ProtocolEnumerator Proto]
    (ss : SearchState Proto) (config : SearchConfig)
    : List (Nat × SearchState Proto) :=
  inst.protocolRuleEnumerators.zipIdx.flatMap fun (enum, idx) =>
    (enum ss config).map (idx, ·)

-- Combine all rule enumerations with applied-rule prioritization.
-- Protocol rules not yet applied on this DFS path come first,
-- already-applied protocol rules come second, attacker rules last.
def enumerateSuccessors {Proto : Protocol} [ProtocolEnumerator Proto]
    (ss : SearchState Proto) (config : SearchConfig)
    (applied : List Nat)
    : List (Option Nat × SearchState Proto) :=
  let tagged := enumerateProtocolTagged ss config
  let (unapplied, reapplied) := tagged.partition fun (idx, _) =>
    !applied.contains idx
  let wrapSome := List.map fun (p : Nat × SearchState Proto) => (some p.1, p.2)
  wrapSome unapplied ++ wrapSome reapplied ++
  -- Attacker rules: untagged (none)
  (enumerateCoerce ss ++ enumerateGenFresh ss ++
   enumerateIsend ss ++ enumerateIrecv ss).map (none, ·)

-- ============================================================================
-- Section 7: DFS Search
-- ============================================================================

def dfs {Proto : Protocol} [ProtocolEnumerator Proto] (config : SearchConfig)
    (goal : SearchState Proto → Option α)
    (ss : SearchState Proto)
    (fuel : Nat)
    (visited : VisitedStates)
    (applied : List Nat) : Option α × VisitedStates :=
  match fuel with
  | 0 => (none, visited)
  | fuel + 1 =>
    -- Check goal FIRST (trace-dependent, must check every path)
    match goal ss with
    | some result => (some result, visited)
    | none =>
      -- Then prune if state already expanded
      let canon := canonicalState ss.stateList
      if canon ∈ visited then (none, visited)
      else
        let visited := canon :: visited
        let successors := enumerateSuccessors ss config applied
        findSomeStateful successors visited fun (tag, ss') v =>
          let applied' := match tag with
            | some idx => idx :: applied
            | none => applied
          dfs config goal ss' fuel v applied'

-- ============================================================================
-- Section 8: Solver Entry Point
-- ============================================================================

def solve {Proto : Protocol} [ProtocolEnumerator Proto] (config : SearchConfig)
    (goal : SearchState Proto → Option α)
    : Option α :=
  (dfs config goal (SearchState.initial Proto) config.maxDepth [] []).1

-- ============================================================================
-- Section 9: Proof Construction from SearchState
-- ============================================================================

-- Extract Traces proof from a SearchState
def SearchState.toTraces (ss : SearchState Proto) :
    Traces (Proto := Proto) ss.trace :=
  Traces.mk ⟨ss.n, ss.state, ss.steps⟩

-- ============================================================================
-- Section 10: Generic Trace Property Solver
-- ============================================================================

-- Witness that a solver-found trace satisfies property P
structure TraceWitness {Proto : Protocol} (P : Trace → Prop) where
  ss : SearchState Proto
  hp : P ss.trace

-- Solve for a trace satisfying a decidable property P
def solveTrace {Proto : Protocol} [ProtocolEnumerator Proto]
    (config : SearchConfig) (P : Trace → Prop) [DecidablePred P]
    : Option (@TraceWitness Proto P) :=
  solve config fun ss => if h : P ss.trace then some ⟨ss, h⟩ else none

-- Convenience: does action fact `a` appear somewhere in the trace?
def traceHas (a : ActionFact) (tr : Trace) : Prop :=
  ∃ (i : Fin tr.length), a ∈ tr[i]

instance instDecidableTraceHas (a : ActionFact) : DecidablePred (traceHas a) := by
  intro tr; unfold traceHas; infer_instance

-- ============================================================================
-- Section 10b: Computable Valid Check
-- ============================================================================

private def pairOkBool (a1 a2 : ActionFact) : Bool :=
  match a1, a2 with
  | ActionFact.Fresh f1, ActionFact.Fresh f2 => decide (f1 ≠ f2)
  | _, _ => true

def validCheckBool (tl : List (List ActionFact)) : Bool :=
  tl.zipIdx.all fun (li, i) =>
    tl.zipIdx.all fun (lj, j) =>
      i == j || (li.all fun a1 => lj.all fun a2 => pairOkBool a1 a2)

private lemma mem_zipIdx_of_lt {tl : List β} (h : i < tl.length) :
    (tl[i], i) ∈ tl.zipIdx := by
  have hlen : i < (tl.zipIdx).length := by simp [List.length_zipIdx]; exact h
  have := List.getElem_mem hlen
  rw [List.getElem_zipIdx] at this
  simpa using this

lemma validCheckBool_sound {Proto : Protocol} (ss : SearchState Proto)
    (h : validCheckBool ss.traceList = true) :
    Valid (Proto := Proto) ss.trace := by
  unfold Valid atIdx
  intro f1 f2 i j ⟨_, hi, hf1⟩ ⟨_, hj, hf2⟩ hij
  have hlen : ss.trace.length = ss.traceList.length := by
    rw [ss.traceEq]; simp [List.length_map]
  have hi' : i < ss.traceList.length := by omega
  have hj' : j < ss.traceList.length := by omega
  -- Convert multiset membership to list membership via simp
  have hf1' : ActionFact.Fresh f1 ∈ ss.traceList[i]'hi' := by
    have : ss.trace[i] = ↑(ss.traceList[i]'hi') := by
      simp [ss.traceEq, List.getElem_map]
    rw [this, Multiset.mem_coe] at hf1; exact hf1
  have hf2' : ActionFact.Fresh f2 ∈ ss.traceList[j]'hj' := by
    have : ss.trace[j] = ↑(ss.traceList[j]'hj') := by
      simp [ss.traceEq, List.getElem_map]
    rw [this, Multiset.mem_coe] at hf2; exact hf2
  -- Extract from validCheckBool
  unfold validCheckBool at h
  rw [List.all_eq_true] at h
  have h_i := h (ss.traceList[i]'hi', i) (mem_zipIdx_of_lt hi')
  rw [List.all_eq_true] at h_i
  have h_ij := h_i (ss.traceList[j]'hj', j) (mem_zipIdx_of_lt hj')
  simp [show ¬(i = j) from hij, List.all_eq_true] at h_ij
  -- h_ij : ∀ x ∈ traceList[i], ∀ x_1 ∈ traceList[j], pairOkBool x x_1 = true
  have h_pair := h_ij (ActionFact.Fresh f1) hf1' (ActionFact.Fresh f2) hf2'
  simp [pairOkBool] at h_pair
  exact h_pair

-- ============================================================================
-- Section 11: Combined solve + validate
-- ============================================================================

def solveAndCheck (Proto : Protocol) [ProtocolEnumerator Proto]
    (config : SearchConfig) (P : Trace → Prop) [DecidablePred P] : Bool :=
  match @solveTrace Proto _ config P _ with
  | some w => validCheckBool w.ss.traceList
  | none => false

lemma solveAndCheck_sound (Proto : Protocol) [ProtocolEnumerator Proto]
    (config : SearchConfig) (P : Trace → Prop) [DecidablePred P]
    (h : solveAndCheck Proto config P = true) :
    ∃ tr, Traces (Proto := Proto) tr ∧ Valid (Proto := Proto) tr ∧ P tr := by
  unfold solveAndCheck at h
  split at h
  · next w _ => exact ⟨w.ss.trace, w.ss.toTraces, validCheckBool_sound w.ss h, w.hp⟩
  · simp at h
