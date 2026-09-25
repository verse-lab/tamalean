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

/-- Construct a Step when we know:
    - Linear premises are contained in state.linear
    - Persistent premises are contained in state.persistent -/
lemma Step.ofLePers (r : Rule Proto P L Q)
    (hLin : P.filterLinear ≤ s.linear)
    (hPers : P.filterPersistent ⊆ s.persistent) :
    Step s r ⟨s.linear - P.filterLinear + Q.filterLinear,
              s.persistent ∪ Q.filterPersistent⟩ := by
  let frame : TamarinState := ⟨s.linear - P.filterLinear, s.persistent⟩
  have hsub : frame.linear + P.filterLinear = s.linear := Multiset.sub_add_cancel hLin
  have hstep : Step ⟨frame.linear + P.filterLinear, frame.persistent⟩ r
      ⟨frame.linear + Q.filterLinear, frame.persistent ∪ Q.filterPersistent⟩ :=
    Step.mk r frame hPers
  simp only [hsub] at hstep
  convert hstep using 2

-- ============================================================================
-- Section 3: SearchState
-- ============================================================================

/-- Search state with explicit linear and persistent fact tracking.
    The stateList represents linear facts, persistentList represents persistent facts. -/
structure SearchState (Proto : Protocol) where
  state : TamarinState
  stateList : List TamarinFact  -- Linear facts as list
  persistentList : List TamarinFact  -- Persistent facts as list
  stateEq : state.linear = ↑stateList ∧ state.persistent = (↑persistentList : Multiset TamarinFact).toFinset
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
  persistentList := []
  stateEq := by simp [initialState]
  trace := []
  traceList := []
  traceEq := rfl
  n := 0
  freshCounter := 0
  steps := Steps.rfl initialState

def canonicalSearchState (ss : SearchState Proto) : List TamarinFact :=
  canonicalState (ss.stateList ++ ss.persistentList)

-- ============================================================================
-- Section 4: Rule Application
-- ============================================================================

-- Apply a rule when linear premises ≤ state.linear and persistent premises ⊆ state.persistent
-- premList/concList must match the rule's P and Q as multisets
def SearchState.applyRule' (ss : SearchState Proto)
    {P : Premise} {L : ActionLabel} {Q : Conclusion}
    (r : Rule Proto P L Q)
    (hLin : P.filterLinear ≤ ss.state.linear)
    (hPers : P.filterPersistent ⊆ ss.state.persistent)
    (premListLin : List TamarinFact) (concListLin : List TamarinFact)
    (concListPers : List TamarinFact)
    (labelList : List ActionFact)
    (hPremLin : P.filterLinear = ↑premListLin)
    (hConcLin : Q.filterLinear = ↑concListLin)
    (hConcPers : Q.filterPersistent = (↑concListPers : Multiset TamarinFact).toFinset)
    (hLabel : L = ↑labelList)
    (ruleName : String)
    : SearchState Proto where
  state := ⟨ss.state.linear - P.filterLinear + Q.filterLinear,
            ss.state.persistent ∪ Q.filterPersistent⟩
  stateList := ss.stateList.diff premListLin ++ concListLin
  persistentList := (ss.persistentList ++ concListPers).dedup
  stateEq := by
    constructor
    · rw [ss.stateEq.1, hPremLin, hConcLin]
      simp [← Multiset.coe_sub, ← Multiset.coe_add]
    · rw [ss.stateEq.2, hConcPers]
      ext x
      simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_coe, List.mem_dedup,
                 List.mem_append]
  trace := ss.trace ++ [L]
  traceList := ss.traceList ++ [labelList]
  traceEq := by simp [ss.traceEq, hLabel]
  n := ss.n + 1
  freshCounter := ss.freshCounter
  steps := Steps.ext r ss.trace ss.n ss.steps (Step.ofLePers r hLin hPers)
  ruleNames := ss.ruleNames ++ [ruleName]

-- Apply the fresh rule (always applicable)
-- Fr is a linear fact, so only the linear part of state changes
def SearchState.applyFr (ss : SearchState Proto) (t : Term) (hfr : IsFresh t)
    : SearchState Proto where
  state := ⟨ss.state.linear + {TamarinFact.Fr t}, ss.state.persistent⟩
  stateList := ss.stateList ++ [TamarinFact.Fr t]
  persistentList := ss.persistentList
  stateEq := by
    constructor
    · rw [ss.stateEq.1]
      simp [← Multiset.coe_add]
    · exact ss.stateEq.2
  trace := ss.trace ++ [{ActionFact.Fresh t}]
  traceList := ss.traceList ++ [[ActionFact.Fresh t]]
  traceEq := by simp [ss.traceEq]
  n := ss.n + 1
  freshCounter := ss.freshCounter + 1
  steps := by
    let r : Rule Proto ∅ {ActionFact.Fresh t} {TamarinFact.Fr t} :=
      Rule.builtIn (BuiltInRule.fr hfr)
    -- Use Step.mk directly with ss.state as frame
    -- Premise is ∅, so persistent premise check is trivial
    have hPers : (∅ : Multiset TamarinFact).filterPersistent ⊆ ss.state.persistent := by
      simp [Multiset.filterPersistent]
    have hstep : Step ⟨ss.state.linear + (∅ : Multiset TamarinFact).filterLinear, ss.state.persistent⟩ r
        ⟨ss.state.linear + ({TamarinFact.Fr t} : Multiset TamarinFact).filterLinear,
         ss.state.persistent ∪ ({TamarinFact.Fr t} : Multiset TamarinFact).filterPersistent⟩ :=
      Step.mk r ss.state hPers
    -- Simplify: Fr is linear, so filterLinear gives {Fr t} and filterPersistent gives ∅
    have hFrLin : ({TamarinFact.Fr t} : Multiset TamarinFact).filterLinear = {TamarinFact.Fr t} := by
      exact filterLinear_singleton_linear (Fr_isPersistent t)
    have hFrPers : ({TamarinFact.Fr t} : Multiset TamarinFact).filterPersistent = ∅ := by
      exact filterPersistent_singleton_linear (Fr_isPersistent t)
    have hEmptyLin : (∅ : Multiset TamarinFact).filterLinear = 0 := by simp [Multiset.filterLinear]
    simp only [hFrLin, hFrPers, hEmptyLin, Multiset.add_zero, Multiset.toFinset_zero] at hstep
    have hunion : ss.state.persistent ∪ ∅ = ss.state.persistent := by
      ext x; simp
    rw [hunion] at hstep
    exact Steps.ext r ss.trace ss.n ss.steps hstep
  ruleNames := ss.ruleNames ++ [BuiltInRule.frName]

-- ============================================================================
-- Section 5: Premise checking helpers
-- ============================================================================

/-- Check if premises are satisfied: linear in state.linear, persistent in state.persistent -/
def premisesSatisfied (P : Premise) (s : TamarinState) : Bool :=
  P.filterLinear ≤ s.linear ∧ P.filterPersistent ⊆ s.persistent

/-- When premisesSatisfied returns true, we can extract the proofs -/
lemma premisesSatisfied_spec {P : Premise} {s : TamarinState}
    (h : premisesSatisfied P s = true) :
    P.filterLinear ≤ s.linear ∧ P.filterPersistent ⊆ s.persistent := by
  simp [premisesSatisfied] at h
  exact h

-- ============================================================================
-- Section 5b: Out(x) → In(x) attacker chain helper
-- ============================================================================

-- ============================================================================
-- Section 6: Generic Attacker Rule Enumeration
-- ============================================================================

-- Note on fact types:
-- Linear: Fr, Out, In (and protocol-specific facts)
-- Persistent: KD, KU, Psk

-- Helper: apply a rule with linear premise → persistent conclusion
-- Used for: irecv (Out→KD), gen_fresh (Fr→KU)
private def applyLinToPers {Proto : Protocol} (ss : SearchState Proto)
    (prem : TamarinFact) (conc : TamarinFact) (L : ActionLabel)
    (r : Rule Proto {prem} L {conc})
    (labelList : List ActionFact) (hLabel : L = ↑labelList)
    (hPremLin : prem.isPersistent = false) (hConcPers : conc.isPersistent = true)
    (ruleName : String)
    : Option (SearchState Proto) :=
  if hIn : {prem} ≤ ss.state.linear then
    let hLin : ({prem} : Multiset TamarinFact).filterLinear ≤ ss.state.linear := by
      simp only [filterLinear_singleton_linear hPremLin]; exact hIn
    let hPers : ({prem} : Multiset TamarinFact).filterPersistent ⊆ ss.state.persistent := by
      simp only [filterPersistent_singleton_linear hPremLin, Multiset.toFinset_zero, Finset.empty_subset]
    some {
      state := ⟨ss.state.linear - ({prem} : Multiset _).filterLinear + ({conc} : Multiset _).filterLinear,
                ss.state.persistent ∪ ({conc} : Multiset _).filterPersistent⟩
      stateList := ss.stateList.diff [prem]
      persistentList := (ss.persistentList ++ [conc]).dedup
      stateEq := by
        constructor
        · simp only [filterLinear_singleton_linear hPremLin, filterLinear_singleton_persistent hConcPers,
                     Multiset.add_zero]
          rw [ss.stateEq.1, ← Multiset.coe_sub]
          rfl
        · simp only [filterPersistent_singleton_persistent hConcPers]
          rw [ss.stateEq.2]
          ext x; simp [List.mem_dedup]
      trace := ss.trace ++ [L]
      traceList := ss.traceList ++ [labelList]
      traceEq := by simp [ss.traceEq, hLabel]
      n := ss.n + 1
      freshCounter := ss.freshCounter
      steps := Steps.ext r ss.trace ss.n ss.steps (Step.ofLePers r hLin hPers)
      ruleNames := ss.ruleNames ++ [ruleName]
    }
  else none

-- Helper: apply a rule with persistent premise → persistent conclusion
-- Used for: coerce (KD→KU)
private def applyPersToPers {Proto : Protocol} (ss : SearchState Proto)
    (prem : TamarinFact) (conc : TamarinFact) (L : ActionLabel)
    (r : Rule Proto {prem} L {conc})
    (labelList : List ActionFact) (hLabel : L = ↑labelList)
    (hPremPers : prem.isPersistent = true) (hConcPers : conc.isPersistent = true)
    (ruleName : String)
    : Option (SearchState Proto) :=
  if hIn : prem ∈ ss.state.persistent then
    let hLin : ({prem} : Multiset TamarinFact).filterLinear ≤ ss.state.linear := by
      simp only [filterLinear_singleton_persistent hPremPers]; exact Multiset.zero_le _
    let hPers : ({prem} : Multiset TamarinFact).filterPersistent ⊆ ss.state.persistent := by
      simp only [filterPersistent_singleton_persistent hPremPers, Multiset.toFinset_singleton,
                 Finset.singleton_subset_iff, hIn]
    some {
      state := ⟨ss.state.linear - ({prem} : Multiset _).filterLinear + ({conc} : Multiset _).filterLinear,
                ss.state.persistent ∪ ({conc} : Multiset _).filterPersistent⟩
      stateList := ss.stateList  -- Linear unchanged
      persistentList := (ss.persistentList ++ [conc]).dedup
      stateEq := by
        constructor
        · simp only [filterLinear_singleton_persistent hPremPers, filterLinear_singleton_persistent hConcPers,
                     Multiset.sub_zero, Multiset.add_zero]
          exact ss.stateEq.1
        · simp only [filterPersistent_singleton_persistent hConcPers]
          rw [ss.stateEq.2]
          ext x; simp [List.mem_dedup]
      trace := ss.trace ++ [L]
      traceList := ss.traceList ++ [labelList]
      traceEq := by simp [ss.traceEq, hLabel]
      n := ss.n + 1
      freshCounter := ss.freshCounter
      steps := Steps.ext r ss.trace ss.n ss.steps (Step.ofLePers r hLin hPers)
      ruleNames := ss.ruleNames ++ [ruleName]
    }
  else none

-- Helper: apply a rule with persistent premise → linear conclusion
-- Used for: isend (KU→In)
private def applyPersToLin {Proto : Protocol} (ss : SearchState Proto)
    (prem : TamarinFact) (conc : TamarinFact) (L : ActionLabel)
    (r : Rule Proto {prem} L {conc})
    (labelList : List ActionFact) (hLabel : L = ↑labelList)
    (hPremPers : prem.isPersistent = true) (hConcLin : conc.isPersistent = false)
    (ruleName : String)
    : Option (SearchState Proto) :=
  if hIn : prem ∈ ss.state.persistent then
    let hLin : ({prem} : Multiset TamarinFact).filterLinear ≤ ss.state.linear := by
      simp only [filterLinear_singleton_persistent hPremPers]; exact Multiset.zero_le _
    let hPers : ({prem} : Multiset TamarinFact).filterPersistent ⊆ ss.state.persistent := by
      simp only [filterPersistent_singleton_persistent hPremPers, Multiset.toFinset_singleton,
                 Finset.singleton_subset_iff, hIn]
    some {
      state := ⟨ss.state.linear - ({prem} : Multiset _).filterLinear + ({conc} : Multiset _).filterLinear,
                ss.state.persistent ∪ ({conc} : Multiset _).filterPersistent⟩
      stateList := ss.stateList ++ [conc]
      persistentList := ss.persistentList  -- Persistent unchanged
      stateEq := by
        constructor
        · simp only [filterLinear_singleton_persistent hPremPers, filterLinear_singleton_linear hConcLin,
                     Multiset.sub_zero]
          rw [ss.stateEq.1, ← Multiset.coe_add]
          rfl
        · simp only [filterPersistent_singleton_linear hConcLin, Multiset.toFinset_zero]
          rw [ss.stateEq.2]
          simp
      trace := ss.trace ++ [L]
      traceList := ss.traceList ++ [labelList]
      traceEq := by simp [ss.traceEq, hLabel]
      n := ss.n + 1
      freshCounter := ss.freshCounter
      steps := Steps.ext r ss.trace ss.n ss.steps (Step.ofLePers r hLin hPers)
      ruleNames := ss.ruleNames ++ [ruleName]
    }
  else none

def applyOutToIn {Proto : Protocol} (ss : SearchState Proto) (x : Term)
    : Option (SearchState Proto) := do
  let ss1 ← applyLinToPers ss (TamarinFact.Out x) (TamarinFact.KD x)
    ∅ (Rule.builtIn (@BuiltInRule.irecv x)) [] rfl
    rfl rfl BuiltInRule.irecvName
  let ss2 ← applyPersToPers ss1 (TamarinFact.KD x) (TamarinFact.KU x)
    {ActionFact.KU x} (Rule.builtIn BuiltInRule.coerce) [ActionFact.KU x] rfl
    rfl rfl BuiltInRule.coerceName
  applyPersToLin ss2 (TamarinFact.KU x) (TamarinFact.In x)
    {ActionFact.K x} (Rule.builtIn BuiltInRule.isend) [ActionFact.K x] rfl
    rfl rfl BuiltInRule.isendName

-- Enumerate coerce: for each KD(x) in persistent state
-- KD is persistent, KU is persistent
private def enumerateCoerce {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  ss.persistentList.filterMap fun prem =>
    match prem with
    | TamarinFact.KD x =>
      applyPersToPers ss (TamarinFact.KD x) (TamarinFact.KU x)
        {ActionFact.KU x} (Rule.builtIn BuiltInRule.coerce) [ActionFact.KU x] rfl
        rfl rfl BuiltInRule.coerceName
    | _ => none

-- Enumerate gen_fresh: for each Fr(x) in linear state
-- Fr is linear, KU is persistent
private def enumerateGenFresh {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractFr ss.stateList).filterMap fun x =>
    applyLinToPers ss (TamarinFact.Fr x) (TamarinFact.KU x)
      {ActionFact.KU x} (Rule.builtIn BuiltInRule.gen_fresh) [ActionFact.KU x] rfl
      rfl rfl BuiltInRule.genFreshName

-- Enumerate isend: for each KU(x) in persistent state
-- KU is persistent, In is linear
private def enumerateIsend {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  ss.persistentList.filterMap fun prem =>
    match prem with
    | TamarinFact.KU x =>
      applyPersToLin ss (TamarinFact.KU x) (TamarinFact.In x)
        {ActionFact.K x} (Rule.builtIn BuiltInRule.isend) [ActionFact.K x] rfl
        rfl rfl BuiltInRule.isendName
    | _ => none

-- Enumerate irecv: for each Out(x) in linear state
-- Out is linear, KD is persistent
private def enumerateIrecv {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractOut ss.stateList).filterMap fun x =>
    applyLinToPers ss (TamarinFact.Out x) (TamarinFact.KD x)
      ∅ (Rule.builtIn (@BuiltInRule.irecv x)) [] rfl
      rfl rfl BuiltInRule.irecvName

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
      let canon := canonicalSearchState ss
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
