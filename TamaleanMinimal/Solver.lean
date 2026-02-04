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
-- Section 1: Decidable instances for term properties
-- ============================================================================

instance : DecidablePred IsFresh := fun t =>
  match t with
  | Term.Fresh _ => isTrue True.intro
  | Term.Const _ => isFalse id
  | Term.Hash _ => isFalse id

instance : DecidablePred IsConst := fun t =>
  match t with
  | Term.Const _ => isTrue True.intro
  | Term.Fresh _ => isFalse id
  | Term.Hash _ => isFalse id

-- ============================================================================
-- Section 2: Helper lemma for Step construction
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

-- ============================================================================
-- Section 5: Fact extraction helpers
-- ============================================================================

def extractFr (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.Fr t => some t
    | _ => none

def extractKD (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.KD t => some t
    | _ => none

def extractKU (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.KU t => some t
    | _ => none

def extractOut (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.Out t => some t
    | _ => none

structure PskTriple where
  A : Term
  B : Term
  psk : Term

def extractPsk (stateList : List TamarinFact) : List PskTriple :=
  stateList.filterMap fun
    | TamarinFact.Psk A B psk => some ⟨A, B, psk⟩
    | _ => none

-- ============================================================================
-- Section 5b: Out(x) → In(x) attacker chain helper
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
      [TamarinFact.Out x] [TamarinFact.KD x] [] rfl rfl rfl
    -- Step 2: coerce (KD(x) → KU(x), action: KU(x))
    let P2 : Premise := {TamarinFact.KD x}
    if h2 : P2 ≤ ss1.state then
      let ss2 := ss1.applyRule' (Rule.builtIn (@BuiltInRule.coerce x)) h2
        [TamarinFact.KD x] [TamarinFact.KU x] [ActionFact.KU x] rfl rfl rfl
      -- Step 3: isend (KU(x) → In(x), action: K(x))
      let P3 : Premise := {TamarinFact.KU x}
      if h3 : P3 ≤ ss2.state then
        some (ss2.applyRule' (Rule.builtIn (@BuiltInRule.isend x)) h3
          [TamarinFact.KU x] [TamarinFact.In x] [ActionFact.K x] rfl rfl rfl)
      else none
    else none
  else none

-- ============================================================================
-- Section 6: Rule Enumeration for MinimalProtocol
-- ============================================================================

-- Helper: apply a single-premise rule
private def applySinglePremise {Proto : Protocol} (ss : SearchState Proto)
    (prem : TamarinFact) (conc : TamarinFact) (L : ActionLabel)
    (r : Rule Proto {prem} L {conc})
    (labelList : List ActionFact) (hLabel : L = ↑labelList)
    : Option (SearchState Proto) :=
  if h : ({prem} : Premise) ≤ ss.state then
    some (ss.applyRule' r h [prem] [conc] labelList rfl rfl hLabel)
  else none

-- Enumerate revealPsk: for each Psk(A,B,psk) in state
private def enumerateReveal (ss : SearchState MinimalProtocol)
    : List (SearchState MinimalProtocol) :=
  (extractPsk ss.stateList).filterMap fun ⟨A, B, psk⟩ =>
    let P : Premise := {TamarinFact.Psk A B psk}
    let r := Rule.protocol (@MinimalProtocolRule.revealPsk A B psk)
    if h : P ≤ ss.state then
      some (ss.applyRule' r h
        [TamarinFact.Psk A B psk] [TamarinFact.Out psk]
        [ActionFact.Reveal A, ActionFact.Reveal B] rfl rfl rfl)
    else none

-- Enumerate registerPsk: for each (A,B) and Fr(psk) or auto-fresh
private def enumerateRegister (ss : SearchState MinimalProtocol) (config : SearchConfig)
    : List (SearchState MinimalProtocol) :=
  config.constants.flatMap fun a =>
    config.constants.flatMap fun b =>
      let A := Term.Const a
      let B := Term.Const b
      let hA : IsConst A := True.intro
      let hB : IsConst B := True.intro
      -- Case 1: use existing Fr(psk) from state
      let fromExisting := (extractFr ss.stateList).filterMap fun psk =>
        if hfr : IsFresh psk then
          let r := Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)
          if h : ({TamarinFact.Fr psk} : Premise) ≤ ss.state then
            some (ss.applyRule' r h
              [TamarinFact.Fr psk] [TamarinFact.Psk A B psk]
              [ActionFact.Register A B psk] rfl rfl rfl)
          else none
        else none
      -- Case 2: auto-generate fresh, then registerPsk
      let psk := Term.Fresh ss.freshCounter
      let hfr : IsFresh psk := True.intro
      let ss1 := ss.applyFr psk hfr
      let r := Rule.protocol (MinimalProtocolRule.registerPsk hfr hA hB)
      let fromFresh :=
        if h : ({TamarinFact.Fr psk} : Premise) ≤ ss1.state then
          [ss1.applyRule' r h
            [TamarinFact.Fr psk] [TamarinFact.Psk A B psk]
            [ActionFact.Register A B psk] rfl rfl rfl]
        else []
      fromExisting ++ fromFresh

-- Enumerate coerce: for each KD(x) in state
private def enumerateCoerce {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractKD ss.stateList).filterMap fun x =>
    applySinglePremise ss (TamarinFact.KD x) (TamarinFact.KU x)
      {ActionFact.KU x} (Rule.builtIn BuiltInRule.coerce) [ActionFact.KU x] rfl

-- Enumerate gen_fresh: for each Fr(x) in state
private def enumerateGenFresh {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractFr ss.stateList).filterMap fun x =>
    applySinglePremise ss (TamarinFact.Fr x) (TamarinFact.KU x)
      {ActionFact.KU x} (Rule.builtIn BuiltInRule.gen_fresh) [ActionFact.KU x] rfl

-- Enumerate isend: for each KU(x) in state
private def enumerateIsend {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractKU ss.stateList).filterMap fun x =>
    applySinglePremise ss (TamarinFact.KU x) (TamarinFact.In x)
      {ActionFact.K x} (Rule.builtIn BuiltInRule.isend) [ActionFact.K x] rfl

-- Enumerate irecv: for each Out(x) in state
private def enumerateIrecv {Proto : Protocol} (ss : SearchState Proto)
    : List (SearchState Proto) :=
  (extractOut ss.stateList).filterMap fun x =>
    let P : Premise := {TamarinFact.Out x}
    let r := Rule.builtIn (@BuiltInRule.irecv x)
    if h : P ≤ ss.state then
      some (ss.applyRule' r h
        [TamarinFact.Out x] [TamarinFact.KD x] [] rfl rfl rfl)
    else none

-- ============================================================================
-- Section 6b: ProtocolEnumerator typeclass
-- ============================================================================

class ProtocolEnumerator (Proto : Protocol) where
  -- Tier 1: Protocol rules whose premises include protocol-specific facts
  -- (e.g., revealPsk needs Psk). These advance existing protocol sessions.
  enumerateTier1 : SearchState Proto → SearchConfig → List (SearchState Proto)
  -- Tier 2: Protocol rules that create new instances
  -- (e.g., registerPsk creates Psk from Fr). Deprioritized to avoid
  -- creating many new role instances before completing existing ones.
  enumerateTier2 : SearchState Proto → SearchConfig → List (SearchState Proto)

instance : ProtocolEnumerator MinimalProtocol where
  enumerateTier1 := fun ss _ => enumerateReveal ss
  enumerateTier2 := enumerateRegister

-- Combine all rule enumerations
-- Priority ordering (DFS explores earlier items first):
-- Tier 1 (highest): Protocol rules with protocol-specific premises
--   These advance existing protocol sessions and are highly constrained.
-- Tier 2 (medium): Protocol rules creating new instances
--   These are broadly applicable but create branching; deprioritized
--   to avoid creating many new role instances before completing existing ones.
-- Tier 3 (lowest): Standalone attacker rules
--   These have the largest branching factor. When a protocol rule needs
--   In(x) and Out(x) is available, prefer using applyOutToIn as part of
--   protocol rule enumeration rather than standalone attacker steps.
def enumerateSuccessors {Proto : Protocol} [ProtocolEnumerator Proto]
    (ss : SearchState Proto) (config : SearchConfig)
    : List (SearchState Proto) :=
  -- Tier 1: Protocol rules with protocol-specific premises
  ProtocolEnumerator.enumerateTier1 ss config ++
  -- Tier 2: Protocol rules creating new instances
  ProtocolEnumerator.enumerateTier2 ss config ++
  -- Tier 3: Standalone attacker rules
  enumerateCoerce ss ++
  enumerateGenFresh ss ++
  enumerateIsend ss ++
  enumerateIrecv ss

-- ============================================================================
-- Section 7: DFS Search
-- ============================================================================

def dfs {Proto : Protocol} [ProtocolEnumerator Proto] (config : SearchConfig)
    (goal : SearchState Proto → Option α)
    (ss : SearchState Proto)
    (fuel : Nat)
    (visited : VisitedStates) : Option α × VisitedStates :=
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
        let successors := enumerateSuccessors ss config
        findSomeStateful successors visited fun ss' v =>
          dfs config goal ss' fuel v

-- ============================================================================
-- Section 8: Solver Entry Point
-- ============================================================================

def solve {Proto : Protocol} [ProtocolEnumerator Proto] (config : SearchConfig)
    (goal : SearchState Proto → Option α)
    : Option α :=
  (dfs config goal (SearchState.initial Proto) config.maxDepth []).1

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

