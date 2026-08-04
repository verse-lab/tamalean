import TamaleanCore.Clash
import TamaleanCore.Constraint
import TamaleanCore.Attacker
import TamaleanCore.MatchDom
import TamaleanCore.Origination
import TamaleanCore.Unify
import TamaleanCore.ValuationsBridge

/-!
# Checked finite provenance certificates

This module is the protocol-independent part of source preprocessing for finite
protocol-state ancestry.  Search is free to enumerate origins and propose a
linear path.  The checker independently verifies that every non-clashing origin
of each queried fact is the single named origin, redoes the projection match,
and checks the selected producer premise.  The soundness interpreter then
follows actual trace origins to an earlier reachable `Fr` or `In` fact.

The restriction to a *single* origin at each hop is deliberate.  It precisely
covers deterministic protocol-state lineages such as
`St -> Setup -> Psk -> Fr`.  A later tree certificate can replace the singleton
site by one child per covered origin without changing the local hop theorem.
-/

namespace TamaleanCore.ProvenanceCert

open TamaleanCore

variable {Sig : GProtocolSignature}

/-- A position in the registry and in a rule's conclusions/actions. -/
structure OriginSite where
  ruleIdx : Nat
  itemIdx : Nat
  deriving DecidableEq, Repr

/-- One indexed, successfully matched fact origin. -/
structure IndexedFactOrigin (Sig : GProtocolSignature) where
  site : OriginSite
  source : GFactPattern Sig
  bindings : Bindings Sig

/-- One indexed, successfully matched action origin. -/
structure IndexedActionOrigin (Sig : GProtocolSignature) where
  site : OriginSite
  source : GActionPattern Sig
  bindings : Bindings Sig

/-- Exhaustively enumerate projection-matchable fact origins. -/
def indexedFactOrigins (registry : GRuleRegistry Sig) (query : GFactPattern Sig) :
    List (IndexedFactOrigin Sig) :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.conclusions.length).filterMap fun ci =>
          match lr.rule.conclusions[ci]? with
          | none => none
          | some source =>
              (matchFactPat source query []).map fun sigma =>
                { site := ⟨ri, ci⟩, source := source, bindings := sigma }

/-- Exhaustively enumerate projection-matchable action origins. -/
def indexedActionOrigins (registry : GRuleRegistry Sig) (query : GActionPattern Sig) :
    List (IndexedActionOrigin Sig) :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.actions.length).filterMap fun ai =>
          match lr.rule.actions[ai]? with
          | none => none
          | some source =>
              (matchActionPat source query []).map fun sigma =>
                { site := ⟨ri, ai⟩, source := source, bindings := sigma }

private def factSiteMatches (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) (site : OriginSite) : Bool :=
  match registry.rules[site.ruleIdx]? with
  | none => false
  | some lr =>
      match lr.rule.conclusions[site.itemIdx]? with
      | none => false
      | some source => (matchFactPat source query []).isSome

private def actionSiteMatches (registry : GRuleRegistry Sig)
    (query : GActionPattern Sig) (site : OriginSite) : Bool :=
  match registry.rules[site.ruleIdx]? with
  | none => false
  | some lr =>
      match lr.rule.actions[site.itemIdx]? with
      | none => false
      | some source => (matchActionPat source query []).isSome

/-- Check an exhaustive list of fact-origin sites.  Every listed site must
match, and every registry conclusion must either clash or match and be listed.
The explicit matcher check rejects the known projection-matcher gap rather than
silently treating it as a covered branch. -/
def factOriginCoverageCheck (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) (sites : List OriginSite) : Bool :=
  sites.all (factSiteMatches registry query) &&
    (List.range registry.rules.length).all fun ri =>
      match registry.rules[ri]? with
      | none => true
      | some lr =>
          (List.range lr.rule.conclusions.length).all fun ci =>
            match lr.rule.conclusions[ci]? with
            | none => true
            | some source =>
                source.clash query ||
                  ((matchFactPat source query []).isSome && decide (⟨ri, ci⟩ ∈ sites))

/-- Action-origin counterpart of `factOriginCoverageCheck`. -/
def actionOriginCoverageCheck (registry : GRuleRegistry Sig)
    (query : GActionPattern Sig) (sites : List OriginSite) : Bool :=
  sites.all (actionSiteMatches registry query) &&
    (List.range registry.rules.length).all fun ri =>
      match registry.rules[ri]? with
      | none => true
      | some lr =>
          (List.range lr.rule.actions.length).all fun ai =>
            match lr.rule.actions[ai]? with
            | none => true
            | some source =>
                source.clash query ||
                  ((matchActionPat source query []).isSome && decide (⟨ri, ai⟩ ∈ sites))

/-- Semantic witness selected by a successful fact-origin coverage check. -/
structure GroundFactOrigin (registry : GRuleRegistry Sig)
    (step : GStep Sig) (query : GFactPattern Sig) (qv : Sig.TermValuation)
    (sites : List OriginSite) where
  site : OriginSite
  site_mem : site ∈ sites
  source : GFactPattern Sig
  bindings : Bindings Sig
  ruleAt : registry.rules[site.ruleIdx]? = some step.lawfulRule
  sourceAt : step.lawfulRule.rule.conclusions[site.itemIdx]? = some source
  matched : matchFactPat source query [] = some bindings
  source_eq : source.eval step.valuation = query.eval qv

/-- Exhaustive origin coverage is semantically complete for a ground fact
concluded by a registered step. -/
theorem factOriginCoverageCheck_sound (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) (sites : List OriginSite)
    (hcheck : factOriginCoverageCheck registry query sites = true)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (qv : Sig.TermValuation) (hconclusion : query.eval qv ∈ step.conclusion) :
    Nonempty (GroundFactOrigin registry step query qv sites) := by
  rw [factOriginCoverageCheck, Bool.and_eq_true] at hcheck
  obtain ⟨_hvalid, hcoverage⟩ := hcheck
  rw [GStep.mem_conclusion] at hconclusion
  obtain ⟨source, hsourceMem, hsourceEq⟩ := hconclusion
  obtain ⟨ri, hri, hrieq⟩ := List.mem_iff_getElem.mp hrule
  obtain ⟨ci, hci, hcieq⟩ := List.mem_iff_getElem.mp hsourceMem
  have hriCoverage :=
    (List.all_eq_true.mp hcoverage) ri (List.mem_range.mpr hri)
  simp only [List.getElem?_eq_getElem hri, hrieq] at hriCoverage
  have hciCoverage :=
    (List.all_eq_true.mp hriCoverage) ci (List.mem_range.mpr hci)
  simp only [List.getElem?_eq_getElem hci, hcieq] at hciCoverage
  rw [Bool.or_eq_true] at hciCoverage
  rcases hciCoverage with hclash | hrest
  · exact (GFactPattern.clash_sound hclash step.valuation qv hsourceEq).elim
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hrest
    obtain ⟨hmatchSome, hsiteMem⟩ := hrest
    cases hmatch : matchFactPat source query [] with
    | none => simp [hmatch] at hmatchSome
    | some sigma =>
        refine ⟨
          { site := ⟨ri, ci⟩
            site_mem := hsiteMem
            source := source
            bindings := sigma
            ruleAt := ?_
            sourceAt := ?_
            matched := hmatch
            source_eq := hsourceEq }⟩
        · simp [List.getElem?_eq_getElem hri, hrieq]
        · simp [List.getElem?_eq_getElem hci, hcieq]

/-- Semantic witness selected by a successful action-origin coverage check. -/
structure GroundActionOrigin (registry : GRuleRegistry Sig)
    (step : GStep Sig) (query : GActionPattern Sig) (qv : Sig.TermValuation)
    (sites : List OriginSite) where
  site : OriginSite
  site_mem : site ∈ sites
  source : GActionPattern Sig
  bindings : Bindings Sig
  ruleAt : registry.rules[site.ruleIdx]? = some step.lawfulRule
  sourceAt : step.lawfulRule.rule.actions[site.itemIdx]? = some source
  matched : matchActionPat source query [] = some bindings
  source_eq : source.eval step.valuation = query.eval qv

/-- Exhaustive action-origin coverage is semantically complete for a ground
action emitted by a registered step. -/
theorem actionOriginCoverageCheck_sound (registry : GRuleRegistry Sig)
    (query : GActionPattern Sig) (sites : List OriginSite)
    (hcheck : actionOriginCoverageCheck registry query sites = true)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (qv : Sig.TermValuation) (hlabel : query.eval qv ∈ step.label) :
    Nonempty (GroundActionOrigin registry step query qv sites) := by
  rw [actionOriginCoverageCheck, Bool.and_eq_true] at hcheck
  obtain ⟨_hvalid, hcoverage⟩ := hcheck
  rw [GStep.mem_label] at hlabel
  obtain ⟨source, hsourceMem, hsourceEq⟩ := hlabel
  obtain ⟨ri, hri, hrieq⟩ := List.mem_iff_getElem.mp hrule
  obtain ⟨ai, hai, haieq⟩ := List.mem_iff_getElem.mp hsourceMem
  have hriCoverage :=
    (List.all_eq_true.mp hcoverage) ri (List.mem_range.mpr hri)
  simp only [List.getElem?_eq_getElem hri, hrieq] at hriCoverage
  have haiCoverage :=
    (List.all_eq_true.mp hriCoverage) ai (List.mem_range.mpr hai)
  simp only [List.getElem?_eq_getElem hai, haieq] at haiCoverage
  rw [Bool.or_eq_true] at haiCoverage
  rcases haiCoverage with hclash | hrest
  · exact (GActionPattern.clash_sound hclash step.valuation qv hsourceEq).elim
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hrest
    obtain ⟨hmatchSome, hsiteMem⟩ := hrest
    cases hmatch : matchActionPat source query [] with
    | none => simp [hmatch] at hmatchSome
    | some sigma =>
        refine ⟨
          { site := ⟨ri, ai⟩
            site_mem := hsiteMem
            source := source
            bindings := sigma
            ruleAt := ?_
            sourceAt := ?_
            matched := hmatch
            source_eq := hsourceEq }⟩
        · simp [List.getElem?_eq_getElem hri, hrieq]
        · simp [List.getElem?_eq_getElem hai, haieq]

/-- One deterministic provenance hop.  `next` is the selected producer premise
after substituting matched query parameters and shifting hidden parameters. -/
structure FactHop (Sig : GProtocolSignature) where
  query : GFactPattern Sig
  producer : OriginSite
  premiseIdx : Nat
  next : GFactPattern Sig
  deriving DecidableEq

/-- Check one hop.  Singleton coverage makes the named producer the only
possible origin; the source matcher and selected premise are rederived. -/
def checkFactHop (registry : GRuleRegistry Sig) (hop : FactHop Sig) : Bool :=
  factOriginCoverageCheck registry hop.query [hop.producer] &&
    match registry.rules[hop.producer.ruleIdx]? with
    | none => false
    | some lr =>
        match lr.rule.conclusions[hop.producer.itemIdx]? with
        | none => false
        | some source =>
            match matchFactPat source hop.query [] with
            | none => false
            | some sigma =>
                match lr.rule.premises[hop.premiseIdx]? with
                | none => false
                | some premise =>
                    decide
                      (hop.next = premise.subst
                        (sigma.toSubstOffset (metaCeil hop.query.metas)))

/-- Result of semantically following one checked hop. -/
structure FollowedHop (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (upper : Nat) (hop : FactHop Sig) (inputValuation : Sig.TermValuation) where
  stepAt : Nat
  stepAtLt : stepAt < dt.length
  beforeUpper : stepAt < upper
  state : GState Sig
  valuation : Sig.TermValuation
  beforeSteps : GSteps registry initialState (dt.take stepAt) state
  ruleAt : registry.rules[hop.producer.ruleIdx]? =
    some (dt[stepAt]'stepAtLt).lawfulRule
  consumed : hop.next.eval valuation ∈ (dt[stepAt]'stepAtLt).premise
  available : hop.next.eval valuation ∈ state
  preserves : ∀ id : TermMetaId, id.val < metaCeil hop.query.metas →
    valuation id = inputValuation id

/-- A checked hop follows the actual producer and makes the selected premise
available in its strict prefix.  Hidden producer parameters are represented by
fresh pattern metas and interpreted through `freshVal`. -/
theorem checkFactHop_sound (registry : GRuleRegistry Sig) (hop : FactHop Sig)
    (hcheck : checkFactHop registry hop = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation}
    (hprefix : GSteps registry initialState (dt.take upper) state)
    (havailable : hop.query.eval qv ∈ state) :
    Nonempty (FollowedHop registry dt upper hop qv) := by
  rw [checkFactHop, Bool.and_eq_true] at hcheck
  obtain ⟨hcoverage, hlocal⟩ := hcheck
  obtain ⟨p, hp, hpu, hconclusion, hrule, _hside⟩ :=
    fact_origin hprefix havailable
  obtain ⟨origin⟩ := factOriginCoverageCheck_sound registry hop.query
    [hop.producer] hcoverage (dt[p]'hp) hrule qv hconclusion
  have hsite : origin.site = hop.producer := by
    simpa using origin.site_mem
  have horiginRuleAt := origin.ruleAt
  rw [hsite] at horiginRuleAt
  simp only [horiginRuleAt] at hlocal
  have horiginSourceAt := origin.sourceAt
  rw [hsite] at horiginSourceAt
  cases hsourceAt : (dt[p]'hp).lawfulRule.rule.conclusions[hop.producer.itemIdx]? with
  | none => rw [hsourceAt] at horiginSourceAt; simp at horiginSourceAt
  | some source =>
      have hsource : source = origin.source := by
        rw [hsourceAt] at horiginSourceAt
        exact Option.some.inj horiginSourceAt
      subst source
      simp only [horiginSourceAt, origin.matched] at hlocal
      cases hpremiseAt : (dt[p]'hp).lawfulRule.rule.premises[hop.premiseIdx]? with
      | none => rw [hpremiseAt] at hlocal; simp at hlocal
      | some premise =>
          rw [hpremiseAt, decide_eq_true_eq] at hlocal
          have hnext : hop.next = premise.subst
              (origin.bindings.toSubstOffset (metaCeil hop.query.metas)) := hlocal
          obtain ⟨_final, hsteps⟩ := htr
          obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
          have hpremiseMem : premise.eval (dt[p]'hp).valuation ∈ (dt[p]'hp).premise := by
            rw [GStep.mem_premise]
            refine ⟨premise, ?_, rfl⟩
            exact List.mem_iff_getElem.mpr ⟨hop.premiseIdx,
              (List.getElem?_eq_some_iff.mp hpremiseAt).1,
              (List.getElem?_eq_some_iff.mp hpremiseAt).2⟩
          let qv' := freshVal (metaCeil hop.query.metas) qv (dt[p]'hp).valuation
          have hqueryFresh : hop.query.eval qv' = hop.query.eval qv :=
            GFactPattern.eval_freshVal (Nat.le_refl _)
          have hagree := val_agree_of_matchFact origin.matched (by
            rw [origin.source_eq, hqueryFresh])
          have hbridge : hop.next.eval qv' = premise.eval (dt[p]'hp).valuation := by
            rw [hnext]
            exact toSubstOffset_eval origin.bindings (metaCeil hop.query.metas)
              qv (dt[p]'hp).valuation premise
              (fun id _ hsome => hagree id (matchFactPat_dom origin.matched id hsome))
          refine ⟨
            { stepAt := p
              stepAtLt := hp
              beforeUpper := hpu
              state := state0
              valuation := qv'
              beforeSteps := hpre0
              ruleAt := horiginRuleAt
              consumed := ?_
              available := ?_
              preserves := ?_ }⟩
          · rw [hbridge]
            exact hpremiseMem
          · rw [hbridge]
            exact htransition.premise_avail _ hpremiseMem
          · intro id hid
            exact freshVal_lt hid

/-- A finite deterministic ancestry certificate. -/
structure FactPath (Sig : GProtocolSignature) where
  root : GFactPattern Sig
  hops : List (FactHop Sig)
  terminal : GFactPattern Sig
  deriving DecidableEq

/-- Only terminal facts useful to the first secrecy preprocessing phase are
accepted. -/
def terminalFact : GFactPattern Sig -> Bool
  | .Fr _ | .In _ => true
  | _ => false

private def checkPathFrom (registry : GRuleRegistry Sig) :
    GFactPattern Sig -> List (FactHop Sig) -> GFactPattern Sig -> Bool
  | current, [], terminal => decide (current = terminal) && terminalFact terminal
  | current, hop :: rest, terminal =>
      decide (hop.query = current) && checkFactHop registry hop &&
        checkPathFrom registry hop.next rest terminal

/-- Check the whole finite path. -/
def checkFactPath (registry : GRuleRegistry Sig) (path : FactPath Sig) : Bool :=
  checkPathFrom registry path.root path.hops path.terminal

/-- Semantic result of interpreting a checked path.  The terminal ground `Fr`
or `In` fact is available in a trace prefix no later than the starting prefix. -/
structure ReachedTerminal (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (upper : Nat) (terminal : GFactPattern Sig) where
  reachedAt : Nat
  reachedAtLe : reachedAt ≤ upper
  state : GState Sig
  valuation : Sig.TermValuation
  beforeSteps : GSteps registry initialState (dt.take reachedAt) state
  available : terminal.eval valuation ∈ state
  isTerminal : terminalFact terminal = true

private theorem checkPathFrom_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (hops : List (FactHop Sig)) (current terminal : GFactPattern Sig),
      checkPathFrom registry current hops terminal = true ->
      ∀ {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation},
        GSteps registry initialState (dt.take upper) state ->
        current.eval qv ∈ state ->
        Nonempty (ReachedTerminal registry dt upper terminal) := by
  intro hops
  induction hops with
  | nil =>
      intro current terminal hcheck upper state qv hprefix havailable
      simp only [checkPathFrom, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨rfl, hterminal⟩ := hcheck
      exact ⟨
        { reachedAt := upper
          reachedAtLe := Nat.le_refl _
          state := state
          valuation := qv
          beforeSteps := hprefix
          available := havailable
          isTerminal := hterminal }⟩
  | cons hop rest ih =>
      intro current terminal hcheck upper state qv hprefix havailable
      simp only [checkPathFrom, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hquery, hhop⟩, hrest⟩ := hcheck
      subst hquery
      obtain ⟨followed⟩ := checkFactHop_sound registry hop hhop htr hprefix havailable
      obtain ⟨reached⟩ := ih hop.next terminal hrest followed.beforeSteps followed.available
      exact ⟨
        { reachedAt := reached.reachedAt
          reachedAtLe := Nat.le_trans reached.reachedAtLe (Nat.le_of_lt followed.beforeUpper)
          state := reached.state
          valuation := reached.valuation
          beforeSteps := reached.beforeSteps
          available := reached.available
          isTerminal := reached.isTerminal }⟩

/-- Main interpreter theorem: a kernel-checked finite provenance path carries
every reachable ground root instance to a reachable ground terminal `Fr`/`In`
instance. -/
theorem checkFactPath_sound (registry : GRuleRegistry Sig) (path : FactPath Sig)
    (hcheck : checkFactPath registry path = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation}
    (hprefix : GSteps registry initialState (dt.take upper) state)
    (havailable : path.root.eval qv ∈ state) :
    Nonempty (ReachedTerminal registry dt upper path.terminal) :=
  checkPathFrom_sound registry htr path.hops path.root path.terminal hcheck
    hprefix havailable

/-! ## Honest freshness at the terminal consumer -/

/-- The last hop must be performed by a rule other than the attacker's own
`genFresh`.  This is kept separate from the ordinary path checker because an
`In` terminal does not need the condition. -/
private def finalHonestConsumerCheck (registry : GRuleRegistry Sig) :
    List (FactHop Sig) -> Bool
  | [] => false
  | hop :: [] =>
      match registry.rules[hop.producer.ruleIdx]? with
      | none => false
      | some lr => decide (lr ≠ AttackerRules.genFresh Sig)
  | _ :: next :: rest => finalHonestConsumerCheck registry (next :: rest)

/-- Every fresh offset crossed by the path lies above the tracked term's metas,
so extending the valuation for hidden producer parameters preserves the tracked
ground value. -/
private def trackingBounds (tracked : Sig.GTermPattern) :
    List (FactHop Sig) -> Bool
  | [] => true
  | hop :: rest =>
      decide (metaCeil tracked.metas ≤ metaCeil hop.query.metas) &&
        trackingBounds tracked rest

/-- A path ending in `Fr` whose final consumer is not `genFresh`. -/
def checkFactPathToHonestFr (registry : GRuleRegistry Sig)
    (path : FactPath Sig) : Bool :=
  checkFactPath registry path &&
    match path.terminal with
    | .Fr n =>
        finalHonestConsumerCheck registry path.hops &&
          trackingBounds n path.hops
    | _ => false

private theorem checkPathFrom_toHonestFr_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (n : Sig.GTermPattern) :
    ∀ (hops : List (FactHop Sig)) (current : GFactPattern Sig),
      checkPathFrom registry current hops (.Fr n) = true ->
      finalHonestConsumerCheck registry hops = true ->
      trackingBounds n hops = true ->
      ∀ {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation},
        GSteps registry initialState (dt.take upper) state ->
        current.eval qv ∈ state ->
        ∃ (p : Nat) (hp : p < dt.length),
          GFact.Fr (n.eval qv) ∈ filterLinear (dt[p]'hp).premise ∧
            (dt[p]'hp).lawfulRule ≠ AttackerRules.genFresh Sig := by
  intro hops
  induction hops with
  | nil =>
      intro current _hpath hfinal _htracking
      simp [finalHonestConsumerCheck] at hfinal
  | cons hop rest ih =>
      intro current hpath hfinal htracking upper state qv hprefix havailable
      simp only [checkPathFrom, Bool.and_eq_true, decide_eq_true_eq] at hpath
      obtain ⟨⟨hquery, hhop⟩, hrestPath⟩ := hpath
      simp only [trackingBounds, Bool.and_eq_true, decide_eq_true_eq] at htracking
      obtain ⟨hbound, hrestTracking⟩ := htracking
      subst current
      obtain ⟨followed⟩ :=
        checkFactHop_sound registry hop hhop htr hprefix havailable
      have htracked : n.eval followed.valuation = n.eval qv :=
        GTermPattern.eval_congr n fun id hid =>
          followed.preserves id
            (Nat.lt_of_lt_of_le (metaCeil_gt hid) hbound)
      cases rest with
      | nil =>
          simp only [checkPathFrom, Bool.and_eq_true, decide_eq_true_eq] at hrestPath
          obtain ⟨hnext, _hterminal⟩ := hrestPath
          simp only [finalHonestConsumerCheck] at hfinal
          cases hruleLookup : registry.rules[hop.producer.ruleIdx]? with
          | none => rw [hruleLookup] at hfinal; simp at hfinal
          | some lr =>
              rw [hruleLookup, decide_eq_true_eq] at hfinal
              have hlr : lr = (dt[followed.stepAt]'followed.stepAtLt).lawfulRule :=
                Option.some.inj (hruleLookup.symm.trans followed.ruleAt)
              have hnotGen :
                  (dt[followed.stepAt]'followed.stepAtLt).lawfulRule ≠
                    AttackerRules.genFresh Sig := by
                intro heq
                exact hfinal (hlr.trans heq)
              refine ⟨followed.stepAt, followed.stepAtLt, ?_, hnotGen⟩
              have hraw : GFact.Fr (n.eval followed.valuation) ∈
                  (dt[followed.stepAt]'followed.stepAtLt).premise := by
                have hconsumed := followed.consumed
                rw [hnext] at hconsumed
                exact hconsumed
              rw [← htracked]
              exact Multiset.mem_filter.mpr ⟨hraw, rfl⟩
      | cons next rest =>
          simp only [finalHonestConsumerCheck] at hfinal
          obtain ⟨p, hp, hcons, hnotGen⟩ := ih hop.next hrestPath hfinal
            hrestTracking followed.beforeSteps followed.available
          refine ⟨p, hp, ?_, hnotGen⟩
          rw [← htracked]
          exact hcons

/-- A checked finite lineage to `Fr(n)` yields exactly the semantic object used
by generic fresh secrecy: some non-`genFresh` step consumed the ground freshness
resource in its linear premise.  The final consumer step is retained by the
certificate interpreter; merely observing a reachable `Fr` is not enough. -/
theorem checkFactPathToHonestFr_sound (registry : GRuleRegistry Sig)
    (path : FactPath Sig) (hcheck : checkFactPathToHonestFr registry path = true)
    {n : Sig.GTermPattern} (hterminal : path.terminal = .Fr n)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation}
    (hprefix : GSteps registry initialState (dt.take upper) state)
    (havailable : path.root.eval qv ∈ state) :
    ∃ (p : Nat) (hp : p < dt.length),
      GFact.Fr (n.eval qv) ∈ filterLinear (dt[p]'hp).premise ∧
        (dt[p]'hp).lawfulRule ≠ AttackerRules.genFresh Sig := by
  rw [checkFactPathToHonestFr, Bool.and_eq_true] at hcheck
  obtain ⟨hpath, hrest⟩ := hcheck
  rw [hterminal, Bool.and_eq_true] at hrest
  obtain ⟨hfinal, htracking⟩ := hrest
  rw [checkFactPath, hterminal] at hpath
  exact checkPathFrom_toHonestFr_sound registry htr n path.hops path.root
    hpath hfinal htracking hprefix havailable

end TamaleanCore.ProvenanceCert
