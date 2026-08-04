import TamaleanCore.AcceptedOutputCert
import TamaleanCore.InputKnowledge
import TamaleanCore.OutputGuardCert

/-!
# Checked trigger-to-secrecy certificates

This module is the final protocol-independent bridge for event-triggered
secrecy.  A finite table exhaustively classifies every origin of an open trigger
action.  Each origin supplies one of two checked explanations:

* the protected term has an honestly consumed `Fr` provenance; or
* the trigger consumed an accepted constructor input whose designated key has
  an honestly consumed `Fr` provenance.

The accepted branch combines the generic network-input boundary with the
checked accepted-output analysis.  The direct and accepted-secret branches both
finish in `FreshSecrecy`'s well-founded deduction theorem.  No protocol symbol,
rule name, constructor, or registry position is hard-coded here.

Search and certificate synthesis remain untrusted.  The Boolean checker
rechecks exhaustive action-origin coverage, every premise anchor, every finite
provenance hop, and every accepted-output certificate.
-/

namespace TamaleanCore.TriggerSecrecyCert

open TamaleanCore
open TamaleanCore.ProvenanceCert
open TamaleanCore.DeductionBoundary TamaleanCore.FreshSecrecy

variable {Sig : GProtocolSignature}

/-! ## Valuation-preserving finite fact paths -/

/-- Check a finite path while retaining the value of `tracked`.  The bound at
each hop ensures that fresh metas introduced for hidden producer parameters do
not overwrite any meta used by `tracked`. -/
private def checkTrackedPathFrom (registry : GRuleRegistry Sig)
    (tracked : Sig.GTermPattern) :
    GFactPattern Sig -> List (FactHop Sig) -> GFactPattern Sig -> Bool
  | current, [], terminal => decide (current = terminal)
  | current, hop :: rest, terminal =>
      decide (hop.query = current) &&
        checkFactHop registry hop &&
        decide (metaCeil tracked.metas <= metaCeil hop.query.metas) &&
        checkTrackedPathFrom registry tracked hop.next rest terminal

/-- Executable tracked-path validation. -/
def checkTrackedFactPath (registry : GRuleRegistry Sig)
    (tracked : Sig.GTermPattern) (path : FactPath Sig) : Bool :=
  checkTrackedPathFrom registry tracked path.root path.hops path.terminal

/-- Semantic result of a tracked path. -/
structure ReachedTrackedTerminal (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (upper : Nat)
    (tracked : Sig.GTermPattern) (terminal : GFactPattern Sig)
    (inputValuation : Sig.TermValuation) where
  reachedAt : Nat
  reachedAtLe : reachedAt <= upper
  state : GState Sig
  valuation : Sig.TermValuation
  beforeSteps : GSteps registry initialState (dt.take reachedAt) state
  available : terminal.eval valuation ∈ state
  tracked_eq : tracked.eval valuation = tracked.eval inputValuation

private theorem checkTrackedPathFrom_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (tracked : Sig.GTermPattern) :
    ∀ (hops : List (FactHop Sig)) (current terminal : GFactPattern Sig),
      checkTrackedPathFrom registry tracked current hops terminal = true ->
      ∀ {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation},
        GSteps registry initialState (dt.take upper) state ->
        current.eval qv ∈ state ->
        Nonempty (ReachedTrackedTerminal registry dt upper tracked terminal qv) := by
  intro hops
  induction hops with
  | nil =>
      intro current terminal hcheck upper state qv hprefix havailable
      simp only [checkTrackedPathFrom, decide_eq_true_eq] at hcheck
      subst current
      exact ⟨
        { reachedAt := upper
          reachedAtLe := Nat.le_refl _
          state := state
          valuation := qv
          beforeSteps := hprefix
          available := havailable
          tracked_eq := rfl }⟩
  | cons hop rest ih =>
      intro current terminal hcheck upper state qv hprefix havailable
      simp only [checkTrackedPathFrom, Bool.and_eq_true,
        decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hquery, hhop⟩, hbound⟩, hrest⟩ := hcheck
      subst current
      obtain ⟨followed⟩ :=
        checkFactHop_sound registry hop hhop htr hprefix havailable
      have htracked : tracked.eval followed.valuation = tracked.eval qv :=
        GTermPattern.eval_congr tracked fun id hid =>
          followed.preserves id
            (Nat.lt_of_lt_of_le (metaCeil_gt hid) hbound)
      obtain ⟨reached⟩ := ih hop.next terminal hrest
        followed.beforeSteps followed.available
      exact ⟨
        { reachedAt := reached.reachedAt
          reachedAtLe := Nat.le_trans reached.reachedAtLe
            (Nat.le_of_lt followed.beforeUpper)
          state := reached.state
          valuation := reached.valuation
          beforeSteps := reached.beforeSteps
          available := reached.available
          tracked_eq := reached.tracked_eq.trans htracked }⟩

/-- Main tracked-path interpreter. -/
theorem checkTrackedFactPath_sound (registry : GRuleRegistry Sig)
    (tracked : Sig.GTermPattern) (path : FactPath Sig)
    (hcheck : checkTrackedFactPath registry tracked path = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation}
    (hprefix : GSteps registry initialState (dt.take upper) state)
    (havailable : path.root.eval qv ∈ state) :
    Nonempty (ReachedTrackedTerminal registry dt upper tracked path.terminal qv) :=
  checkTrackedPathFrom_sound registry htr tracked path.hops path.root
    path.terminal hcheck hprefix havailable

/-- Specialization used by accepted-trigger cases: a checked path ending in
`In(carrier)` preserves the carrier's ground value all the way to the terminal
state. -/
theorem checkTrackedFactPathToInput_sound (registry : GRuleRegistry Sig)
    (carrier : Sig.GTermPattern) (path : FactPath Sig)
    (hcheck : checkTrackedFactPath registry carrier path = true)
    (hterminal : path.terminal = .In carrier)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {upper : Nat} {state : GState Sig} {qv : Sig.TermValuation}
    (hprefix : GSteps registry initialState (dt.take upper) state)
    (havailable : path.root.eval qv ∈ state) :
    ∃ reachedAt reachedState,
      reachedAt <= upper ∧
      GSteps registry initialState (dt.take reachedAt) reachedState ∧
      GFact.In (carrier.eval qv) ∈ reachedState := by
  obtain ⟨reached⟩ := checkTrackedFactPath_sound registry carrier path
    hcheck htr hprefix havailable
  have hterminalEval : path.terminal.eval reached.valuation =
      (GFactPattern.In carrier).eval reached.valuation :=
    congrArg (fun terminal : GFactPattern Sig => terminal.eval reached.valuation)
      hterminal
  have hinput : (GFactPattern.In carrier).eval reached.valuation ∈
      reached.state := hterminalEval ▸ reached.available
  simp only [GFactPattern.eval] at hinput
  rw [reached.tracked_eq] at hinput
  exact ⟨reached.reachedAt, reached.state, reached.reachedAtLe,
    reached.beforeSteps, hinput⟩

/-! ## Trigger certificate data -/

/-- A provenance path anchored at one premise of the trigger-emitting rule. -/
structure PremisePath (Sig : GProtocolSignature) where
  premiseIdx : Nat
  path : FactPath Sig
  deriving DecidableEq

/-- Honest freshness rooted at a trigger premise.  The direct form is needed
when the trigger rule itself consumes `Fr`; the path form follows a protocol
state premise to a later checked `Fr` terminal. -/
inductive HonestUse (Sig : GProtocolSignature) where
  | direct (premiseIdx : Nat)
  | path (anchor : PremisePath Sig)
  deriving DecidableEq

/-- Data for a trigger that accepts a protected constructor input.  Patterns
are per-origin and therefore may contain shifted metas representing hidden rule
parameters. -/
structure AcceptedCase (Sig : GProtocolSignature) where
  cipher : Sig.GTermPattern
  key : Sig.GTermPattern
  input : PremisePath Sig
  keyUse : HonestUse Sig
  outputs : AcceptedOutputCert.Cert Sig

/-- Checked semantic explanation of one trigger origin. -/
inductive OriginKind (Sig : GProtocolSignature) where
  | directFresh (secretUse : HonestUse Sig)
  | acceptedCipher (data : AcceptedCase Sig)

/-- One row in the exhaustive trigger-origin table. -/
structure OriginCase (Sig : GProtocolSignature) where
  site : OriginSite
  kind : OriginKind Sig

/-- Exhaustive trigger-origin certificate. -/
structure Cert (Sig : GProtocolSignature) where
  origins : List (OriginCase Sig)

/-! ## Local executable checks -/

private def checkHonestUse (registry : GRuleRegistry Sig)
    (lr : GLawfulProtocolRule Sig) (sigma : Bindings Sig) (off : Nat)
    (tracked : Sig.GTermPattern) : HonestUse Sig -> Bool
  | .direct premiseIdx =>
      match lr.rule.premises[premiseIdx]? with
      | none => false
      | some premise =>
          decide (premise.subst (sigma.toSubstOffset off) = .Fr tracked) &&
            decide (lr ≠ AttackerRules.genFresh Sig)
  | .path anchor =>
      match lr.rule.premises[anchor.premiseIdx]? with
      | none => false
      | some premise =>
          decide (anchor.path.root =
            premise.subst (sigma.toSubstOffset off)) &&
          decide (anchor.path.terminal = .Fr tracked) &&
          checkFactPathToHonestFr registry anchor.path

private def checkInputPath (registry : GRuleRegistry Sig)
    (lr : GLawfulProtocolRule Sig) (sigma : Bindings Sig) (off : Nat)
    (carrier : Sig.GTermPattern) (anchor : PremisePath Sig) : Bool :=
  match lr.rule.premises[anchor.premiseIdx]? with
  | none => false
  | some premise =>
      decide (anchor.path.root = premise.subst (sigma.toSubstOffset off)) &&
        decide (anchor.path.terminal = .In carrier) &&
        checkTrackedFactPath registry carrier anchor.path

/-- Validate one origin row against its exact action source and its instantiated
trigger premises. -/
def checkOriginCase (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (trigger : GActionPattern Sig) (protectedTerm : Sig.GTermPattern)
    (escape : GActionPattern Sig) (entry : OriginCase Sig) : Bool :=
  match registry.rules[entry.site.ruleIdx]? with
  | none => false
  | some lr =>
      match lr.rule.actions[entry.site.itemIdx]? with
      | none => false
      | some source =>
          match matchActionPat source trigger [] with
          | none => false
          | some sigma =>
              let off := metaCeil trigger.metas
              match entry.kind with
              | .directFresh secretUse =>
                  checkHonestUse registry lr sigma off protectedTerm secretUse
              | .acceptedCipher data =>
                  checkInputPath registry lr sigma off data.cipher data.input &&
                    checkHonestUse registry lr sigma off data.key data.keyUse &&
                    AcceptedOutputCert.check registry axioms data.cipher protectedTerm
                      data.key escape data.outputs

/-- Validate exhaustive trigger coverage and every local branch. -/
def check (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (trigger : GActionPattern Sig) (protectedTerm : Sig.GTermPattern)
    (escape : GActionPattern Sig) (cert : Cert Sig) : Bool :=
  decide (metaCeil protectedTerm.metas <= metaCeil trigger.metas) &&
    actionOriginCoverageCheck registry trigger (cert.origins.map (·.site)) &&
    cert.origins.all
      (checkOriginCase registry axioms trigger protectedTerm escape)

/-! ## Soundness of instantiated trigger premises -/

/-- Matching a trigger source and instantiating one of its premises with an
offset substitution recovers that premise's actual ground value in the firing
step. -/
private theorem instantiatedPremise_consumed
    (trigger source : GActionPattern Sig) (sigma : Bindings Sig)
    (hmatch : matchActionPat source trigger [] = some sigma)
    {step : GStep Sig} {lr : GLawfulProtocolRule Sig}
    (hrule : step.lawfulRule = lr)
    (queryValuation : Sig.TermValuation)
    (hsourceEq : source.eval step.valuation =
      trigger.eval queryValuation)
    {premiseIdx : Nat} {premise : GFactPattern Sig}
    (hpremiseAt : lr.rule.premises[premiseIdx]? = some premise) :
    let off := metaCeil trigger.metas
    (premise.subst (sigma.toSubstOffset off)).eval
        (freshVal off queryValuation step.valuation) ∈ step.premise := by
  dsimp only
  let off := metaCeil trigger.metas
  let extended := freshVal off queryValuation step.valuation
  have htriggerFresh : trigger.eval extended =
      trigger.eval queryValuation :=
    GActionPattern.eval_freshVal (off := off) (Nat.le_refl _)
  have hagree := val_agree_of_matchAction hmatch
    (hsourceEq.trans htriggerFresh.symm)
  have hbridge :
      (premise.subst (sigma.toSubstOffset off)).eval extended =
        premise.eval step.valuation :=
    toSubstOffset_eval sigma off queryValuation step.valuation premise
      (fun id _ hsome => hagree id
        (matchActionPat_dom hmatch id hsome))
  rw [hbridge, GStep.mem_premise]
  refine ⟨premise, ?_, rfl⟩
  rw [hrule]
  exact List.mem_iff_getElem.mpr ⟨premiseIdx,
    (List.getElem?_eq_some_iff.mp hpremiseAt).1,
    (List.getElem?_eq_some_iff.mp hpremiseAt).2⟩

/-- A checked trigger-premise freshness explanation yields the semantic honest
fresh use under the extended trigger valuation. -/
private theorem checkHonestUse_sound
    (registry : GRuleRegistry Sig)
    (trigger source : GActionPattern Sig)
    (lr : GLawfulProtocolRule Sig) (sigma : Bindings Sig)
    (hmatch : matchActionPat source trigger [] = some sigma)
    (tracked : Sig.GTermPattern) (cert : HonestUse Sig)
    (hcheck : checkHonestUse registry lr sigma (metaCeil trigger.metas)
      tracked cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {stepAt : Nat} (hstepAt : stepAt < dt.length)
    (hrule : (dt[stepAt]'hstepAt).lawfulRule = lr)
    (queryValuation : Sig.TermValuation)
    (hsourceEq : source.eval (dt[stepAt]'hstepAt).valuation =
      trigger.eval queryValuation)
    {state : GState Sig}
    (hprefix : GSteps registry initialState (dt.take stepAt) state)
    (hpremises : ∀ fact ∈ (dt[stepAt]'hstepAt).premise, fact ∈ state) :
    HonestFreshUse dt
      (tracked.eval (freshVal (metaCeil trigger.metas) queryValuation
        (dt[stepAt]'hstepAt).valuation)) := by
  cases cert with
  | direct premiseIdx =>
      simp only [checkHonestUse] at hcheck
      cases hpremiseAt : lr.rule.premises[premiseIdx]? with
      | none => rw [hpremiseAt] at hcheck; simp at hcheck
      | some premise =>
          rw [hpremiseAt, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨hinstantiated, hnotGenFresh⟩ := hcheck
          have hconsumed := instantiatedPremise_consumed trigger source sigma
            hmatch hrule queryValuation hsourceEq hpremiseAt
          dsimp only at hconsumed
          rw [hinstantiated] at hconsumed
          simp only [GFactPattern.eval] at hconsumed
          refine ⟨stepAt, hstepAt,
            Multiset.mem_filter.mpr ⟨hconsumed, rfl⟩, ?_⟩
          intro heq
          exact (of_decide_eq_true hnotGenFresh) (hrule.symm.trans heq)
  | path anchor =>
      simp only [checkHonestUse] at hcheck
      cases hpremiseAt : lr.rule.premises[anchor.premiseIdx]? with
      | none => rw [hpremiseAt] at hcheck; simp at hcheck
      | some premise =>
          rw [hpremiseAt] at hcheck
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
          obtain ⟨⟨hroot, hterminal⟩, hpath⟩ := hcheck
          have hconsumed := instantiatedPremise_consumed trigger source sigma
            hmatch hrule queryValuation hsourceEq hpremiseAt
          have hrootAvailable : anchor.path.root.eval
              (freshVal (metaCeil trigger.metas) queryValuation
                (dt[stepAt]'hstepAt).valuation) ∈ state := by
            rw [hroot]
            exact hpremises _ hconsumed
          obtain ⟨p, hp, hfr, hnotGen⟩ :=
            checkFactPathToHonestFr_sound registry anchor.path hpath hterminal
              htr hprefix hrootAvailable
          exact ⟨p, hp, hfr, hnotGen⟩

/-- A checked accepted-trigger input path reaches the exact ground carrier under
the extended trigger valuation. -/
private theorem checkInputPath_sound
    (registry : GRuleRegistry Sig)
    (trigger source : GActionPattern Sig)
    (lr : GLawfulProtocolRule Sig) (sigma : Bindings Sig)
    (hmatch : matchActionPat source trigger [] = some sigma)
    (carrier : Sig.GTermPattern) (anchor : PremisePath Sig)
    (hcheck : checkInputPath registry lr sigma (metaCeil trigger.metas)
      carrier anchor = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {stepAt : Nat} (hstepAt : stepAt < dt.length)
    (hrule : (dt[stepAt]'hstepAt).lawfulRule = lr)
    (queryValuation : Sig.TermValuation)
    (hsourceEq : source.eval (dt[stepAt]'hstepAt).valuation =
      trigger.eval queryValuation)
    {state : GState Sig}
    (hprefix : GSteps registry initialState (dt.take stepAt) state)
    (hpremises : ∀ fact ∈ (dt[stepAt]'hstepAt).premise, fact ∈ state) :
    let extended := freshVal (metaCeil trigger.metas) queryValuation
      (dt[stepAt]'hstepAt).valuation
    ∃ reachedAt reachedState,
      reachedAt <= stepAt ∧
      GSteps registry initialState (dt.take reachedAt) reachedState ∧
      GFact.In (carrier.eval extended) ∈ reachedState := by
  dsimp only
  unfold checkInputPath at hcheck
  cases hpremiseAt : lr.rule.premises[anchor.premiseIdx]? with
  | none => rw [hpremiseAt] at hcheck; simp at hcheck
  | some premise =>
      rw [hpremiseAt] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hroot, hterminal⟩, hpath⟩ := hcheck
      have hconsumed := instantiatedPremise_consumed trigger source sigma
        hmatch hrule queryValuation hsourceEq hpremiseAt
      have hrootAvailable : anchor.path.root.eval
          (freshVal (metaCeil trigger.metas) queryValuation
            (dt[stepAt]'hstepAt).valuation) ∈ state := by
        rw [hroot]
        exact hpremises _ hconsumed
      exact checkTrackedFactPathToInput_sound registry carrier anchor.path
        hpath hterminal htr hprefix hrootAvailable

/-! ## Complete trigger-to-secrecy bridge -/

/-- A checked exhaustive trigger table, together with the generic registry and
output checks, turns an observed trigger and reachable construction knowledge
of the protected term into an instance of the open escape action.

This is the semantic API consumed by checker-facing secrecy normalization.  Its
only non-certificate hypotheses are ordinary trace validity, fresh uniqueness,
the observed trigger, and the reachable `KU` fact supplied by the checker
context. -/
theorem trigger_and_KU_implies_actionEscape
    (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (hKD : kdSourceCoverCheck registry axioms = true)
    (hKU : kuSourceCoverCheck registry = true)
    (hPayload : freshPayloadCheck registry = true)
    (hFrFromFresh : registry.frFromFreshB = true)
    (hInput : InputKnowledge.inputSourceCoverCheck registry = true)
    (trigger : GActionPattern Sig) (protectedTerm : Sig.GTermPattern)
    (escape : GActionPattern Sig)
    (outputGuard : OutputGuardCert.PC.Cert Sig)
    (hOutputGuard : OutputGuardCert.PC.check registry axioms escape
      outputGuard = true)
    (cert : Cert Sig)
    (hcert : check registry axioms trigger protectedTerm escape cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique)
    (triggerValuation : Sig.TermValuation) {triggerAt : Nat}
    (htrigger : dt.actionAtIdx (trigger.eval triggerValuation) triggerAt)
    {knowledgeAt : Nat} {knowledgeState : GState Sig}
    (hknowledgePrefix : GSteps registry initialState
      (dt.take knowledgeAt) knowledgeState)
    (hConstructible : GFact.KU (protectedTerm.eval triggerValuation) ∈
      knowledgeState) :
    OutputGuardCert.PC.ActionEscape escape dt := by
  simp only [check, Bool.and_eq_true] at hcert
  obtain ⟨⟨hprotectedBoundB, hcoverage⟩, hcases⟩ := hcert
  have hprotectedBound : metaCeil protectedTerm.metas <=
      metaCeil trigger.metas := of_decide_eq_true hprotectedBoundB
  obtain ⟨hi, hlabel, hruleMem, _hside, triggerState,
      htriggerPrefix, hpremises⟩ := actionAtIdx_origin htr htrigger
  obtain ⟨origin⟩ := actionOriginCoverageCheck_sound registry trigger
    (cert.origins.map (·.site)) hcoverage (dt[triggerAt]'hi) hruleMem
    triggerValuation hlabel
  obtain ⟨entry, hentryMem, hentrySite⟩ := List.mem_map.mp origin.site_mem
  have hentryCheck := List.all_eq_true.mp hcases entry hentryMem
  have hruleAt : registry.rules[entry.site.ruleIdx]? =
      some (dt[triggerAt]'hi).lawfulRule := by
    rw [hentrySite]
    exact origin.ruleAt
  have hsourceAt :
      (dt[triggerAt]'hi).lawfulRule.rule.actions[entry.site.itemIdx]? =
        some origin.source := by
    rw [hentrySite]
    exact origin.sourceAt
  let extended := freshVal (metaCeil trigger.metas) triggerValuation
    (dt[triggerAt]'hi).valuation
  have hprotectedEval : protectedTerm.eval extended =
      protectedTerm.eval triggerValuation :=
    GTermPattern.eval_congr protectedTerm fun id hid =>
      freshVal_lt (Nat.lt_of_lt_of_le (metaCeil_gt hid) hprotectedBound)
  let freshGuard : OutputGuardCertificate registry axioms
      (OutputGuardCert.PC.ActionEscape escape) :=
    OutputGuardCert.PC.ofCheck registry axioms escape outputGuard hOutputGuard
  have finishFresh : ∀ {term : Sig.GTerm}, HonestFreshUse dt term ->
      GFact.KU term ∈ knowledgeState ->
      OutputGuardCert.PC.ActionEscape escape dt := by
    intro term huse htermKU
    exact honestFreshUse_and_KU_implies_escape registry axioms hKD hKU
      hPayload hFrFromFresh (OutputGuardCert.PC.ActionEscape escape)
      freshGuard htr hfu knowledgeAt knowledgeState hknowledgePrefix
      huse htermKU
  cases hkind : entry.kind with
  | directFresh secretUse =>
      simp only [checkOriginCase, hruleAt, hsourceAt, origin.matched,
        hkind] at hentryCheck
      have huseExtended := checkHonestUse_sound registry trigger origin.source
        (dt[triggerAt]'hi).lawfulRule origin.bindings origin.matched
        protectedTerm secretUse hentryCheck htr hi rfl triggerValuation
        origin.source_eq htriggerPrefix hpremises
      have huse : HonestFreshUse dt
          (protectedTerm.eval triggerValuation) := by
        rw [← hprotectedEval]
        exact huseExtended
      exact finishFresh huse hConstructible
  | acceptedCipher data =>
      simp only [checkOriginCase, hruleAt, hsourceAt, origin.matched,
        hkind, Bool.and_eq_true] at hentryCheck
      obtain ⟨⟨hinputCheck, hkeyCheck⟩, hacceptedOutputs⟩ := hentryCheck
      have hkeyUse := checkHonestUse_sound registry trigger origin.source
        (dt[triggerAt]'hi).lawfulRule origin.bindings origin.matched
        data.key data.keyUse hkeyCheck htr hi rfl triggerValuation
        origin.source_eq htriggerPrefix hpremises
      obtain ⟨inputAt, inputState, _hinputLe, hinputPrefix, hinput⟩ :=
        checkInputPath_sound registry trigger origin.source
          (dt[triggerAt]'hi).lawfulRule origin.bindings origin.matched
          data.cipher data.input hinputCheck htr hi rfl triggerValuation
          origin.source_eq htriggerPrefix hpremises
      obtain ⟨_sendAt, _hsend, cipherState, _hsendBefore, _hisend,
          cipherPrefix, hcipherKU, _hKcipher⟩ :=
        InputKnowledge.input_origin_constructible registry hInput htr
          hinputPrefix hinput
      have haccepted : AcceptedOutputCert.AcceptedWithGuard data.cipher
          protectedTerm data.key dt (data.cipher.eval extended)
          (protectedTerm.eval extended) :=
        ⟨extended, rfl, rfl, hkeyUse⟩
      have hconstructorCheck : ConstructorGuard.check data.cipher data.key
          data.outputs.constructorGuard = true := by
        have houtputs := hacceptedOutputs
        simp only [AcceptedOutputCert.check, Bool.and_eq_true] at houtputs
        exact houtputs.1.1
      have hconstructed : AcceptedCipher.ConstructedTerm
          (data.cipher.eval extended) :=
        ConstructorGuard.constructedTerm data.cipher data.key
          data.outputs.constructorGuard hconstructorCheck extended
      let acceptedAnalysis := AcceptedOutputCert.analysisCertificate registry
        axioms data.cipher protectedTerm data.key escape data.outputs
          hacceptedOutputs
      have acceptedFreshGuard : OutputGuardCertificate registry axioms
          (AcceptedOutputCert.Escape escape) := by
        simpa [OutputGuardCert.PC.ActionEscape,
          AcceptedOutputCert.Escape] using freshGuard
      rcases AcceptedCipher.acceptedCipher_KU_implies_escape_or_secretFresh
          registry axioms hKD hKU hPayload hFrFromFresh
          (AcceptedOutputCert.Escape escape) acceptedFreshGuard
          (AcceptedOutputCert.AcceptedWithGuard data.cipher protectedTerm
            data.key) acceptedAnalysis htr hfu cipherPrefix haccepted
          hconstructed hcipherKU with hescape | hsecretUseExtended
      · simpa [OutputGuardCert.PC.ActionEscape,
          AcceptedOutputCert.Escape] using hescape
      · have hsecretUse : HonestFreshUse dt
            (protectedTerm.eval triggerValuation) := by
          rw [← hprotectedEval]
          exact hsecretUseExtended
        exact finishFresh hsecretUse hConstructible

end TamaleanCore.TriggerSecrecyCert
