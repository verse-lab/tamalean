import TamaleanCore.AcceptedCipher
import TamaleanCore.ConstructorGuard
import TamaleanCore.ExtractionProtection
import TamaleanCore.OutputGuardCert
import TamaleanCore.ProvenanceCert

/-!
# Checked accepted-cipher output analysis

This module turns a finite classification of every protocol `Out` conclusion
into the two callbacks required by `AcceptedCipher.AnalysisCertificate`.

The checker is deliberately exhaustive.  Each output site is either:

* **disclosed**: the same rule emits an instance of the open escape action; or
* **protected**: a checked `ExtractionProtection` certificate identifies the
  outer guard, a checked premise ancestry proves that guard was consumed as an
  honest `Fr`, and the reflexive extraction case is either an exact replay with
  checked secret freshness or is ruled out by structural clash.

All searches producing this table are untrusted.  The Boolean checker repeats
registry lookups, matching, extraction coverage, and provenance validation.
-/

namespace TamaleanCore.AcceptedOutputCert

open TamaleanCore
open TamaleanCore.DeductionBoundary TamaleanCore.FreshSecrecy
open TamaleanCore.ProvenanceCert

variable {Sig : GProtocolSignature}

/-- The semantic escape denoted by an open action pattern.  Both output
certificate layers use this single representation. -/
abbrev Escape (escape : GActionPattern Sig) (dt : GDetailedTrace Sig) : Prop :=
  OutputGuardCert.PC.ActionEscape escape dt

/-- Accepted messages share one pattern valuation.  The accepted constructor
guard's honest use is retained for the immediate `kuApply` callback. -/
def AcceptedWithGuard
    (acceptedCipher acceptedSecret acceptedKey : Sig.GTermPattern)
    (dt : GDetailedTrace Sig) (cipher secret : Sig.GTerm) : Prop :=
  ∃ valuation : Sig.TermValuation,
    cipher = acceptedCipher.eval valuation ∧
    secret = acceptedSecret.eval valuation ∧
    HonestFreshUse dt (acceptedKey.eval valuation)

/-- Provenance of a tracked term from one premise of the output-producing
rule.  The direct case covers a rule that itself consumes `Fr(tracked)`; the
path case follows an available state premise to an honest `Fr` consumer. -/
inductive HonestUseCert (Sig : GProtocolSignature) where
  | direct (premiseIdx : Nat)
  | path (premiseIdx : Nat) (ancestry : FactPath Sig)

/-- Check premise-anchored honest freshness. -/
def checkHonestUse (registry : GRuleRegistry Sig) (ruleIdx : Nat)
    (tracked : Sig.GTermPattern) : HonestUseCert Sig -> Bool
  | .direct premiseIdx =>
      match registry.rules[ruleIdx]? with
      | none => false
      | some lr =>
          decide (lr ≠ AttackerRules.genFresh Sig) &&
            decide (lr.rule.premises[premiseIdx]? = some (.Fr tracked))
  | .path premiseIdx ancestry =>
      match registry.rules[ruleIdx]? with
      | none => false
      | some lr =>
          decide (lr.rule.premises[premiseIdx]? = some ancestry.root) &&
            decide (ancestry.terminal = .Fr tracked) &&
            checkFactPathToHonestFr registry ancestry

/-- Reflexive extraction handling for a protected output. -/
inductive ReplayCase (Sig : GProtocolSignature) where
  /-- The output is an exact accepted-cipher replay. `secretAtOutput` is the
  rule-local representation of the accepted secret. -/
  | replay (secretAtOutput : Sig.GTermPattern) (secretUse : HonestUseCert Sig)
  /-- The output pattern can never equal the accepted cipher. -/
  | clash

/-- Data attached to a protected output site. -/
structure ProtectedCase (Sig : GProtocolSignature) where
  guard : Sig.GTermPattern
  extraction : ExtractionProtection.Cert Sig
  guardUse : HonestUseCert Sig
  replay : ReplayCase Sig

/-- Classification of one output conclusion. -/
inductive OutputKind (Sig : GProtocolSignature) where
  | disclosed (escapeActionIdx : Nat)
  | guarded (data : ProtectedCase Sig)

structure OutputCase (Sig : GProtocolSignature) where
  site : OriginSite
  kind : OutputKind Sig

abbrev OutputTable (Sig : GProtocolSignature) := List (OutputCase Sig)

def OutputCase.covers (site : OriginSite) (entry : OutputCase Sig) : Bool :=
  decide (entry.site = site)

/-- Check that a rule action is an instance of the open escape schema. -/
private def disclosedCheck (lr : GLawfulProtocolRule Sig)
    (escape : GActionPattern Sig) (actionIdx : Nat) : Bool :=
  match lr.rule.actions[actionIdx]? with
  | none => false
  | some action => (matchActionPat escape action []).isSome

private def replayCheck (registry : GRuleRegistry Sig) (ruleIdx : Nat)
    (carrier acceptedCipher acceptedSecret : Sig.GTermPattern) :
    ReplayCase Sig -> Bool
  | .clash => carrier.clash acceptedCipher
  | .replay secretAtOutput secretUse =>
      match matchTermPat carrier acceptedCipher [] with
      | none => false
      | some sigma =>
          secretAtOutput.metas.all
              (fun id => decide (id ∈ carrier.metas)) &&
            decide (secretAtOutput.subst sigma.toSubst = acceptedSecret) &&
            checkHonestUse registry ruleIdx secretAtOutput secretUse

private def protectedCheck (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ruleIdx : Nat) (carrier acceptedCipher acceptedSecret : Sig.GTermPattern)
    (data : ProtectedCase Sig) : Bool :=
  ExtractionProtection.check axioms carrier data.guard data.extraction &&
    checkHonestUse registry ruleIdx data.guard data.guardUse &&
    replayCheck registry ruleIdx carrier acceptedCipher acceptedSecret data.replay

/-- Validate one table row against its exact registry output site. -/
def checkOutputCase (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (acceptedCipher acceptedSecret : Sig.GTermPattern)
    (escape : GActionPattern Sig) (entry : OutputCase Sig) : Bool :=
  match registry.rules[entry.site.ruleIdx]? with
  | none => false
  | some lr =>
      match lr.rule.conclusions[entry.site.itemIdx]? with
      | some (.Out carrier) =>
          match entry.kind with
          | .disclosed actionIdx => disclosedCheck lr escape actionIdx
          | .guarded data => protectedCheck registry axioms
              entry.site.ruleIdx carrier acceptedCipher acceptedSecret data
      | _ => false

/-- Every literal `Out` position in the registry is named by the table. -/
def outputCoverage (registry : GRuleRegistry Sig)
    (table : OutputTable Sig) : Bool :=
  (List.range registry.rules.length).all fun ruleIdx =>
    match registry.rules[ruleIdx]? with
    | none => true
    | some lr =>
        (List.range lr.rule.conclusions.length).all fun conclusionIdx =>
          match lr.rule.conclusions[conclusionIdx]? with
          | some (.Out _) => table.any
              (OutputCase.covers ⟨ruleIdx, conclusionIdx⟩)
          | _ => true

/-- Complete finite accepted-output certificate. -/
structure Cert (Sig : GProtocolSignature) where
  constructorGuard : ConstructorGuard.Cert
  outputs : OutputTable Sig

/-- Executable validation of constructor and output analyses. -/
def check (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (acceptedCipher acceptedSecret acceptedKey : Sig.GTermPattern)
    (escape : GActionPattern Sig) (cert : Cert Sig) : Bool :=
  ConstructorGuard.check acceptedCipher acceptedKey cert.constructorGuard &&
    outputCoverage registry cert.outputs &&
    cert.outputs.all
      (checkOutputCase registry axioms acceptedCipher acceptedSecret escape)

/-! ## Soundness of local certificate components -/

/-- A checked premise anchor yields the semantic honest-fresh-use object. -/
theorem checkHonestUse_sound (registry : GRuleRegistry Sig) (ruleIdx : Nat)
    (tracked : Sig.GTermPattern) (cert : HonestUseCert Sig)
    (hcheck : checkHonestUse registry ruleIdx tracked cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {stepAt : Nat} (hstepAt : stepAt < dt.length)
    (hruleAt : registry.rules[ruleIdx]? =
      some (dt[stepAt]'hstepAt).lawfulRule)
    {state : GState Sig}
    (hprefix : GSteps registry initialState (dt.take stepAt) state)
    (hpremise : ∀ fact ∈ (dt[stepAt]'hstepAt).premise, fact ∈ state) :
    HonestFreshUse dt (tracked.eval (dt[stepAt]'hstepAt).valuation) := by
  cases cert with
  | direct premiseIdx =>
      simp only [checkHonestUse, hruleAt, Bool.and_eq_true,
        decide_eq_true_eq] at hcheck
      obtain ⟨hnotGenFresh, hpremiseAt⟩ := hcheck
      have hpremisePattern : GFactPattern.Fr tracked ∈
          (dt[stepAt]'hstepAt).lawfulRule.rule.premises :=
        List.mem_iff_getElem.mpr ⟨premiseIdx,
          (List.getElem?_eq_some_iff.mp hpremiseAt).1,
          (List.getElem?_eq_some_iff.mp hpremiseAt).2⟩
      have hraw : GFact.Fr (tracked.eval (dt[stepAt]'hstepAt).valuation) ∈
          (dt[stepAt]'hstepAt).premise :=
        GStep.mem_premise.mpr ⟨.Fr tracked, hpremisePattern, rfl⟩
      exact ⟨stepAt, hstepAt, Multiset.mem_filter.mpr ⟨hraw, rfl⟩,
        hnotGenFresh⟩
  | path premiseIdx ancestry =>
      simp only [checkHonestUse, hruleAt, Bool.and_eq_true,
        decide_eq_true_eq] at hcheck
      obtain ⟨⟨hpremiseAt, hterminal⟩, hpath⟩ := hcheck
      have hpremisePattern : ancestry.root ∈
          (dt[stepAt]'hstepAt).lawfulRule.rule.premises :=
        List.mem_iff_getElem.mpr ⟨premiseIdx,
          (List.getElem?_eq_some_iff.mp hpremiseAt).1,
          (List.getElem?_eq_some_iff.mp hpremiseAt).2⟩
      have hrootRaw : ancestry.root.eval (dt[stepAt]'hstepAt).valuation ∈
          (dt[stepAt]'hstepAt).premise :=
        GStep.mem_premise.mpr ⟨ancestry.root, hpremisePattern, rfl⟩
      exact checkFactPathToHonestFr_sound registry ancestry hpath hterminal
        htr hprefix (hpremise _ hrootRaw)

/-- A checked disclosed row really emits an instance of the open escape action. -/
theorem disclosedCheck_sound (escape : GActionPattern Sig)
    {lr : GLawfulProtocolRule Sig} {actionIdx : Nat}
    (hcheck : disclosedCheck lr escape actionIdx = true)
    {dt : GDetailedTrace Sig} {stepAt : Nat} (hstepAt : stepAt < dt.length)
    (hrule : (dt[stepAt]'hstepAt).lawfulRule = lr) : Escape escape dt := by
  unfold disclosedCheck at hcheck
  cases hactionAt : lr.rule.actions[actionIdx]? with
  | none => rw [hactionAt] at hcheck; simp at hcheck
  | some action =>
      rw [hactionAt] at hcheck
      cases hmatch : matchActionPat escape action [] with
      | none => simp [hmatch] at hcheck
      | some sigma =>
          let valuation : Sig.TermValuation :=
            fun id => (sigma.toSubst id).eval (dt[stepAt]'hstepAt).valuation
          refine ⟨valuation, stepAt, GDetailedTrace.actionAtIdx_intro hstepAt ?_⟩
          rw [GStep.mem_label]
          refine ⟨action, ?_, ?_⟩
          · rw [hrule]
            exact List.mem_iff_getElem.mpr ⟨actionIdx,
              (List.getElem?_eq_some_iff.mp hactionAt).1,
              (List.getElem?_eq_some_iff.mp hactionAt).2⟩
          · change action.eval (dt[stepAt]'hstepAt).valuation =
              escape.eval valuation
            rw [← GActionPattern.eval_subst]
            rw [GActionPattern.matchActionPat_sound hmatch]

/-- Exact-replay matching transports the rule-local secret to the shared
accepted-pattern valuation. -/
theorem replayCheck_secret_eq (registry : GRuleRegistry Sig) (ruleIdx : Nat)
    (carrier acceptedCipher acceptedSecret secretAtOutput : Sig.GTermPattern)
    (secretUse : HonestUseCert Sig)
    (hcheck : replayCheck registry ruleIdx carrier acceptedCipher acceptedSecret
      (.replay secretAtOutput secretUse) = true)
    (stepValuation queryValuation : Sig.TermValuation)
    (hcarrier : carrier.eval stepValuation =
      acceptedCipher.eval queryValuation) :
    secretAtOutput.eval stepValuation = acceptedSecret.eval queryValuation := by
  simp only [replayCheck] at hcheck
  cases hmatch : matchTermPat carrier acceptedCipher [] with
  | none => rw [hmatch] at hcheck; simp at hcheck
  | some sigma =>
      rw [hmatch, Bool.and_eq_true] at hcheck
      obtain ⟨hshape, _huse⟩ := hcheck
      rw [Bool.and_eq_true, decide_eq_true_eq] at hshape
      obtain ⟨hmetas, hsubst⟩ := hshape
      have hmatchedEval : carrier.eval
          (fun id => (sigma.toSubst id).eval queryValuation) =
          acceptedCipher.eval queryValuation := by
        rw [← GTermPattern.eval_subst]
        rw [GTermPattern.matchTermPat_sound hmatch]
      have hagree : ∀ id ∈ carrier.metas,
          stepValuation id = (sigma.toSubst id).eval queryValuation :=
        GTermPattern.eval_determines carrier
          (hcarrier.trans hmatchedEval.symm)
      calc
        secretAtOutput.eval stepValuation = secretAtOutput.eval
            (fun id => (sigma.toSubst id).eval queryValuation) :=
          GTermPattern.eval_congr secretAtOutput fun id hid =>
            hagree id (of_decide_eq_true
              (List.all_eq_true.mp hmetas id hid))
        _ = (secretAtOutput.subst sigma.toSubst).eval queryValuation :=
          (GTermPattern.eval_subst sigma.toSubst secretAtOutput
            queryValuation).symm
        _ = acceptedSecret.eval queryValuation := by rw [hsubst]

/-- The replay check retains the checked honest-use anchor for the rule-local
secret. -/
theorem replayCheck_honestUse (registry : GRuleRegistry Sig) (ruleIdx : Nat)
    (carrier acceptedCipher acceptedSecret secretAtOutput : Sig.GTermPattern)
    (secretUse : HonestUseCert Sig)
    (hcheck : replayCheck registry ruleIdx carrier acceptedCipher acceptedSecret
      (.replay secretAtOutput secretUse) = true) :
    checkHonestUse registry ruleIdx secretAtOutput secretUse = true := by
  simp only [replayCheck] at hcheck
  cases hmatch : matchTermPat carrier acceptedCipher [] with
  | none => rw [hmatch] at hcheck; simp at hcheck
  | some sigma =>
      rw [hmatch, Bool.and_eq_true] at hcheck
      exact hcheck.2

/-! ## Exhaustive output-site selection -/

/-- Semantic row selected for one concrete output conclusion. -/
structure GroundOutputCase (registry : GRuleRegistry Sig)
    (step : GStep Sig) (carrier : Sig.GTerm) (table : OutputTable Sig) where
  entry : OutputCase Sig
  entry_mem : entry ∈ table
  carrierPattern : Sig.GTermPattern
  ruleAt : registry.rules[entry.site.ruleIdx]? = some step.lawfulRule
  sourceAt : step.lawfulRule.rule.conclusions[entry.site.itemIdx]? =
    some (.Out carrierPattern)
  carrier_eq : carrierPattern.eval step.valuation = carrier

/-- Exhaustive `Out` coverage selects a table row for the actual producer. -/
theorem outputCoverage_sound (registry : GRuleRegistry Sig)
    (table : OutputTable Sig) (hcoverage : outputCoverage registry table = true)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    {carrier : Sig.GTerm} (hconclusion : GFact.Out carrier ∈ step.conclusion) :
    Nonempty (GroundOutputCase registry step carrier table) := by
  rw [GStep.mem_conclusion] at hconclusion
  obtain ⟨source, hsourceMem, hsourceEq⟩ := hconclusion
  obtain ⟨ruleIdx, hruleIdx, hruleGet⟩ := List.mem_iff_getElem.mp hrule
  obtain ⟨conclusionIdx, hconclusionIdx, hconclusionGet⟩ :=
    List.mem_iff_getElem.mp hsourceMem
  have hruleCoverage := (List.all_eq_true.mp hcoverage) ruleIdx
    (List.mem_range.mpr hruleIdx)
  simp only [List.getElem?_eq_getElem hruleIdx, hruleGet] at hruleCoverage
  have hsiteCoverage := (List.all_eq_true.mp hruleCoverage) conclusionIdx
    (List.mem_range.mpr hconclusionIdx)
  simp only [List.getElem?_eq_getElem hconclusionIdx, hconclusionGet] at hsiteCoverage
  cases source with
  | Out carrierPattern =>
      rw [List.any_eq_true] at hsiteCoverage
      obtain ⟨entry, hentryMem, hentryCovers⟩ := hsiteCoverage
      simp only [OutputCase.covers, decide_eq_true_eq] at hentryCovers
      have hsite : entry.site = ⟨ruleIdx, conclusionIdx⟩ := hentryCovers
      refine ⟨
        { entry := entry
          entry_mem := hentryMem
          carrierPattern := carrierPattern
          ruleAt := ?_
          sourceAt := ?_
          carrier_eq := ?_ }⟩
      · rw [hsite]
        simp [List.getElem?_eq_getElem hruleIdx, hruleGet]
      · rw [hsite]
        simp [List.getElem?_eq_getElem hconclusionIdx, hconclusionGet]
      · simpa [GFactPattern.eval] using GFact.Out.inj hsourceEq
  | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ =>
      simp only [GFactPattern.eval] at hsourceEq
      exact (GFact.noConfusion hsourceEq)

/-! ## Complete accepted-cipher analysis certificate -/

/-- A successful finite check supplies both protocol-facing callbacks required
by the generic accepted-cipher theorem.  Search may construct `cert` however it
likes; this theorem depends only on the Boolean checker result. -/
def analysisCertificate (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (acceptedCipher acceptedSecret acceptedKey : Sig.GTermPattern)
    (escape : GActionPattern Sig) (cert : Cert Sig)
    (hcheck : check registry axioms acceptedCipher acceptedSecret acceptedKey
      escape cert = true) :
    AcceptedCipher.AnalysisCertificate registry axioms (Escape escape)
      (AcceptedWithGuard acceptedCipher acceptedSecret acceptedKey) where
  constructorSource := by
    intro dt p hp cipher secret haccepted hsource hconclusion
    simp only [check, Bool.and_eq_true] at hcheck
    obtain ⟨⟨hconstructor, _hcoverage⟩, _houtputs⟩ := hcheck
    obtain ⟨queryValuation, hcipher, _hsecret, hkeyUse⟩ := haccepted
    refine ⟨acceptedKey.eval queryValuation, hkeyUse, ?_⟩
    apply ConstructorGuard.producer_guard_premise acceptedCipher acceptedKey
      cert.constructorGuard hconstructor queryValuation hsource
    simpa [hcipher] using hconclusion
  extractionBoundary := by
    intro dt htr cipher secret upper haccepted boundary
    simp only [check, Bool.and_eq_true] at hcheck
    obtain ⟨⟨_hconstructor, hcoverage⟩, houtputs⟩ := hcheck
    obtain ⟨queryValuation, hcipher, hsecret, _hacceptedKeyUse⟩ := haccepted
    obtain ⟨p, hp, _hpout, hconclusion, hruleMem, _hside⟩ :=
      fact_origin boundary.outPrefix boundary.outAvailable
    obtain ⟨ground⟩ := outputCoverage_sound registry cert.outputs hcoverage
      (dt[p]'hp) hruleMem hconclusion
    have hentryCheck :=
      List.all_eq_true.mp houtputs ground.entry ground.entry_mem
    have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
    cases hkind : ground.entry.kind with
    | disclosed actionIdx =>
        simp only [checkOutputCase, ground.ruleAt, ground.sourceAt, hkind]
          at hentryCheck
        exact .inl (disclosedCheck_sound escape hentryCheck hp rfl)
    | guarded data =>
        simp only [checkOutputCase, ground.ruleAt, ground.sourceAt, hkind,
          protectedCheck, Bool.and_eq_true] at hentryCheck
        obtain ⟨⟨hprotection, hguardCheck⟩, hreplayCheck⟩ := hentryCheck
        have hguardUse : HonestFreshUse dt
            (data.guard.eval (dt[p]'hp).valuation) :=
          checkHonestUse_sound registry ground.entry.site.ruleIdx data.guard
            data.guardUse hguardCheck htr hp ground.ruleAt hpre0
            htransition.premise_avail
        rcases ExtractionProtection.check_path_refl_or_guard axioms
            ground.carrierPattern data.guard data.extraction hprotection
            (dt[p]'hp).valuation boundary.path ground.carrier_eq.symm with
          ⟨hresultCarrier, _hkeysEmpty⟩ | hguardMem
        · have hcarrierAccepted :
              ground.carrierPattern.eval (dt[p]'hp).valuation =
                acceptedCipher.eval queryValuation :=
            ground.carrier_eq.trans (hresultCarrier.symm.trans hcipher)
          cases hreplay : data.replay with
          | clash =>
              simp only [replayCheck, hreplay] at hreplayCheck
              exact (GTermPattern.clash_sound hreplayCheck
                (dt[p]'hp).valuation queryValuation hcarrierAccepted).elim
          | replay secretAtOutput secretUse =>
              rw [hreplay] at hreplayCheck
              have hsecretEq := replayCheck_secret_eq registry
                ground.entry.site.ruleIdx ground.carrierPattern acceptedCipher
                acceptedSecret secretAtOutput secretUse hreplayCheck
                (dt[p]'hp).valuation queryValuation hcarrierAccepted
              have hsecretUseCheck := replayCheck_honestUse registry
                ground.entry.site.ruleIdx ground.carrierPattern acceptedCipher
                acceptedSecret secretAtOutput secretUse hreplayCheck
              have hsecretUse : HonestFreshUse dt
                  (secretAtOutput.eval (dt[p]'hp).valuation) :=
                checkHonestUse_sound registry ground.entry.site.ruleIdx
                  secretAtOutput secretUse hsecretUseCheck htr hp ground.ruleAt
                  hpre0 htransition.premise_avail
              right
              left
              rw [hsecret, ← hsecretEq]
              exact hsecretUse
        · exact .inr (.inr ⟨data.guard.eval (dt[p]'hp).valuation,
            hguardMem, hguardUse⟩)

end TamaleanCore.AcceptedOutputCert
