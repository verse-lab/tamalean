import TamaleanCore.ExtractionProtection
import TamaleanCore.FreshSecrecy
import TamaleanCore.ProvenanceCert

/-!
# Checked protocol-output guard certificates

`FreshSecrecy` reduces generic attacker deduction to one protocol callback:
every network output from which a fresh target is extracted either emits the
escape action or is protected by an honestly consumed fresh key.  This module
turns that callback into finite, kernel-checked data.

Every registry `Out` conclusion site is named by one certificate entry:

* `disclosed` names an action of the same rule matched by the supplied escape
  action schema; or
* `guarded` supplies a checked extraction-protection certificate and a checked
  provenance path from one premise of the output rule to `Fr(guard)`.

The provenance anchor handles both useful shapes.  A zero-hop path means the
output rule itself directly consumes `Fr(guard)`; a nonempty path follows a
protocol-state lineage and retains the final honest consumer.  In both cases
the resulting ground guard is `guard.eval outputStep.valuation`, not merely a
syntactically related term under an unrelated existential valuation.
-/

namespace TamaleanCore.OutputGuardCert

open TamaleanCore

variable {Sig : GProtocolSignature}

namespace PC

open ProvenanceCert

/-- The escape proposition induced by an open action schema. -/
def ActionEscape (escape : GActionPattern Sig) (dt : GDetailedTrace Sig) : Prop :=
  ∃ valuation : Sig.TermValuation, ∃ time : Nat,
    dt.actionAtIdx (escape.eval valuation) time

/-- A path anchored at one premise of an output-producing rule. -/
structure GuardPath (Sig : GProtocolSignature) where
  premiseIdx : Nat
  path : FactPath Sig

/-- A named disclosure case. -/
structure DisclosedSource (Sig : GProtocolSignature) where
  site : OriginSite
  carrier : Sig.GTermPattern
  actionIdx : Nat

/-- A named guarded-output case. -/
structure GuardedSource (Sig : GProtocolSignature) where
  site : OriginSite
  carrier : Sig.GTermPattern
  guard : Sig.GTermPattern
  protection : ExtractionProtection.Cert Sig
  provenance : GuardPath Sig

/-- One exhaustive output-source entry. -/
inductive Source (Sig : GProtocolSignature) where
  | disclosed (source : DisclosedSource Sig)
  | guarded (source : GuardedSource Sig)

abbrev Cert (Sig : GProtocolSignature) := List (Source Sig)

def Source.site : Source Sig -> OriginSite
  | .disclosed source => source.site
  | .guarded source => source.site

def Source.covers (ri ci : Nat) (source : Source Sig) : Bool :=
  decide (source.site = ⟨ri, ci⟩)

/-- Check that a provenance path is rooted at the selected rule premise and
ends in the same guard pattern.  Empty paths use the output step itself as the
honest consumer; nonempty paths use `ProvenanceCert`'s tracked interpreter. -/
def checkGuardPath (registry : GRuleRegistry Sig)
    (lr : GLawfulProtocolRule Sig) (guard : Sig.GTermPattern)
    (anchor : GuardPath Sig) : Bool :=
  match lr.rule.premises[anchor.premiseIdx]? with
  | none => false
  | some premise =>
      decide (anchor.path.root = premise) &&
        decide (anchor.path.terminal = .Fr guard) &&
        match anchor.path.hops with
        | [] =>
            decide (anchor.path.root = anchor.path.terminal) &&
              checkFactPath registry anchor.path &&
              decide (lr ≠ AttackerRules.genFresh Sig)
        | _ :: _ => checkFactPathToHonestFr registry anchor.path

/-- Validate one output entry against its exact registry site. -/
def checkSource (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (escape : GActionPattern Sig) : Source Sig -> Bool
  | .disclosed source =>
      match registry.rules[source.site.ruleIdx]? with
      | none => false
      | some lr =>
          match lr.rule.conclusions[source.site.itemIdx]? with
          | some (.Out carrier) =>
              decide (carrier = source.carrier) &&
                match lr.rule.actions[source.actionIdx]? with
                | none => false
                | some action => (matchActionPat escape action []).isSome
          | _ => false
  | .guarded source =>
      match registry.rules[source.site.ruleIdx]? with
      | none => false
      | some lr =>
          match lr.rule.conclusions[source.site.itemIdx]? with
          | some (.Out carrier) =>
              decide (carrier = source.carrier) &&
                ExtractionProtection.check axioms source.carrier source.guard
                  source.protection &&
                checkGuardPath registry lr source.guard source.provenance
          | _ => false

/-- Every actual registry `Out` site is named by a sibling entry. -/
def coverage (registry : GRuleRegistry Sig) (cert : Cert Sig) : Bool :=
  (List.range registry.rules.length).all fun ri =>
    match registry.rules[ri]? with
    | none => true
    | some lr =>
        (List.range lr.rule.conclusions.length).all fun ci =>
          match lr.rule.conclusions[ci]? with
          | some (.Out _) => cert.any (Source.covers ri ci)
          | _ => true

/-- Executable validation of the whole output certificate. -/
def check (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (escape : GActionPattern Sig) (cert : Cert Sig) : Bool :=
  coverage registry cert && cert.all (checkSource registry axioms escape)

/-! ## Soundness of the anchored freshness path -/

/-- A checked anchored path yields an honest fresh use of the guard evaluated
under the concrete output step's valuation. -/
theorem checkGuardPath_sound (registry : GRuleRegistry Sig)
    (lr : GLawfulProtocolRule Sig) (guard : Sig.GTermPattern)
    (anchor : GuardPath Sig) (hcheck : checkGuardPath registry lr guard anchor = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {p : Nat} (hp : p < dt.length)
    (hrule : (dt[p]'hp).lawfulRule = lr)
    {state : GState Sig}
    (hprefix : GSteps registry initialState (dt.take p) state)
    (hpremises : ∀ f ∈ (dt[p]'hp).premise, f ∈ state) :
    FreshSecrecy.HonestFreshUse dt (guard.eval (dt[p]'hp).valuation) := by
  unfold checkGuardPath at hcheck
  cases hpremiseAt : lr.rule.premises[anchor.premiseIdx]? with
  | none => rw [hpremiseAt] at hcheck; simp at hcheck
  | some premise =>
      rw [hpremiseAt] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hroot, hterminal⟩, hpath⟩ := hcheck
      have hpremisePattern : premise ∈ lr.rule.premises :=
        List.mem_iff_getElem.mpr ⟨anchor.premiseIdx,
          (List.getElem?_eq_some_iff.mp hpremiseAt).1,
          (List.getElem?_eq_some_iff.mp hpremiseAt).2⟩
      have hpremiseRaw : premise.eval (dt[p]'hp).valuation ∈ (dt[p]'hp).premise := by
        rw [GStep.mem_premise]
        refine ⟨premise, ?_, rfl⟩
        simpa [hrule] using hpremisePattern
      cases hhops : anchor.path.hops with
      | nil =>
          rw [hhops] at hpath
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpath
          obtain ⟨⟨hrootTerminal, _hpathChecked⟩, hnotGen⟩ := hpath
          refine ⟨p, hp, ?_, ?_⟩
          · have hraw : GFact.Fr (guard.eval (dt[p]'hp).valuation) ∈
                (dt[p]'hp).premise := by
              have hraw := hpremiseRaw
              rw [← hroot, hrootTerminal, hterminal] at hraw
              exact hraw
            exact Multiset.mem_filter.mpr ⟨hraw, rfl⟩
          · simpa [hrule] using hnotGen
      | cons hop rest =>
          rw [hhops] at hpath
          have hrootAvailable : anchor.path.root.eval (dt[p]'hp).valuation ∈ state := by
            rw [hroot]
            exact hpremises _ hpremiseRaw
          obtain ⟨q, hq, hcons, hnotGen⟩ :=
            checkFactPathToHonestFr_sound registry anchor.path hpath
              hterminal htr hprefix hrootAvailable
          exact ⟨q, hq, hcons, hnotGen⟩

/-! ## Certificate soundness -/

/-- A successful escape match constructs a valuation witnessing the supplied
escape schema from the concrete action at the output step. -/
private theorem matched_escape_witness
    (escape action : GActionPattern Sig) (step : GStep Sig)
    (hmatchSome : (matchActionPat escape action []).isSome = true) :
    ∃ valuation : Sig.TermValuation,
      escape.eval valuation = action.eval step.valuation := by
  cases hmatch : matchActionPat escape action [] with
  | none => simp [hmatch] at hmatchSome
  | some sigma =>
      refine ⟨fun id => (sigma.toSubst id).eval step.valuation, ?_⟩
      rw [← GActionPattern.eval_subst]
      rw [GActionPattern.matchActionPat_sound hmatch]

/-- Turn a checked finite output table into the protocol callback consumed by
`FreshSecrecy`'s generic strong-induction theorem. -/
def ofCheck (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (escape : GActionPattern Sig) (cert : Cert Sig)
    (hcheck : check registry axioms escape cert = true) :
    FreshSecrecy.OutputGuardCertificate registry axioms (ActionEscape escape) where
  analyze := by
    intro dt htr target upper boundary hfresh
    simp only [check, Bool.and_eq_true] at hcheck
    obtain ⟨hcoverage, hsources⟩ := hcheck
    obtain ⟨p, hp, _hpout, hconclusion, hruleMem, _hside⟩ :=
      fact_origin boundary.outPrefix boundary.outAvailable
    obtain ⟨carrierPattern, hcarrierMem, hcarrierEval⟩ :=
      GStep.mem_conclusion.mp hconclusion
    obtain ⟨ri, hri, hrieq⟩ := List.mem_iff_getElem.mp hruleMem
    obtain ⟨ci, hci, hcieq⟩ := List.mem_iff_getElem.mp hcarrierMem
    have hriCoverage :=
      (List.all_eq_true.mp hcoverage) ri (List.mem_range.mpr hri)
    simp only [List.getElem?_eq_getElem hri, hrieq] at hriCoverage
    have hciCoverage :=
      (List.all_eq_true.mp hriCoverage) ci (List.mem_range.mpr hci)
    simp only [List.getElem?_eq_getElem hci, hcieq] at hciCoverage
    cases carrierPattern with
    | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ =>
        simp only [GFactPattern.eval] at hcarrierEval
        exact (GFact.noConfusion hcarrierEval)
    | Out actualCarrierPattern =>
        rw [List.any_eq_true] at hciCoverage
        obtain ⟨entry, hentryMem, hentryCovers⟩ := hciCoverage
        have hentryCheck := List.all_eq_true.mp hsources entry hentryMem
        simp only [Source.covers, decide_eq_true_eq] at hentryCovers
        have hentrySite : entry.site = ⟨ri, ci⟩ := hentryCovers
        have htr' := htr
        obtain ⟨_final, hsteps⟩ := htr'
        obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
        cases entry with
        | disclosed source =>
            simp only [Source.site] at hentrySite
            have hsite : source.site = ⟨ri, ci⟩ := hentrySite
            simp only [checkSource] at hentryCheck
            have hruleAt : registry.rules[source.site.ruleIdx]? =
                some (dt[p]'hp).lawfulRule := by
              rw [hsite]
              simp [List.getElem?_eq_getElem hri, hrieq]
            simp only [hruleAt] at hentryCheck
            have hconclusionAt :
                (dt[p]'hp).lawfulRule.rule.conclusions[source.site.itemIdx]? =
                  some (.Out actualCarrierPattern) := by
              rw [hsite]
              simp [List.getElem?_eq_getElem hci, hcieq]
            simp only [hconclusionAt] at hentryCheck
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hentryCheck
            obtain ⟨_hcarrierPattern, haction⟩ := hentryCheck
            cases hactionAt :
                (dt[p]'hp).lawfulRule.rule.actions[source.actionIdx]? with
            | none => rw [hactionAt] at haction; simp at haction
            | some action =>
                rw [hactionAt] at haction
                obtain ⟨escapeValuation, hescapeEval⟩ :=
                  matched_escape_witness escape action (dt[p]'hp) haction
                left
                refine ⟨escapeValuation, p,
                  GDetailedTrace.actionAtIdx_intro hp ?_⟩
                rw [hescapeEval, GStep.mem_label]
                refine ⟨action, ?_, rfl⟩
                exact List.mem_iff_getElem.mpr ⟨source.actionIdx,
                  (List.getElem?_eq_some_iff.mp hactionAt).1,
                  (List.getElem?_eq_some_iff.mp hactionAt).2⟩
        | guarded source =>
            simp only [Source.site] at hentrySite
            have hsite : source.site = ⟨ri, ci⟩ := hentrySite
            simp only [checkSource] at hentryCheck
            have hruleAt : registry.rules[source.site.ruleIdx]? =
                some (dt[p]'hp).lawfulRule := by
              rw [hsite]
              simp [List.getElem?_eq_getElem hri, hrieq]
            simp only [hruleAt] at hentryCheck
            have hconclusionAt :
                (dt[p]'hp).lawfulRule.rule.conclusions[source.site.itemIdx]? =
                  some (.Out actualCarrierPattern) := by
              rw [hsite]
              simp [List.getElem?_eq_getElem hci, hcieq]
            simp only [hconclusionAt] at hentryCheck
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hentryCheck
            obtain ⟨⟨hcarrierPatternEq, hprotection⟩, hprovenance⟩ := hentryCheck
            have hgroundCarrier : boundary.carrier =
                source.carrier.eval (dt[p]'hp).valuation := by
              simp only [GFactPattern.eval] at hcarrierEval
              injection hcarrierEval with hcarrierEval
              rw [← hcarrierEval, hcarrierPatternEq]
            have path := boundary.path
            rw [hgroundCarrier] at path
            have hkeyMem : source.guard.eval (dt[p]'hp).valuation ∈
                boundary.obligationKeys :=
              ExtractionProtection.check_fresh_result_requires_guard
                axioms source.carrier source.guard source.protection hprotection
                (dt[p]'hp).valuation path hfresh
            have hguardUse : FreshSecrecy.HonestFreshUse dt
                (source.guard.eval (dt[p]'hp).valuation) :=
              checkGuardPath_sound registry (dt[p]'hp).lawfulRule source.guard
                source.provenance hprovenance htr hp rfl hpre0
                htransition.premise_avail
            exact .inr ⟨source.guard.eval (dt[p]'hp).valuation,
              hkeyMem, hguardUse⟩

end PC

end TamaleanCore.OutputGuardCert
