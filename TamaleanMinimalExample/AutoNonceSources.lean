import TamaleanCore.TriggerSecrecyCert
import TamaleanMinimalExample.AutoNonceCertificates

/-!
# Checked nonce-secrecy certificate materialization for MinimalPSK

Raw-source preprocessing lives in `TamaleanCore.RawSources` and depends only on
the protocol registry.  This module is deliberately downstream and
property-facing: it materializes the finite trigger certificate carried by the
supplied `triggerSecrecy` plan reduction.

The search remains untrusted.  `TriggerSecrecyCert.check` independently replays
every registry lookup, match, premise anchor, provenance path, and action-origin
coverage row.  There is no checker-facing `SourceRefinement` or theorem-specific
raw-source normalizer here.
-/

namespace TamaleanMinimalExample.AutoNonceSources

open TamaleanCore
  TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

abbrev ActionPattern := GActionPattern protocolSig

/-- The escape schema synthesized from the property-facing certificate input. -/
abbrev revealPattern : ActionPattern :=
  AutoNonceCertificates.escapePattern AutoNonceAnalysis.nonceProblem

/-- Recover the premise anchor of a search path by replaying the trigger-source
match.  This is untrusted synthesis data; `TriggerSecrecyCert.check` repeats the
lookup, match, substitution, and anchor equality. -/
private def premiseAnchor? (problem : AutoNonceAnalysis.SecrecyProblem)
    (site : AutoNonceAnalysis.Site) (path : AutoNonceAnalysis.FactPath) :
    Option (TriggerSecrecyCert.PremisePath protocolSig) := do
  let lr <- registry.rules[site.ruleIdx]?
  let source <- lr.rule.actions[site.itemIdx]?
  let sigma <- matchActionPat source problem.trigger []
  let off := metaCeil problem.trigger.metas
  let (_, premiseIdx) <- lr.rule.premises.zipIdx.find? fun (premise, _) =>
    decide (premise.subst (sigma.toSubstOffset off) = path.root)
  pure { premiseIdx, path := AutoNonceCertificates.toFactPath path }

private def honestUse? (problem : AutoNonceAnalysis.SecrecyProblem)
    (site : AutoNonceAnalysis.Site) (path : AutoNonceAnalysis.FactPath) :
    Option (TriggerSecrecyCert.HonestUse protocolSig) := do
  let anchor <- premiseAnchor? problem site path
  if anchor.path.hops.isEmpty then
    pure (.direct anchor.premiseIdx)
  else
    pure (.path anchor)

/-- Translate one automatically discovered trigger outcome.  No rule name,
site, message shape, or provenance path is supplied here. -/
private def triggerOriginCase?
    (problem : AutoNonceAnalysis.SecrecyProblem) :
    AutoNonceAnalysis.TriggerEvidence →
      Option (TriggerSecrecyCert.OriginCase protocolSig)
  | .directFresh site fresh => do
      let secretUse <- honestUse? problem site fresh
      pure
        { site := AutoNonceCertificates.toOriginSite site
          kind := .directFresh secretUse }
  | .acceptedCipher site input _extraction key keyFresh => do
      let cipher <- match input.leaf with
        | .In cipher => some cipher
        | _ => none
      let inputAnchor <- premiseAnchor? problem site input
      let keyUse <- honestUse? problem site keyFresh
      pure
        { site := AutoNonceCertificates.toOriginSite site
          kind := .acceptedCipher
            { cipher
              key
              input := inputAnchor
              keyUse
              outputs := AutoNonceCertificates.acceptedOutputCert } }
  | .unresolved _ => none

/-- Convert the complete trigger search result and retain it only when the
generic Boolean checker accepts every row and exhaustive action coverage. -/
def synthesizeTriggerCert? (problem : AutoNonceAnalysis.SecrecyProblem)
    (fuel : Nat := 8) : Option (TriggerSecrecyCert.Cert protocolSig) := do
  let origins <- (AutoNonceAnalysis.analyze problem fuel).triggers.mapM
    (triggerOriginCase? problem)
  let cert : TriggerSecrecyCert.Cert protocolSig := { origins }
  if TriggerSecrecyCert.check registry axioms problem.trigger
      problem.secretTerm (AutoNonceCertificates.escapePattern problem) cert then
    some cert
  else
    none

private theorem triggerSynthesis_isSome :
    (synthesizeTriggerCert? AutoNonceAnalysis.nonceProblem).isSome := by
  decide

/-- Certificate data placed in the supplied plan. -/
def triggerCert : TriggerSecrecyCert.Cert protocolSig :=
  (synthesizeTriggerCert? AutoNonceAnalysis.nonceProblem).get
    triggerSynthesis_isSome

theorem triggerCert_checked :
    TriggerSecrecyCert.check registry axioms
      AutoNonceAnalysis.nonceProblem.trigger
      AutoNonceAnalysis.nonceProblem.secretTerm revealPattern triggerCert = true := by
  decide

end TamaleanMinimalExample.AutoNonceSources
