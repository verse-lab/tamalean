import TamaleanCore.AcceptedOutputCert
import TamaleanCore.OutputGuardCert
import TamaleanMinimalExample.AutoNonceAnalysis

/-!
# Zero-hint checked certificates for MinimalPSK nonce secrecy

This module turns the existing executable `AutoNonceAnalysis` search into the
concrete certificate formats checked by `OutputGuardCert` and
`AcceptedOutputCert`.  The synthesis code uses registry positions, pattern
matching, and the generic Boolean checkers only.  It never names a protocol
rule and contains no protocol-specific provenance theorem.

The formula-facing input is `nonceProblem`.  Its accepted-cipher shape is
recovered from the computed responder trigger branch: the terminal `In`
message is the carrier, the requested protected term is the logical secret,
and the computed destructor obligation is the accepted key.
-/

namespace TamaleanMinimalExample.AutoNonceCertificates

open TamaleanCore
  TamaleanMinimalExample.Signature
  TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

abbrev TermPattern := protocolSig.GTermPattern
abbrev FactPattern := GFactPattern protocolSig
abbrev ActionPattern := GActionPattern protocolSig

/-- Convert the searcher's registry position to the generic checked format. -/
def toOriginSite (site : AutoNonceAnalysis.Site) : ProvenanceCert.OriginSite :=
  { ruleIdx := site.ruleIdx, itemIdx := site.itemIdx }

private def toFactHop (hop : AutoNonceAnalysis.FactHop) :
    ProvenanceCert.FactHop protocolSig :=
  { query := hop.query
    producer := toOriginSite hop.producer
    premiseIdx := hop.premiseIdx
    next := hop.next }

/-- Erase search-only path packaging into the independently checked ancestry
certificate. -/
def toFactPath (path : AutoNonceAnalysis.FactPath) :
    ProvenanceCert.FactPath protocolSig :=
  { root := path.root
    hops := path.hops.map toFactHop
    terminal := path.leaf }

/-- One honestly consumed fresh-pattern candidate rooted at a concrete premise
of the rule currently being classified. -/
structure FreshCandidate where
  guard : TermPattern
  premiseIdx : Nat
  path : ProvenanceCert.FactPath protocolSig

private def freshCandidate? (premiseIdx : Nat)
    (path : AutoNonceAnalysis.FactPath) : Option FreshCandidate :=
  match path.leaf with
  | .Fr guard => some { guard, premiseIdx, path := toFactPath path }
  | _ => none

/-- Enumerate fresh leaves below every premise, preserving the premise anchor
required by both trusted checkers. -/
def freshCandidates (fuel : Nat) (lr : GLawfulProtocolRule protocolSig) :
    List FreshCandidate :=
  lr.rule.premises.zipIdx.flatMap fun (premise, premiseIdx) =>
    (AutoNonceAnalysis.factAncestry fuel premise).filterMap
      (freshCandidate? premiseIdx)

private def FreshCandidate.guardPath (candidate : FreshCandidate) :
    OutputGuardCert.PC.GuardPath protocolSig :=
  { premiseIdx := candidate.premiseIdx, path := candidate.path }

private def FreshCandidate.honestUse (candidate : FreshCandidate) :
    AcceptedOutputCert.HonestUseCert protocolSig :=
  if candidate.path.hops.isEmpty then
    .direct candidate.premiseIdx
  else
    .path candidate.premiseIdx candidate.path

/-- The full open escape schema supplied by the formula-level problem. -/
def escapePattern (problem : AutoNonceAnalysis.SecrecyProblem) : ActionPattern :=
  problem.escape

/-- Shared accepted-message patterns recovered from the search result rather
than supplied as protocol-rule hints. -/
structure AcceptedPatterns where
  cipher : TermPattern
  secret : TermPattern
  key : TermPattern
  deriving DecidableEq

private def acceptedPatternsFromEvidence? (problem : AutoNonceAnalysis.SecrecyProblem) :
    AutoNonceAnalysis.TriggerEvidence -> Option AcceptedPatterns
  | .acceptedCipher _ input extraction key _ =>
      match input.leaf with
      | .In cipher =>
          if extraction.target = problem.secretTerm then
            some { cipher, secret := problem.secretTerm, key }
          else none
      | _ => none
  | _ => none

/-- Find the accepted first ciphertext in whichever trigger source requires
decryption. -/
def synthesizeAcceptedPatterns? (problem : AutoNonceAnalysis.SecrecyProblem)
    (fuel : Nat := 8) : Option AcceptedPatterns :=
  (AutoNonceAnalysis.analyze problem fuel).triggers.findSome?
    (acceptedPatternsFromEvidence? problem)

private def disclosedOutputGuard? (escape : ActionPattern)
    (output : AutoNonceAnalysis.OutputCase) :
    Option (OutputGuardCert.PC.Source protocolSig) :=
  output.actions.zipIdx.findSome? fun (action, actionIdx) =>
    if (matchActionPat escape action []).isSome then
      some (.disclosed
        { site := toOriginSite output.site
          carrier := output.message
          actionIdx })
    else none

private def guardedOutputGuard? (fuel : Nat) (escape : ActionPattern)
    (output : AutoNonceAnalysis.OutputCase) :
    Option (OutputGuardCert.PC.Source protocolSig) :=
  match registry.rules[output.site.ruleIdx]? with
  | none => none
  | some lr =>
      (freshCandidates fuel lr).findSome? fun candidate =>
        match ExtractionProtection.synthesize? axioms output.message
            candidate.guard with
        | none => none
        | some protection =>
            let source : OutputGuardCert.PC.Source protocolSig := .guarded
              { site := toOriginSite output.site
                carrier := output.message
                guard := candidate.guard
                protection
                provenance := candidate.guardPath }
            if OutputGuardCert.PC.checkSource registry axioms escape source then
              some source
            else none

private def outputGuardEntry? (fuel : Nat) (escape : ActionPattern)
    (output : AutoNonceAnalysis.OutputCase) :
    Option (OutputGuardCert.PC.Source protocolSig) :=
  match disclosedOutputGuard? escape output with
  | some source => some source
  | none => guardedOutputGuard? fuel escape output

/-- Synthesize and then independently validate the complete generic
`FreshSecrecy` output certificate. -/
def synthesizeOutputGuardCert? (problem : AutoNonceAnalysis.SecrecyProblem)
    (fuel : Nat := 8) : Option (OutputGuardCert.PC.Cert protocolSig) := do
  let escape := escapePattern problem
  let cert <- (AutoNonceAnalysis.outputCases fuel).mapM (outputGuardEntry? fuel escape)
  if OutputGuardCert.PC.check registry axioms escape cert then some cert else none

private def disclosedAcceptedOutput? (accepted : AcceptedPatterns)
    (escape : ActionPattern) (output : AutoNonceAnalysis.OutputCase) :
    Option (AcceptedOutputCert.OutputCase protocolSig) :=
  output.actions.zipIdx.findSome? fun (action, actionIdx) =>
    if (matchActionPat escape action []).isSome then
      let entry : AcceptedOutputCert.OutputCase protocolSig :=
        { site := toOriginSite output.site
          kind := .disclosed actionIdx }
      if AcceptedOutputCert.checkOutputCase registry axioms accepted.cipher
          accepted.secret escape entry then some entry else none
    else none

private def replayCandidates (candidates : List FreshCandidate) :
    List (AcceptedOutputCert.ReplayCase protocolSig) :=
  .clash :: candidates.map fun candidate =>
    .replay candidate.guard candidate.honestUse

private def guardedAcceptedOutput? (fuel : Nat) (accepted : AcceptedPatterns)
    (escape : ActionPattern) (output : AutoNonceAnalysis.OutputCase) :
    Option (AcceptedOutputCert.OutputCase protocolSig) :=
  match registry.rules[output.site.ruleIdx]? with
  | none => none
  | some lr =>
      let candidates := freshCandidates fuel lr
      candidates.findSome? fun guardCandidate =>
        match ExtractionProtection.synthesize? axioms output.message
            guardCandidate.guard with
        | none => none
        | some protection =>
            (replayCandidates candidates).findSome? fun replay =>
              let entry : AcceptedOutputCert.OutputCase protocolSig :=
                { site := toOriginSite output.site
                  kind := .guarded
                    { guard := guardCandidate.guard
                      extraction := protection
                      guardUse := guardCandidate.honestUse
                      replay } }
              if AcceptedOutputCert.checkOutputCase registry axioms accepted.cipher
                  accepted.secret escape entry then some entry else none

private def acceptedOutputEntry? (fuel : Nat) (accepted : AcceptedPatterns)
    (escape : ActionPattern) (output : AutoNonceAnalysis.OutputCase) :
    Option (AcceptedOutputCert.OutputCase protocolSig) :=
  match disclosedAcceptedOutput? accepted escape output with
  | some entry => some entry
  | none => guardedAcceptedOutput? fuel accepted escape output

/-- Synthesize and then independently validate the complete accepted-cipher
analysis certificate. -/
def synthesizeAcceptedOutputCert? (problem : AutoNonceAnalysis.SecrecyProblem)
    (fuel : Nat := 8) : Option (AcceptedPatterns × AcceptedOutputCert.Cert protocolSig) := do
  let accepted <- synthesizeAcceptedPatterns? problem fuel
  let constructorGuard <- ConstructorGuard.synthesize? accepted.cipher accepted.key
  let escape := escapePattern problem
  let outputs <- (AutoNonceAnalysis.outputCases fuel).mapM
    (acceptedOutputEntry? fuel accepted escape)
  let cert : AcceptedOutputCert.Cert protocolSig := { constructorGuard, outputs }
  if AcceptedOutputCert.check registry axioms accepted.cipher accepted.secret
      accepted.key escape cert then
    some (accepted, cert)
  else none

/-! ## Materialized certificates and executable acceptance tests -/

private theorem outputGuardSynthesis_isSome :
    (synthesizeOutputGuardCert? AutoNonceAnalysis.nonceProblem).isSome := by
  decide

def outputGuardCert : OutputGuardCert.PC.Cert protocolSig :=
  (synthesizeOutputGuardCert? AutoNonceAnalysis.nonceProblem).get
    outputGuardSynthesis_isSome

private theorem acceptedSynthesis_isSome :
    (synthesizeAcceptedOutputCert? AutoNonceAnalysis.nonceProblem).isSome := by
  decide

private def acceptedSynthesis :
    AcceptedPatterns × AcceptedOutputCert.Cert protocolSig :=
  (synthesizeAcceptedOutputCert? AutoNonceAnalysis.nonceProblem).get
    acceptedSynthesis_isSome

def acceptedPatterns : AcceptedPatterns := acceptedSynthesis.1

def acceptedOutputCert : AcceptedOutputCert.Cert protocolSig :=
  acceptedSynthesis.2

example : (synthesizeAcceptedPatterns? AutoNonceAnalysis.nonceProblem).isSome = true := by
  native_decide

example : (synthesizeOutputGuardCert? AutoNonceAnalysis.nonceProblem).isSome = true := by
  native_decide

theorem outputGuardCert_check : OutputGuardCert.PC.check registry axioms
    (escapePattern AutoNonceAnalysis.nonceProblem) outputGuardCert = true := by
  decide

example : (synthesizeAcceptedOutputCert? AutoNonceAnalysis.nonceProblem).isSome = true := by
  native_decide

theorem acceptedOutputCert_check : AcceptedOutputCert.check registry axioms acceptedPatterns.cipher
    acceptedPatterns.secret acceptedPatterns.key
    (escapePattern AutoNonceAnalysis.nonceProblem) acceptedOutputCert = true := by
  decide

/-- The checked semantic output-guard callback, with no protocol proof term. -/
def outputGuardCertificate :=
  OutputGuardCert.PC.ofCheck registry axioms
    (escapePattern AutoNonceAnalysis.nonceProblem) outputGuardCert
    outputGuardCert_check

/-- The checked semantic accepted-cipher analysis, likewise obtained solely by
interpreting synthesized finite data. -/
def acceptedCipherAnalysis :=
  AcceptedOutputCert.analysisCertificate registry axioms
    acceptedPatterns.cipher acceptedPatterns.secret acceptedPatterns.key
    (escapePattern AutoNonceAnalysis.nonceProblem) acceptedOutputCert
    acceptedOutputCert_check

/-- The exhaustive table contains exactly the three registry output sites. -/
example : outputGuardCert.length = 3 := by
  native_decide

example : acceptedOutputCert.outputs.length = 3 := by
  native_decide

end TamaleanMinimalExample.AutoNonceCertificates
