import TamaleanCore.Constraint
import TamaleanCore.Clash
import TamaleanCore.DeductionBoundary
import TamaleanCore.Unify
import TamaleanMinimalExample.Registry

/-!
# Zero-hint secrecy-certificate search for MinimalPSK

This file deliberately imports only the protocol data and generic Core
machinery.  It contains no protocol-specific provenance or secrecy lemmas.

This is separate from the property-independent raw-source phase in
`TamaleanCore.RawSources`. The executable search below builds downstream proof
data for a supplied `triggerSecrecy` plan step, so it starts from the two pieces
of information carried by that step:

* the trigger action `Secret(?A, ?B, ?s)` and the protected term `?s`; and
* the permitted open escape action schema `Reveal(?X)`.

It then computes, without rule-name hints:

* every source of the trigger action;
* the complete protocol-state ancestry below each source;
* whether the protected term is directly honestly fresh or was accepted under
  an honestly fresh decryption key;
* the destructor shapes materialised in the registry;
* a classification of every protocol `Out` conclusion as a disclosure or as
  protected by an honestly fresh construction-knowledge obligation; and
* the immediate `KU` producer classes and the generic `KD` coverage check.

The result is deliberately untrusted certificate-search state. `AutoNonceCertificates`
translates its output and retains it only after the generic Core checkers accept
the finite certificates; `AutoNonceSources` materializes the trigger
certificate. The structural checker rechecks it directly, with no source
refinement or theorem-specific raw normalizer. This separation keeps search
heuristics outside the soundness boundary.
-/

namespace TamaleanMinimalExample.AutoNonceAnalysis

open TamaleanCore
  TamaleanMinimalExample.Signature
  TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

abbrev TermPattern := protocolSig.GTermPattern
abbrev FactPattern := GFactPattern protocolSig
abbrev ActionPattern := GActionPattern protocolSig

/-- A stable position in the registry and in one of a rule's pattern lists. -/
structure Site where
  ruleIdx : Nat
  itemIdx : Nat
  deriving DecidableEq, Repr

/-- One matched fact origin, with all producer premises instantiated.  Unbound
producer parameters are shifted above the current query's metavariables. -/
structure FactOrigin where
  site : Site
  query : FactPattern
  source : FactPattern
  premises : List FactPattern

/-- One matched action origin, with all emitter premises instantiated. -/
structure ActionOrigin where
  site : Site
  query : ActionPattern
  source : ActionPattern
  premises : List FactPattern

/-- Exhaustively enumerate matchable fact origins by position. -/
def factOrigins (query : FactPattern) : List FactOrigin :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.conclusions.length).filterMap fun ci =>
          match lr.rule.conclusions[ci]? with
          | none => none
          | some source =>
              match matchFactPat source query [] with
              | none => none
              | some sigma =>
                  let off := metaCeil query.metas
                  some
                    { site := ⟨ri, ci⟩
                      query := query
                      source := source
                      premises := lr.rule.premises.map
                        (fun p => p.subst (sigma.toSubstOffset off)) }

/-- Exhaustively enumerate matchable action origins by position. -/
def actionOrigins (query : ActionPattern) : List ActionOrigin :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.actions.length).filterMap fun ai =>
          match lr.rule.actions[ai]? with
          | none => none
          | some source =>
              match matchActionPat source query [] with
              | none => none
              | some sigma =>
                  let off := metaCeil query.metas
                  some
                    { site := ⟨ri, ai⟩
                      query := query
                      source := source
                      premises := lr.rule.premises.map
                        (fun p => p.subst (sigma.toSubstOffset off)) }

/-- A single producer-to-premise edge in a protocol-state ancestry. -/
structure FactHop where
  producer : Site
  query : FactPattern
  premiseIdx : Nat
  next : FactPattern

/-- One path from a root fact to a non-state leaf (`Fr`, `In`, ...). -/
structure FactPath where
  root : FactPattern
  hops : List FactHop
  leaf : FactPattern

private def leafPath (query : FactPattern) : FactPath :=
  { root := query, hops := [], leaf := query }

private def isProtocolState : FactPattern -> Bool
  | .ProtoFact _ _ => true
  | _ => false

/-- Follow every protocol-state producer and every one of its premises.  The
fuel is a search resource only; the returned paths record every selected rule
and premise and are intended to be checked independently. -/
def factAncestry : Nat -> FactPattern -> List FactPath
  | 0, query => [leafPath query]
  | fuel + 1, query =>
      if isProtocolState query then
        let origins := factOrigins query
        if origins.isEmpty then [leafPath query]
        else
          origins.flatMap fun origin =>
            origin.premises.zipIdx.flatMap fun (premise, pi) =>
              (factAncestry fuel premise).map fun tail =>
                { root := query
                  hops :=
                    { producer := origin.site
                      query := query
                      premiseIdx := pi
                      next := premise } :: tail.hops
                  leaf := tail.leaf }
      else [leafPath query]

/-- The ancestry below one trigger emitter. -/
structure TriggerCase where
  origin : ActionOrigin
  paths : List FactPath

def triggerCases (fuel : Nat) (query : ActionPattern) : List TriggerCase :=
  (actionOrigins query).map fun origin =>
    { origin := origin
      paths := origin.premises.flatMap (factAncestry fuel) }

private def freshLeaf? (path : FactPath) : Option TermPattern :=
  match path.leaf with
  | .Fr t => some t
  | _ => none

private def inputLeaf? (path : FactPath) : Option TermPattern :=
  match path.leaf with
  | .In t => some t
  | _ => none

/-- A destructor edge reconstructed from an actual registered rule.  For the
generated `kdApply` rules, `carrier` is its `KD` premise, `result` its `KD`
conclusion, and `requiredKU` its construction-knowledge side premises. -/
structure DestructorShape where
  site : Site
  carrier : TermPattern
  result : TermPattern
  requiredKU : List TermPattern

private def asKD? : FactPattern -> Option TermPattern
  | .KD t => some t
  | _ => none

private def asKU? : FactPattern -> Option TermPattern
  | .KU t => some t
  | _ => none

/-- All materialised destructor shapes, derived without naming `fst`, `snd`, or
`sdec`.  `irecv` is excluded because it has no `KD` premise. -/
def destructorShapes : List DestructorShape :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.conclusions.length).flatMap fun ci =>
          match lr.rule.conclusions[ci]? >>= asKD? with
          | none => []
          | some result =>
              lr.rule.premises.filterMap asKD? |>.map fun carrier =>
                { site := ⟨ri, ci⟩
                  carrier := carrier
                  result := result
                  requiredKU := lr.rule.premises.filterMap asKU? }

/-- One instantiated destructor step in a syntactic extraction path. -/
structure ExtractionStep where
  source : Site
  carrier : TermPattern
  result : TermPattern
  requiredKU : List TermPattern

/-- A finite path from an available carrier to an extracted target. -/
structure ExtractionCert where
  carrier : TermPattern
  target : TermPattern
  steps : List ExtractionStep
  requiredKU : List TermPattern

private def reflExtraction (t : TermPattern) : ExtractionCert :=
  { carrier := t, target := t, steps := [], requiredKU := [] }

/-- Compute every destructor path from the concrete symbolic `carrier` to
`target`.  Valid rewrite rules are subterm-convergent, so a small fuel suffices
for the finite terms in the registry; equality is checked before unfolding. -/
def extractionPaths : Nat -> TermPattern -> TermPattern -> List ExtractionCert
  | 0, target, carrier =>
      if target = carrier then [reflExtraction target] else []
  | fuel + 1, target, carrier =>
      if target = carrier then [reflExtraction target]
      else
        destructorShapes.flatMap fun shape =>
          match matchTermPat shape.carrier carrier [] with
          | none => []
          | some sigma =>
              let result := shape.result.subst sigma.toSubst
              let keys := shape.requiredKU.map (fun k => k.subst sigma.toSubst)
              if result = carrier then []
              else
                (extractionPaths fuel target result).map fun tail =>
                  { carrier := carrier
                    target := target
                    steps :=
                      { source := shape.site
                        carrier := carrier
                        result := result
                        requiredKU := keys } :: tail.steps
                    requiredKU := keys ++ tail.requiredKU }

/-- The property-facing inputs to downstream secrecy-certificate search. -/
structure SecrecyProblem where
  trigger : ActionPattern
  secretTerm : TermPattern
  escape : ActionPattern

/-- Evidence synthesized for one source of the trigger action. -/
inductive TriggerEvidence where
  | directFresh (origin : Site) (fresh : FactPath)
  | acceptedCipher (origin : Site) (input : FactPath)
      (extraction : ExtractionCert) (key : TermPattern) (keyFresh : FactPath)
  | unresolved (origin : Site)

namespace TriggerEvidence

def resolved : TriggerEvidence -> Bool
  | .directFresh .. | .acceptedCipher .. => true
  | .unresolved .. => false

end TriggerEvidence

private def directFreshCandidates (problem : SecrecyProblem)
    (trigger : TriggerCase) : List FactPath :=
  trigger.paths.filter fun path => freshLeaf? path = some problem.secretTerm

private structure AcceptedCandidate where
  input : FactPath
  extraction : ExtractionCert
  key : TermPattern
  keyFresh : FactPath

private def acceptedCandidates (fuel : Nat) (problem : SecrecyProblem)
    (trigger : TriggerCase) : List AcceptedCandidate :=
  trigger.paths.flatMap fun inputPath =>
    match inputLeaf? inputPath with
    | none => []
    | some message =>
        (extractionPaths fuel problem.secretTerm message).flatMap fun extraction =>
          extraction.requiredKU.flatMap fun key =>
            trigger.paths.filterMap fun freshPath =>
              if freshLeaf? freshPath = some key then
                some
                  { input := inputPath
                    extraction := extraction
                    key := key
                    keyFresh := freshPath }
              else none

/-- Classify a trigger source using only its computed ancestry and the
registered destructor shapes.  Direct nonce generation is preferred over the
accepted-cipher case. -/
def classifyTrigger (fuel : Nat) (problem : SecrecyProblem)
    (trigger : TriggerCase) : TriggerEvidence :=
  match (directFreshCandidates problem trigger).head? with
  | some fresh => .directFresh trigger.origin.site fresh
  | none =>
      match (acceptedCandidates fuel problem trigger).head? with
      | some candidate =>
          .acceptedCipher trigger.origin.site candidate.input
            candidate.extraction candidate.key candidate.keyFresh
      | none => .unresolved trigger.origin.site

/-- One protocol `Out` conclusion and the ancestry of the emitting rule's
premises, in the rule's own metavariable scope. -/
structure OutputCase where
  site : Site
  message : TermPattern
  actions : List ActionPattern
  paths : List FactPath

def outputCases (fuel : Nat) : List OutputCase :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.conclusions.length).filterMap fun ci =>
          match lr.rule.conclusions[ci]? with
          | none => none
          | some conclusion =>
              match conclusion with
              | GFactPattern.Out message =>
                  some
                    { site := ⟨ri, ci⟩
                      message := message
                      actions := lr.rule.actions
                      paths := lr.rule.premises.flatMap (factAncestry fuel) }
              | _ => none

/-- Checked-search evidence for a protocol network output.  A disclosure needs
only an action with the formula's escape symbol.  A protected output records the
outer destructor KU obligation and an ancestry path to `Fr(key)`. -/
structure GuardEvidence where
  edge : ExtractionStep
  key : TermPattern
  keyFresh : FactPath

inductive OutputEvidence where
  | disclosed (site : Site) (actionIdx : Nat)
  /-- One guard for every registered destructor edge applicable at the outer
  message constructor.  This list is exhaustive, not a favorable-path choice. -/
  | guarded (site : Site) (guards : List GuardEvidence)
  | unresolved (site : Site)

namespace OutputEvidence

def resolved : OutputEvidence -> Bool
  | .disclosed .. | .guarded .. => true
  | .unresolved .. => false

end OutputEvidence

private def disclosureAction? (problem : SecrecyProblem)
    (actions : List ActionPattern) : Option Nat :=
  (actions.zipIdx.find? fun (action, _) =>
    (matchActionPat problem.escape action []).isSome).map (fun pair => pair.2)

/-- Classify an output.  For protection we only need the first destructor edge:
every nontrivial extraction from an encryption crosses that edge and therefore
requires its KU argument. -/
def classifyOutput (problem : SecrecyProblem) (output : OutputCase) : OutputEvidence :=
  match disclosureAction? problem output.actions with
  | some ai => .disclosed output.site ai
  | none =>
      let edges := destructorShapes.filterMap fun shape =>
        match matchTermPat shape.carrier output.message [] with
        | none => none
        | some sigma =>
            let result := shape.result.subst sigma.toSubst
            let keys := shape.requiredKU.map (fun k => k.subst sigma.toSubst)
            some
              { source := shape.site
                carrier := output.message
                result := result
                requiredKU := keys }
      let guard? (edge : ExtractionStep) : Option GuardEvidence :=
        edge.requiredKU.findSome? fun key =>
          output.paths.findSome? fun path =>
            if freshLeaf? path = some key then
              some { edge := edge, key := key, keyFresh := path }
            else none
      if edges.isEmpty then .unresolved output.site
      else
        match edges.mapM guard? with
        | some guards => .guarded output.site guards
        | none => .unresolved output.site

/-- Immediate construction-knowledge source classes needed by the generic
fresh-knowledge induction. -/
inductive KUProducerKind where
  | coerce
  | publicConstant
  | generatedFresh
  | constructorApply
  | unsupported
  deriving DecidableEq, Repr

structure KUProducerCase where
  site : Site
  kind : KUProducerKind

private def sameUnaryFact (expected : FactPattern) : List FactPattern -> Bool
  | [actual] => actual = expected
  | _ => false

private def isConstConditionFor (t : TermPattern) : List (GTermCondition protocolSig.toGTermSignature) -> Bool
  | [.isConst actual] => actual = t
  | _ => false

private def classifyKUConclusion (lr : GLawfulProtocolRule protocolSig)
    (t : TermPattern) : KUProducerKind :=
  match t with
  | .func _ args =>
      if lr.rule.premises = args.map GFactPattern.KU then .constructorApply
      else .unsupported
  | _ =>
      if sameUnaryFact (.KD t) lr.rule.premises then .coerce
      else if sameUnaryFact (.Fr t) lr.rule.premises then .generatedFresh
      else if lr.rule.premises.isEmpty && isConstConditionFor t lr.rule.sideConditions then
        .publicConstant
      else .unsupported

/-- Classify every actual `KU` conclusion in the registry. -/
def kuProducerCases : List KUProducerCase :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr =>
        (List.range lr.rule.conclusions.length).filterMap fun ci =>
          match lr.rule.conclusions[ci]? with
          | none => none
          | some conclusion =>
              match conclusion with
              | GFactPattern.KU t =>
                  some { site := ⟨ri, ci⟩, kind := classifyKUConclusion lr t }
              | _ => none

def KUProducerCase.supported (c : KUProducerCase) : Bool :=
  c.kind != .unsupported

/-- The complete finite secrecy-certificate search result. -/
structure Analysis where
  triggers : List TriggerEvidence
  outputs : List OutputEvidence
  kuProducers : List KUProducerCase
  kdCovered : Bool

/-- Search acceptance is deliberately syntactic.  The result gains semantic
force only after the generic Core certificate checkers independently replay
the recorded paths and origin coverage. -/
def Analysis.accepted (analysis : Analysis) : Bool :=
  !analysis.triggers.isEmpty
    && analysis.triggers.all TriggerEvidence.resolved
    && analysis.outputs.all OutputEvidence.resolved
    && analysis.kuProducers.all KUProducerCase.supported
    && analysis.kdCovered

/-- Run the default analysis.  The only inputs are the formula-derived problem
and a fuel bound for finite protocol-state ancestry. -/
def analyze (problem : SecrecyProblem) (fuel : Nat := 8) : Analysis :=
  { triggers := (triggerCases fuel problem.trigger).map (classifyTrigger fuel problem)
    outputs := (outputCases fuel).map (classifyOutput problem)
    kuProducers := kuProducerCases
    kdCovered := DeductionBoundary.kdSourceCoverCheck registry axioms }

/-- The exact query extracted from the requested secrecy property. -/
def nonceProblem : SecrecyProblem :=
  { trigger := .ProtoAction .secret [mv 0, mv 1, mv 2]
    secretTerm := mv 2
    escape := .ProtoAction .reveal [mv 3] }

/-- The registry and plan-step patterns suffice to synthesize every finite case
needed by the checked trigger-secrecy certificate. -/
example : (analyze nonceProblem).accepted = true := by
  native_decide

/-- There are exactly the two computed `Secret` origins, and both are resolved
without an origin hint. -/
example : (analyze nonceProblem).triggers.length = 2 := by
  native_decide

example : (analyze nonceProblem).triggers.all TriggerEvidence.resolved = true := by
  native_decide

private def ruleNameAt (site : Site) : String :=
  (registry.rules[site.ruleIdx]?).map (fun lr => lr.rule.name) |>.getD "<missing>"

private def TriggerEvidence.summary : TriggerEvidence -> String × String
  | .directFresh site _ => (ruleNameAt site, "direct-fresh")
  | .acceptedCipher site .. => (ruleNameAt site, "accepted-cipher")
  | .unresolved site => (ruleNameAt site, "unresolved")

/-- The responder source is inferred through its accepted first ciphertext;
the initiator source is inferred through the `Fr(s)` ancestry. -/
example : (analyze nonceProblem).triggers.map TriggerEvidence.summary =
    [("b2Send", "accepted-cipher"), ("a2Receive", "direct-fresh")] := by
  native_decide

/-- Every protocol output is classified from its action label, outer destructor
shape, and computed key ancestry. -/
example : (analyze nonceProblem).outputs.length = 3 := by
  native_decide

example : (analyze nonceProblem).outputs.all OutputEvidence.resolved = true := by
  native_decide

private def OutputEvidence.summary : OutputEvidence -> String × String
  | .disclosed site _ => (ruleNameAt site, "disclosed")
  | .guarded site .. => (ruleNameAt site, "guarded")
  | .unresolved site => (ruleNameAt site, "unresolved")

example : (analyze nonceProblem).outputs.map OutputEvidence.summary =
    [("revealPsk", "disclosed"), ("i1Send", "guarded"),
     ("b2Send", "guarded")] := by
  native_decide

/-- The search state also contains the three generated destructor edges and the
six possible immediate KU producers (`coerce`, public, generated fresh, and the
three constructor rules). -/
example : destructorShapes.length = 3 := by
  native_decide

example : (analyze nonceProblem).kuProducers.length = 6 := by
  native_decide

example : (analyze nonceProblem).kuProducers.all KUProducerCase.supported = true := by
  native_decide

/-- The generic KD coverage condition is discovered from the registry and the
declared rewrite axioms, not asserted as a protocol theorem. -/
example : (analyze nonceProblem).kdCovered = true := by
  native_decide

end TamaleanMinimalExample.AutoNonceAnalysis
