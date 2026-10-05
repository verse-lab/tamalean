import TamaleanMinimalExample.DhTranslated
import TamaleanTheories.DH.Normalize
import TamaleanCore.Proof.Constraints.Constraint
import TamaleanCore.Proof.Sources.SourceSets

/-!
# DH normalization in the translated model

The user-facing input is the normalizer selected by `builtins: diffie-hellman`.
The framework invokes it at every semantic ingress: rule premises, labels,
conclusions, trace queries, and reachable-state queries.  Consequently the DH
shared key — Alice's `Y^x` (with `Y = g^y`) and Bob's `X^y` (with `X = g^x`) —
is represented by one syntactic normal form everywhere after rule evaluation.

The current certified theory is intentionally narrower than Tamarin's complete
DH message theory: it canonicalizes exponent towers modulo permutation of their
exponents.  The translated model only uses that fragment; multiplication and
inverses of exponents are not present in its signature.
-/

namespace TamaleanMinimalExample.DHNormalizeDemo

open TamaleanCore TamaleanTheories.DH

abbrev T := GTerm Dh.protocolSig.toGTermSignature

private def g : T := .const "g"
private def x : T := .fresh 0
private def y : T := .fresh 1
private def z : T := .fresh 2
private def e (a b : T) : T := .func Dh.Fun.exp [a, b]

private def canonicalKey : T := e (e g x) y
private def noncanonicalKey : T := e (e g y) x

-- The DH agreement: `(g^y)^x` and `(g^x)^y` share a normal form.
example : dhNorm Dh.Fun.exp canonicalKey = dhNorm Dh.Fun.exp noncanonicalKey := by decide

-- The raw syntax is genuinely different before normalization.
example : canonicalKey ≠ noncanonicalKey := by decide

-- Deeper towers commute in any exponent order.
example :
    dhNorm Dh.Fun.exp (e (e (e g x) y) z) = dhNorm Dh.Fun.exp (e (e (e g z) x) y) := by decide

-- Distinct exponent multisets stay distinct (the procedure is not collapsing).
example : dhNorm Dh.Fun.exp (e g x) ≠ dhNorm Dh.Fun.exp (e g y) := by decide

-- Idempotence on these terms.
example :
    dhNorm Dh.Fun.exp (dhNorm Dh.Fun.exp (e (e g y) x))
      = dhNorm Dh.Fun.exp (e (e g y) x) := by decide

-- The canonical form: base `g` with exponents sorted `[~0, ~1]`.
#eval dhNorm Dh.Fun.exp (e (e g y) x)   -- exp(exp($g, ~0), ~1)

/-! ## Normalization at the semantic boundary

The two registered rules below deliberately contain the noncanonical exponent
order.  The first produces a persistent `ProtoFact`; the second has that fact
as a genuine premise, checks a freshness side condition, emits a `ProtoAction`,
and produces an `Out` fact.  Thus the regression covers every rule projection
and a state transition that really consumes/checks a premise. -/

private def agentA : T := .const "A"
private def roleI : T := .const "I"
private def roleR : T := .const "R"

private def rawSessionFact : GFact Dh.protocolSig :=
  .ProtoFact .Sk [agentA, noncanonicalKey]

private def normalizedSessionFact : GFact Dh.protocolSig :=
  .ProtoFact .Sk [agentA, canonicalKey]

private def rawCommit : GAction Dh.protocolSig :=
  .ProtoAction .Commit [roleI, roleR, noncanonicalKey]

private def normalizedCommit : GAction Dh.protocolSig :=
  .ProtoAction .Commit [roleI, roleR, canonicalKey]

private def seedRuleData : GProtocolRule Dh.protocolSig where
  name := "dh_normalization_seed"
  params := []
  premises := []
  actions := []
  conclusions := [
    .ProtoFact .Sk [.concrete agentA, .concrete noncanonicalKey]]

private def seedRule : GLawfulProtocolRule Dh.protocolSig where
  rule := seedRuleData
  role := .protocol
  valid := by decide

private def consumeRuleData : GProtocolRule Dh.protocolSig where
  name := "dh_normalization_consume"
  params := []
  premises := [
    .ProtoFact .Sk [.concrete agentA, .concrete noncanonicalKey]]
  actions := [
    .ProtoAction .Commit
      [.concrete roleI, .concrete roleR, .concrete noncanonicalKey]]
  conclusions := [.Out (.concrete noncanonicalKey)]
  sideConditions := [.isFresh (.concrete x)]

private def consumeRule : GLawfulProtocolRule Dh.protocolSig where
  rule := consumeRuleData
  role := .protocol
  valid := by decide

private def normalizationRegistry : GRuleRegistry Dh.protocolSig where
  rules := [seedRule, consumeRule]
  theory := Dh.registry.theory

private def seedStep : GStep Dh.protocolSig where
  lawfulRule := seedRule
  valuation := fun _ => g
  theory := normalizationRegistry.theory

private def consumeStep : GStep Dh.protocolSig where
  lawfulRule := consumeRule
  valuation := fun _ => g
  theory := normalizationRegistry.theory

private def stateAfterSeed : GState Dh.protocolSig :=
  ⟨0, {normalizedSessionFact}⟩

private def finalState : GState Dh.protocolSig :=
  ⟨{.Out canonicalKey}, {normalizedSessionFact}⟩

-- The registry generated from `builtins: diffie-hellman-commutation` carries the DH theory
-- — now *composed* with the model's own `equations:`, which are folded into the carrier as
-- destructor rules (`RTheory.withDestructors`).  So the carrier is the combined rewrite
-- theory, not the builtin on its own.
example : Dh.registry.theory = GTheory.ofRTheory Dh.rtheory := rfl

-- The composition is conservative over the builtin: on destructor-free terms — every term
-- this file exhibits, and every term a trace ever exhibits — the combined normalizer *is*
-- the DH one, so everything below still reads as DH normalization.
example (t : Dh.protocolSig.GTerm) (ht : destrFree Dh.destructors t = true) :
    Dh.registry.theory.normTerm t
      = (TamaleanTheories.DH.theory Dh.protocolSig Dh.Fun.exp).normTerm t :=
  withDestructors_rNorm_eq _ Dh.destructors _ _ t ht

-- `TamaleanTheories.DH.theory` is the AC-engine instance `AC.towerSpec₁`, definitionally, at a generic term.
example (t : Dh.protocolSig.GTerm) :
    (TamaleanTheories.DH.theory Dh.protocolSig Dh.Fun.exp).normTerm t = AC.acNorm (AC.towerSpec₁ Dh.Fun.exp) t := rfl

-- Noncanonical rule syntax becomes canonical in all four semantic checks/projections.
example : seedStep.conclusion = {normalizedSessionFact} := by decide
example : consumeStep.premise = {normalizedSessionFact} := by decide
example : consumeStep.label = {normalizedCommit} := by decide
example : consumeStep.conclusion = {GFact.Out canonicalKey} := by decide
example : consumeStep.sideConditionsHold := by decide

private theorem seedTransition :
    GTransition normalizationRegistry initialState seedStep stateAfterSeed :=
  GTransition.mk' seedStep initialState
    (by simp [normalizationRegistry, seedStep])
    rfl
    (by decide)
    (by decide)
    (by decide)
    (by decide)

private theorem consumeTransition :
    GTransition normalizationRegistry stateAfterSeed consumeStep finalState :=
  GTransition.mk' consumeStep stateAfterSeed
    (by simp [normalizationRegistry, consumeStep])
    rfl
    (by decide)
    (by decide)
    (by decide)
    (by decide)

private theorem seedSteps :
    GSteps normalizationRegistry initialState [seedStep] stateAfterSeed :=
  GSteps.ext (GSteps.refl initialState) seedTransition

private theorem normalizationSteps :
    GSteps normalizationRegistry initialState [seedStep, consumeStep] finalState :=
  GSteps.ext seedSteps consumeTransition

private theorem normalizationTrace :
    normalizationRegistry.DetailedTraces [seedStep, consumeStep] :=
  ⟨finalState, normalizationSteps⟩

-- The semantic invariant certifies both the stored trace data and the reached state.
example : normalizationRegistry.theory.FactNormalized normalizedSessionFact := by
  exact seedStep.conclusion_normalized _ (by decide)

example : normalizationRegistry.theory.ActionNormalized normalizedCommit := by
  exact consumeStep.label_normalized _ (by decide)

example : finalState.Normalized normalizationRegistry.theory := by
  exact consumeTransition.normalized (seedTransition.normalized
    (initialState_normalized normalizationRegistry.theory)
  )

example :
    ∀ ra ∈ ([seedStep, consumeStep] : GDetailedTrace Dh.protocolSig),
      (∀ f ∈ ra.premise, normalizationRegistry.theory.FactNormalized f) ∧
      (∀ a ∈ ra.label, normalizationRegistry.theory.ActionNormalized a) ∧
      (∀ f ∈ ra.conclusion, normalizationRegistry.theory.FactNormalized f) := by
  intro ra hra
  exact (normalizationRegistry.detailedTrace_normalized normalizationTrace).1 ra hra |>.2

-- Raw and canonical trace queries reduce to the same syntactic membership test.
example : normalizationRegistry.actionAtIdx
    [seedStep, consumeStep] rawCommit 1 := by
  unfold GRuleRegistry.actionAtIdx GDetailedTrace.actionAtIdx
  refine ⟨by decide, ?_⟩
  decide

example : normalizationRegistry.actionAtIdx
    [seedStep, consumeStep] normalizedCommit 1 := by
  unfold GRuleRegistry.actionAtIdx GDetailedTrace.actionAtIdx
  refine ⟨by decide, ?_⟩
  decide

-- Reachable-state queries normalize `ProtoFact` arguments too.
example : normalizationRegistry.factOccursAt
    [seedStep, consumeStep] rawSessionFact 1 := by
  unfold GRuleRegistry.factOccursAt
  refine ⟨[seedStep], [consumeStep], stateAfterSeed, rfl, rfl, seedSteps, ?_⟩
  change normalizationRegistry.theory.normFact rawSessionFact ∈
      stateAfterSeed.linear ∨
      normalizationRegistry.theory.normFact rawSessionFact ∈
      stateAfterSeed.persistent
  right
  decide

example : normalizationRegistry.factOccursAt
    [seedStep, consumeStep] normalizedSessionFact 1 := by
  unfold GRuleRegistry.factOccursAt
  refine ⟨[seedStep], [consumeStep], stateAfterSeed, rfl, rfl, seedSteps, ?_⟩
  change normalizationRegistry.theory.normFact normalizedSessionFact ∈
      stateAfterSeed.linear ∨
      normalizationRegistry.theory.normFact normalizedSessionFact ∈
      stateAfterSeed.persistent
  right
  decide

-- The final `Out` fact is likewise found under either spelling.
example : normalizationRegistry.factOccursAt
    [seedStep, consumeStep] (GFact.Out noncanonicalKey) 2 := by
  unfold GRuleRegistry.factOccursAt
  refine ⟨[seedStep, consumeStep], [], finalState, by simp, rfl,
    normalizationSteps, ?_⟩
  change normalizationRegistry.theory.normFact (GFact.Out noncanonicalKey) ∈
      finalState.linear ∨
      normalizationRegistry.theory.normFact (GFact.Out noncanonicalKey) ∈
      finalState.persistent
  left
  decide

-- Source-refinement reachability uses the same normalized query boundary.
example : ReachableFactBefore normalizationRegistry
    [seedStep, consumeStep] 2 rawSessionFact := by
  refine ⟨1, by decide, stateAfterSeed, seedSteps, ?_⟩
  change normalizationRegistry.theory.normFact rawSessionFact ∈
      stateAfterSeed.linear ∨
      normalizationRegistry.theory.normFact rawSessionFact ∈
      stateAfterSeed.persistent
  right
  decide

/-! ## Formula and constraint boundaries

The formula query uses the noncanonical key while the trace stores only the
canonical action.  Its second conjunct exercises equality modulo the registry
theory. -/

private def formulaQuery : TraceFormula Dh.protocolSig :=
  .and
    (.action
      (.ProtoAction .Commit
        [.concrete roleI, .concrete roleR, .concrete noncanonicalKey]) ⟨0⟩)
    (.mEq (.concrete noncanonicalKey) (.concrete canonicalKey))

private def noTerms : Dh.protocolSig.TermValuation := fun _ => g
private def atConsumer : TimeValuation := fun _ => 1

example : formulaQuery.evalT normalizationRegistry.theory
    [seedStep, consumeStep] noTerms atConsumer := by
  simp only [formulaQuery, TraceFormula.evalT]
  constructor
  · change ∃ h : 1 < 2, normalizedCommit ∈ consumeStep.label
    exact ⟨by decide, by decide⟩
  · change normalizationRegistry.theory.normTerm noncanonicalKey =
      normalizationRegistry.theory.normTerm canonicalKey
    decide

-- Message quantifiers canonicalize their witness before binding it.
private def quantifiedEquality : TraceFormula Dh.protocolSig :=
  .exM .msg ⟨0⟩ (.mEq (.metaVar ⟨0⟩) (.concrete canonicalKey))

example : quantifiedEquality.evalT normalizationRegistry.theory
    [seedStep, consumeStep] noTerms atConsumer := by
  refine ⟨noncanonicalKey, by trivial, ?_⟩
  change normalizationRegistry.theory.normTerm
      (normalizationRegistry.theory.normTerm noncanonicalKey) =
    normalizationRegistry.theory.normTerm canonicalKey
  decide

private def observedConstraint :
    TamaleanCore.Refutation.Checker.Constraint Dh.protocolSig :=
  TamaleanCore.Refutation.Checker.Constraint.observed
    (.ProtoAction .Commit
      [.concrete roleI, .concrete roleR, .concrete noncanonicalKey]) ⟨0⟩

example : observedConstraint.holds normalizationRegistry
    [seedStep, consumeStep] noTerms atConsumer := by
  change ∃ h : 1 < 2, normalizedCommit ∈ consumeStep.label
  exact ⟨by decide, by decide⟩

private def equalityConstraint :
    TamaleanCore.Refutation.Checker.Constraint Dh.protocolSig :=
  TamaleanCore.Refutation.Checker.Constraint.eqTerm
    (.concrete noncanonicalKey) (.concrete canonicalKey)

example : equalityConstraint.holds normalizationRegistry
    [seedStep, consumeStep] noTerms atConsumer := by
  change normalizationRegistry.theory.normTerm noncanonicalKey =
    normalizationRegistry.theory.normTerm canonicalKey
  decide

end TamaleanMinimalExample.DHNormalizeDemo
