module

public import Tamalean.Examples.DH.Model
public import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
public import Tamalean.Metatheory.Proof.Sources.TraceFacts
public import Tamalean.Engine.Proof.Checker.RefutationChecker
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
meta import Tamalean.Metatheory.Proof.Sources.TraceFacts
meta import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# DH normalization at every semantic boundary

The registry selected by `builtins: diffie-hellman` normalizes at every semantic ingress: rule
premises, labels, conclusions, trace queries, reachable-state queries, formulas and constraints.
Consequently the DH shared key — Alice's `Y^x` (with `Y = g^y`) and Bob's `X^y` (with `X = g^x`)
— is represented by one syntactic normal form, `g^(x*y)`, everywhere after rule evaluation.  The
carrier is the model's whole theory (`registry.theory`): Tamarin's DH theory, with `dh.spthy`'s
destructor equations and its ground equation on top.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.DHNormalization

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH.Dh

abbrev T := GTerm protocolSig.toGTermSignature

private def g : T := .const "g"
private def x : T := .fresh 0
private def y : T := .fresh 1
private def z : T := .fresh 2
private def e (a b : T) : T := .func Fun.exp [a, b]
private def m (a b : T) : T := .func Fun.mult [a, b]

/-- The normal form of the shared key: base `g`, exponent the product `~0*~1`. -/
private def canonicalKey : T := e g (m x y)
/-- Alice's spelling of it, `(g^~1)^~0`. -/
private def noncanonicalKey : T := e (e g y) x

-- The DH agreement: `(g^y)^x` and `(g^x)^y` share a normal form, and it is `g^(x*y)`.
example : registry.theory.normTerm (e (e g x) y) = registry.theory.normTerm noncanonicalKey := by
  decide
example : registry.theory.normTerm noncanonicalKey = canonicalKey := by decide

-- The raw syntax is genuinely different before normalization.
example : e (e g x) y ≠ noncanonicalKey := by decide

-- Deeper towers commute in any exponent order.
example :
    registry.theory.normTerm (e (e (e g x) y) z)
      = registry.theory.normTerm (e (e (e g z) x) y) := by decide

-- Distinct exponents stay distinct (the procedure is not collapsing).
example : registry.theory.normTerm (e g x) ≠ registry.theory.normTerm (e g y) := by decide

-- Idempotence on these terms.
example :
    registry.theory.normTerm (registry.theory.normTerm noncanonicalKey)
      = registry.theory.normTerm noncanonicalKey := by decide

/-! ## Normalization at the semantic boundary

The two registered rules below deliberately contain the noncanonical exponent
order.  The first produces a persistent `ProtoFact`; the second has that fact
as a genuine premise, checks a freshness side condition on its variable `?0`
(which its step binds to the fresh name `x`), emits a `ProtoAction`, and
produces an `Out` fact.  Thus the regression covers every rule projection
and a state transition that really consumes/checks a premise. -/

private def agentA : T := .const "A"
private def roleI : T := .const "I"
private def roleR : T := .const "R"

private def rawSessionFact : GFact protocolSig :=
  .ProtoFact .Sk [agentA, noncanonicalKey]

private def normalizedSessionFact : GFact protocolSig :=
  .ProtoFact .Sk [agentA, canonicalKey]

private def rawCommit : GAction protocolSig :=
  .ProtoAction .Commit [roleI, roleR, noncanonicalKey]

private def normalizedCommit : GAction protocolSig :=
  .ProtoAction .Commit [roleI, roleR, canonicalKey]

private def seedRuleData : GProtocolRule protocolSig where
  name := "dh_normalization_seed"
  params := []
  premises := []
  actions := []
  conclusions := [
    .ProtoFact .Sk [agentA.toPattern, noncanonicalKey.toPattern]]

private def seedRule : GLawfulProtocolRule protocolSig where
  rule := seedRuleData
  role := .protocol
  valid := by decide

private def consumeRuleData : GProtocolRule protocolSig where
  name := "dh_normalization_consume"
  params := [⟨0⟩]
  premises := [
    .ProtoFact .Sk [agentA.toPattern, noncanonicalKey.toPattern]]
  actions := [
    .ProtoAction .Commit
      [roleI.toPattern, roleR.toPattern, noncanonicalKey.toPattern]]
  conclusions := [.Out (noncanonicalKey.toPattern)]
  sideConditions := [.isFresh (.metaVar ⟨0⟩)]

private def consumeRule : GLawfulProtocolRule protocolSig where
  rule := consumeRuleData
  role := .protocol
  valid := by decide

private def normalizationRegistry : GRuleRegistry protocolSig where
  rules := [seedRule, consumeRule]

private instance : RegistryCarrier normalizationRegistry := ⟨registry.theory⟩

private def seedStep : GStep protocolSig where
  lawfulRule := seedRule
  valuation := fun _ => g
  theory := normalizationRegistry.theory

private def consumeStep : GStep protocolSig where
  lawfulRule := consumeRule
  valuation := fun _ => x
  theory := normalizationRegistry.theory

private def stateAfterSeed : GState protocolSig :=
  ⟨0, {normalizedSessionFact}⟩

private def finalState : GState protocolSig :=
  ⟨{.Out canonicalKey}, {normalizedSessionFact}⟩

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
    ∀ ra ∈ ([seedStep, consumeStep] : GDetailedTrace protocolSig),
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

private def formulaQuery : TraceFormula protocolSig :=
  .and
    (.action
      (.ProtoAction .Commit
        [roleI.toPattern, roleR.toPattern, noncanonicalKey.toPattern]) ⟨0⟩)
    (.mEq (noncanonicalKey.toPattern) (canonicalKey.toPattern))

private def noTerms : protocolSig.TermValuation := fun _ => g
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
private def quantifiedEquality : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ (.mEq (.metaVar ⟨0⟩) (canonicalKey.toPattern))

example : quantifiedEquality.evalT normalizationRegistry.theory
    [seedStep, consumeStep] noTerms atConsumer := by
  refine ⟨noncanonicalKey, by trivial, ?_⟩
  change normalizationRegistry.theory.normTerm
      (normalizationRegistry.theory.normTerm noncanonicalKey) =
    normalizationRegistry.theory.normTerm canonicalKey
  decide

private def observedConstraint :
    Tamalean.Engine.Refutation.Checker.Constraint protocolSig :=
  Tamalean.Engine.Refutation.Checker.Constraint.observed
    (.ProtoAction .Commit
      [roleI.toPattern, roleR.toPattern, noncanonicalKey.toPattern]) ⟨0⟩

example (π : Nat → Nat → Option (Nat × Nat)) : observedConstraint.holds normalizationRegistry
    [seedStep, consumeStep] noTerms atConsumer π := by
  change ∃ h : 1 < 2, normalizedCommit ∈ consumeStep.label
  exact ⟨by decide, by decide⟩

private def equalityConstraint :
    Tamalean.Engine.Refutation.Checker.Constraint protocolSig :=
  Tamalean.Engine.Refutation.Checker.Constraint.eqTerm
    (noncanonicalKey.toPattern) (canonicalKey.toPattern)

example (π : Nat → Nat → Option (Nat × Nat)) : equalityConstraint.holds normalizationRegistry
    [seedStep, consumeStep] noTerms atConsumer π := by
  change normalizationRegistry.theory.normTerm noncanonicalKey =
    normalizationRegistry.theory.normTerm canonicalKey
  decide

end Tamalean.Test.Semantics.DHNormalization
