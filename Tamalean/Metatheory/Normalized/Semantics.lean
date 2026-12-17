module

public import Tamalean.Metatheory.Normalized.RegistrySound
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Tamalean.Metatheory.Theory.TheorySound

/-!
# Trace semantics

The meaning of a protocol, derived entirely from its registry: a step is "some
registered rule fired with some parameter valuation" (`GProtocolRule.Fires`,
`GRuleRegistry.Fires`).  There is no separate built-in rule relation —
the attacker rules are ordinary registry entries.

States are multisets of facts with Tamarin's persistent-fact discipline:
persistent facts (`!F`) are only checked (not consumed) by premises and have
multiplicity at most one; linear facts are consumed.

A *detailed trace* is a sequence of *steps*: each `GStep` records which
registered rule fired and with which valuation; its premises/label/conclusion
are *computed* from that, not carried separately.  Trace validity
(`GDetailedTrace.FreshUnique`) imposes the freshness discipline that the `fr`
step alone cannot: every fresh name is generated at most once, that is, two steps
whose labels contain the same built-in `Fresh t` are one step.  The discipline is
stated on the observable labels.  Tamarin's Fresh rule logs no action, and Tamarin states
the discipline on rule instances instead (constraint rule DG4);
`GRuleRegistry.freshUnique_iff_freshInstanceUnique` (`Freshness.lean`) proves the two
readings equivalent on the traces of every registry that passes
`GRuleRegistry.frFromFreshB`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Facts in bulk: premises, labels, conclusions, persistence filters
-- ============================================================================

abbrev Premise (Sig : GProtocolSignature) := Multiset (GFact Sig)
abbrev Conclusion (Sig : GProtocolSignature) := Multiset (GFact Sig)
abbrev ActionLabel (Sig : GActionSignature) := Multiset (GAction Sig)
abbrev GTrace (Sig : GActionSignature) := List (ActionLabel Sig)

/-- The persistent facts of a multiset, as a set (persistent facts have
multiplicity at most one in states). -/
def filterPersistent (s : Multiset (GFact Sig)) : Finset (GFact Sig) :=
  (s.filter fun f => f.isPersistent = true).toFinset

/-- The linear (non-persistent) facts of a multiset. -/
def filterLinear (s : Multiset (GFact Sig)) : Multiset (GFact Sig) :=
  s.filter fun f => f.isPersistent = false

-- ============================================================================
-- States
-- ============================================================================

/-- A protocol state: a multiset of linear facts and a set of persistent
facts. -/
structure GState (Sig : GProtocolSignature) where
  linear : Multiset (GFact Sig)
  persistent : Finset (GFact Sig)

-- The derived `DecidableEq` would use `Eq.rec`, which gets kernel-stuck on
-- the quotient-backed fields; this formulation keeps `decide` usable on
-- concrete states.
instance : DecidableEq (GState Sig) := fun s s' =>
  decidable_of_iff (s.linear = s'.linear ∧ s.persistent = s'.persistent)
    (by cases s; cases s'; simp)

instance : Membership (GFact Sig) (GState Sig) :=
  ⟨fun s f => f ∈ s.linear ∨ f ∈ s.persistent⟩

@[simp] def initialState : GState Sig := ⟨0, ∅⟩

/-- Every fact stored in a state is a fixed point of the selected theory's
normalizer. -/
def GState.Normalized (T : GTheory Sig) (s : GState Sig) : Prop :=
  (∀ f ∈ s.linear, T.FactNormalized f) ∧
  (∀ f ∈ s.persistent, T.FactNormalized f)

@[simp] theorem initialState_normalized (T : GTheory Sig) :
    (initialState : GState Sig).Normalized T := by
  simp [GState.Normalized]

-- ============================================================================
-- Firing a step
-- ============================================================================

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A rule fires under parameter valuation `ρ`: the premises, action
label, and conclusions are the `ρ`-instances of the step's patterns, and the
side conditions hold. -/
def GProtocolRule.Fires (step : GProtocolRule Sig) (ρ : Sig.TermValuation)
    (P : Premise Sig) (L : ActionLabel Sig) (Q : Conclusion Sig)
    (T : GTheory Sig := GTheory.free Sig) : Prop :=
  P = ↑(step.premises.map (·.evalT T ρ))
    ∧ L = ↑(step.actions.map (·.evalT T ρ))
    ∧ Q = ↑(step.conclusions.map (·.evalT T ρ))
    ∧ ∀ c ∈ step.sideConditions, c.evalT T ρ

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The protocol's rule relation, derived from the registry: some registered
rule fired with some valuation. -/
def GRuleRegistry.Fires (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (P : Premise Sig) (L : ActionLabel Sig) (Q : Conclusion Sig) : Prop :=
  ∃ lawfulRule ∈ registry.rules, ∃ ρ,
    lawfulRule.rule.Fires ρ P L Q registry.theory

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Rule applications and the step relation
-- ============================================================================

/-- A step: one node of a detailed trace, recording which rule fired and with
which valuation.  Premises, label, and conclusion are computed, not carried. -/
structure GStep (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature] where
  lawfulRule : GLawfulProtocolRule Sig
  valuation : Sig.TermValuation
  /-- The theory used to evaluate this rule instance.  Valid transitions require
  it to be exactly the enclosing registry's theory. -/
  theory : GTheory Sig := GTheory.free Sig

namespace GStep

def premise (step : GStep Sig) : Premise Sig :=
  ↑(step.lawfulRule.rule.premises.map (·.evalT step.theory step.valuation))

def label (step : GStep Sig) : ActionLabel Sig :=
  ↑(step.lawfulRule.rule.actions.map (·.evalT step.theory step.valuation))

def conclusion (step : GStep Sig) : Conclusion Sig :=
  ↑(step.lawfulRule.rule.conclusions.map (·.evalT step.theory step.valuation))

def sideConditionsHold (step : GStep Sig) : Prop :=
  ∀ c ∈ step.lawfulRule.rule.sideConditions, c.evalT step.theory step.valuation

instance (step : GStep Sig) : Decidable step.sideConditionsHold :=
  List.decidableBAll _ _

/-- All facts/actions exposed by a step are normalized by construction. -/
theorem premise_normalized (step : GStep Sig) :
    ∀ f ∈ step.premise, step.theory.FactNormalized f := by
  intro f hf
  rw [premise, Multiset.mem_coe, List.mem_map] at hf
  obtain ⟨F, _, rfl⟩ := hf
  exact step.theory.normFact_normalized (F.eval step.valuation)

theorem label_normalized (step : GStep Sig) :
    ∀ a ∈ step.label, step.theory.ActionNormalized a := by
  intro a ha
  rw [label, Multiset.mem_coe, List.mem_map] at ha
  obtain ⟨A, _, rfl⟩ := ha
  exact step.theory.normAction_normalized (A.eval step.valuation)

theorem conclusion_normalized (step : GStep Sig) :
    ∀ f ∈ step.conclusion, step.theory.FactNormalized f := by
  intro f hf
  rw [conclusion, Multiset.mem_coe, List.mem_map] at hf
  obtain ⟨F, _, rfl⟩ := hf
  exact step.theory.normFact_normalized (F.eval step.valuation)

theorem fires (step : GStep Sig) (hside : step.sideConditionsHold) :
    step.lawfulRule.rule.Fires step.valuation step.premise step.label step.conclusion
      step.theory :=
  ⟨rfl, rfl, rfl, hside⟩

end GStep

/-- The transition relation — performing one step, with Tamarin's
persistent-fact semantics:

* persistent premises are checked via set membership (not consumed);
* linear premises are consumed from the state;
* persistent conclusions are added via set union;
* linear conclusions are added to the multiset. -/
inductive GTransition (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    GState Sig → GStep Sig → GState Sig → Prop where
  | mk (ra : GStep Sig) (frame : GState Sig)
      (hmem : ra.lawfulRule ∈ registry.rules)
      (htheory : ra.theory = registry.theory)
      (hside : ra.sideConditionsHold)
      (hpers : filterPersistent ra.premise ⊆ frame.persistent) :
      GTransition registry
        ⟨frame.linear + filterLinear ra.premise, frame.persistent⟩ ra
        ⟨frame.linear + filterLinear ra.conclusion,
         frame.persistent ∪ filterPersistent ra.conclusion⟩

/-- Transition constructor for explicitly given states: instead of requiring
the states to be in the constructor's syntactic form, take (decidable) state
equalities.  This is what concrete-trace proofs use, discharging the
equalities by `decide`. -/
theorem GTransition.mk' {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ra : GStep Sig) (frame : GState Sig)
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    (hpers : filterPersistent ra.premise ⊆ frame.persistent)
    {s s' : GState Sig}
    (hpre : s = ⟨frame.linear + filterLinear ra.premise, frame.persistent⟩)
    (hpost : s' = ⟨frame.linear + filterLinear ra.conclusion,
        frame.persistent ∪ filterPersistent ra.conclusion⟩) :
    GTransition registry s ra s' := by
  subst hpre hpost
  exact .mk ra frame hmem htheory hside hpers

/-- A valid transition evaluates its step with the enclosing registry's
theory; a step cannot smuggle a different normalizer into a trace. -/
theorem GTransition.theory_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s') :
    ra.theory = registry.theory := by
  cases h
  assumption

/-- A transition from a normalized state produces another normalized state. -/
theorem GTransition.normalized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.Normalized registry.theory) : s'.Normalized registry.theory := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    constructor
    · intro f hf
      rw [Multiset.mem_add] at hf
      rcases hf with hframe | hconclusion
      · exact hs.1 f (by exact Multiset.mem_add.mpr (.inl hframe))
      · have hf' := (Multiset.mem_filter.mp hconclusion).1
        rw [← htheory]
        exact ra.conclusion_normalized f hf'
    · intro f hf
      rw [Finset.mem_union] at hf
      rcases hf with hframe | hconclusion
      · exact hs.2 f hframe
      · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hconclusion
        rw [← htheory]
        exact ra.conclusion_normalized f hconclusion.1

/-- Adequacy of the operational semantics: every trace step is a rule instance
of the registry (`GRuleRegistry.Fires`).

A `GStep` *records* the rule and valuation and computes its premises, label,
and conclusion; `Fires` takes premises/label/conclusion as given and asserts
they are some rule's instance.  This lemma certifies the two views agree —
`GTransition` admits no behaviour beyond the declarative rule relation. -/
theorem GTransition.fires {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s') :
    registry.Fires ra.premise ra.label ra.conclusion := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    refine ⟨ra.lawfulRule, hmem, ra.valuation, ?_⟩
    rw [← htheory]
    exact ra.fires hside

-- ============================================================================
-- Traces
-- ============================================================================

/-- A detailed trace: the sequence of steps. -/
abbrev GDetailedTrace (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    := List (GStep Sig)

/-- Project a detailed trace to its action labels. -/
def GDetailedTrace.toTrace (dt : GDetailedTrace Sig) :
    GTrace Sig.toGActionSignature :=
  dt.map (·.label)

/-- Remove silent (empty) action labels from a trace. -/
def GTrace.filterEmpty {ActionSig : GActionSignature}
    (trace : GTrace ActionSig) : GTrace ActionSig :=
  trace.filter (· ≠ 0)

inductive GSteps (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    GState Sig → GDetailedTrace Sig → GState Sig → Prop where
  | refl (s : GState Sig) : GSteps registry s [] s
  | ext {s s' s'' : GState Sig} {dt : GDetailedTrace Sig} {ra : GStep Sig} :
      GSteps registry s dt s' → GTransition registry s' ra s'' →
      GSteps registry s (dt ++ [ra]) s''

/-- Every step in a valid run uses the registry's theory.  Together with the
fixed-point lemmas above, this is the normalized-trace invariant. -/
theorem GSteps.step_theory {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ s : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps registry s₀ dt s) :
    ∀ ra ∈ dt, ra.theory = registry.theory := by
  intro ra hra
  induction h with
  | refl => simp at hra
  | ext hprefix hlast ih =>
      simp only [List.mem_append, List.mem_singleton] at hra
      rcases hra with hp | hp
      · exact ih hp
      · subst hp
        exact hlast.theory_eq

/-- Reachability preserves state normality. -/
theorem GSteps.state_normalized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ s : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps registry s₀ dt s)
    (h₀ : s₀.Normalized registry.theory) : s.Normalized registry.theory := by
  induction h with
  | refl => exact h₀
  | ext _ hlast ih => exact hlast.normalized ih

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The detailed traces of the protocol. -/
def GRuleRegistry.DetailedTraces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) : Prop :=
  ∃ s', GSteps registry initialState dt s'

/-- Every indexed step of a valid detailed trace uses the registry's theory. -/
theorem GRuleRegistry.step_theory {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} (hi : i < dt.length) : dt[i].theory = registry.theory := by
  obtain ⟨_, hsteps⟩ := htr
  exact hsteps.step_theory _ (List.getElem_mem hi)

/-- Every observable fact and action in a valid detailed trace is normalized
with the registry theory, and every state reachable along it is normalized as
well. -/
theorem GRuleRegistry.detailedTrace_normalized {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} (h : registry.DetailedTraces dt) :
    (∀ ra ∈ dt,
      ra.theory = registry.theory ∧
      (∀ f ∈ ra.premise, registry.theory.FactNormalized f) ∧
      (∀ a ∈ ra.label, registry.theory.ActionNormalized a) ∧
      (∀ f ∈ ra.conclusion, registry.theory.FactNormalized f)) ∧
    ∀ {i : Nat} {s : GState Sig},
      GSteps registry initialState (dt.take i) s → s.Normalized registry.theory := by
  obtain ⟨final, hsteps⟩ := h
  constructor
  · intro ra hra
    have hT := hsteps.step_theory ra hra
    refine ⟨hT, ?_, ?_, ?_⟩
    · simpa [hT] using ra.premise_normalized
    · simpa [hT] using ra.label_normalized
    · simpa [hT] using ra.conclusion_normalized
  · intro i s hprefix
    exact hprefix.state_normalized (initialState_normalized registry.theory)

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Occurrence predicates
-- ============================================================================

/-- The action fact `a` occurs in the label at index `i`. -/
def GDetailedTrace.actionAtIdx (dt : GDetailedTrace Sig) (a : GAction Sig)
    (i : Nat) : Prop :=
  ∃ h : i < dt.length, a ∈ dt[i].label

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Theory-aware occurrence: normalize a query, then use ordinary syntactic
membership in the already-normalized trace label. -/
def GRuleRegistry.actionAtIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (a : GAction Sig) (i : Nat) : Prop :=
  dt.actionAtIdx (registry.theory.normAction a) i

/-- The fact `f` is available in the state reached after the first `i` steps. -/
def GRuleRegistry.factOccursAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ (pre tail : GDetailedTrace Sig) (s' : GState Sig),
    pre ++ tail = dt ∧ pre.length = i ∧ GSteps registry initialState pre s' ∧
      registry.theory.normFact f ∈ s'

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Trace validity: freshness discipline
-- ============================================================================

/-- Every fresh name is generated at most once: two steps whose labels contain the same
built-in `Fresh t` (`GAction.Fresh`, never a protocol action of that name) are the same step.
The `fr` rule alone cannot impose this, so it is part of trace validity.

This is stated on the label `fr` logs, and so differs from Tamarin in two deliberate ways
(`LIMITATIONS.md`, §3.1).  Tamarin's Fresh rule `[] --[]-> [Fr(~x)]` logs no action
(`mkFreshRuleAC` in `lib/theory/src/Theory/Constraint/Solver/Reduction.hs`), and its
freshness discipline is a condition on rule instances: Fresh-rule instances are unique
(constraint rule DG4, `enforceNodeUniqueness` in
`lib/theory/src/Theory/Constraint/Solver/Simplify.hs`), that is, two steps concluding the same
`Fr(t)` are one step (`GDetailedTrace.FreshInstanceUnique`).  Here `fr` logs `Fresh(~x)`, and
uniqueness is read off the observable trace, which is what a refinement proof relates to an
implementation.  On the traces of a registry that passes `GRuleRegistry.frFromFreshB` the two
readings coincide (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`): there the steps whose
label contains `Fresh t` are exactly the steps that conclude `Fr t`. -/
def GDetailedTrace.FreshUnique (dt : GDetailedTrace Sig) : Prop :=
  ∀ (t : Sig.GTerm) (i j : Nat),
    (∃ hi : i < dt.length, GAction.Fresh t ∈ dt[i].label) →
    (∃ hj : j < dt.length, GAction.Fresh t ∈ dt[j].label) → i = j

/-- Tamarin's reading of freshness: two steps that conclude the same `Fr t` are the same step.
On a registry that passes `GRuleRegistry.frFromFresh`, every rule concluding `Fr` has the shape
of the Fresh rule, so the steps concluding `Fr t` are Fresh-rule instances, and this is
Tamarin's constraint rule DG4: Fresh-rule instances are unique.  On other registries it says
only that no two steps conclude the same `Fr t`.  It is not trace validity here
(`GDetailedTrace.FreshUnique` is), but equivalent to it on the traces of every registry that
passes `GRuleRegistry.frFromFreshB` (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`),
which is how the reasoning about `Fr` facts (`Freshness.lean`) uses it. -/
def GDetailedTrace.FreshInstanceUnique (dt : GDetailedTrace Sig) : Prop :=
  ∀ (t : Sig.GTerm) (i j : Nat),
    (∃ hi : i < dt.length, GFact.Fr t ∈ dt[i].conclusion) →
    (∃ hj : j < dt.length, GFact.Fr t ∈ dt[j].conclusion) → i = j

/-- `FreshUnique` reads only the labels: two traces with the same labels, step by step,
satisfy it together. -/
theorem GDetailedTrace.freshUnique_of_toTrace {dt dt' : GDetailedTrace Sig}
    (h : dt.toTrace = dt'.toTrace) (hfu : dt'.FreshUnique) : dt.FreshUnique := by
  have hlen : dt.length = dt'.length := by
    simpa [GDetailedTrace.toTrace] using congrArg List.length h
  have hget : ∀ (k : Nat) (h1 : k < dt.length) (h2 : k < dt'.length),
      dt[k].label = dt'[k].label := by
    intro k h1 h2
    have := congrArg (fun l => l[k]?) h
    simpa [GDetailedTrace.toTrace, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this
  intro t i j ⟨hi, hmi⟩ ⟨hj, hmj⟩
  exact hfu t i j ⟨hlen ▸ hi, hget i hi (hlen ▸ hi) ▸ hmi⟩
    ⟨hlen ▸ hj, hget j hj (hlen ▸ hj) ▸ hmj⟩

/-- Observable freshness discipline: the same fresh value does not occur in
two distinct action labels. -/
def GTrace.FreshUnique {ActionSig : GActionSignature}
    (trace : GTrace ActionSig) : Prop :=
  trace.Pairwise fun left right =>
    ∀ t : ActionSig.GTerm,
      GAction.Fresh t ∈ left → GAction.Fresh t ∈ right → False

/-- `FreshUnique` is equivalently pairwise uniqueness across action labels. -/
theorem GDetailedTrace.freshUnique_iff_toTrace
    {dt : GDetailedTrace Sig} :
    dt.FreshUnique ↔ dt.toTrace.FreshUnique := by
  constructor
  · intro hunique
    rw [GTrace.FreshUnique, List.pairwise_iff_getElem]
    intro i j hi hj hij t hleft hright
    have hi' : i < dt.length := by
      simpa [GDetailedTrace.toTrace] using hi
    have hj' : j < dt.length := by
      simpa [GDetailedTrace.toTrace] using hj
    have heq := hunique t i j
      ⟨hi', by simpa [GDetailedTrace.toTrace] using hleft⟩
      ⟨hj', by simpa [GDetailedTrace.toTrace] using hright⟩
    exact (Nat.ne_of_lt hij) heq
  · intro hunique t i j hi hj
    obtain ⟨hi', hleft⟩ := hi
    obtain ⟨hj', hright⟩ := hj
    rw [GTrace.FreshUnique, List.pairwise_iff_getElem] at hunique
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exfalso
      exact hunique i j (by simpa [GDetailedTrace.toTrace])
        (by simpa [GDetailedTrace.toTrace]) hij t
        (by simpa [GDetailedTrace.toTrace] using hleft)
        (by simpa [GDetailedTrace.toTrace] using hright)
    · exact hij
    · exfalso
      exact hunique j i (by simpa [GDetailedTrace.toTrace])
        (by simpa [GDetailedTrace.toTrace]) hij t
        (by simpa [GDetailedTrace.toTrace] using hright)
        (by simpa [GDetailedTrace.toTrace] using hleft)

/-- The observable discipline survives putting back the silent (empty) labels, which log no
`Fresh`. -/
theorem GTrace.pairwise_fresh_of_filterEmpty {ActionSig : GActionSignature}
    {trace : GTrace ActionSig}
    (hunique : trace.filterEmpty.FreshUnique) :
    trace.FreshUnique := by
  induction trace with
  | nil => simp [GTrace.FreshUnique]
  | cons label tail ih =>
      by_cases hempty : label = 0
      · subst label
        rw [GTrace.FreshUnique, List.pairwise_cons]
        refine ⟨?_, ih ?_⟩
        · intro right _ t hmem _
          simp at hmem
        · simpa [GTrace.filterEmpty] using hunique
      · have hcons : GTrace.filterEmpty (label :: tail) =
            label :: GTrace.filterEmpty tail := by
          simp [GTrace.filterEmpty, hempty]
        rw [hcons, GTrace.FreshUnique, List.pairwise_cons] at hunique
        rw [GTrace.FreshUnique, List.pairwise_cons]
        refine ⟨?_, ih hunique.2⟩
        intro right hright
        by_cases hrightEmpty : right = 0
        · subst right
          intro t _ hmem
          simp at hmem
        · apply hunique.1 right
          simp [GTrace.filterEmpty, hright, hrightEmpty]

/-- The built-in `Fresh` occurrences of a trace, with their indices.  Computed
from the rules' action patterns (lists), so it stays kernel-computable. -/
def GDetailedTrace.freshOccurrences (dt : GDetailedTrace Sig) :
    List (GTerm Sig.toGTermSignature × Nat) :=
  dt.zipIdx.flatMap fun p =>
    (p.1.lawfulRule.rule.actions.filterMap fun ap =>
      match ap.evalT p.1.theory p.1.valuation with
      | .Fresh t => some t
      | _ => none).map ((·, p.2))

theorem GDetailedTrace.mem_freshOccurrences {dt : GDetailedTrace Sig}
    {t : Sig.GTerm} {i : Nat} (hi : i < dt.length)
    (hmem : GAction.Fresh t ∈ dt[i].label) :
    (t, i) ∈ dt.freshOccurrences := by
  rw [GDetailedTrace.freshOccurrences, List.mem_flatMap]
  refine ⟨(dt[i], i), ?_, ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hi]
  · rw [GStep.label, Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨ap, hap, heval⟩ := hmem
    rw [List.mem_map]
    exact ⟨t, List.mem_filterMap.mpr ⟨ap, hap, by rw [heval]⟩, rfl⟩

/-- Freshness discipline from a decidable pairwise check on the (finitely
many) built-in `Fresh` occurrences — concrete traces discharge the hypothesis by
`decide`. -/
theorem GDetailedTrace.freshUnique_of_occ {dt : GDetailedTrace Sig}
    (h : dt.freshOccurrences.Pairwise fun a b => a.1 = b.1 → a.2 = b.2) :
    dt.FreshUnique := by
  intro t i j ⟨hi, hmi⟩ ⟨hj, hmj⟩
  have h1 := GDetailedTrace.mem_freshOccurrences hi hmi
  have h2 := GDetailedTrace.mem_freshOccurrences hj hmj
  have key : ∀ (l : List (Sig.GTerm × Nat)),
      l.Pairwise (fun a b => a.1 = b.1 → a.2 = b.2) →
      ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2 := by
    intro l hl a ha b hb hab
    rw [List.pairwise_iff_getElem] at hl
    obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨k2, hk2, rfl⟩ := List.mem_iff_getElem.mp hb
    rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
    · exact hl k1 k2 hk1 hk2 hlt hab
    · rfl
    · exact (hl k2 k1 hk2 hk1 hgt hab.symm).symm
  exact key _ h _ h1 _ h2 rfl

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Properties over all traces are stated relative to validity. -/
def GRuleRegistry.forallTraces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (P : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → P dt

/-- Existential trace properties (attack finding) need a valid witness. -/
def GRuleRegistry.existsTrace (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (P : GDetailedTrace Sig → Prop) : Prop :=
  ∃ dt, registry.DetailedTraces dt ∧ dt.FreshUnique ∧ P dt

/-- The observable traces admitted by a registry, restricted to detailed
traces satisfying the global freshness discipline. Empty labels are silent. -/
@[no_expose] def GRuleRegistry.Traces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    Set (GTrace Sig.toGActionSignature) :=
  {trace | ∃ dt, registry.DetailedTraces dt ∧ dt.FreshUnique ∧
      dt.toTrace.filterEmpty = trace}

/-- The observable traces admitted by a registry without imposing the global
freshness discipline. Empty labels are silent. -/
@[no_expose] def GRuleRegistry.Traces' (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    Set (GTrace Sig.toGActionSignature) :=
  {trace | ∃ dt, registry.DetailedTraces dt ∧
      dt.toTrace.filterEmpty = trace}

theorem GRuleRegistry.Traces_subset_Traces'
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    registry.Traces ⊆ registry.Traces' := by
  rintro trace ⟨dt, htrace, _, hproject⟩
  exact ⟨dt, htrace, hproject⟩

/-- Freshness is decided by the observable trace: a trace of `Traces'` whose labels never
repeat a built-in `Fresh t` is a trace of `Traces`. -/
theorem GRuleRegistry.mem_Traces_of_mem_Traces'_of_freshUnique
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {trace : GTrace Sig.toGActionSignature}
    (htrace : trace ∈ registry.Traces') (hfresh : trace.FreshUnique) :
    trace ∈ registry.Traces := by
  obtain ⟨dt, hdetailed, hproject⟩ := htrace
  refine ⟨dt, hdetailed, ?_, hproject⟩
  rw [GDetailedTrace.freshUnique_iff_toTrace]
  apply GTrace.pairwise_fresh_of_filterEmpty
  rwa [hproject]

/-- Inclusion of the observable traces without the freshness discipline gives inclusion of
the valid ones, since that discipline reads only the observable labels. -/
theorem GRuleRegistry.Traces'_inclusion_to_Trace_inclusion
    {registryA registryB : GRuleRegistry Sig}
    [RegistryCarrier registryA] [RegistryCarrier registryB]
    (hinclusion : registryA.Traces' ⊆ registryB.Traces') :
    registryA.Traces ⊆ registryB.Traces := by
  rintro trace ⟨traceA, htraceA, hfreshA, hprojectA⟩
  obtain ⟨traceB, htraceB, hprojectB⟩ :=
    hinclusion ⟨traceA, htraceA, hprojectA⟩
  refine ⟨traceB, htraceB, ?_, hprojectB⟩
  rw [GDetailedTrace.freshUnique_iff_toTrace]
  apply GTrace.pairwise_fresh_of_filterEmpty
  rw [hprojectB, ← hprojectA]
  exact List.Pairwise.filter (fun label => label ≠ 0)
    (GDetailedTrace.freshUnique_iff_toTrace.mp hfreshA)

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Consequences of the validity checks
-- ============================================================================

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Conclusions of a protocol-disciplined step are `Out` or protocol facts. -/
theorem GProtocolRule.fires_conclusion_shape {step : GProtocolRule Sig}
    (hC : step.conclusionsProtocolOnly = true) {T : GTheory Sig} {ρ P L Q}
    (hf : step.Fires ρ P L Q T) {f : GFact Sig} (hmem : f ∈ Q) :
    (∃ t, f = .Out t) ∨ (∃ s args, f = .ProtoFact s args) := by
  obtain ⟨-, -, hQ, -⟩ := hf
  subst hQ
  rw [Multiset.mem_coe, List.mem_map] at hmem
  obtain ⟨fp, hfp, heval⟩ := hmem
  have hcheck := List.all_eq_true.mp hC fp hfp
  cases fp with
  | Out tp =>
      subst heval
      exact Or.inl ⟨T.normTerm (tp.eval ρ), by
        simp [GFactPattern.evalT, GFact.eval, T.normFact_eq, GFact.mapTerms]⟩
  | ProtoFact s args =>
      subst heval
      exact Or.inr ⟨s, args.map (fun p => T.normTerm (p.eval ρ)), by
        simp [GFactPattern.evalT, GFact.eval, T.normFact_eq, GFact.mapTerms,
          List.map_map, Function.comp_def]⟩
  | In tp => simp at hcheck
  | Fr tp => simp at hcheck
  | KD tp => simp at hcheck
  | KU tp => simp at hcheck
  | K tp => simp at hcheck

/-- Actions of a protocol-disciplined step are protocol actions. -/
theorem GProtocolRule.fires_action_shape {step : GProtocolRule Sig}
    (hA : step.actionsProtocolOnly = true) {T : GTheory Sig} {ρ P L Q}
    (hf : step.Fires ρ P L Q T) {a : GAction Sig} (hmem : a ∈ L) :
    ∃ s args, a = .ProtoAction s args := by
  obtain ⟨-, hL, -, -⟩ := hf
  subst hL
  rw [Multiset.mem_coe, List.mem_map] at hmem
  obtain ⟨ap, hap, heval⟩ := hmem
  have hcheck := List.all_eq_true.mp hA ap hap
  cases ap with
  | ProtoAction s args =>
      subst heval
      exact ⟨s, args.map (fun p => T.normTerm (p.eval ρ)), by
        simp [GActionPattern.evalT, GAction.eval, T.normAction_eq, GAction.mapTerms,
          List.map_map, Function.comp_def]⟩
  | Fresh tp => simp at hcheck
  | K tp => simp at hcheck
  | KU tp => simp at hcheck

/-- A protocol-disciplined step never produces freshness facts — only the
attacker-role `fr` step does. -/
theorem GProtocolRule.fires_no_Fr {step : GProtocolRule Sig}
    (hC : step.conclusionsProtocolOnly = true) {T : GTheory Sig} {ρ P L Q}
    (hf : step.Fires ρ P L Q T) (t : Sig.GTerm) : GFact.Fr t ∉ Q := by
  intro hmem
  rcases step.fires_conclusion_shape hC hf hmem with ⟨t', h⟩ | ⟨s, args, h⟩ <;> simp at h

/-- A protocol-disciplined step never logs the built-in `Fresh` — only the
attacker-role `fr` step does. -/
theorem GProtocolRule.fires_no_Fresh {step : GProtocolRule Sig}
    (hA : step.actionsProtocolOnly = true) {T : GTheory Sig} {ρ P L Q}
    (hf : step.Fires ρ P L Q T) (t : Sig.GTerm) : GAction.Fresh t ∉ L := by
  intro hmem
  obtain ⟨s, args, h⟩ := step.fires_action_shape hA hf hmem
  simp at h

end Tamalean.Spec
