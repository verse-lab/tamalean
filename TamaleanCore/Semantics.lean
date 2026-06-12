import TamaleanCore.Registry
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Basic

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
step alone cannot: every fresh name is generated at most once.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Facts in bulk: premises, labels, conclusions, persistence filters
-- ============================================================================

abbrev Premise (Sig : GProtocolSignature) := Multiset (GFact Sig)
abbrev Conclusion (Sig : GProtocolSignature) := Multiset (GFact Sig)
abbrev ActionLabel (Sig : GProtocolSignature) := Multiset (GAction Sig)
abbrev GTrace (Sig : GProtocolSignature) := List (ActionLabel Sig)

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

-- ============================================================================
-- Firing a step
-- ============================================================================

/-- A rule fires under parameter valuation `ρ`: the premises, action
label, and conclusions are the `ρ`-instances of the step's patterns, and the
side conditions hold. -/
def GProtocolRule.Fires (step : GProtocolRule Sig) (ρ : Sig.TermValuation)
    (P : Premise Sig) (L : ActionLabel Sig) (Q : Conclusion Sig) : Prop :=
  P = ↑(step.premises.map (·.eval ρ))
    ∧ L = ↑(step.actions.map (·.eval ρ))
    ∧ Q = ↑(step.conclusions.map (·.eval ρ))
    ∧ ∀ c ∈ step.sideConditions, c.eval ρ

/-- The protocol's rule relation, derived from the registry: some registered
rule fired with some valuation. -/
def GRuleRegistry.Fires (registry : GRuleRegistry Sig)
    (P : Premise Sig) (L : ActionLabel Sig) (Q : Conclusion Sig) : Prop :=
  ∃ lawfulRule ∈ registry.rules, ∃ ρ, lawfulRule.rule.Fires ρ P L Q

-- ============================================================================
-- Rule applications and the step relation
-- ============================================================================

/-- A step: one node of a detailed trace, recording which rule fired and with
which valuation.  Premises, label, and conclusion are computed, not carried. -/
structure GStep (Sig : GProtocolSignature) where
  lawfulRule : GLawfulProtocolRule Sig
  valuation : Sig.TermValuation

namespace GStep

def premise (step : GStep Sig) : Premise Sig :=
  ↑(step.lawfulRule.rule.premises.map (·.eval step.valuation))

def label (step : GStep Sig) : ActionLabel Sig :=
  ↑(step.lawfulRule.rule.actions.map (·.eval step.valuation))

def conclusion (step : GStep Sig) : Conclusion Sig :=
  ↑(step.lawfulRule.rule.conclusions.map (·.eval step.valuation))

def sideConditionsHold (step : GStep Sig) : Prop :=
  ∀ c ∈ step.lawfulRule.rule.sideConditions, c.eval step.valuation

instance (step : GStep Sig) : Decidable step.sideConditionsHold :=
  List.decidableBAll _ _

lemma fires (step : GStep Sig) (hside : step.sideConditionsHold) :
    step.lawfulRule.rule.Fires step.valuation step.premise step.label step.conclusion :=
  ⟨rfl, rfl, rfl, hside⟩

end GStep

/-- The transition relation — performing one step, with Tamarin's
persistent-fact semantics:

* persistent premises are checked via set membership (not consumed);
* linear premises are consumed from the state;
* persistent conclusions are added via set union;
* linear conclusions are added to the multiset. -/
inductive GTransition (registry : GRuleRegistry Sig) :
    GState Sig → GStep Sig → GState Sig → Prop where
  | mk (ra : GStep Sig) (frame : GState Sig)
      (hmem : ra.lawfulRule ∈ registry.rules)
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
lemma GTransition.mk' {registry : GRuleRegistry Sig}
    (ra : GStep Sig) (frame : GState Sig)
    (hmem : ra.lawfulRule ∈ registry.rules)
    (hside : ra.sideConditionsHold)
    (hpers : filterPersistent ra.premise ⊆ frame.persistent)
    {s s' : GState Sig}
    (hpre : s = ⟨frame.linear + filterLinear ra.premise, frame.persistent⟩)
    (hpost : s' = ⟨frame.linear + filterLinear ra.conclusion,
        frame.persistent ∪ filterPersistent ra.conclusion⟩) :
    GTransition registry s ra s' := by
  subst hpre hpost
  exact .mk ra frame hmem hside hpers

/-- Adequacy of the operational semantics: every trace step is a rule instance
of the registry (`GRuleRegistry.Fires`).

A `GStep` *records* the rule and valuation and computes its premises, label,
and conclusion; `Fires` takes premises/label/conclusion as given and asserts
they are some rule's instance.  This lemma certifies the two views agree —
`GTransition` admits no behaviour beyond the declarative rule relation. -/
lemma GTransition.fires {registry : GRuleRegistry Sig}
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s') :
    registry.Fires ra.premise ra.label ra.conclusion := by
  cases h with
  | mk ra frame hmem hside hpers =>
    exact ⟨ra.lawfulRule, hmem, ra.valuation, ra.fires hside⟩

-- ============================================================================
-- Traces
-- ============================================================================

/-- A detailed trace: the sequence of steps. -/
abbrev GDetailedTrace (Sig : GProtocolSignature) := List (GStep Sig)

/-- Project a detailed trace to its action labels. -/
def GDetailedTrace.toTrace (dt : GDetailedTrace Sig) : GTrace Sig :=
  dt.map (·.label)

inductive GSteps (registry : GRuleRegistry Sig) :
    GState Sig → GDetailedTrace Sig → GState Sig → Prop where
  | refl (s : GState Sig) : GSteps registry s [] s
  | ext {s s' s'' : GState Sig} {dt : GDetailedTrace Sig} {ra : GStep Sig} :
      GSteps registry s dt s' → GTransition registry s' ra s'' →
      GSteps registry s (dt ++ [ra]) s''

/-- The detailed traces of the protocol. -/
def GRuleRegistry.DetailedTraces (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) : Prop :=
  ∃ s', GSteps registry initialState dt s'

-- ============================================================================
-- Occurrence predicates
-- ============================================================================

/-- The action fact `a` occurs in the label at index `i`. -/
def GDetailedTrace.actionAtIdx (dt : GDetailedTrace Sig) (a : GAction Sig)
    (i : Nat) : Prop :=
  ∃ h : i < dt.length, a ∈ dt[i].label

/-- The fact `f` is available in the state reached after the first `i` steps. -/
def GRuleRegistry.factOccursAt (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ (pre tail : GDetailedTrace Sig) (s' : GState Sig),
    pre ++ tail = dt ∧ pre.length = i ∧ GSteps registry initialState pre s' ∧ f ∈ s'

-- ============================================================================
-- Trace validity: freshness discipline
-- ============================================================================

/-- Every fresh name is generated at most once: two `Fresh` actions for the
same term must be the same trace event.  This is the global discipline the
`fr` step alone cannot impose. -/
def GDetailedTrace.FreshUnique (dt : GDetailedTrace Sig) : Prop :=
  ∀ (t : Sig.GTerm) (i j : Nat),
    dt.actionAtIdx (.Fresh t) i → dt.actionAtIdx (.Fresh t) j → i = j

/-- The `Fresh`-action occurrences of a trace, with their indices.  Computed
from the rules' action patterns (lists), so it stays kernel-computable. -/
def GDetailedTrace.freshOccurrences (dt : GDetailedTrace Sig) :
    List (GTerm Sig.toGTermSignature × Nat) :=
  dt.zipIdx.flatMap fun p =>
    (p.1.lawfulRule.rule.actions.filterMap fun ap =>
      match ap.eval p.1.valuation with
      | .Fresh t => some t
      | _ => none).map ((·, p.2))

lemma GDetailedTrace.mem_freshOccurrences {dt : GDetailedTrace Sig}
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
many) `Fresh` occurrences — concrete traces discharge the hypothesis by
`decide`. -/
lemma GDetailedTrace.freshUnique_of_occ {dt : GDetailedTrace Sig}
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

/-- Properties over all traces are stated relative to validity. -/
def GRuleRegistry.forallTraces (registry : GRuleRegistry Sig)
    (P : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → P dt

/-- Existential trace properties (attack finding) need a valid witness. -/
def GRuleRegistry.existsTrace (registry : GRuleRegistry Sig)
    (P : GDetailedTrace Sig → Prop) : Prop :=
  ∃ dt, registry.DetailedTraces dt ∧ dt.FreshUnique ∧ P dt

-- ============================================================================
-- Consequences of the validity checks
-- ============================================================================

/-- Conclusions of a protocol-disciplined step are `Out` or protocol facts. -/
lemma GProtocolRule.fires_conclusion_shape {step : GProtocolRule Sig}
    (hC : step.conclusionsProtocolOnly = true) {ρ P L Q}
    (hf : step.Fires ρ P L Q) {f : GFact Sig} (hmem : f ∈ Q) :
    (∃ t, f = .Out t) ∨ (∃ s args, f = .ProtoFact s args) := by
  obtain ⟨-, -, hQ, -⟩ := hf
  subst hQ
  rw [Multiset.mem_coe, List.mem_map] at hmem
  obtain ⟨fp, hfp, heval⟩ := hmem
  have hcheck := List.all_eq_true.mp hC fp hfp
  cases fp with
  | Out tp => subst heval; exact Or.inl ⟨tp.eval ρ, rfl⟩
  | ProtoFact s args => subst heval; exact Or.inr ⟨s, args.map (·.eval ρ), rfl⟩
  | In tp => simp at hcheck
  | Fr tp => simp at hcheck
  | KD tp => simp at hcheck
  | KU tp => simp at hcheck

/-- Actions of a protocol-disciplined step are protocol actions. -/
lemma GProtocolRule.fires_action_shape {step : GProtocolRule Sig}
    (hA : step.actionsProtocolOnly = true) {ρ P L Q}
    (hf : step.Fires ρ P L Q) {a : GAction Sig} (hmem : a ∈ L) :
    ∃ s args, a = .ProtoAction s args := by
  obtain ⟨-, hL, -, -⟩ := hf
  subst hL
  rw [Multiset.mem_coe, List.mem_map] at hmem
  obtain ⟨ap, hap, heval⟩ := hmem
  have hcheck := List.all_eq_true.mp hA ap hap
  cases ap with
  | ProtoAction s args => subst heval; exact ⟨s, args.map (·.eval ρ), rfl⟩
  | Fresh tp => simp at hcheck
  | K tp => simp at hcheck
  | KU tp => simp at hcheck

/-- A protocol-disciplined step never produces freshness facts — only the
attacker-role `fr` step does. -/
lemma GProtocolRule.fires_no_Fr {step : GProtocolRule Sig}
    (hC : step.conclusionsProtocolOnly = true) {ρ P L Q}
    (hf : step.Fires ρ P L Q) (t : Sig.GTerm) : GFact.Fr t ∉ Q := by
  intro hmem
  rcases step.fires_conclusion_shape hC hf hmem with ⟨t', h⟩ | ⟨s, args, h⟩ <;> simp at h

/-- A protocol-disciplined step never emits `Fresh` labels — only the
attacker-role `fr` step does. -/
lemma GProtocolRule.fires_no_Fresh {step : GProtocolRule Sig}
    (hA : step.actionsProtocolOnly = true) {ρ P L Q}
    (hf : step.Fires ρ P L Q) (t : Sig.GTerm) : GAction.Fresh t ∉ L := by
  intro hmem
  obtain ⟨s, args, h⟩ := step.fires_action_shape hA hf hmem
  simp at h

end TamaleanCore
