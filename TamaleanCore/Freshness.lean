import TamaleanCore.Attacker
import TamaleanCore.Linearity
import TamaleanCore.Origination

/-!
# Freshness bridge: a fresh fact is consumed at most once

The linear-consumption kernel (`Linearity.lean`) says a fact is consumed no more
often than produced.  Freshness closes the loop: a `Fr t` fact is *produced* at
most once.  Two things give this.  Trace validity (`FreshUnique`) makes the step
concluding `Fr t` unique, and the registry discipline `frFromFresh` makes every
rule that concludes `Fr` a copy of Tamarin's Fresh rule, which concludes nothing
else, so that step produces `Fr t` once.

Both are Tamarin's.  Its Fresh rule `[] --[]-> [Fr(~x)]` has no premises, logs no
action and has the single conclusion `Fr(~x)` of fresh sort; its instances are
unique (constraint rule DG4); and no other rule may conclude `Fr` (the
well-formedness check on special facts).  `frFromFresh` checks exactly that shape
for every rule concluding `Fr`, so on a registry that passes it `FreshUnique` is
DG4.  In this framework a `.protocol`-role rule fails `valid` if it concludes `Fr`
(`conclusionsProtocolOnly`), so `frFromFresh` is *vacuous* on protocol rules and a
fixed fact about the attacker rules: only `fr` concludes `Fr`.

Result (`fresh_consumed_unique`): two steps consuming the same `Fr t` are the
same step — Tamarin's `NonInjectiveFactInstance` closing rule for fresh facts,
the kernel for injective-uniqueness (`#i = #ii`).
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A registry produces `Fr` facts only by copies of Tamarin's Fresh rule
`[] --[]-> [Fr(~x)]`: a rule concluding `Fr p` has no premises, no actions, the sole
conclusion `Fr p`, and the side condition `isFresh p`.  Vacuous for protocol rules (they
cannot conclude `Fr`); a fixed fact about the attacker rules (only `fr` concludes `Fr`). -/
def GRuleRegistry.frFromFresh (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.Fr p ∈ lr.rule.conclusions →
      lr.rule.premises = [] ∧ lr.rule.actions = [] ∧
        lr.rule.conclusions = [GFactPattern.Fr p] ∧
          GTermCondition.isFresh p ∈ lr.rule.sideConditions

/-- Decidable form of `frFromFresh`, checkable by `decide` on a concrete
registry (vacuous on protocol rules, holds for the attacker rules). -/
def GRuleRegistry.frFromFreshB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p =>
        lr.rule.premises.isEmpty && lr.rule.actions.isEmpty &&
          decide (lr.rule.conclusions = [GFactPattern.Fr p]) &&
            decide (GTermCondition.isFresh p ∈ lr.rule.sideConditions)
      | _ => true

theorem GRuleRegistry.frFromFresh_of_B {registry : GRuleRegistry Sig}
    (h : registry.frFromFreshB = true) : registry.frFromFresh := by
  intro lr hlr p hp
  have h1 := (List.all_eq_true.mp h) lr hlr
  have h2 := (List.all_eq_true.mp h1) (GFactPattern.Fr p) hp
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

/-! ## Fresh payloads -/

/-- Check that every `Fr(p)` conclusion carries the side condition
`isFresh(p)`.  This is what turns a reachable freshness resource into a
structurally fresh ground term; it is intentionally separate from
`frFromFreshB`, which (with `FreshUnique`) supplies uniqueness of the resource. -/
def GRuleRegistry.freshPayloadCheck (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p => decide (GTermCondition.isFresh p ∈ lr.rule.sideConditions)
      | _ => true

/-- A reachable `Fr(t)` has a genuinely fresh payload when the registry passes
`freshPayloadCheck`. -/
theorem reachable_Fr_isFresh (registry : GRuleRegistry Sig)
    (hcheck : registry.freshPayloadCheck = true)
    {dt : GDetailedTrace Sig} {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (hFr : GFact.Fr t ∈ state) : t.IsFresh := by
  obtain ⟨p, hp, _hpi, hconcl, hrule, hside⟩ := fact_origin hpre hFr
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hconcl
  have hrulecheck := List.all_eq_true.mp hcheck _ hrule
  have hfpcheck := List.all_eq_true.mp hrulecheck _ hfpmem
  cases fp with
  | Fr pattern =>
      simp only [decide_eq_true_eq] at hfpcheck
      have hfresh := hside (.isFresh pattern) hfpcheck
      rw [GFactPattern.evalT, (dt[p]'hp).theory.normFact_eq] at hfpeval
      simp only [GFactPattern.eval, GFact.mapTerms] at hfpeval
      injection hfpeval with heq
      simpa [GTermCondition.evalT, heq] using hfresh
  | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
      rw [GFactPattern.evalT, (dt[p]'hp).theory.normFact_eq] at hfpeval
      simp only [GFactPattern.eval, GFact.mapTerms] at hfpeval
      exact GFact.noConfusion rfl (heq_of_eq hfpeval)

/-! ## Honest fresh uses -/

/-- A freshness resource consumed by a step other than the attacker's own
`gen_fresh` rule.  Protocol-generated nonces and registered long-term keys share
this same protocol-independent representation. -/
def HonestFreshUse (dt : GDetailedTrace Sig) (t : Sig.GTerm) : Prop :=
  ∃ p, ∃ hp : p < dt.length,
    GFact.Fr t ∈ filterLinear (dt[p]'hp).premise ∧
      (dt[p]'hp).lawfulRule ≠ AttackerRules.genFresh Sig

namespace HonestFreshUse

/-- A consumed honest freshness resource was available in a reachable pre-state,
so its payload is fresh under the checked registry discipline. -/
theorem isFresh {registry : GRuleRegistry Sig}
    (hpayload : registry.freshPayloadCheck = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {t : Sig.GTerm} (use : HonestFreshUse dt t) : t.IsFresh := by
  obtain ⟨p, hp, hcons, _hnotGenFresh⟩ := use
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
  apply reachable_Fr_isFresh registry hpayload hpre0
  apply htransition.premise_avail
  exact (Multiset.mem_filter.mp hcons).1

end HonestFreshUse

/-- A step that produces `Fr t` produces it exactly once: its rule has `Fr` as its sole
conclusion (`frFromFresh`). -/
theorem GStep.linProduces_Fr_eq_one {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {ra : GStep Sig} (hmem : ra.lawfulRule ∈ registry.rules)
    {t : Sig.GTerm} (h : 1 ≤ ra.linProduces (GFact.Fr t)) :
    ra.linProduces (GFact.Fr t) = 1 := by
  have hmemc : GFact.Fr t ∈ filterLinear ra.conclusion := by
    rw [GStep.linProduces] at h; exact Multiset.count_pos.mp h
  have hmemc' : GFact.Fr t ∈ ra.conclusion := Multiset.mem_of_mem_filter hmemc
  rw [GStep.conclusion, Multiset.mem_coe, List.mem_map] at hmemc'
  obtain ⟨fp, hfp, hev⟩ := hmemc'
  cases fp with
  | Fr p =>
    rw [GFactPattern.evalT, ra.theory.normFact_eq] at hev
    simp only [GFactPattern.eval, GFact.mapTerms] at hev
    injection hev with hpt
    have hcncl := (hwf ra.lawfulRule hmem p hfp).2.2.1
    rw [GStep.linProduces, GStep.conclusion, hcncl]
    simp [GFactPattern.evalT, ra.theory.normFact_eq, GFactPattern.eval,
      GFact.mapTerms, hpt, filterLinear, Multiset.filter_singleton]
  | In p | Out p | KD p | KU p =>
      rw [GFactPattern.evalT, ra.theory.normFact_eq] at hev
      simp only [GFactPattern.eval, GFact.mapTerms] at hev
      exact GFact.noConfusion rfl (heq_of_eq hev)
  | ProtoFact s args =>
      rw [GFactPattern.evalT, ra.theory.normFact_eq] at hev
      simp only [GFactPattern.eval, GFact.mapTerms] at hev
      exact GFact.noConfusion rfl (heq_of_eq hev)

/-- A step that produces `Fr t` concludes it. -/
theorem GStep.Fr_mem_conclusion_of_linProduces {ra : GStep Sig} {t : Sig.GTerm}
    (h : 1 ≤ ra.linProduces (GFact.Fr t)) : GFact.Fr t ∈ ra.conclusion := by
  rw [GStep.linProduces] at h
  exact Multiset.mem_of_mem_filter (Multiset.count_pos.mp h)

/-- **Freshness base case.**  A fresh fact is produced at most once: two
producers would be two distinct steps concluding `Fr t`, contradicting
`FreshUnique`.  This is `L₀` of a lineage chain (`uniquelyProduced (Fr t)`). -/
theorem produced_Fr_le_one {registry : GRuleRegistry Sig} (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (t : Sig.GTerm) : dt.produced (GFact.Fr t) ≤ 1 := by
  by_contra h
  have hp2 : 2 ≤ dt.produced (GFact.Fr t) := by omega
  have hle : ∀ k, ∀ _ : k < dt.length, dt[k].linProduces (GFact.Fr t) ≤ 1 := by
    intro k hk
    rcases Nat.lt_or_ge (dt[k].linProduces (GFact.Fr t)) 1 with hh | hh
    · omega
    · exact le_of_eq (GStep.linProduces_Fr_eq_one hwf (registry.rule_mem_of_traces htr hk) hh)
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := dt.exists_two_producers hle hp2
  exact hab (hfu t a b ⟨ha, GStep.Fr_mem_conclusion_of_linProduces hpa⟩
    ⟨hb, GStep.Fr_mem_conclusion_of_linProduces hpb⟩)

/-- **Fresh-collision closing rule.**  In a valid trace, two steps that consume
the same fresh fact `Fr t` are the same step.  The `Fr` (depth-0) instance of the
general linear-fact collision, with uniqueness from `produced_Fr_le_one`. -/
theorem fresh_consumed_unique {registry : GRuleRegistry Sig} (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTerm} {i j : Nat} (hi : i < dt.length) (hj : j < dt.length)
    (hci : GFact.Fr t ∈ filterLinear dt[i].premise)
    (hcj : GFact.Fr t ∈ filterLinear dt[j].premise) : i = j :=
  registry.linearCollision htr (produced_Fr_le_one hwf htr hfu t) hi hj hci hcj

end TamaleanCore
