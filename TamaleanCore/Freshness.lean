import TamaleanCore.Attacker
import TamaleanCore.Linearity
import TamaleanCore.Origination

/-!
# Freshness bridge: a fresh fact is consumed at most once

The linear-consumption kernel (`Linearity.lean`) says a fact is consumed no more
often than produced.  Freshness closes the loop: a `Fr t` fact is *produced* at
most once.  Two things give this.  The registry discipline `frFromFresh` makes every
rule that concludes `Fr` or logs the built-in `Fresh` a copy of the `fr` rule
`[] --[Fresh(~x)]-> [Fr(~x)]`, which concludes nothing else; and trace validity
(`FreshUnique`: two steps logging the same `Fresh t` are one step) then makes the step
concluding `Fr t` unique (`GRuleRegistry.freshInstanceUnique_of_freshUnique`).

That last step is Tamarin's constraint rule DG4 (uniqueness of Fresh-rule instances,
`GDetailedTrace.FreshInstanceUnique`), proved here as a theorem: on a registry that passes
`frFromFresh` the steps whose label contains `Fresh t` are exactly the steps concluding
`Fr t` (`GStep.Fr_mem_conclusion_iff_Fresh_mem_label`), so the label reading of freshness
and Tamarin's reading on rule instances coincide
(`GRuleRegistry.freshUnique_iff_freshInstanceUnique`).  `frFromFresh` holds of every
registry here: a `.protocol`-role rule fails `valid` if it concludes `Fr`
(`conclusionsProtocolOnly`, Tamarin's well-formedness check on special facts) or logs a
built-in action (`actionsProtocolOnly`), so the check is *vacuous* on protocol rules and a
fixed fact about the attacker rules: only `fr` concludes `Fr` or logs `Fresh`.

Result (`fresh_consumed_unique`): two steps consuming the same `Fr t` are the
same step — Tamarin's `NonInjectiveFactInstance` closing rule for fresh facts,
the kernel for injective-uniqueness (`#i = #ii`).
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A registry concludes `Fr` facts and logs the built-in `Fresh` action only by copies of
the `fr` rule `[] --[Fresh(~x)]-> [Fr(~x)]`: a rule that concludes `Fr p` or logs `Fresh p`
has no premises, the sole action `Fresh p`, the sole conclusion `Fr p`, and the side condition
`isFresh p`.  Vacuous for protocol rules (they can neither conclude `Fr` nor log a built-in
action); a fixed fact about the attacker rules (only `fr` concludes `Fr` or logs `Fresh`).
It is Tamarin's well-formedness check 3 (no protocol rule concludes `Fr`,
`lib/theory/src/Theory/Tools/Wellformedness.hs`) together with the shape of `fr`, which is what
makes the label reading of freshness equivalent to Tamarin's DG4
(`GRuleRegistry.freshUnique_iff_freshInstanceUnique`). -/
def GRuleRegistry.frFromFresh (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.Fr p ∈ lr.rule.conclusions ∨ GActionPattern.Fresh p ∈ lr.rule.actions →
      lr.rule.premises = [] ∧ lr.rule.actions = [GActionPattern.Fresh p] ∧
        lr.rule.conclusions = [GFactPattern.Fr p] ∧
          GTermCondition.isFresh p ∈ lr.rule.sideConditions

/-- The shape `frFromFresh` requires of a rule concluding `Fr p` or logging `Fresh p`. -/
def GProtocolRule.isFrShapeB (rule : GProtocolRule Sig) (p : Sig.GTermPattern) : Bool :=
  rule.premises.isEmpty && decide (rule.actions = [GActionPattern.Fresh p]) &&
    decide (rule.conclusions = [GFactPattern.Fr p]) &&
      decide (GTermCondition.isFresh p ∈ rule.sideConditions)

/-- Decidable form of `frFromFresh`, checkable by `decide` on a concrete
registry (vacuous on protocol rules, holds for the attacker rules). -/
def GRuleRegistry.frFromFreshB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p => lr.rule.isFrShapeB p
      | _ => true) &&
    (lr.rule.actions.all fun ap =>
      match ap with
      | .Fresh p => lr.rule.isFrShapeB p
      | _ => true)

theorem GRuleRegistry.frFromFresh_of_B {registry : GRuleRegistry Sig}
    (h : registry.frFromFreshB = true) : registry.frFromFresh := by
  intro lr hlr p hp
  have h1 := (List.all_eq_true.mp h) lr hlr
  simp only [Bool.and_eq_true] at h1
  have h2 : lr.rule.isFrShapeB p = true := by
    rcases hp with hp | hp
    · exact (List.all_eq_true.mp h1.1) (GFactPattern.Fr p) hp
    · exact (List.all_eq_true.mp h1.2) (GActionPattern.Fresh p) hp
  simp only [GProtocolRule.isFrShapeB, Bool.and_eq_true, List.isEmpty_iff,
    decide_eq_true_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

/-! ## The built-in `Fresh` label and Tamarin's DG4 -/

/-- On a registry that passes `frFromFresh`, a step concludes `Fr t` exactly when its label
contains the built-in `Fresh t`: both hold of the `fr` steps generating `t`, and of no other
step. -/
theorem GStep.Fr_mem_conclusion_iff_Fresh_mem_label {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules)
    (t : Sig.GTerm) : GFact.Fr t ∈ st.conclusion ↔ GAction.Fresh t ∈ st.label := by
  constructor
  · intro h
    obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp h
    rw [GFactPattern.evalT, st.theory.normFact_eq] at hev
    cases fp with
    | Fr p =>
        simp only [GFactPattern.eval, GFact.mapTerms] at hev
        injection hev with hpt
        have hact := (hwf st.lawfulRule hmem p (.inl hfp)).2.1
        refine GStep.mem_label.mpr ⟨GActionPattern.Fresh p, by simp [hact], ?_⟩
        rw [GActionPattern.evalT, st.theory.normAction_eq]
        simp only [GActionPattern.eval, GAction.mapTerms, hpt]
    | In p | Out p | KD p | KU p | ProtoFact _ _ =>
        simp only [GFactPattern.eval, GFact.mapTerms] at hev
        cases hev
  · intro h
    obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
    rw [GActionPattern.evalT, st.theory.normAction_eq] at hev
    cases ap with
    | Fresh p =>
        simp only [GActionPattern.eval, GAction.mapTerms] at hev
        injection hev with hpt
        have hcon := (hwf st.lawfulRule hmem p (.inr hap)).2.2.1
        refine GStep.mem_conclusion.mpr ⟨GFactPattern.Fr p, by simp [hcon], ?_⟩
        rw [GFactPattern.evalT, st.theory.normFact_eq]
        simp only [GFactPattern.eval, GFact.mapTerms, hpt]
    | K p | KU p | ProtoAction _ _ =>
        simp only [GActionPattern.eval, GAction.mapTerms] at hev
        cases hev

/-- **Tamarin's DG4 from trace validity.**  On a registry that passes `frFromFresh`, two
steps of a valid trace that conclude the same `Fr t` are the same step: Fresh-rule instances
are unique, as Tamarin's constraint rule DG4 states it.  Trace validity (`FreshUnique`) says
this of the steps logging the built-in `Fresh t`, and those are the steps concluding `Fr t`
(`GStep.Fr_mem_conclusion_iff_Fresh_mem_label`). -/
theorem GRuleRegistry.freshInstanceUnique_of_freshUnique {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) : dt.FreshInstanceUnique := by
  intro t i j ⟨hi, hmi⟩ ⟨hj, hmj⟩
  exact hfu t i j
    ⟨hi, (GStep.Fr_mem_conclusion_iff_Fresh_mem_label hwf
      (registry.rule_mem_of_traces htr hi) t).mp hmi⟩
    ⟨hj, (GStep.Fr_mem_conclusion_iff_Fresh_mem_label hwf
      (registry.rule_mem_of_traces htr hj) t).mp hmj⟩

/-- The converse: on a registry that passes `frFromFresh`, Tamarin's DG4 gives trace
validity. -/
theorem GRuleRegistry.freshUnique_of_freshInstanceUnique {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (h : dt.FreshInstanceUnique) : dt.FreshUnique := by
  intro t i j ⟨hi, hmi⟩ ⟨hj, hmj⟩
  exact h t i j
    ⟨hi, (GStep.Fr_mem_conclusion_iff_Fresh_mem_label hwf
      (registry.rule_mem_of_traces htr hi) t).mpr hmi⟩
    ⟨hj, (GStep.Fr_mem_conclusion_iff_Fresh_mem_label hwf
      (registry.rule_mem_of_traces htr hj) t).mpr hmj⟩

/-- **The two readings of freshness coincide.**  On the traces of a registry that passes
`frFromFresh` (every registry here, by `decide` on `frFromFreshB`), trace validity — two steps
logging the same built-in `Fresh t` are one step — is exactly Tamarin's DG4 — two steps
concluding the same `Fr t` are one step.  So stating uniqueness on the label changes no
statement's meaning on such a registry. -/
theorem GRuleRegistry.freshUnique_iff_freshInstanceUnique {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    dt.FreshUnique ↔ dt.FreshInstanceUnique :=
  ⟨registry.freshInstanceUnique_of_freshUnique hwf htr,
    registry.freshUnique_of_freshInstanceUnique hwf htr⟩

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
    have hcncl := (hwf ra.lawfulRule hmem p (.inl hfp)).2.2.1
    rw [GStep.linProduces, GStep.conclusion, hcncl]
    simp [GFactPattern.evalT, ra.theory.normFact_eq, GFactPattern.eval,
      GFact.mapTerms, hpt, filterLinear]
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
producers would be two distinct steps concluding `Fr t`, contradicting DG4
(`GRuleRegistry.freshInstanceUnique_of_freshUnique`).  This is `L₀` of a lineage chain
(`uniquelyProduced (Fr t)`). -/
theorem produced_Fr_le_one {registry : GRuleRegistry Sig} (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (t : Sig.GTerm) : dt.produced (GFact.Fr t) ≤ 1 := by
  by_contra h
  have hp2 : 2 ≤ dt.produced (GFact.Fr t) := by omega
  have hle : ∀ k, ∀ _ : k < dt.length, dt[k].linProduces (GFact.Fr t) ≤ 1 := by
    intro k hk
    rcases Nat.lt_or_ge (dt[k].linProduces (GFact.Fr t)) 1 with hh | hh
    · omega
    · exact Nat.le_of_eq (GStep.linProduces_Fr_eq_one hwf (registry.rule_mem_of_traces htr hk) hh)
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := dt.exists_two_producers hle hp2
  exact hab (registry.freshInstanceUnique_of_freshUnique hwf htr hfu t a b
    ⟨ha, GStep.Fr_mem_conclusion_of_linProduces hpa⟩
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
