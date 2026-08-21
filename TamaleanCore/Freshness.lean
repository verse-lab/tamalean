import TamaleanCore.Attacker
import TamaleanCore.Linearity
import TamaleanCore.Origination

/-!
# Freshness bridge: a fresh fact is consumed at most once

The linear-consumption kernel (`Linearity.lean`) says a fact is consumed no more
often than produced.  Freshness closes the loop: a `Fr t` fact is *produced* at
most once, because the only rule concluding `Fr` is the built-in `fr` rule, which
emits a `Fresh t` action, and `FreshUnique` makes that action's timepoint unique.

The "only `fr` concludes `Fr`" discipline is **not a new obligation on protocol
authors**: a `.protocol`-role rule fails `valid` if it concludes `Fr`
(`conclusionsProtocolOnly`), so this is captured by a registry predicate that is
*vacuous* on protocol rules and a fixed fact about the attacker rules.

Result (`fresh_consumed_unique`): two steps consuming the same `Fr t` are the
same step — Tamarin's `NonInjectiveFactInstance` closing rule for fresh facts,
the kernel for injective-uniqueness (`#i = #ii`).
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A registry produces `Fr` facts only via a `Fresh`-emitting rule with that
sole conclusion.  Vacuous for protocol rules (they cannot conclude `Fr`); a fixed
fact about the attacker rules (only `fr` concludes `Fr`, emitting `Fresh`). -/
def GRuleRegistry.frFromFresh (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.Fr p ∈ lr.rule.conclusions →
      lr.rule.conclusions = [GFactPattern.Fr p] ∧ GActionPattern.Fresh p ∈ lr.rule.actions

/-- Decidable form of `frFromFresh`, checkable by `decide` on a concrete
registry (vacuous on protocol rules, holds for the attacker rules). -/
def GRuleRegistry.frFromFreshB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p =>
        decide (lr.rule.conclusions = [GFactPattern.Fr p]) &&
          decide (GActionPattern.Fresh p ∈ lr.rule.actions)
      | _ => true

theorem GRuleRegistry.frFromFresh_of_B {registry : GRuleRegistry Sig}
    (h : registry.frFromFreshB = true) : registry.frFromFresh := by
  intro lr hlr p hp
  have h1 := (List.all_eq_true.mp h) lr hlr
  have h2 := (List.all_eq_true.mp h1) (GFactPattern.Fr p) hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2

/-! ## Fresh payloads -/

/-- Check that every `Fr(p)` conclusion carries the side condition
`isFresh(p)`.  This is what turns a reachable freshness resource into a
structurally fresh ground term; it is intentionally separate from
`frFromFreshB`, which supplies uniqueness of the resource. -/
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
      simp only [GFactPattern.eval] at hfpeval
      injection hfpeval with heq
      simpa [GTermCondition.eval, heq] using hfresh
  | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
      simp only [GFactPattern.eval] at hfpeval
      exact nomatch hfpeval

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

/-- A step that produces `Fr t` does so exactly once and emits `Fresh t`. -/
theorem GStep.fresh_of_linProduces {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {ra : GStep Sig} (hmem : ra.lawfulRule ∈ registry.rules)
    {t : Sig.GTerm} (h : 1 ≤ ra.linProduces (GFact.Fr t)) :
    GAction.Fresh t ∈ ra.label ∧ ra.linProduces (GFact.Fr t) = 1 := by
  have hmemc : GFact.Fr t ∈ filterLinear ra.conclusion := by
    rw [GStep.linProduces] at h; exact Multiset.count_pos.mp h
  have hmemc' : GFact.Fr t ∈ ra.conclusion := Multiset.mem_of_mem_filter hmemc
  rw [GStep.conclusion, Multiset.mem_coe, List.mem_map] at hmemc'
  obtain ⟨fp, hfp, hev⟩ := hmemc'
  cases fp with
  | Fr p =>
    simp only [GFactPattern.eval] at hev
    injection hev with hpt
    obtain ⟨hcncl, hfresh⟩ := hwf ra.lawfulRule hmem p hfp
    refine ⟨?_, ?_⟩
    · rw [GStep.label, Multiset.mem_coe, List.mem_map]
      exact ⟨GActionPattern.Fresh p, hfresh, by simp only [GActionPattern.eval, hpt]⟩
    · have hconclusion : ra.conclusion = {GFact.Fr t} := by
        rw [GStep.conclusion, hcncl]
        simp [GFactPattern.eval, hpt]
      rw [GStep.linProduces, hconclusion]
      unfold filterLinear
      calc
        Multiset.count (GFact.Fr t)
            (Multiset.filter (fun f : GFact Sig => f.isPersistent = false) {GFact.Fr t}) =
            Multiset.count (GFact.Fr t) {GFact.Fr t} :=
          Multiset.count_filter_of_pos (p := fun f : GFact Sig => f.isPersistent = false)
            (a := GFact.Fr t) (s := {GFact.Fr t}) (GFact.Fr_isPersistent t)
        _ = 1 := Multiset.count_singleton_self _
  | In p => simp only [GFactPattern.eval] at hev; exact nomatch hev
  | Out p => simp only [GFactPattern.eval] at hev; exact nomatch hev
  | KD p => simp only [GFactPattern.eval] at hev; exact nomatch hev
  | KU p => simp only [GFactPattern.eval] at hev; exact nomatch hev
  | ProtoFact s args => simp only [GFactPattern.eval] at hev; exact nomatch hev

/-- **Freshness base case.**  A fresh fact is produced at most once: two
producers would be two `Fresh t` actions at distinct timepoints, contradicting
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
    · exact le_of_eq (GStep.fresh_of_linProduces hwf (registry.rule_mem_of_traces htr hk) hh).2
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := dt.exists_two_producers hle hp2
  have hfa := (GStep.fresh_of_linProduces hwf (registry.rule_mem_of_traces htr ha) hpa).1
  have hfb := (GStep.fresh_of_linProduces hwf (registry.rule_mem_of_traces htr hb) hpb).1
  exact hab (hfu t a b ⟨ha, hfa⟩ ⟨hb, hfb⟩)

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
