module

public import Tamalean.Metatheory.Normalized.Semantics

/-!
# Backward reasoning over traces

The two primitives of backward search, as trace lemmas:

* **action origination** (`actionAtIdx_origin`): an action observed at index
  `i` was emitted by the step at `i`, whose rule is registered, whose side
  conditions hold, and whose premises were available in the state reached by
  the first `i` steps;
* **fact origination** (`fact_origin`): a fact available after the first `i`
  steps was concluded by some earlier step `j < i`, again with a registered
  rule.

A backward-search proof alternates the two: trace the observed action to its
emitting rule (case analysis over the registry), collect its premises, trace
each premise to its producing rule, and so on.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Membership plumbing
-- ============================================================================

@[simp] theorem GState.mem_def {s : GState Sig} {f : GFact Sig} :
    f ∈ s ↔ f ∈ s.linear ∨ f ∈ s.persistent :=
  Iff.rfl

@[simp] theorem not_mem_initialState (f : GFact Sig) : f ∉ (initialState : GState Sig) := by
  simp

theorem GDetailedTrace.actionAtIdx_intro {dt : GDetailedTrace Sig} {a : GAction Sig}
    {i : Nat} (hi : i < dt.length)
    (hmem : a ∈ dt[i].label) :
    dt.actionAtIdx a i :=
  ⟨hi, hmem⟩

theorem GStep.mem_premise {step : GStep Sig} {f : GFact Sig} :
    f ∈ step.premise ↔
      ∃ fp ∈ step.lawfulRule.rule.premises,
        fp.evalT step.theory step.valuation = f := by
  simp [GStep.premise]

theorem GStep.mem_label {step : GStep Sig} {a : GAction Sig} :
    a ∈ step.label ↔
      ∃ ap ∈ step.lawfulRule.rule.actions,
        ap.evalT step.theory step.valuation = a := by
  simp [GStep.label]

theorem GStep.mem_conclusion {step : GStep Sig} {f : GFact Sig} :
    f ∈ step.conclusion ↔
      ∃ fp ∈ step.lawfulRule.rule.conclusions,
        fp.evalT step.theory step.valuation = f := by
  simp [GStep.conclusion]

/-- A step's conclusions are available in its post-state: linear conclusions join the linear
multiset, persistent ones the persistent set. -/
theorem GTransition.conclusion_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    {f : GFact Sig} (hf : f ∈ ra.conclusion) : f ∈ s' := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    by_cases hp : f.isPersistent = true
    · refine GState.mem_def.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
      rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hf, hp⟩
    · refine GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
      rw [filterLinear, Multiset.mem_filter]
      exact ⟨hf, by simpa using hp⟩

-- ============================================================================
-- Transition inversion
-- ============================================================================

theorem GTransition.rule_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig}
    {ra : GStep Sig} (h : GTransition registry s ra s') :
    ra.lawfulRule ∈ registry.rules := by
  cases h; assumption

theorem GTransition.side {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig}
    {ra : GStep Sig} (h : GTransition registry s ra s') :
    ra.sideConditionsHold := by
  cases h; assumption

/-- All premises of a step are available in its pre-state: linear premises are
part of the linear state, persistent premises are in the persistent set. -/
theorem GTransition.premise_avail {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig}
    {ra : GStep Sig} (h : GTransition registry s ra s') :
    ∀ f ∈ ra.premise, f ∈ s := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    intro f hf
    by_cases hp : f.isPersistent = true
    · right
      exact hpers (by simp [filterPersistent, hf, hp])
    · left
      rw [Multiset.mem_add]
      right
      simp only [filterLinear, Multiset.mem_filter]
      exact ⟨hf, by simpa using hp⟩

-- ============================================================================
-- Trace decomposition and fact origination
-- ============================================================================

private theorem GSteps.nil_inv_aux {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ s : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps registry s₀ dt s) :
    dt = [] → s = s₀ := by
  cases h with
  | refl => intro _; rfl
  | ext h1 h2 => intro heq; exact absurd heq (by simp)

/-- Inversion: a run of the empty trace stays put. -/
theorem GSteps.nil_inv {registry : GRuleRegistry Sig} [RegistryCarrier registry] {s₀ s : GState Sig}
    (h : GSteps registry s₀ [] s) : s = s₀ :=
  h.nil_inv_aux rfl

private theorem GSteps.snoc_inv_aux {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ s : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps registry s₀ dt s) :
    ∀ {tr : GDetailedTrace Sig} {ra : GStep Sig}, dt = tr ++ [ra] →
    ∃ s', GSteps registry s₀ tr s' ∧ GTransition registry s' ra s := by
  cases h with
  | refl => intro tr ra heq; exact absurd heq (by simp)
  | ext h1 h2 =>
    intro tr ra heq
    obtain ⟨rfl, hra⟩ := List.append_inj' heq rfl
    obtain rfl : _ = ra := by simpa using hra
    exact ⟨_, h1, h2⟩

/-- Inversion: a run of `tr ++ [ra]` is a run of `tr` followed by one
transition for `ra`. -/
theorem GSteps.snoc_inv {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ s : GState Sig}
    {tr : GDetailedTrace Sig} {ra : GStep Sig}
    (h : GSteps registry s₀ (tr ++ [ra]) s) :
    ∃ s', GSteps registry s₀ tr s' ∧ GTransition registry s' ra s :=
  h.snoc_inv_aux rfl

/-- Decompose a run at index `i`: the prefix of length `i` reaches some state
from which the `i`-th step makes a transition. -/
theorem GSteps.decompose {registry : GRuleRegistry Sig} [RegistryCarrier registry] {s₀ : GState Sig}
    {dt : GDetailedTrace Sig} : ∀ {s : GState Sig}, GSteps registry s₀ dt s →
    ∀ {i : Nat}, (hi : i < dt.length) →
    ∃ s₁ s₂, GSteps registry s₀ (dt.take i) s₁ ∧ GTransition registry s₁ dt[i] s₂ := by
  induction dt using List.reverseRecOn with
  | nil => intro s _ i hi; simp at hi
  | append_singleton tr ra ih =>
    intro s h i hi
    obtain ⟨s', h1, h2⟩ := h.snoc_inv
    rcases Nat.lt_or_ge i tr.length with hlt | hge
    · obtain ⟨s₁, s₂, hpre, ht⟩ := ih h1 hlt
      refine ⟨s₁, s₂, ?_, ?_⟩
      · rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      · rwa [List.getElem_append_left hlt]
    · have heq : i = tr.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst heq
      refine ⟨s', s, ?_, ?_⟩
      · rw [List.take_left]
        exact h1
      · simpa [List.getElem_concat_length] using h2

/-- A fact in the reached state is either initial or was concluded by some
step of the run. -/
theorem GSteps.mem_origin {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ : GState Sig}
    {dt : GDetailedTrace Sig} : ∀ {s : GState Sig}, GSteps registry s₀ dt s →
    ∀ {f : GFact Sig}, f ∈ s →
    f ∈ s₀ ∨ ∃ j, ∃ hj : j < dt.length, f ∈ dt[j].conclusion := by
  induction dt using List.reverseRecOn with
  | nil => intro s h f hf; rw [h.nil_inv] at hf; exact .inl hf
  | append_singleton tr ra ih =>
    intro s h f hf
    obtain ⟨s', h1, h2⟩ := h.snoc_inv
    -- lift an origination index of the prefix into the extended trace
    have lift : (∃ j, ∃ hj : j < tr.length, f ∈ tr[j].conclusion) →
        ∃ j, ∃ hj : j < (tr ++ [ra]).length, f ∈ (tr ++ [ra])[j].conclusion := by
      rintro ⟨j, hj, hc⟩
      refine ⟨j, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hj]
    -- the last step produced it
    have last : f ∈ ra.conclusion →
        ∃ j, ∃ hj : j < (tr ++ [ra]).length, f ∈ (tr ++ [ra])[j].conclusion := by
      intro hc
      exact ⟨tr.length, by simp, by simpa [List.getElem_concat_length] using hc⟩
    cases h2 with
    | mk _ frame hmem hside hpers =>
      rcases hf with hf | hf
      · rw [Multiset.mem_add] at hf
        rcases hf with hf | hf
        · -- still in the frame: was already in the pre-state
          rcases ih h1 (.inl (Multiset.mem_add.mpr (.inl hf))) with h0 | horig
          · exact .inl h0
          · exact .inr (lift horig)
        · -- a linear conclusion of the last step
          exact .inr (last (Multiset.mem_filter.mp hf).1)
      · rcases Finset.mem_union.mp hf with hf | hf
        · -- still persistent from the pre-state
          rcases ih h1 (.inr hf) with h0 | horig
          · exact .inl h0
          · exact .inr (lift horig)
        · -- a persistent conclusion of the last step
          rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
          exact .inr (last hf.1)

/-- **Fact origination**: a fact available after the first `i` steps was
concluded by an earlier step `j < i` whose rule is registered and whose side
conditions hold. -/
theorem fact_origin {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {i : Nat} {s₁ : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) s₁)
    {f : GFact Sig} (hf : f ∈ s₁) :
    ∃ j, ∃ hj : j < dt.length, j < i ∧ f ∈ dt[j].conclusion ∧
      dt[j].lawfulRule ∈ registry.rules ∧ dt[j].sideConditionsHold := by
  rcases hpre.mem_origin hf with h0 | ⟨j, hj, hc⟩
  · exact absurd h0 (not_mem_initialState f)
  · have hjlen : j < dt.length := by
      have := hj; simp [List.length_take] at this; omega
    have hji : j < i := by
      have := hj; simp [List.length_take] at this; omega
    have hgetEq : (dt.take i)[j] = dt[j] := List.getElem_take ..
    obtain ⟨t₁, t₂, _, ht⟩ := hpre.decompose hj
    rw [hgetEq] at hc ht
    exact ⟨j, hjlen, hji, hc, ht.rule_mem, ht.side⟩

/-- **Action origination**: an action observed at index `i` was emitted by the
step at `i`; that step's rule is registered, its side conditions hold, and its
premises were available in the state reached by the first `i` steps. -/
theorem actionAtIdx_origin {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {a : GAction Sig} {i : Nat}
    (h : dt.actionAtIdx a i) :
    ∃ hi : i < dt.length, a ∈ dt[i].label ∧
      dt[i].lawfulRule ∈ registry.rules ∧ dt[i].sideConditionsHold ∧
      ∃ s₁, GSteps registry initialState (dt.take i) s₁ ∧
        ∀ f ∈ dt[i].premise, f ∈ s₁ := by
  obtain ⟨hi, hmem⟩ := h
  obtain ⟨s, hsteps⟩ := htr
  obtain ⟨s₁, s₂, hpre, ht⟩ := hsteps.decompose hi
  exact ⟨hi, hmem, ht.rule_mem, ht.side, s₁, hpre, ht.premise_avail⟩

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every step (by index) of a valid trace fired a registered rule. -/
theorem GRuleRegistry.rule_mem_of_traces {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} (h : registry.DetailedTraces dt) {k : Nat} (hk : k < dt.length) :
    dt[k].lawfulRule ∈ registry.rules := by
  obtain ⟨sf, hsteps⟩ := h
  obtain ⟨s₁, s₂, _, ht⟩ := hsteps.decompose hk
  exact ht.rule_mem

/-- Every step occurring in a valid trace fired a registered rule. -/
theorem GRuleRegistry.rule_mem_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {ra : GStep Sig} (hra : ra ∈ dt) :
    ra.lawfulRule ∈ registry.rules := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hra
  exact hke ▸ registry.rule_mem_of_traces htr hk

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A fact the step at `j` concluded is available after the first `j + 1` steps. -/
theorem avail_after {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {j : Nat} (hj : j < dt.length) {f : GFact Sig}
    (hf : f ∈ (dt[j]'hj).conclusion) :
    ∃ s, GSteps registry initialState (dt.take (j + 1)) s ∧ f ∈ s := by
  obtain ⟨s0, s1, hpre0, htrans⟩ := htr.choose_spec.decompose hj
  refine ⟨s1, ?_, htrans.conclusion_mem hf⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  exact GSteps.ext hpre0 htrans

end Tamalean.Metatheory
