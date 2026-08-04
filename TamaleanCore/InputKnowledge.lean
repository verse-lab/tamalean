import TamaleanCore.Attacker
import TamaleanCore.Sources

/-!
# Input and observed-knowledge origins

The network-input boundary has one generic producer: the attacker's `isend`
rule.  This module checks that discipline directly from a concrete registry and
turns it into two semantic bridges:

* a reachable `In(t)` was produced by an earlier `isend` step, whose prior
  state contains `KU(t)` and whose label contains `K(t)`;
* an observed `K(t)` action was emitted by an `isend` step, so `KU(t)` was
  already available in the state immediately before that action.

Both checks are conservative: a rule is accepted only when every conclusion or
action that might match the corresponding open query belongs to `isend`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

namespace InputKnowledge

/-! ## Checked registry disciplines -/

/-- Open input query used to identify every rule that might conclude `In(t)`. -/
def inQuery : GFactPattern Sig := .In (.metaVar ⟨0⟩)

/-- Open observed-knowledge query used to identify every rule that might emit
`K(t)`. -/
def kQuery : GActionPattern Sig := .K (.metaVar ⟨0⟩)

/-- A list of rules covers every producer of an action pattern.  This is the
action-label analogue of `GRuleRegistry.SourcesCovered`. -/
def ActionSourcesCovered (registry : GRuleRegistry Sig)
    (A : GActionPattern Sig) (rules : List (GLawfulProtocolRule Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    ∀ {k : Nat} (hk : k < dt.length), ∀ {qv : Sig.TermValuation},
      A.eval qv ∈ (dt[k]'hk).label → (dt[k]'hk).lawfulRule ∈ rules

/-- Decidable coverage of every possible `In` conclusion by `isend`. -/
def inputSourceCoverCheck (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      fp.clash inQuery || decide (lr = AttackerRules.isend Sig)

/-- Decidable coverage of every possible `K` action by `isend`. -/
def knowledgeSourceCoverCheck (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.actions.all fun ap =>
      ap.clash kQuery || decide (lr = AttackerRules.isend Sig)

/-- The input coverage check supplies the semantic fact-source contract. -/
theorem inputSourceCoverCheck_sound (registry : GRuleRegistry Sig)
    (hcheck : inputSourceCoverCheck registry = true) :
    registry.SourcesCovered inQuery [AttackerRules.isend Sig] := by
  intro dt htr k hk qv hconcl
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hconcl
  have hrulemem : (dt[k]'hk).lawfulRule ∈ registry.rules :=
    registry.rule_mem_of_traces htr hk
  have hrulecheck := List.all_eq_true.mp hcheck _ hrulemem
  have hfpcheck := List.all_eq_true.mp hrulecheck _ hfpmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hfpcheck
  rcases hfpcheck with hclash | hsource
  · exact absurd hfpeval
      (GFactPattern.clash_sound hclash (dt[k]'hk).valuation qv)
  · simpa using hsource

/-- The action coverage check supplies the semantic action-source contract. -/
theorem knowledgeSourceCoverCheck_sound (registry : GRuleRegistry Sig)
    (hcheck : knowledgeSourceCoverCheck registry = true) :
    ActionSourcesCovered registry kQuery [AttackerRules.isend Sig] := by
  intro dt htr k hk qv hlabel
  obtain ⟨ap, hapmem, hapeval⟩ := GStep.mem_label.mp hlabel
  have hrulemem : (dt[k]'hk).lawfulRule ∈ registry.rules :=
    registry.rule_mem_of_traces htr hk
  have hrulecheck := List.all_eq_true.mp hcheck _ hrulemem
  have hapcheck := List.all_eq_true.mp hrulecheck _ hapmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hapcheck
  rcases hapcheck with hclash | hsource
  · exact absurd hapeval
      (GActionPattern.clash_sound hclash (dt[k]'hk).valuation qv)
  · simpa using hsource

/-! ## Inversion of the generic `isend` rule -/

/-- An `In(t)` conclusion fixes the sole parameter of an `isend` instance. -/
theorem isend_value_of_input_conclusion {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.isend Sig)
    (hconcl : GFact.In t ∈ step.conclusion) :
    step.valuation ⟨0⟩ = t := by
  rw [GStep.conclusion, hrule] at hconcl
  have : t = step.valuation ⟨0⟩ := by
    simpa [AttackerRules.isend, AttackerRules.x, AttackerRules.x_id,
      GFactPattern.eval] using hconcl
  exact this.symm

/-- The construction-knowledge premise consumed by an `isend` step that
concludes `In(t)`. -/
theorem isend_ku_premise_of_input {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.isend Sig)
    (hconcl : GFact.In t ∈ step.conclusion) :
    GFact.KU t ∈ step.premise := by
  have ht := isend_value_of_input_conclusion hrule hconcl
  rw [GStep.mem_premise]
  refine ⟨.KU AttackerRules.x, ?_, ?_⟩
  · rw [hrule]
    simp [AttackerRules.isend]
  · simp [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, ht]

/-- The observed-knowledge label emitted by an `isend` step that concludes
`In(t)`. -/
theorem isend_k_label_of_input {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.isend Sig)
    (hconcl : GFact.In t ∈ step.conclusion) :
    GAction.K t ∈ step.label := by
  have ht := isend_value_of_input_conclusion hrule hconcl
  rw [GStep.mem_label]
  refine ⟨.K AttackerRules.x, ?_, ?_⟩
  · rw [hrule]
    simp [AttackerRules.isend]
  · simp [GActionPattern.eval, AttackerRules.x, AttackerRules.x_id, ht]

/-- A `K(t)` label fixes the sole parameter of an `isend` instance. -/
theorem isend_value_of_knowledge_label {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.isend Sig)
    (hlabel : GAction.K t ∈ step.label) :
    step.valuation ⟨0⟩ = t := by
  rw [GStep.label, hrule] at hlabel
  have : t = step.valuation ⟨0⟩ := by
    simpa [AttackerRules.isend, AttackerRules.x, AttackerRules.x_id,
      GActionPattern.eval] using hlabel
  exact this.symm

/-- The construction-knowledge premise consumed by an `isend` step that emits
`K(t)`. -/
theorem isend_ku_premise_of_knowledge {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.isend Sig)
    (hlabel : GAction.K t ∈ step.label) :
    GFact.KU t ∈ step.premise := by
  have ht := isend_value_of_knowledge_label hrule hlabel
  rw [GStep.mem_premise]
  refine ⟨.KU AttackerRules.x, ?_, ?_⟩
  · rw [hrule]
    simp [AttackerRules.isend]
  · simp [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, ht]

/-! ## Semantic bridges -/

/-- A reachable input was produced strictly earlier by `isend`.  Its prior
state already contained construction knowledge of the message, and the same
step emitted the corresponding observed-knowledge action. -/
theorem input_origin_constructible (registry : GRuleRegistry Sig)
    (hcover : inputSourceCoverCheck registry = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (hin : GFact.In t ∈ state) :
    ∃ p, ∃ hp : p < dt.length, ∃ state0,
      p < i ∧
      (dt[p]'hp).lawfulRule = AttackerRules.isend Sig ∧
      GSteps registry initialState (dt.take p) state0 ∧
      GFact.KU t ∈ state0 ∧
      dt.actionAtIdx (.K t) p := by
  obtain ⟨p, hp, hpi, hconcl, _hrulemem, _hside⟩ := fact_origin hpre hin
  let targetVal : Sig.TermValuation := fun _ => t
  have hrulemem : (dt[p]'hp).lawfulRule ∈ [AttackerRules.isend Sig] := by
    apply (inputSourceCoverCheck_sound registry hcover) htr hp (qv := targetVal)
    simpa [inQuery, targetVal, GFactPattern.eval, GTermPattern.eval] using hconcl
  have hrule : (dt[p]'hp).lawfulRule = AttackerRules.isend Sig := by
    simpa using hrulemem
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
  have hKU : GFact.KU t ∈ state0 :=
    htransition.premise_avail _ (isend_ku_premise_of_input hrule hconcl)
  have hK : dt.actionAtIdx (.K t) p :=
    GDetailedTrace.actionAtIdx_intro hp (isend_k_label_of_input hrule hconcl)
  exact ⟨p, hp, state0, hpi, hrule, hpre0, hKU, hK⟩

/-- Observing `K(t)` means construction knowledge of `t` was already available
in the reachable state immediately before that action. -/
theorem knowledge_implies_constructible (registry : GRuleRegistry Sig)
    (hcover : knowledgeSourceCoverCheck registry = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {t : Sig.GTerm} {i : Nat} (hK : dt.actionAtIdx (.K t) i) :
    ∃ state0, GSteps registry initialState (dt.take i) state0 ∧
      GFact.KU t ∈ state0 := by
  obtain ⟨hi, hlabel, _hrulemem, _hside, state0, hpre, hprem⟩ :=
    actionAtIdx_origin htr hK
  let targetVal : Sig.TermValuation := fun _ => t
  have hrulemem : (dt[i]'hi).lawfulRule ∈ [AttackerRules.isend Sig] := by
    apply (knowledgeSourceCoverCheck_sound registry hcover) htr hi (qv := targetVal)
    simpa [kQuery, targetVal, GActionPattern.eval, GTermPattern.eval] using hlabel
  have hrule : (dt[i]'hi).lawfulRule = AttackerRules.isend Sig := by
    simpa using hrulemem
  exact ⟨state0, hpre, hprem _ (isend_ku_premise_of_knowledge hrule hlabel)⟩

end InputKnowledge

end TamaleanCore
