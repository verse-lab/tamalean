module

public import Tamalean.Engine.Normalized.StandardRegistry
import Tamalean.Core.Normalized.Origination
public import Tamalean.Core.Normalized.Semantics

/-!
# Standard registries: the producer classification

In a standard registry (`GRuleRegistry.StandardWith`, `StandardRegistry.lean`) a step that
concludes a `KU` fact fired `coerce`, `pub`, `genFresh` or a construction rule `ku_f`
(`ku_producer_classification`), and the rule of a construction step is the attacker's `ku_f`
(`kuApply_lawful`): the protocol rules conclude no attacker fact.
-/

public section

namespace Tamalean.Core.StandardRegistry

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- `protoConcludesNoAttacker` rules out `KU` conclusions (Bool → Prop). -/
theorem noKU_of_all {ps : List (GLawfulProtocolRule Sig)}
    (h : ps.all protoConcludesNoAttacker = true) :
    ∀ R ∈ ps, ∀ t : Sig.GTermPattern, GFactPattern.KU t ∉ R.rule.conclusions := by
  intro R hR t hmem
  have h1 : protoConcludesNoAttacker R = true := List.all_eq_true.mp h R hR
  rw [protoConcludesNoAttacker, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 (GFactPattern.KU t) hmem
  simp at h2

/-- In a standard registry, any step concluding a `KU` fact fired one of the fixed
construction rules: `coerce`, `pub`, `genFresh`, or some `kuApply f`.  (Protocol rules
conclude no `KU`; the other attacker rules conclude `Fr`/`In`/`KD`/nothing.)  This holds
over any theory and union symbols: the theory- and union-deconstruction rules conclude `KD`. -/
theorem ku_producer_classification {registry : GRuleRegistry Sig}
    {thys unions : List Sig.FunSym}
    (hstd : registry.StandardWith thys unions) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KU t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.coerce Sig ∨
    step.lawfulRule = AttackerRules.pub Sig ∨
    step.lawfulRule = AttackerRules.genFresh Sig ∨
    ∃ f, step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f := by
  obtain ⟨_, axioms, ps, hrules, hnoKUKD, _⟩ := hstd
  have hnoKU := noKU_of_all hnoKUKD
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KU p := by
    cases fp with
    | KU p => exact ⟨p, rfl⟩
    | In _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | Out _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | Fr _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | KD _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | ProtoFact _ _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules] at hAtt
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (((hBase | hKu) | hKd) | hKdT) | hKdU
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.fr])
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.isend])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.irecv])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.iequality])
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _hg⟩, _, hgeq⟩ := hKu
      exact Or.inr (Or.inr (Or.inr ⟨g, by rw [← hgeq]⟩))
    · obtain ⟨ax, -, hax⟩ := AttackerRules.mem_kdApplyRules Sig hKd
      rw [AttackerRules.kdRulesOf_conclusions Sig hax] at hfpmem
      simp at hfpmem
    · obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hKdT
      exact absurd (hr ▸ hfpmem) (by simp [AttackerRules.kdTheoryRule])
    · obtain ⟨u, -, -, -, hr, -⟩ := AttackerRules.mem_kdUnionRules Sig hKdU
      exact absurd (hr ▸ hfpmem) (by simp [AttackerRules.kdUnionRule])
  · exact absurd hfpmem (hnoKU _ hPs p)

/-- **The rule of a construction step in a standard registry is the attacker's `ku_f`**
(`AttackerRules.kuApplyLawful`): a protocol rule concludes no `KU`, and every rule of the default
attacker is the attacker's. -/
theorem kuApply_lawful {registry : GRuleRegistry Sig} {thys unions : List Sig.FunSym}
    (hstd : registry.StandardWith thys unions) {lr : GLawfulProtocolRule Sig}
    (hmem : lr ∈ registry.rules) {f : Sig.FunSym}
    (hku : lr.rule = AttackerRules.kuApplyRule Sig f) : lr = AttackerRules.kuApplyLawful Sig f := by
  obtain ⟨_, axioms, ps, hrules, hnoKUKD, _⟩ := hstd
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · have hrole := AttackerRules.defaultAttackerRules_role Sig axioms thys unions lr hmem
    cases lr
    simp only at hku hrole
    subst hku hrole
    rfl
  · have h := List.all_eq_true.mp hnoKUKD lr hmem
    simp only [protoConcludesNoAttacker, Bool.and_eq_true, List.all_eq_true, hku,
      AttackerRules.kuApplyRule] at h
    exact absurd (h.2 _ List.mem_cons_self) (by simp)

end Tamalean.Core.StandardRegistry
