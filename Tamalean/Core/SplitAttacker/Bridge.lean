module

public import Tamalean.Core.SplitAttacker.Model
public import Tamalean.Core.NonRedundant.Restrictions
public import Tamalean.Core.Textbook.Registry

/-!
# From a model's split attacker to the model

A lemma of a model (`model.Holds φ`, `model.Sat ψ`) is the statement the engine's bridges are
about: the same proposition over the textbook registry of the model's split registry
(`GRuleRegistry.textbook`), under the model's restrictions.  The two sides have the same traces
because the split registry's protocol rules are the model's (`protocolRules_registry`), and the
textbook registry adds the textbook attacker for the model's unions, which is the model's attacker
(`DYModel.isDY`).

The engine's bridges from the textbook registry to the split registry and to its non-redundant
traces (`TextbookAttacker.holds_iff`, `holds_iff_nonRedundant`, `holds_textbook_iff_registry`)
are unchanged; these theorems carry their results to the model.
-/

@[expose] public section

namespace Tamalean.Core.SplitAttackerModel

variable {Sig : GProtocolSignature}

/-- Every rule of the default attacker is of attacker role. -/
theorem default_role (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys us : List Sig.FunSym) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys us, lr.role = .attacker := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  · rcases hlr with h | h | h | h | h | h | h <;> subst h <;> rfl
  · rw [AttackerRules.kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, -⟩, -, rfl⟩ := hlr
    rfl
  · obtain ⟨ax, -, h⟩ := AttackerRules.mem_kdApplyRules Sig hlr
    rcases AttackerRules.mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, -, -, hr⟩
    · rfl
    · exact hr
  · obtain ⟨f, -, -, i, -, -, hr⟩ := AttackerRules.mem_kdTheoryRules Sig hlr
    exact hr
  · obtain ⟨f, -, -, -, -, hr⟩ := AttackerRules.mem_kdUnionRules Sig hlr
    exact hr

/-- **The split registry's protocol rules are the model's.** -/
theorem protocolRules_registry (S : SplitAttackerModel Sig) :
    S.registry.protocolRules = S.rules := by
  simp only [GRuleRegistry.protocolRules, registry, attackerRules, List.filter_append]
  have h1 : (defaultAttackerRules Sig S.destructorRules S.theorySymbols S.unionSymbols).filter
      (fun lr => decide (lr.role = .protocol)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro lr hlr
    simp [default_role _ _ _ lr hlr]
  have h2 : S.rules.filter (fun lr => decide (lr.role = .protocol)) = S.rules :=
    List.filter_eq_self.mpr fun lr hlr => List.all_eq_true.mp S.protocol lr hlr
  rw [h1, h2, List.nil_append]

/-- **The bridge for all-traces lemmas**: a lemma of the model is the statement over the textbook
registry of its split registry, under the model's restrictions. -/
theorem holds_iff (M : DYModel Sig) (φ : TraceFormula Sig) :
    M.Holds φ ↔
      ModuloTheory.HoldsUnder (toSplitAttacker M).registry.textbook M.restrictions φ := by
  unfold Model.Holds Model.Traces Model.textbookRules ModuloTheory.HoldsUnder
    ModuloTheory.AdmittedTraces
  rw [M.isDY, GRuleRegistry.textbook_rules, protocolRules_registry]
  exact Iff.rfl

/-- **The bridge for exists-trace lemmas.** -/
theorem sat_iff (M : DYModel Sig) (ψ : TraceFormula Sig) :
    M.Sat ψ ↔
      ModuloTheory.SatUnder (toSplitAttacker M).registry.textbook M.restrictions ψ := by
  unfold Model.Sat Model.Traces Model.textbookRules ModuloTheory.SatUnder
    ModuloTheory.AdmittedTraces
  rw [M.isDY, GRuleRegistry.textbook_rules, protocolRules_registry]
  exact Iff.rfl

/-- Without restrictions, a lemma of the model is `ModuloTheory.Holds` of the textbook
registry. -/
theorem holds_iff_of_nil (M : DYModel Sig) (h : M.restrictions = []) (φ : TraceFormula Sig) :
    M.Holds φ ↔ ModuloTheory.Holds (toSplitAttacker M).registry.textbook φ := by
  rw [holds_iff, h]
  unfold ModuloTheory.HoldsUnder ModuloTheory.AdmittedTraces ModuloTheory.Holds
    TraceFormula.HoldsE
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨fun h dt hq hf => h dt ⟨hq, hf⟩, fun h dt ⟨hq, hf⟩ => h dt hq hf⟩

/-- Without restrictions, an exists-trace lemma of the model is `ModuloTheory.Sat` of the textbook
registry. -/
theorem sat_iff_of_nil (M : DYModel Sig) (h : M.restrictions = []) (ψ : TraceFormula Sig) :
    M.Sat ψ ↔ ModuloTheory.Sat (toSplitAttacker M).registry.textbook ψ := by
  rw [sat_iff, h]
  unfold ModuloTheory.SatUnder ModuloTheory.AdmittedTraces ModuloTheory.Sat TraceFormula.SatE
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨fun ⟨dt, ⟨hq, hf⟩, he⟩ => ⟨dt, hq, hf, he⟩, fun ⟨dt, hq, hf, he⟩ => ⟨dt, ⟨hq, hf⟩, he⟩⟩

end Tamalean.Core.SplitAttackerModel
