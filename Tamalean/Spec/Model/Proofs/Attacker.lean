module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Proofs.Pattern

/-!
# The attacker's rules: the proofs

That the rule that applies a function symbol is a valid rule of the attacker
(`TextbookAttacker.applyRule_valid`), which `Tamalean/Spec/Model/Attacker.lean` uses to make it a
lawful rule.  It is stated about the rule as written there, so that this file comes first.  Proofs only: a reader of the
specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Spec

namespace TextbookAttacker

/-- The rule that applies `f` (`TextbookAttacker.applyRule`) is a valid rule of the attacker. -/
theorem applyRule_valid (Sig : GProtocolSignature) (f : Sig.FunSym) :
    ({ name := s!"apply_{Sig.funName f}"
       params := (List.range (Sig.funArity f)).map (⟨·⟩)
       premises := ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩).map .K
       actions := []
       conclusions := [.K (.func f ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩))]
       sideConditions := [] } : GProtocolRule Sig).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [GProtocolRule.metas, GFactPattern.metas_K,
      GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_map, List.map_map,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Function.comp_apply] at hid ⊢
    grind
  · simp [GProtocolRule.wellFormed, List.all_map, Function.comp_def]

end TextbookAttacker

end Tamalean.Spec
