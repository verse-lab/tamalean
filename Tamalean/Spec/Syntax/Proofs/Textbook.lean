module

public import Tamalean.Spec.Syntax.TextbookApply
public import Tamalean.Spec.Syntax.Theories.AC
public import Tamalean.Spec.Syntax.Proofs.Pattern

/-!
# The textbook attacker's rules: the proofs

That the rule that applies a function symbol (`TextbookAttacker.applyRule_valid`) and the rule that
takes a union apart (`TextbookAttacker.takeApart_valid`) are valid rules of the attacker, which
`Tamalean/Spec/Syntax/Textbook.lean` uses to make them lawful rules.  Proofs only: a reader of the
specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

namespace TextbookAttacker

variable (Sig : GProtocolSignature)

theorem applyRule_valid (f : Sig.FunSym) : (applyRule Sig f).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [applyRule, argPatterns, know, GProtocolRule.metas, GFactPattern.metas_K,
      GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_map, List.map_map,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Function.comp_apply] at hid ⊢
    grind
  · simp [applyRule, argPatterns, know, GProtocolRule.wellFormed, List.all_map,
      Function.comp_def]

open AttackerRules in
/-- The rule that takes the union `S.mun` apart (`takeApart`) is a valid rule of the attacker. -/
theorem takeApart_valid (S : Theories.Multiset.Symbols Sig.toGTermSignature) :
    ({ name := s!"take_apart_{Sig.funName S.mun}"
       params := [x_id, y_id]
       premises := [know Sig (.func S.mun [x, y])]
       actions := []
       conclusions := [know Sig x] } : GProtocolRule Sig .textbook).valid .attacker = true := by
    simp [GProtocolRule.valid, GProtocolRule.wellScoped, GProtocolRule.metas,
      GProtocolRule.wellFormed, know, S.arity]

end TextbookAttacker

end Tamalean.Core
