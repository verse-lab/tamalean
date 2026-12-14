module

public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Theories.Multiset
public import Tamalean.Spec.Syntax.Proofs.Theories.Multiset
public import Tamalean.Spec.Syntax.Proofs.Pattern

/-!
# The attacker's rules: the proofs

That the rule that applies a function symbol and the rule that takes a union apart are valid
rules of the attacker (`TextbookAttacker.applyRule_valid`, `TextbookAttacker.takeApart_valid`),
which `Tamalean/Spec/Syntax/Attacker.lean` uses to make them lawful rules.  Each is stated about
the rule as written there, so that this file comes first.  Proofs only: a reader of the
specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Spec.Syntax

namespace TextbookAttacker

/-- The rule that applies `f` (`TextbookAttacker.applyRule`) is a valid rule of the attacker. -/
theorem applyRule_valid (Sig : GProtocolSignature) (f : Sig.FunSym) :
    ({ name := s!"apply_{Sig.funName f}"
       premises := ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩).map .K
       actions := []
       conclusions := [.K (.func f ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩))]
       sideConditions := [] } : GProtocolRule Sig).valid .attacker = true := by
  simp [GProtocolRule.valid, GProtocolRule.wellFormed, List.all_map, Function.comp_def]

/-- The rule that takes the union `S.mun` apart (`TextbookAttacker.takeApart`) is a valid rule of
the attacker. -/
theorem takeApart_valid (Sig : GProtocolSignature)
    (S : Theories.Multiset.Symbols Sig.toGTermSignature) :
    ({ name := s!"take_apart_{Sig.funName S.mun}"
       premises := [.K (.func S.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩])]
       actions := []
       conclusions := [.K (.metaVar ⟨0⟩)] } : GProtocolRule Sig).valid .attacker = true := by
  simp [GProtocolRule.valid, GProtocolRule.wellFormed, S.arity_mun]

end TextbookAttacker

end Tamalean.Spec.Syntax
