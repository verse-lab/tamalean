module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Proofs.Pattern

/-!
# The multiset builtin: the proofs

That the rule that takes a union apart is a valid rule of the attacker
(`Theories.Multiset.takeApart_valid`), which `Tamalean/Spec/Model/Theories/Multiset.lean` uses to
make it a lawful rule.  It is stated about the rule as written there, for any binary symbol, so
that this file comes first.  Proofs only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Spec

/-- The rule that takes a union apart (`Theories.Multiset.takeApart`) is a valid rule of the
attacker, at any binary symbol `mun`. -/
theorem Theories.Multiset.takeApart_valid (Sig : GProtocolSignature) (mun : Sig.FunSym)
    (h : Sig.funArity mun = 2) :
    ({ name := s!"take_apart_{Sig.funName mun}"
       params := [⟨0⟩, ⟨1⟩]
       premises := [.K (.func mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩])]
       actions := []
       conclusions := [.K (.metaVar ⟨0⟩)] } : GProtocolRule Sig).valid .attacker = true := by
  simp [GProtocolRule.valid, GProtocolRule.wellScoped, GProtocolRule.metas,
    GProtocolRule.wellFormed, h]

end Tamalean.Spec
