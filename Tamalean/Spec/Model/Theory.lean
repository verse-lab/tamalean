module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# Theories

A model's function symbols get their meaning from its theories, as in Tamarin from `builtins:`
and `equations:`.  A theory has the symbols it states equations about, its equations, and the
attacker rules it brings: some theories cannot be stated by equations alone (multiset brings a
rule that takes a union apart, `Theories.Multiset.takeApart`).  Two theories may have a symbol in
common (`pk` in asymmetric encryption and signing).  The builtins' theories are in
`Tamalean/Spec/Model/Theories/`; each takes the model's symbols as arguments
(`Theories.Xor.theory .xor .zero`).
-/

@[expose] public section

namespace Tamalean.Spec

/-- **A theory**: the symbols it states equations about, its equations, and its attacker rules. -/
structure Theory (Sig : GProtocolSignature) where
  /-- the symbols the theory states equations about -/
  symbols : List Sig.FunSym
  /-- the equations -/
  equations : Equations Sig.toGTermSignature
  /-- the attacker rules the theory brings; none by default -/
  attackerRules : List (GLawfulProtocolRule Sig) := []

end Tamalean.Spec
