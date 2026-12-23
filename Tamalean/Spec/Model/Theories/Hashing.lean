module

public import Tamalean.Spec.Model.Theory

/-!
# Hashing

The builtin `hashing`: its theory (`Theories.Hashing.theory`).  It has no equation: a hash is a
free symbol.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Hashing

/-- **The builtin `hashing`**: the hash function `h` (unary), no equation, and no attacker
rule. -/
def theory {Sig : GProtocolSignature} (h : Sig.FunSym) : Theory Sig where
  symbols := [h]
  -- none: a hash has no equation
  equations := []

end Tamalean.Spec.Theories.Hashing
