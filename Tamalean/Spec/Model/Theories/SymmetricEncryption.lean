module

public import Tamalean.Spec.Model.Theory

/-!
# Symmetric encryption

The builtin `symmetric-encryption`: its equation (`Theories.SymmetricEncryption.equations`) and
its theory (`Theories.SymmetricEncryption.theory`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.SymmetricEncryption

open GTermPattern (x y)

/-- The equation of encryption `senc` and decryption `sdec`: `sdec(senc(x, y), y) = x`. -/
def equations {TSig : GTermSignature} (senc sdec : TSig.FunSym) : Equations TSig :=
  [ -- sdec(senc(x, y), y) = x
    (.func sdec [.func senc [x, y], y], x) ]

/-- **The builtin `symmetric-encryption`**: encryption `senc(message, key)` and decryption
`sdec(ciphertext, key)` (both binary), their equation, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (senc sdec : Sig.FunSym) : Theory Sig where
  symbols := [senc, sdec]
  equations := equations senc sdec

end Tamalean.Spec.Theories.SymmetricEncryption
