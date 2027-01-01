module

public import Tamalean.Spec.Model.Theory

/-!
# Asymmetric encryption

The builtin `asymmetric-encryption`: `aenc`, `adec`, the public key `pk` and the equation
`adec(aenc(x, pk(y)), y) = x`.  The signing builtins declare the same `pk`: a model with several
of them has one `pk`, as in Tamarin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.AsymmetricEncryption

open GTermPattern (x y)

/-- Encryption `aenc(message, public key)`. -/
def aenc : Decl := ⟨"aenc", 2⟩
/-- Decryption `adec(ciphertext, private key)`. -/
def adec : Decl := ⟨"adec", 2⟩
/-- The public key of a private key. -/
def pk : Decl := ⟨"pk", 1⟩

/-- **The builtin `asymmetric-encryption`**: `adec(aenc(x, pk(y)), y) = x`. -/
def theory : Theory where
  decls := [aenc, adec, pk]
  equations := [(.func adec.sym [.func aenc.sym [x, .func pk.sym [y]], y], x)]

end Tamalean.Spec.Theories.AsymmetricEncryption
