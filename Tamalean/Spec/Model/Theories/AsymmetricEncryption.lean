module

public import Tamalean.Spec.Model.Theory

/-!
# Asymmetric encryption

The builtin `asymmetric-encryption`: its equation (`Theories.AsymmetricEncryption.equations`) and
its theory (`Theories.AsymmetricEncryption.theory`).  The public key `pk` is shared: the
signing builtins have it too, and a model with several of them has one `pk`, as in Tamarin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.AsymmetricEncryption

open GTermPattern (x y)

/-- The equation of encryption `aenc`, decryption `adec` and the public key `pk`:
`adec(aenc(x, pk(y)), y) = x`. -/
def equations {TSig : GTermSignature} (aenc adec pk : TSig.FunSym) : Equations TSig :=
  [ -- adec(aenc(x, pk(y)), y) = x
    (.func adec [.func aenc [x, .func pk [y]], y], x) ]

/-- **The builtin `asymmetric-encryption`**: encryption `aenc(message, public key)` and
decryption `adec(ciphertext, private key)` (both binary), the public key `pk` of a private key
(unary), their equation, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (aenc adec pk : Sig.FunSym) : Theory Sig where
  symbols := [aenc, adec, pk]
  equations := equations aenc adec pk

end Tamalean.Spec.Theories.AsymmetricEncryption
