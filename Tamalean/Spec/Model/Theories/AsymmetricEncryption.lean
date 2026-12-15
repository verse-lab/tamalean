module

public import Tamalean.Spec.Model.Builtin

/-!
# Asymmetric encryption

The builtin `asymmetric-encryption`: its symbols (`Theories.AsymmetricEncryption.Symbols`) and
its theory (`Theories.AsymmetricEncryption.builtinTheory`).  The public key `pk` is shared: the
signing builtins have it too, and a model with several of them has one `pk`, as in Tamarin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.AsymmetricEncryption

open GTermPattern (x y)

/-- The three symbols of asymmetric encryption and their arities (`by decide` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption `aenc(message, public key)`, binary -/
  aenc : TSig.FunSym
  /-- decryption `adec(ciphertext, private key)`, binary -/
  adec : TSig.FunSym
  /-- the public key of a private key, unary; shared with the signing builtins -/
  pk : TSig.FunSym
  /-- the arity per symbol -/
  arities : [aenc, adec, pk].map TSig.funArity = [2, 2, 1]

/-- **The builtin `asymmetric-encryption`**: its own symbols `aenc` and `adec`, the shared `pk`,
the equation `adec(aenc(x, pk(y)), y) = x`, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .asymmetricEncryption
  symbols S := [S.aenc, S.adec]
  sharedSymbols S := [S.pk]
  equations S :=
    [ -- adec(aenc(x, pk(y)), y) = x
      (.func S.adec [.func S.aenc [x, .func S.pk [y]], y], x) ]
  attackerRules _ := []

end Tamalean.Spec.Theories.AsymmetricEncryption
