module

public import Tamalean.Spec.Model.Builtin

/-!
# Symmetric encryption

The builtin `symmetric-encryption`: its symbols (`Theories.SymmetricEncryption.Symbols`) and its
theory (`Theories.SymmetricEncryption.builtinTheory`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.SymmetricEncryption

open GTermPattern (x y)

/-- The two symbols of symmetric encryption and their arities (`by decide` at a concrete
signature).  The two have one arity; the model's `symbols_nodup` tells them apart. -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption `senc(message, key)`, binary -/
  senc : TSig.FunSym
  /-- decryption `sdec(ciphertext, key)`, binary -/
  sdec : TSig.FunSym
  /-- the arity per symbol -/
  arities : [senc, sdec].map TSig.funArity = [2, 2]

/-- **The builtin `symmetric-encryption`**: its two symbols, the equation
`sdec(senc(x, y), y) = x`, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .symmetricEncryption
  symbols S := [S.senc, S.sdec]
  equations S :=
    [ -- sdec(senc(x, y), y) = x
      (.func S.sdec [.func S.senc [x, y], y], x) ]
  attackerRules _ := []

end Tamalean.Spec.Theories.SymmetricEncryption
