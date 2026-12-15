module

public import Tamalean.Spec.Model.Builtin

/-!
# Signing

The builtin `signing`: its symbols (`Theories.Signing.Symbols`) and its theory
(`Theories.Signing.builtinTheory`).  The public key `pk` and the constant `true` are shared: a
model with asymmetric encryption or revealing signing too has one `pk` and one `true`, as in
Tamarin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Signing

open GTermPattern (x y)

/-- The four symbols of signing and their arities (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- signing `sign(message, private key)`, binary -/
  sign : TSig.FunSym
  /-- verification `verify(signature, message, public key)`, ternary -/
  verify : TSig.FunSym
  /-- the public key of a private key, unary; shared -/
  pk : TSig.FunSym
  /-- the result of a successful verification, 0-ary; shared -/
  true : TSig.FunSym
  /-- the arity per symbol -/
  arities : [sign, verify, pk, true].map TSig.funArity = [2, 3, 1, 0]

/-- **The builtin `signing`**: its own symbols `sign` and `verify`, the shared `pk` and `true`,
the equation `verify(sign(x, y), x, pk(y)) = true`, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .signing
  symbols S := [S.sign, S.verify]
  sharedSymbols S := [S.pk, S.true]
  equations S :=
    [ -- verify(sign(x, y), x, pk(y)) = true
      (.func S.verify [.func S.sign [x, y], x, .func S.pk [y]], .func S.true []) ]
  attackerRules _ := []

end Tamalean.Spec.Theories.Signing
