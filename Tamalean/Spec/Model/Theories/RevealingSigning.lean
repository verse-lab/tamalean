module

public import Tamalean.Spec.Model.Builtin

/-!
# Revealing signing

The builtin `revealing-signing`: its symbols (`Theories.RevealingSigning.Symbols`) and its theory
(`Theories.RevealingSigning.builtinTheory`).  A signature reveals its message (`getMessage`).
The public key `pk` and the constant `true` are shared, as in `signing`.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.RevealingSigning

open GTermPattern (x y)

/-- The five symbols of revealing signing and their arities (`by decide` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- signing `revealSign(message, private key)`, binary -/
  revealSign : TSig.FunSym
  /-- verification `revealVerify(signature, message, public key)`, ternary -/
  revealVerify : TSig.FunSym
  /-- the message of a signature, unary -/
  getMessage : TSig.FunSym
  /-- the public key of a private key, unary; shared -/
  pk : TSig.FunSym
  /-- the result of a successful verification, 0-ary; shared -/
  true : TSig.FunSym
  /-- the arity per symbol -/
  arities : [revealSign, revealVerify, getMessage, pk, true].map TSig.funArity = [2, 3, 1, 1, 0]

/-- **The builtin `revealing-signing`**: its own symbols `revealSign`, `revealVerify` and
`getMessage`, the shared `pk` and `true`, the equations
`revealVerify(revealSign(x, y), x, pk(y)) = true` and `getMessage(revealSign(x, y)) = x`, and no
attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .revealingSigning
  symbols S := [S.revealSign, S.revealVerify, S.getMessage]
  sharedSymbols S := [S.pk, S.true]
  equations S :=
    [ -- revealVerify(revealSign(x, y), x, pk(y)) = true
      (.func S.revealVerify [.func S.revealSign [x, y], x, .func S.pk [y]], .func S.true []),
      -- getMessage(revealSign(x, y)) = x
      (.func S.getMessage [.func S.revealSign [x, y]], x) ]
  attackerRules _ := []

end Tamalean.Spec.Theories.RevealingSigning
