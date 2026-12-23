module

public import Tamalean.Spec.Model.Theory

/-!
# Revealing signing

The builtin `revealing-signing`: its equations (`Theories.RevealingSigning.equations`) and its
theory (`Theories.RevealingSigning.theory`).  A signature reveals its message (`getMessage`).
The public key `pk` and the constant `true` are shared, as in `signing`.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.RevealingSigning

open GTermPattern (x y)

/-- The equations of signing `revealSign`, verification `revealVerify`, the message of a
signature `getMessage`, the public key `pk` and `true`:
`revealVerify(revealSign(x, y), x, pk(y)) = true` and `getMessage(revealSign(x, y)) = x`. -/
def equations {TSig : GTermSignature} (revealSign revealVerify getMessage pk true : TSig.FunSym) :
    Equations TSig :=
  [ -- revealVerify(revealSign(x, y), x, pk(y)) = true
    (.func revealVerify [.func revealSign [x, y], x, .func pk [y]], .func true []),
    -- getMessage(revealSign(x, y)) = x
    (.func getMessage [.func revealSign [x, y]], x) ]

/-- **The builtin `revealing-signing`**: signing `revealSign(message, private key)` (binary),
verification `revealVerify(signature, message, public key)` (ternary), the message of a
signature `getMessage` (unary), the public key `pk` of a private key (unary) and the result
`true` of a successful verification (0-ary), their equations, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (revealSign revealVerify getMessage pk true : Sig.FunSym) :
    Theory Sig where
  symbols := [revealSign, revealVerify, getMessage, pk, true]
  equations := equations revealSign revealVerify getMessage pk true

end Tamalean.Spec.Theories.RevealingSigning
