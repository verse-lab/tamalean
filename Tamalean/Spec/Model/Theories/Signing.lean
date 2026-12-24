module

public import Tamalean.Spec.Model.Theory

/-!
# Signing

The builtin `signing`: its equation (`Theories.Signing.equations`) and its theory
(`Theories.Signing.theory`).  The public key `pk` and the constant `true` are shared: a
model with asymmetric encryption or revealing signing too has one `pk` and one `true`, as in
Tamarin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Signing

open GTermPattern (x y)

/-- The equation of signing `sign`, verification `verify`, the public key `pk` and `true`:
`verify(sign(x, y), x, pk(y)) = true`. -/
def equations {TSig : GTermSignature} (sign verify pk true : TSig.FunSym) : Equations TSig :=
  [ -- verify(sign(x, y), x, pk(y)) = true
    (.func verify [.func sign [x, y], x, .func pk [y]], .func true []) ]

/-- **The builtin `signing`**: signing `sign(message, private key)` (binary), verification
`verify(signature, message, public key)` (ternary), the public key `pk` of a private key (unary)
and the result `true` of a successful verification (0-ary), their equation, and no attacker
rule. -/
def theory {Sig : GProtocolSignature} (sign verify pk true : Sig.FunSym) : Theory Sig where
  symbols := [sign, verify, pk, true]
  equations := equations sign verify pk true

end Tamalean.Spec.Theories.Signing
