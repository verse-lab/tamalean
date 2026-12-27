module

public import Tamalean.Spec.Model.Theory

/-!
# Signing

The builtin `signing`: `sign`, `verify`, the public key `pk`, the constant `true` and the equation
`verify(sign(x, y), x, pk(y)) = true`.  Asymmetric encryption and revealing signing declare the
same `pk` and `true`: a model with several of them has one of each, as in Tamarin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Signing

open GTermPattern (x y)

/-- Signing `sign(message, private key)`. -/
def sign : Decl := ⟨"sign", 2⟩
/-- Verification `verify(signature, message, public key)`. -/
def verify : Decl := ⟨"verify", 3⟩
/-- The public key of a private key. -/
def pk : Decl := ⟨"pk", 1⟩
/-- The result of a successful verification. -/
def «true» : Decl := ⟨"true", 0⟩

/-- **The builtin `signing`**: `verify(sign(x, y), x, pk(y)) = true`. -/
def theory : Theory where
  decls := [sign, verify, pk, «true»]
  equations :=
    [(.func verify.sym [.func sign.sym [x, y], x, .func pk.sym [y]], .func «true».sym [])]

end Tamalean.Spec.Theories.Signing
