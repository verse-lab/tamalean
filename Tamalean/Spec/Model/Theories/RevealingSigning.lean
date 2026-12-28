module

public import Tamalean.Spec.Model.Theory

/-!
# Revealing signing

The builtin `revealing-signing`: `revealSign`, `revealVerify`, `getMessage`, the public key `pk`,
the constant `true`, and the equations `revealVerify(revealSign(x, y), x, pk(y)) = true` and
`getMessage(revealSign(x, y)) = x`: a signature reveals its message.  `pk` and `true` are
signing's.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.RevealingSigning

open GTermPattern (x y)

/-- Signing `revealSign(message, private key)`. -/
def revealSign : Decl := ⟨"revealSign", 2⟩
/-- Verification `revealVerify(signature, message, public key)`. -/
def revealVerify : Decl := ⟨"revealVerify", 3⟩
/-- The message of a signature. -/
def getMessage : Decl := ⟨"getMessage", 1⟩
/-- The public key of a private key. -/
def pk : Decl := ⟨"pk", 1⟩
/-- The result of a successful verification. -/
def «true» : Decl := ⟨"true", 0⟩

/-- **The builtin `revealing-signing`**: `revealVerify(revealSign(x, y), x, pk(y)) = true` and
`getMessage(revealSign(x, y)) = x`. -/
def theory : Theory where
  decls := [revealSign, revealVerify, getMessage, pk, «true»]
  equations :=
    [ -- revealVerify(revealSign(x, y), x, pk(y)) = true
      (.func revealVerify.sym [.func revealSign.sym [x, y], x, .func pk.sym [y]],
        .func «true».sym []),
      -- getMessage(revealSign(x, y)) = x
      (.func getMessage.sym [.func revealSign.sym [x, y]], x) ]

end Tamalean.Spec.Theories.RevealingSigning
