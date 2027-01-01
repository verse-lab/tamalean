module

public import Tamalean.Spec.Model.Theory

/-!
# Symmetric encryption

The builtin `symmetric-encryption`: `senc`, `sdec` and the equation `sdec(senc(x, y), y) = x`.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.SymmetricEncryption

open GTermPattern (x y)

/-- Encryption `senc(message, key)`. -/
def senc : Decl := ⟨"senc", 2⟩
/-- Decryption `sdec(ciphertext, key)`. -/
def sdec : Decl := ⟨"sdec", 2⟩

/-- **The builtin `symmetric-encryption`**: `sdec(senc(x, y), y) = x`. -/
def theory : Theory where
  decls := [senc, sdec]
  equations := [(.func sdec.sym [.func senc.sym [x, y], y], x)]

end Tamalean.Spec.Theories.SymmetricEncryption
