module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# Additively homomorphic encryption

The builtin `additive-homomorphic-encryption`: public-key encryption `henc(m, hpk(k))` with
decryption `hdec`, whose ciphertexts form an abelian group (`hadd`, `hneg`, `hzero`) and add by
adding their plaintexts, which form one too (`padd`, `pneg`, `pzero`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.AdditiveHomomorphicEncryption

open GTermPattern (x y z)

/-- Encryption: plaintext, key. -/
def henc : Decl := ⟨"henc", 2⟩
/-- Decryption: ciphertext, secret key. -/
def hdec : Decl := ⟨"hdec", 2⟩
/-- The public key of a secret key. -/
def hpk : Decl := ⟨"hpk", 1⟩
/-- The sum of ciphertexts. -/
def hadd : Decl := ⟨"hadd", 2⟩
/-- The inverse of a ciphertext. -/
def hneg : Decl := ⟨"hneg", 1⟩
/-- The unit of `hadd`. -/
def hzero : Decl := ⟨"hzero", 0⟩
/-- The sum of plaintexts. -/
def padd : Decl := ⟨"padd", 2⟩
/-- The inverse of a plaintext. -/
def pneg : Decl := ⟨"pneg", 1⟩
/-- The unit of `padd`. -/
def pzero : Decl := ⟨"pzero", 0⟩

/-- **The builtin `additive-homomorphic-encryption`**: AC of `padd` and `hadd` (`AC.equations`),
then six equations, and no attacker rule. -/
def theory : Theory where
  decls := [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero]
  equations :=
    AC.equations padd.sym ++ AC.equations hadd.sym ++
    [ -- padd(x, pzero) = x
      (.func padd.sym [x, .func pzero.sym []], x),
      -- padd(x, pneg(x)) = pzero
      (.func padd.sym [x, .func pneg.sym [x]], .func pzero.sym []),
      -- hadd(x, hzero) = x
      (.func hadd.sym [x, .func hzero.sym []], x),
      -- hadd(x, hneg(x)) = hzero
      (.func hadd.sym [x, .func hneg.sym [x]], .func hzero.sym []),
      -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
      (.func hadd.sym [.func henc.sym [x, z], .func henc.sym [y, z]],
        .func henc.sym [.func padd.sym [x, y], z]),
      -- hdec(henc(x, hpk(y)), y) = x
      (.func hdec.sym [.func henc.sym [x, .func hpk.sym [y]], y], x) ]

end Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
