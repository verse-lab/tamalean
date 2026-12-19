module

public import Tamalean.Spec.Model.Builtin
public import Tamalean.Spec.Model.Theories.AC

/-!
# The equations of additively homomorphic encryption

The symbols of the theory (`Theories.AdditiveHomomorphicEncryption.Symbols`) and its equations
(`Theories.AdditiveHomomorphicEncryption.theory`).

Public-key encryption `henc(m, hpk(k))` with decryption `hdec`, whose ciphertexts form an abelian
group (`hadd`, `hneg`, `hzero`) and add by adding their plaintexts, which form one too (`padd`,
`pneg`, `pzero`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.AdditiveHomomorphicEncryption

open GTermPattern (x y z)

/-- The nine symbols of the theory, their distinctness and their arities (`by decide` at a
concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption, binary: plaintext, key -/
  henc : TSig.FunSym
  /-- decryption, binary: ciphertext, secret key -/
  hdec : TSig.FunSym
  /-- the public key of a secret key, unary -/
  hpk : TSig.FunSym
  /-- the sum of ciphertexts, binary, associative and commutative -/
  hadd : TSig.FunSym
  /-- the inverse of a ciphertext, unary -/
  hneg : TSig.FunSym
  /-- the unit of `hadd`, 0-ary -/
  hzero : TSig.FunSym
  /-- the sum of plaintexts, binary, associative and commutative -/
  padd : TSig.FunSym
  /-- the inverse of a plaintext, unary -/
  pneg : TSig.FunSym
  /-- the unit of `padd`, 0-ary -/
  pzero : TSig.FunSym
  /-- the nine symbols are pairwise distinct -/
  distinct : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].Nodup
  /-- the arity per symbol -/
  arities : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].map TSig.funArity =
    [2, 2, 1, 2, 1, 0, 2, 1, 0]

/-- The six equations besides AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- padd(x, pneg(x)) = pzero
    (.func S.padd [x, .func S.pneg [x]], .func S.pzero []),
    -- hadd(x, hzero) = x
    (.func S.hadd [x, .func S.hzero []], x),
    -- hadd(x, hneg(x)) = hzero
    (.func S.hadd [x, .func S.hneg [x]], .func S.hzero []),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]], .func S.henc [.func S.padd [x, y], z]),
    -- hdec(henc(x, hpk(y)), y) = x
    (.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x) ]

/-- **The builtin `additive-homomorphic-encryption`**: its nine symbols, its equations, and no
attacker rule. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.henc, S.hdec, S.hpk, S.hadd, S.hneg, S.hzero, S.padd, S.pneg, S.pzero]
  -- padd(padd(x, y), z) = padd(padd(x, z), y) and padd(x, y) = padd(y, x) (`AC.equations`),
  -- the same for hadd, then the six equations above
  equations S := AC.equations S.padd ++ AC.equations S.hadd ++ eqsWithoutAC S
  attackerRules _ := []

end Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
