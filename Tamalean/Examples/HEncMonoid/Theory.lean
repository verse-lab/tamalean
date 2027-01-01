module

public import Tamalean.Spec.Model

/-!
# Additively homomorphic encryption, a theory of the example's own

The theory (`HEnc.theory`): public-key encryption `henc(m, pk(k))` with decryption `hdec`, whose
ciphertexts add (`hadd`, unit `hunit`) by adding their plaintexts (`padd`, unit `pzero`).  Both
additions are associative and commutative, and plaintexts form a commutative monoid: there is no
subtraction.

    hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)      hdec(henc(x, pk(y)), y) = x
    padd(x, pzero) = x                                      hadd(x, hunit) = x

It is outside the equations Tamarin supports, which must have finite variants (an operator
homomorphic over an associative and commutative one has none), and the engine has no builtin for
it: its normalizer and proofs are in this folder (`Normalize.lean`, `Laws.lean`).

This file is the theory in the specification, which the model's statements read; it imports only
the specification.  `Model.lean` supplies it, with its normalizer and laws, to the model the reader
reads from `henc_tally.spthy`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

namespace HEnc

open GTermPattern (x y z)

/-- Encryption `henc(plaintext, key)`. -/
def henc : Decl := ⟨"henc", 2⟩
/-- Decryption `hdec(ciphertext, secret key)`. -/
def hdec : Decl := ⟨"hdec", 2⟩
/-- The public key of a secret key. -/
def pk : Decl := ⟨"pk", 1⟩
/-- The sum of ciphertexts. -/
def hadd : Decl := ⟨"hadd", 2⟩
/-- The unit of `hadd`. -/
def hunit : Decl := ⟨"hunit", 0⟩
/-- The sum of plaintexts. -/
def padd : Decl := ⟨"padd", 2⟩
/-- The unit of `padd`. -/
def pzero : Decl := ⟨"pzero", 0⟩

/-- **The theory**: AC for `padd` and `hadd` (`AC.equations`) and the four equations. -/
def theory : Theory where
  decls := [henc, hdec, pk, hadd, hunit, padd, pzero]
  equations := Theories.AC.equations padd.sym ++ Theories.AC.equations hadd.sym ++
    [(.func padd.sym [x, .func pzero.sym []], x),
      (.func hadd.sym [x, .func hunit.sym []], x),
      (.func hadd.sym [.func henc.sym [x, z], .func henc.sym [y, z]],
        .func henc.sym [.func padd.sym [x, y], z]),
      (.func hdec.sym [.func henc.sym [x, .func pk.sym [y]], y], x)]

end HEnc

end Tamalean.Examples.HEncMonoid
