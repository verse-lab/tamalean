module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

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

This file is the theory's value in the specification, which the model's statements read; it
imports only the specification.  `Model.lean` supplies the theory, with its normalizer and laws,
to the model the reader reads from `henc_tally.spthy`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

namespace HEnc

open GTermPattern (x y z)

/-- The seven symbols of the theory, their distinctness and their arities (`by decide` at a
concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption, binary: plaintext, key -/
  henc : TSig.FunSym
  /-- decryption, binary: ciphertext, secret key -/
  hdec : TSig.FunSym
  /-- the public key of a secret key, unary -/
  pk : TSig.FunSym
  /-- the sum of ciphertexts, binary, associative and commutative -/
  hadd : TSig.FunSym
  /-- the unit of `hadd`, 0-ary -/
  hunit : TSig.FunSym
  /-- the sum of plaintexts, binary, associative and commutative -/
  padd : TSig.FunSym
  /-- the unit of `padd`, 0-ary -/
  pzero : TSig.FunSym
  /-- the seven symbols are pairwise distinct -/
  distinct : [henc, hdec, pk, hadd, hunit, padd, pzero].Nodup
  /-- the arity per symbol -/
  arities : [henc, hdec, pk, hadd, hunit, padd, pzero].map TSig.funArity = [2, 2, 1, 2, 0, 2, 0]

/-- The equations: AC for `padd` and `hadd` (`AC.equations`) and four more. -/
def equations {TSig : GTermSignature} (henc hdec pk hadd hunit padd pzero : TSig.FunSym) :
    Equations TSig :=
  Theories.AC.equations padd ++ Theories.AC.equations hadd ++
  [ -- padd(x, pzero) = x
    (.func padd [x, .func pzero []], x),
    -- hadd(x, hunit) = x
    (.func hadd [x, .func hunit []], x),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func hadd [.func henc [x, z], .func henc [y, z]], .func henc [.func padd [x, y], z]),
    -- hdec(henc(x, pk(y)), y) = x
    (.func hdec [.func henc [x, .func pk [y]], y], x) ]

/-- **The theory**: its seven symbols, their equations, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (henc hdec pk hadd hunit padd pzero : Sig.FunSym) :
    Theory Sig where
  symbols := [henc, hdec, pk, hadd, hunit, padd, pzero]
  equations := equations henc hdec pk hadd hunit padd pzero

end HEnc

end Tamalean.Examples.HEncMonoid
