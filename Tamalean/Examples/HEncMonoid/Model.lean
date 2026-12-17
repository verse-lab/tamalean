module

public import Tamalean
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Additively homomorphic encryption, a theory of the example's own

The theory (`HEnc.theory`): public-key encryption `henc(m, pk(k))` with decryption `hdec`, whose
ciphertexts add (`hadd`, unit `hunit`) by adding their plaintexts (`padd`, unit `pzero`).  Both
additions are associative and commutative, and plaintexts form a commutative monoid: there is no
subtraction.

    hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)      hdec(henc(x, pk(y)), y) = x
    padd(x, pzero) = x                                      hadd(x, hunit) = x

Tamarin cannot state it (an operator homomorphic over an associative and commutative one has no
finite variants), and the engine has no builtin for it: its normalizer and proofs are in this
folder (`Normalize.lean` and the files after it).

`henc_tally.spthy` declares the seven symbols as free functions.  The reader reads it as written
(`HEncTally`); the model here is that model with the theory among its builtins (`Patched.model`),
and the file's lemmas are restated of it (`Patched.Lemmas`).  The theory is in this file since the
lemmas' statements read it.  The registry, its carrier and its bridges are in `Registry.lean`.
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

/-- The four equations besides AC. -/
def rules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- hadd(x, hunit) = x
    (.func S.hadd [x, .func S.hunit []], x),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]], .func S.henc [.func S.padd [x, y], z]),
    -- hdec(henc(x, pk(y)), y) = x
    (.func S.hdec [.func S.henc [x, .func S.pk [y]], y], x) ]

/-- **The theory**: its seven symbols, AC for `padd` and `hadd` (`AC.equations`), the four
equations above, and no attacker rule. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.henc, S.hdec, S.pk, S.hadd, S.hunit, S.padd, S.pzero]
  equations S := Theories.AC.equations S.padd ++ Theories.AC.equations S.hadd ++ rules S

end HEnc

tamarin_theory_file "henc_tally.spthy"

namespace Patched

open HEncTally

/-- The model's symbols as the theory's. -/
def heSymbols : HEnc.Symbols protocolSig.toGTermSignature :=
  ⟨.henc, .hdec, .pk, .hadd, .hunit, .padd, .pzero, by decide, rfl⟩

/-- **The model**: the file's, with the theory among its builtins. -/
def model : DYModel protocolSig where
  builtins := HEncTally.model.builtins ++ [⟨heSymbols⟩]
  userEquations := HEncTally.model.userEquations
  protocolRules := HEncTally.model.protocolRules
  restrictions := HEncTally.model.restrictions
  protocol := HEncTally.model.protocol

/-! ## The lemmas

The file's lemmas, with the formulas the reader read, as statements of this model. -/

namespace Lemmas

/-- `tally_executable`, read by the reader (`HEncTally.Lemmas.tally_executable`), of this model. -/
abbrev tally_executable : Prop :=
  model.Sat (⟨_, rfl⟩ :
    {φ // HEncTally.Lemmas.tally_executable = HEncTally.model.Sat φ}).1

/-- `tally_integrity`, read by the reader (`HEncTally.Lemmas.tally_integrity`), of this model. -/
abbrev tally_integrity : Prop :=
  model.Holds (⟨_, rfl⟩ :
    {φ // HEncTally.Lemmas.tally_integrity = HEncTally.model.Holds φ}).1

/-- `vote_secrecy`, read by the reader (`HEncTally.Lemmas.vote_secrecy`), of this model. -/
abbrev vote_secrecy : Prop :=
  model.Holds (⟨_, rfl⟩ : {φ // HEncTally.Lemmas.vote_secrecy = HEncTally.model.Holds φ}).1

end Lemmas

end Patched

end Tamalean.Examples.HEncMonoid
