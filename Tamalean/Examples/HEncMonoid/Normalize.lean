module

public import Tamalean.Examples.HEncMonoid.Theory
public import Tamalean.Engine.Theory.EquationalTheory
public import Tamalean.Engine.Theory.SymbolNormalizer

/-!
# The normalizer of homomorphic encryption, described per symbol

The engine names the theory's symbols by `Symbols`, which implements `theory` (`impl`).
`perSymbol S` says how normalization treats each of the seven symbols, by the builder's primitives:

    henc, pk, hunit, pzero: kept
    padd: ac pzero
    hadd: ac hunit, linear henc 0 padd  hadd(henc(x, k), henc(y, k)) ⇒ henc(padd(x, y), k)
    hdec: rule                         hdec(henc(x, pk(y)), y) ⇒ x

A ciphertext under the plaintext `pzero` stays: `henc(pzero, k)` is not `hunit`.  The engine's
`SymbolNormalizer.top` is the normalizing constructor.  Structural recursion only, so the kernel
evaluates it under `decide`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Examples.HEncMonoid.HEnc

open GTermPattern (x y)

variable {TSig : GTermSignature}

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

open GTermPattern (z) in
/-- The four equations besides AC. -/
def rules (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- hadd(x, hunit) = x
    (.func S.hadd [x, .func S.hunit []], x),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]], .func S.henc [.func S.padd [x, y], z]),
    -- hdec(henc(x, pk(y)), y) = x
    (.func S.hdec [.func S.henc [x, .func S.pk [y]], y], x) ]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.padd ++ Theories.AC.equations S.hadd ++ rules S

/-- In a model with the theory, its seven declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ henc.sym, ρ hdec.sym, ρ pk.sym, ρ hadd.sym, ρ hunit.sym, ρ padd.sym, ρ pzero.sym,
      ι.nodup_map
        (l := [henc.sym, hdec.sym, pk.sym, hadd.sym, hunit.sym, padd.sym, pzero.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.henc, .kept),
    (S.hdec, .root (.rules [(.func S.hdec [.func S.henc [x, .func S.pk [y]], y], x)])),
    (S.pk, .kept),
    (S.hadd, .ac S.hunit (some (.linear (into := S.henc) (arity := 2) (pos := 0) (sum := S.padd)
      (one := none)))),
    (S.hunit, .kept), (S.padd, .ac S.pzero none), (S.pzero, .kept)]
  nodup := S.distinct

end Tamalean.Examples.HEncMonoid.HEnc
