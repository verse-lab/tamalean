module

public import Tamalean.Engine.Theory.Builtins
public import Tamalean.Metatheory.Theories.SymbolNormalizer

/-!
# Additively homomorphic encryption, described per symbol

The builtin `additive-homomorphic-encryption` (`Engine.Theories.AdditiveHomomorphicEncryption`):
public-key encryption `henc(m, hpk(k))` with decryption `hdec`, whose ciphertexts form an abelian
group (`hadd`, `hneg`, `hzero`) and add by adding their plaintexts, which form one too (`padd`,
`pneg`, `pzero`):

    hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)      hdec(henc(x, hpk(y)), y) = x

Its normalizer is a table of the builder's primitives (`perSymbol`):

    hpk, hzero, pzero: kept
    padd: group pneg pzero                          pneg: its inverse
    hadd: group hneg hzero, linear henc 0 padd      hneg: its inverse
    henc: rule henc(pzero, z) ⇒ hzero
    hdec: rules hdec(henc(x, hpk(y)), y) ⇒ x, hdec(hzero, y) ⇒ pzero

A sum of ciphertexts keeps one per key, positive: `hneg(henc(m, k))` is `henc(pneg(m), k)`.  The
two rules besides the theory's equations hold: `henc(pzero, z) = hzero` is the group's unit rule
(`UnitRuleOf`), and `hdec(hzero, y) = pzero` decryption's unit instance (`UnitInstance`).

The laws (`laws`) are the table's (`symbol_normalizer_laws`): nothing but the table is written.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption

open Tamalean.Engine.Theories.AdditiveHomomorphicEncryption
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.SymbolNormalizer
open GTermPattern (x y z)

variable {TSig : GTermSignature}

/-- Decryption, and decryption of the unit. -/
def decRules (S : Symbols TSig) : List (GTermPattern TSig × GTermPattern TSig) :=
  [(.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x),
    (.func S.hdec [.func S.hzero [], y], .func S.pzero [])]

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.henc, .root (.rules [(.func S.henc [.func S.pzero [], z], .func S.hzero [])])),
    (S.hdec, .root (.rules (decRules S))), (S.hpk, .kept),
    (S.hadd, .group S.hneg S.hzero (some (.linear S.henc 2 0 S.padd none))),
    (S.hneg, .inverse S.hadd S.hzero), (S.hzero, .kept), (S.padd, .group S.pneg S.pzero none),
    (S.pneg, .inverse S.padd S.pzero), (S.pzero, .kept)]
  nodup := S.distinct

/-- **The normalizer's laws**, from the table alone. -/
theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) := by
  symbol_normalizer_laws [perSymbol, eqsWithoutAC, decRules]

end Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
