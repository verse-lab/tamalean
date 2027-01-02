module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts
public import Tamalean.Metatheory.Theories.SymbolNormalizer.MergedEntry

/-!
# The ciphertexts of additively homomorphic encryption over groups, as a table

`HEncGroup.lean`'s theory without decryption: ciphertexts `henc(m, k)` that form an abelian group
(`hadd`, `hneg`, `hzero`) and add by adding their plaintexts, which form one too (`padd`, `pneg`,
`pzero`), one ciphertext per key:

    hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)

    henc: rule henc(pzero, z) ⇒ hzero
    hadd: group hneg hzero, linear henc 0 padd      hneg: its inverse     hzero: kept
    padd: group pneg pzero                          pneg: its inverse     pzero: kept

It supplies its theory to a model with `with_theories` (`Test/Redundancy/HEncGroup.lean`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.HEncCipher

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories
  Tamalean.Metatheory.Theories.SymbolNormalizer
open GTermPattern (x y z)

/-- The seven symbols of the theory, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption, binary: plaintext, key -/
  henc : TSig.FunSym
  /-- the sum of ciphertexts, binary -/
  hadd : TSig.FunSym
  /-- the inverse of a ciphertext, unary -/
  hneg : TSig.FunSym
  /-- the unit of `hadd`, 0-ary -/
  hzero : TSig.FunSym
  /-- the sum of plaintexts, binary -/
  padd : TSig.FunSym
  /-- the inverse of a plaintext, unary -/
  pneg : TSig.FunSym
  /-- the unit of `padd`, 0-ary -/
  pzero : TSig.FunSym
  /-- the seven symbols are pairwise distinct -/
  distinct : [henc, hadd, hneg, hzero, padd, pneg, pzero].Nodup
  /-- the arity per symbol -/
  arities : [henc, hadd, hneg, hzero, padd, pneg, pzero].map TSig.funArity = [2, 2, 1, 0, 2, 1, 0]

variable {TSig : GTermSignature}

/-- The five equations besides AC. -/
def eqsWithoutAC (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- padd(x, pneg(x)) = pzero
    (.func S.padd [x, .func S.pneg [x]], .func S.pzero []),
    -- hadd(x, hzero) = x
    (.func S.hadd [x, .func S.hzero []], x),
    -- hadd(x, hneg(x)) = hzero
    (.func S.hadd [x, .func S.hneg [x]], .func S.hzero []),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]],
      .func S.henc [.func S.padd [x, y], z]) ]

def henc : Decl := ⟨"henc", 2⟩
def hadd : Decl := ⟨"hadd", 2⟩
def hneg : Decl := ⟨"hneg", 1⟩
def hzero : Decl := ⟨"hzero", 0⟩
def padd : Decl := ⟨"padd", 2⟩
def pneg : Decl := ⟨"pneg", 1⟩
def pzero : Decl := ⟨"pzero", 0⟩

/-- **The theory**: its seven declarations, AC for `padd` and `hadd`, and the five equations
above. -/
def theory : Theory where
  decls := [henc, hadd, hneg, hzero, padd, pneg, pzero]
  equations := Theories.AC.equations padd.sym ++ Theories.AC.equations hadd.sym ++
    [(.func padd.sym [x, .func pzero.sym []], x),
      (.func padd.sym [x, .func pneg.sym [x]], .func pzero.sym []),
      (.func hadd.sym [x, .func hzero.sym []], x),
      (.func hadd.sym [x, .func hneg.sym [x]], .func hzero.sym []),
      (.func hadd.sym [.func henc.sym [x, z], .func henc.sym [y, z]],
        .func henc.sym [.func padd.sym [x, y], z])]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.padd ++ Theories.AC.equations S.hadd ++ eqsWithoutAC S

/-- In a model with the theory, its seven declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ henc.sym, ρ hadd.sym, ρ hneg.sym, ρ hzero.sym, ρ padd.sym, ρ pneg.sym, ρ pzero.sym,
      ι.nodup_map (l := [henc.sym, hadd.sym, hneg.sym, hzero.sym, padd.sym, pneg.sym,
        pzero.sym]) (by decide), by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.henc, .root (.rules [(.func S.henc [.func S.pzero [], z], .func S.hzero [])])),
    (S.hadd, .group S.hneg S.hzero (some (.linear S.henc 2 0 S.padd none))),
    (S.hneg, .inverse S.hadd S.hzero), (S.hzero, .kept), (S.padd, .group S.pneg S.pzero none),
    (S.pneg, .inverse S.padd S.pzero), (S.pzero, .kept)]
  nodup := S.distinct

/-- **The normalizer's laws**, from which `NormalizedEquationalTheory.ofSymbolNormalizer` derives the
rest. -/
theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) := by
  symbol_normalizer_laws [perSymbol, eqsWithoutAC]

open Tamalean.Metatheory.Theories in
/-- The theory with its normalizer, and the laws the frontend reads. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  .ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: one theory, a group whose atoms merge. -/
instance tableParts : Theories.TableParts theory where
  parts := [⟨[henc.sym, pzero.sym, hzero.sym, hadd.sym, hneg.sym, padd.sym, pneg.sym],
    some (.merged hadd.sym hneg.sym hzero.sym henc.sym padd.sym pneg.sym pzero.sym 2 0 none)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end Tamalean.Test.Theories.HEncCipher
