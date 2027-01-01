module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts

/-!
# A sum next to an additive homomorphism

`SumHom` has the sum and tag of `MSum` (`SymbolNormalizerNonCancelling.lean`), which cancel at most
to an argument, next to an encryption `henc` whose ciphertexts under one key add (`hadd`, unit
`hzero`) to the encryption of their plaintexts' sum, in an abelian group (`padd`, `pneg`,
`pzero`), as one table of primitives.  Its equations are the table's, written out.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SumHom

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open GTermPattern (x y z)

variable {TSig : GTermSignature}

/-- The eight symbols, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  msum : TSig.FunSym
  tag : TSig.FunSym
  henc : TSig.FunSym
  hadd : TSig.FunSym
  hzero : TSig.FunSym
  padd : TSig.FunSym
  pneg : TSig.FunSym
  pzero : TSig.FunSym
  distinct : [msum, tag, henc, hadd, hzero, padd, pneg, pzero].Nodup
  arities : [msum, tag, henc, hadd, hzero, padd, pneg, pzero].map TSig.funArity =
    [2, 1, 2, 2, 0, 2, 1, 0]

/-- **The normalizer, per symbol**: `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`. -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.msum, .acOnly), (S.tag, .kept), (S.henc, .kept),
    (S.hadd, .ac S.hzero (some (.linear S.henc 2 0 S.padd none))), (S.hzero, .kept),
    (S.padd, .group S.pneg S.pzero none), (S.pneg, .inverse S.padd S.pzero), (S.pzero, .kept)]
  nodup := S.distinct

def msum : Decl := ⟨"msum", 2⟩
def tag : Decl := ⟨"tag", 1⟩
def henc : Decl := ⟨"henc", 2⟩
def hadd : Decl := ⟨"hadd", 2⟩
def hzero : Decl := ⟨"hzero", 0⟩
def padd : Decl := ⟨"padd", 2⟩
def pneg : Decl := ⟨"pneg", 1⟩
def pzero : Decl := ⟨"pzero", 0⟩

/-- **The theory**: AC for `msum`, `hadd` and `padd`, `hzero` the unit of `hadd`, the linear
equation, and the group laws of `padd`. -/
def theory : Theory where
  decls := [msum, tag, henc, hadd, hzero, padd, pneg, pzero]
  equations := Theories.AC.equations msum.sym ++ Theories.AC.equations hadd.sym ++
    Theories.AC.equations padd.sym ++
    [(.func hadd.sym [x, .func hzero.sym []], x),
      (.func hadd.sym [.func henc.sym [x, z], .func henc.sym [y, z]],
        .func henc.sym [.func padd.sym [x, y], z]),
      (.func padd.sym [x, .func pzero.sym []], x),
      (.func padd.sym [x, .func pneg.sym [x]], .func pzero.sym [])]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.msum ++ Theories.AC.equations S.hadd ++
    Theories.AC.equations S.padd ++
    [(.func S.hadd [x, .func S.hzero []], x),
      (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]],
        .func S.henc [.func S.padd [x, y], z]),
      (.func S.padd [x, .func S.pzero []], x),
      (.func S.padd [x, .func S.pneg [x]], .func S.pzero [])]

/-- In a model with the theory, its eight declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ msum.sym, ρ tag.sym, ρ henc.sym, ρ hadd.sym, ρ hzero.sym, ρ padd.sym, ρ pneg.sym,
      ρ pzero.sym,
      ι.nodup_map (l := [msum.sym, tag.sym, henc.sym, hadd.sym, hzero.sym, padd.sym,
        pneg.sym, pzero.sym]) (by decide), by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol, GTermPattern.x, GTermPattern.y, GTermPattern.z,
    GTermPattern.x_id, GTermPattern.y_id, GTermPattern.z_id, SymbolNorm.groupEquations, linPats,
    argPut]

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: the sum's, which cancels at most to an argument, and
the encryption's, which passes none of the kernel's checks. -/
instance tableParts : TableParts theory where
  parts := [⟨[msum.sym, tag.sym], some .nonCancelling⟩,
    ⟨[henc.sym, hadd.sym, hzero.sym, padd.sym, pneg.sym, pzero.sym], some .exempt⟩]
  keeps := false
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end Tamalean.Test.Theories.SumHom
