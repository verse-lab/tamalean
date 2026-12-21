module

public import Tamalean.Metatheory.Theories.PerSymbol
public import Tamalean.Metatheory.Theories.PerSymbol.Parts

/-!
# An additive homomorphism

`AddHom` is the homomorphism of `SumHom` (`SumHom.lean`) without the sum: an encryption `henc`
whose ciphertexts under one key add (`hadd`, unit `hzero`) to the encryption of their plaintexts'
sum, in an abelian group (`padd`, `pneg`, `pzero`), as a table of primitives.  Its equations are
the table's, written out.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.AddHom

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.PerSymbol
open GTermPattern (x y z)

variable {TSig : GTermSignature}

/-- The six symbols, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  henc : TSig.FunSym
  hadd : TSig.FunSym
  hzero : TSig.FunSym
  padd : TSig.FunSym
  pneg : TSig.FunSym
  pzero : TSig.FunSym
  distinct : [henc, hadd, hzero, padd, pneg, pzero].Nodup
  arities : [henc, hadd, hzero, padd, pneg, pzero].map TSig.funArity = [2, 2, 0, 2, 1, 0]

/-- **The normalizer, per symbol**: `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`. -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.henc, .kept), (S.hadd, .ac S.hzero (some (.linear S.henc 2 0 S.padd none))),
    (S.hzero, .kept), (S.padd, .group S.pneg S.pzero none), (S.pneg, .inverse S.padd S.pzero),
    (S.pzero, .kept)]
  nodup := S.distinct

/-- **The theory**: AC for `hadd` and `padd`, `hzero` the unit of `hadd`, the linear equation,
and the group laws of `padd`. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.henc, S.hadd, S.hzero, S.padd, S.pneg, S.pzero]
  equations S := Theories.AC.equations S.hadd ++ Theories.AC.equations S.padd ++
    [(.func S.hadd [x, .func S.hzero []], x),
      (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]],
        .func S.henc [.func S.padd [x, y], z]),
      (.func S.padd [x, .func S.pzero []], x),
      (.func S.padd [x, .func S.pneg [x]], .func S.pzero [])]

theorem laws (S : Symbols TSig) :
    Laws (perSymbol S) (EquationalTheory.equations S) (perSymbol S).equations := by
  per_symbol_laws [perSymbol, GTermPattern.x, GTermPattern.y, GTermPattern.z,
    GTermPattern.x_id, GTermPattern.y_id, GTermPattern.z_id, SymbolNorm.groupEquations, linPats,
    argPut]

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

/-- The theory's table, which the frontend reads. -/
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

end Tamalean.Test.Theories.AddHom
