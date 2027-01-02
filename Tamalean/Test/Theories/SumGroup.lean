module

public import Tamalean.Test.Theories.SymbolNormalizerNonCancelling
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Parts

/-!
# A table with a group, alone and next to a sum

`GrpT`: an abelian group written as a table, a product `gm ↦ .group gi gu none`, its inverse
`gi ↦ .inverse gm gu` and its unit.  `SumGrp`: the sum and tag of `MSum`
(`SymbolNormalizerNonCancelling.lean`) next to it, as one table, the union of the two
(`SymbolNormalizer.union`).  Both supply their theory to a model with `with_theories`; the
models are in `Test/Redundancy/Groups.lean`.  In the union, the sum's laws hold for its symbols
(`sum_layer`, `sum_offLayer`) and the group's layer-atom law for the group's (`group_layer`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SumGroup

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization Tamalean.Metatheory.Theories
  Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Test.Theories.SymbolNormalizerNonCancelling (MSum.Symbols MSum.perSymbol MSum.laws
  MSum.nonCancellingB_perSymbol MSum.msum MSum.tag MSum.theory)
open Tamalean.Engine.Theories.Group (groupSymbols)
open GTermPattern (x)

variable {TSig : GTermSignature}

/-! ## A group as a table -/

namespace GrpT

/-- The three symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  gm : TSig.FunSym
  gi : TSig.FunSym
  gu : TSig.FunSym
  distinct : [gm, gi, gu].Nodup
  arities : [gm, gi, gu].map TSig.funArity = [2, 1, 0]

def gm : Decl := ⟨"gm", 2⟩
def gi : Decl := ⟨"gi", 1⟩
def gu : Decl := ⟨"gu", 0⟩

/-- **The theory**: AC for the product, the unit law and the inverse law. -/
def theory : Theory where
  decls := [gm, gi, gu]
  equations := Theories.AC.equations gm.sym ++
    [(.func gm.sym [x, .func gu.sym []], x), (.func gm.sym [x, .func gi.sym [x]], .func gu.sym [])]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.gm ++
    [(.func S.gm [x, .func S.gu []], x), (.func S.gm [x, .func S.gi [x]], .func S.gu [])]

/-- In a model with the theory, its three declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ gm.sym, ρ gi.sym, ρ gu.sym,
      ι.nodup_map (l := [gm.sym, gi.sym, gu.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.gm, .group S.gi S.gu none), (S.gi, .inverse S.gm S.gu), (S.gu, .kept)]
  nodup := S.distinct

theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol, GTermPattern.x, GTermPattern.y, GTermPattern.z,
    GTermPattern.x_id, GTermPattern.y_id, GTermPattern.z_id, SymbolNorm.groupEquations]

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: one theory, the group of `gm`, `gi` and `gu`. -/
instance tableParts : TableParts theory where
  parts := [⟨[gm.sym, gi.sym, gu.sym], some (.group gm.sym gi.sym gu.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end GrpT

/-! ## The sum next to it -/

/-- The five symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  msum : TSig.FunSym
  tag : TSig.FunSym
  gm : TSig.FunSym
  gi : TSig.FunSym
  gu : TSig.FunSym
  distinct : [msum, tag, gm, gi, gu].Nodup
  arities : [msum, tag, gm, gi, gu].map TSig.funArity = [2, 1, 2, 1, 0]

namespace Symbols

variable (S : Symbols TSig)

/-- The sum's symbols. -/
def sum : MSum.Symbols TSig where
  msum := S.msum
  tag := S.tag
  distinct := List.Nodup.sublist (List.sublist_append_left [S.msum, S.tag] _) S.distinct
  arities := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
    exact ⟨h.1, h.2.1, trivial⟩

/-- The group's symbols. -/
def grp : GrpT.Symbols TSig where
  gm := S.gm
  gi := S.gi
  gu := S.gu
  distinct := List.Nodup.sublist (List.sublist_append_right [S.msum, S.tag] _) S.distinct
  arities := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
    exact h.2.2

end Symbols

/-- **The theory**: the sum's declarations and the group's, with their equations. -/
def theory : Theory where
  decls := MSum.theory.decls ++ GrpT.theory.decls
  equations := Theories.AC.equations MSum.msum.sym ++ (Theories.AC.equations GrpT.gm.sym ++
    [(.func GrpT.gm.sym [x, .func GrpT.gu.sym []], x),
      (.func GrpT.gm.sym [x, .func GrpT.gi.sym [x]], .func GrpT.gu.sym [])])

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := EquationalTheory.equations S.sum ++ EquationalTheory.equations S.grp

/-- In a model with the theory, its five declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ MSum.msum.sym, ρ MSum.tag.sym, ρ GrpT.gm.sym, ρ GrpT.gi.sym, ρ GrpT.gu.sym,
      ι.nodup_map
        (l := [MSum.msum.sym, MSum.tag.sym, GrpT.gm.sym, GrpT.gi.sym, GrpT.gu.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

variable (S : Symbols TSig)

theorem nodup :
    (((MSum.perSymbol S.sum).entries ++ (GrpT.perSymbol S.grp).entries).map (·.1)).Nodup :=
  S.distinct

/-- **The normalizer**: the union of the two tables. -/
def perSymbol : SymbolNormalizer TSig :=
  SymbolNormalizer.union (MSum.perSymbol S.sum) (GrpT.perSymbol S.grp) (nodup S)

/-- …with its laws from theirs. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) :=
  union_laws (nodup S) (MSum.laws S.sum) (GrpT.laws S.grp)

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: the sum's, which cancels at most to an argument, and
the group's. -/
instance tableParts : TableParts theory where
  parts := [⟨[MSum.msum.sym, MSum.tag.sym], some .nonCancelling⟩,
    ⟨[GrpT.gm.sym, GrpT.gi.sym, GrpT.gu.sym],
      some (.group GrpT.gm.sym GrpT.gi.sym GrpT.gu.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

/-! ## Each table's laws in the union -/

/-- The sum's rewrite theory. -/
def sumR : RTheory TSig := rtheory _ _ _ (MSum.laws S.sum)

/-- The sum's symbols. -/
abbrev inSum : TSig.FunSym → Bool := (sumR S).theorySymbol

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S))

/-- The model's carrier normalizes the sum's symbols by its table. -/
theorem sum_carrier : TableCarrier (NormalizedEquationalTheory.carrier S D hd)
    (MSum.perSymbol S.sum) :=
  (NormalizedEquationalTheory.tableCarrier S D hd).of_hasEntries (MSum.laws S.sum)
    (hasEntries_union_left (nodup S))

/-- **The sum's layer-atom law**, in the carrier of a model over the union. -/
theorem sum_layer : (NormalizedEquationalTheory.carrier S D hd).LayerAtomsLaw (inSum S) :=
  (sum_carrier S D hd).layerAtomsLaw (MSum.laws S.sum)

/-- **The sum's normal forms leave its layer only as an argument**, in the carrier of a model over
the union. -/
theorem sum_offLayer : (NormalizedEquationalTheory.carrier S D hd).OffLayerArgument (inSum S) :=
  (sum_carrier S D hd).offLayerArgument (MSum.laws S.sum)
    (nonCancelling_of_check (MSum.laws S.sum) (MSum.nonCancellingB_perSymbol S.sum))

/-- **The group's layer-atom law**, in the carrier of a model over the union. -/
theorem group_layer : (NormalizedEquationalTheory.carrier S D hd).LayerAtomsLaw
    (groupSymbols S.gm S.gi S.gu) := by
  have h : groupSymbols S.gm S.gi S.gu = layer (GrpT.perSymbol S.grp) := by
    funext f
    rw [Bool.eq_iff_iff]
    simp [groupSymbols, layer, SymbolNormalizer.isOpaque, GrpT.perSymbol, Symbols.grp, or_assoc,
      eq_comm (a := f)]
  exact h ▸ ((NormalizedEquationalTheory.tableCarrier S D hd).of_hasEntries (GrpT.laws S.grp)
    (hasEntries_union_right (nodup S))).layerAtomsLaw (GrpT.laws S.grp)

end Model

end Tamalean.Test.Theories.SumGroup
