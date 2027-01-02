module

public import Tamalean.Test.Theories.SymbolNormalizerNonCancelling
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union
public import Tamalean.Metatheory.Theories.SymbolNormalizer.GroupEntry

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

theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol, SymbolNormalizer.union, MSum.perSymbol, GrpT.perSymbol,
    Symbols.sum, Symbols.grp, GTermPattern.x, GTermPattern.y, GTermPattern.z,
    GTermPattern.x_id, GTermPattern.y_id, GTermPattern.z_id, SymbolNorm.groupEquations]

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

theorem inSum_iff {f : TSig.FunSym} :
    inSum S f = true ↔ (MSum.perSymbol S.sum).isOpaque f = false := by
  simp [inSum, RTheory.theorySymbol, sumR, rtheory]

theorem top_eq : (perSymbol S).top =
    joinTop (rtheory (MSum.perSymbol S.sum) _ _ (MSum.laws S.sum))
      (rtheory (GrpT.perSymbol S.grp) _ _ (GrpT.laws S.grp)) :=
  SymbolNormalizer.top_union (MSum.laws S.sum) (GrpT.laws S.grp) (nodup S)
    (by simp [MSum.perSymbol, Recognized]) (by simp [GrpT.perSymbol, Recognized])

theorem disjoint : (rtheory (MSum.perSymbol S.sum) _ _ (MSum.laws S.sum)).Disjoint
    (rtheory (GrpT.perSymbol S.grp) _ _ (GrpT.laws S.grp)) :=
  SymbolNormalizer.rtheory_disjoint (MSum.laws S.sum) (GrpT.laws S.grp) (nodup S)

theorem union_of_sum {f : TSig.FunSym} (hf : inSum S f = true) :
    (perSymbol S).isOpaque f = false := by
  obtain ⟨k, hk⟩ := SymbolNormalizer.mem_of_not_isOpaque ((inSum_iff S).mp hf)
  exact isOpaque_of_mem (P := perSymbol S) (List.mem_append_left _ hk)

theorem top_sum {f : TSig.FunSym} (hf : inSum S f = true) (args : List (GTerm TSig)) :
    (perSymbol S).top f args = (MSum.perSymbol S.sum).top f args := by
  rw [top_eq]
  exact Join.top_of_left _ _ ((inSum_iff S).mp hf) args

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S))

omit [Destructors Sig.toGTermSignature] in
theorem grp_iff {f : Sig.FunSym} :
    groupSymbols S.gm S.gi S.gu f = true ↔ (GrpT.perSymbol S.grp).isOpaque f = false := by
  by_cases h1 : f = S.gm
  · subst h1; simp [groupSymbols, SymbolNormalizer.isOpaque, GrpT.perSymbol, Symbols.grp]
  · by_cases h2 : f = S.gi
    · subst h2; simp [groupSymbols, SymbolNormalizer.isOpaque, GrpT.perSymbol, Symbols.grp]
    · by_cases h3 : f = S.gu
      · subst h3; simp [groupSymbols, SymbolNormalizer.isOpaque, GrpT.perSymbol, Symbols.grp]
      · simp [groupSymbols, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3,
          SymbolNormalizer.isOpaque, GrpT.perSymbol, Symbols.grp]

omit [Destructors Sig.toGTermSignature] in
theorem top_grp {f : Sig.FunSym} (hf : groupSymbols S.gm S.gi S.gu f = true)
    (args : List Sig.GTerm) :
    (perSymbol S).top f args = (GrpT.perSymbol S.grp).top f args := by
  rw [top_eq]
  refine Join.top_of_right _ _ ?_ ((grp_iff S).mp hf) args
  rcases disjoint S f with h | h
  · exact h
  · have h' := (grp_iff S).mp hf
    exact absurd h (by simp [rtheory, h'])

/-- **The sum's layer-atom law**, in the carrier of a model over the union. -/
theorem sum_layer :
    (GTheory.ofRTheory (RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
      (NormalizedEquationalTheory.composable S) hd)).LayerAtomsLaw (inSum S) :=
  RTheory.withDestructors_layerAtomsLaw_of _ D _ hd (fun _ hf => union_of_sum S hf)
    fun f hf args u hu => by
      change u ∈ layerAtoms _ ((perSymbol S).top f args) at hu
      rw [top_sum S hf] at hu
      exact layerAtomsClosed (MSum.laws S.sum) f hf args u hu

/-- **The group's layer-atom law**, in the carrier of a model over the union. -/
theorem group_layer :
    (GTheory.ofRTheory (RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
      (NormalizedEquationalTheory.composable S) hd)).LayerAtomsLaw
      (groupSymbols S.gm S.gi S.gu) := by
  have hlay : groupSymbols S.gm S.gi S.gu = layer (GrpT.perSymbol S.grp) := by
    funext f
    cases h : groupSymbols S.gm S.gi S.gu f with
    | true => simp [layer, (grp_iff S).mp h]
    | false =>
        have : (GrpT.perSymbol S.grp).isOpaque f = true := by
          cases h' : (GrpT.perSymbol S.grp).isOpaque f with
          | true => rfl
          | false => rw [(grp_iff S).mpr h'] at h; cases h
        simp [layer, this]
  refine RTheory.withDestructors_layerAtomsLaw_of _ D _ hd (fun f hf => ?_) fun f hf args u hu => ?_
  · obtain ⟨k, hk⟩ := SymbolNormalizer.mem_of_not_isOpaque ((grp_iff S).mp hf)
    exact isOpaque_of_mem (P := perSymbol S) (List.mem_append_right _ hk)
  · change u ∈ layerAtoms _ ((perSymbol S).top f args) at hu
    rw [top_grp S hf, hlay] at hu
    rw [hlay] at hf ⊢
    exact layerAtomsClosed (GrpT.laws S.grp) f hf args u hu

/-- **The sum's normal forms leave its layer only as an argument**, in the carrier of a model over
the union. -/
theorem sum_offLayer :
    (GTheory.ofRTheory (RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
      (NormalizedEquationalTheory.composable S) hd)).OffLayerArgument (inSum S) := by
  intro f hf args hargs hoff
  have hmap : args.map (norm (destrTop (NormalizedEquationalTheory.rtheory S) D)) = args :=
    (List.map_congr_left hargs).trans (List.map_id _)
  have heq : (GTheory.ofRTheory (RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
      (NormalizedEquationalTheory.composable S) hd)).normTerm (.func f args) =
        (MSum.perSymbol S.sum).top f args := by
    change norm (destrTop (NormalizedEquationalTheory.rtheory S) D) (.func f args) = _
    rw [norm_func, hmap]
    exact (destrTop_layer (laws S) D hd (union_of_sum S hf) args).trans (top_sum S hf args)
  have hlayer : ∀ t : Sig.GTerm, onLayer (inSum S) t = headIn (layer (MSum.perSymbol S.sum)) t := by
    intro t; cases t <;> rfl
  rw [heq] at hoff ⊢
  refine top_offLayer (MSum.laws S.sum)
    (nonCancelling_of_check (MSum.laws S.sum) (MSum.nonCancellingB_perSymbol S.sum)) hf
    (fun a ha => Join.canon_join_left (disjoint S) ?_) (by rw [← hlayer]; exact hoff)
  have := canon_of_normal (laws S) D (NormalizedEquationalTheory.composable S) hd (hargs a ha)
  change Canon (perSymbol S).top a at this
  rwa [top_eq] at this

end Model

end Tamalean.Test.Theories.SumGroup
