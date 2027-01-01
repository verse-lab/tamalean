module

public import Tamalean.Test.Theories.SymbolNormalizerNonCancelling
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Cancel
public import Tamalean.Metatheory.Theories.Xor.Slice

/-!
# A table that cancels, alone and next to a sum

`XorT`: xor written as a table, a cancelling entry `xx ↦ .ac zz (some .cancel)` and a kept unit.
`SumXor`: the sum and tag of `MSum` (`SymbolNormalizerNonCancelling.lean`) next to it, as one table,
the union of the two (`SymbolNormalizer.union`).  Both supply their theory to a model with
`with_theories`; the models are in `Test/Redundancy/Cancellation.lean`.  Each table's entries keep
every closed property (`keepsB`), so the models' carriers have the construction laws; in the
union, the sum's laws hold for its symbols (`sum_layer`, `sum_offLayer`) and xor's layer-atom law
for xor's (`xor_layer`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SumXor

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization Tamalean.Metatheory.Theories
  Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Test.Theories.SymbolNormalizerNonCancelling (MSum.Symbols MSum.perSymbol MSum.laws
  MSum.nonCancellingB_perSymbol MSum.msum MSum.tag MSum.theory)
open Tamalean.Engine.Theories.Xor (xorEqs xorRules xorSymbols)
open GTermPattern (x)

variable {TSig : GTermSignature}

/-! ## xor as a table -/

namespace XorT

/-- The two symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  xx : TSig.FunSym
  zz : TSig.FunSym
  distinct : [xx, zz].Nodup
  arities : [xx, zz].map TSig.funArity = [2, 0]

def xx : Decl := ⟨"xx", 2⟩
def zz : Decl := ⟨"zz", 0⟩

/-- **The theory**: xor's equations at `xx` and `zz`. -/
def theory : Theory where
  decls := [xx, zz]
  equations := Theories.AC.equations xx.sym ++
    [(.func xx.sym [x, .func zz.sym []], x), (.func xx.sym [x, x], .func zz.sym [])]

/-- xor's equations at these symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S :=
    EquationalTheory.equations (⟨S.xx, S.zz, S.arities⟩ : Engine.Theories.Xor.Symbols _)

/-- In a model with the theory, its two declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ xx.sym, ρ zz.sym, ι.nodup_map (l := [xx.sym, zz.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.xx, .ac S.zz (some .cancel)), (S.zz, .kept)]
  nodup := S.distinct

theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) (xorRules S.xx S.zz) := by
  symbol_normalizer_laws [perSymbol, Engine.Theories.Xor.eqsWithoutAC, xorEqs, xorRules]

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: one theory, `xx` cancelling with its unit `zz`. -/
instance tableParts : TableParts theory where
  parts := [⟨[xx.sym, zz.sym], some (.cancelling xx.sym zz.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end XorT

/-! ## The sum next to it -/

/-- The four symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  msum : TSig.FunSym
  tag : TSig.FunSym
  xx : TSig.FunSym
  zz : TSig.FunSym
  distinct : [msum, tag, xx, zz].Nodup
  arities : [msum, tag, xx, zz].map TSig.funArity = [2, 1, 2, 0]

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

/-- xor's symbols. -/
def xor : XorT.Symbols TSig where
  xx := S.xx
  zz := S.zz
  distinct := List.Nodup.sublist (List.sublist_append_right [S.msum, S.tag] _) S.distinct
  arities := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
    exact h.2.2

end Symbols

/-- **The theory**: the sum's declarations and xor's, with their equations. -/
def theory : Theory where
  decls := MSum.theory.decls ++ XorT.theory.decls
  equations := Theories.AC.equations MSum.msum.sym ++ (Theories.AC.equations XorT.xx.sym ++
    [(.func XorT.xx.sym [x, .func XorT.zz.sym []], x),
      (.func XorT.xx.sym [x, x], .func XorT.zz.sym [])])

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := EquationalTheory.equations S.sum ++ EquationalTheory.equations S.xor

/-- In a model with the theory, its four declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ MSum.msum.sym, ρ MSum.tag.sym, ρ XorT.xx.sym, ρ XorT.zz.sym,
      ι.nodup_map (l := [MSum.msum.sym, MSum.tag.sym, XorT.xx.sym, XorT.zz.sym])
        (by decide), by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

variable (S : Symbols TSig)

theorem nodup :
    (((MSum.perSymbol S.sum).entries ++ (XorT.perSymbol S.xor).entries).map (·.1)).Nodup :=
  S.distinct

/-- **The normalizer**: the union of the two tables. -/
def perSymbol : SymbolNormalizer TSig :=
  SymbolNormalizer.union (MSum.perSymbol S.sum) (XorT.perSymbol S.xor) (nodup S)

theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol, SymbolNormalizer.union, MSum.perSymbol, XorT.perSymbol,
    Symbols.sum, Symbols.xor, Engine.Theories.Xor.eqsWithoutAC, xorEqs, xorRules]

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: the sum's, which cancels at most to an argument, and
xor's. -/
instance tableParts : TableParts theory where
  parts := [⟨[MSum.msum.sym, MSum.tag.sym], some .nonCancelling⟩,
    ⟨[XorT.xx.sym, XorT.zz.sym], some (.cancelling XorT.xx.sym XorT.zz.sym)⟩]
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
      (rtheory (XorT.perSymbol S.xor) _ _ (XorT.laws S.xor)) :=
  SymbolNormalizer.top_union (MSum.laws S.sum) (XorT.laws S.xor) (nodup S)
    (by simp [MSum.perSymbol, Recognized]) (by simp [XorT.perSymbol, Recognized])

theorem disjoint : (rtheory (MSum.perSymbol S.sum) _ _ (MSum.laws S.sum)).Disjoint
    (rtheory (XorT.perSymbol S.xor) _ _ (XorT.laws S.xor)) :=
  SymbolNormalizer.rtheory_disjoint (MSum.laws S.sum) (XorT.laws S.xor) (nodup S)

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
theorem xor_iff {f : Sig.FunSym} :
    xorSymbols S.xx S.zz f = true ↔ (XorT.perSymbol S.xor).isOpaque f = false := by
  by_cases hx : f = S.xx
  · subst hx
    simp [xorSymbols, SymbolNormalizer.isOpaque, XorT.perSymbol, Symbols.xor]
  · by_cases hz : f = S.zz
    · subst hz
      simp [xorSymbols, SymbolNormalizer.isOpaque, XorT.perSymbol, Symbols.xor]
    · simp [xorSymbols, hx, hz, Ne.symm hx, Ne.symm hz, SymbolNormalizer.isOpaque, XorT.perSymbol,
        Symbols.xor]

omit [Destructors Sig.toGTermSignature] in
theorem top_xor {f : Sig.FunSym} (hf : xorSymbols S.xx S.zz f = true) (args : List Sig.GTerm) :
    (perSymbol S).top f args = (XorT.perSymbol S.xor).top f args := by
  rw [top_eq]
  refine Join.top_of_right _ _ ?_ ((xor_iff S).mp hf) args
  rcases disjoint S f with h | h
  · exact h
  · have h' := (xor_iff S).mp hf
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

/-- **xor's layer-atom law**, in the carrier of a model over the union. -/
theorem xor_layer :
    (GTheory.ofRTheory (RTheory.withDestructors (NormalizedEquationalTheory.rtheory S) D
      (NormalizedEquationalTheory.composable S) hd)).LayerAtomsLaw (xorSymbols S.xx S.zz) := by
  have hlay : xorSymbols S.xx S.zz = layer (XorT.perSymbol S.xor) := by
    funext f
    cases h : xorSymbols S.xx S.zz f with
    | true => simp [layer, (xor_iff S).mp h]
    | false =>
        have : (XorT.perSymbol S.xor).isOpaque f = true := by
          cases h' : (XorT.perSymbol S.xor).isOpaque f with
          | true => rfl
          | false => rw [(xor_iff S).mpr h'] at h; cases h
        simp [layer, this]
  refine RTheory.withDestructors_layerAtomsLaw_of _ D _ hd (fun f hf => ?_) fun f hf args u hu => ?_
  · obtain ⟨k, hk⟩ := SymbolNormalizer.mem_of_not_isOpaque ((xor_iff S).mp hf)
    exact isOpaque_of_mem (P := perSymbol S) (List.mem_append_right _ hk)
  · change u ∈ layerAtoms _ ((perSymbol S).top f args) at hu
    rw [top_xor S hf, hlay] at hu
    rw [hlay] at hf ⊢
    exact layerAtomsClosed (XorT.laws S.xor) f hf args u hu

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

end Tamalean.Test.Theories.SumXor
