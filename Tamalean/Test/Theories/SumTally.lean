module

public import Tamalean.Test.Theories.SymbolNormalizerNonCancelling
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Parts
public import Tamalean.Examples.HEncMonoid.Laws
public import Tamalean.Metatheory.Theories.Exempt

/-!
# A sum next to a homomorphic tally

`SumTally` has the sum and tag of `MSum` (`SymbolNormalizerNonCancelling.lean`), which cancel at
most to an argument, and the seven symbols of the homomorphic tally (`Examples/HEncMonoid`), whose
`hdec` extracts a plaintext, as one table: the union of the two tables
(`SymbolNormalizer.union`).  The model's carrier is that of the union, and each table's laws
hold there for its own symbols: the sum's layer-atom law and its normal forms off its layer only as
an argument (`sum_layer`, `sum_offLayer`), the tally's layer-atom law (`tally_layer`).  A model over
it (`Test/Redundancy/Slices.lean`) takes the sum's slice and the tally's exempt one.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SumTally

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization Tamalean.Metatheory.Theories
  Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Test.Theories.SymbolNormalizerNonCancelling (MSum.Symbols MSum.perSymbol MSum.laws
  MSum.nonCancellingB_perSymbol MSum.msum MSum.tag MSum.theory)
open Tamalean.Examples.HEncMonoid (HEnc.Symbols HEnc.perSymbol HEnc.laws HEnc.rules HEnc.henc
  HEnc.hdec HEnc.pk HEnc.hadd HEnc.hunit HEnc.padd HEnc.pzero HEnc.theory)
open GTermPattern (x y z)

variable {TSig : GTermSignature}

/-- The nine symbols, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  msum : TSig.FunSym
  tag : TSig.FunSym
  henc : TSig.FunSym
  hdec : TSig.FunSym
  pk : TSig.FunSym
  hadd : TSig.FunSym
  hunit : TSig.FunSym
  padd : TSig.FunSym
  pzero : TSig.FunSym
  distinct : [msum, tag, henc, hdec, pk, hadd, hunit, padd, pzero].Nodup
  arities : [msum, tag, henc, hdec, pk, hadd, hunit, padd, pzero].map TSig.funArity =
    [2, 1, 2, 2, 1, 2, 0, 2, 0]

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

/-- The tally's symbols. -/
def tally : HEnc.Symbols TSig where
  henc := S.henc
  hdec := S.hdec
  pk := S.pk
  hadd := S.hadd
  hunit := S.hunit
  padd := S.padd
  pzero := S.pzero
  distinct := List.Nodup.sublist (List.sublist_append_right [S.msum, S.tag] _) S.distinct
  arities := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
    exact h.2.2

end Symbols

/-- **The theory**: the sum's declarations and the tally's, with their equations. -/
def theory : Theory where
  decls := MSum.theory.decls ++ HEnc.theory.decls
  equations := Theories.AC.equations MSum.msum.sym ++
    (Theories.AC.equations HEnc.padd.sym ++ Theories.AC.equations HEnc.hadd.sym ++
      [(.func HEnc.padd.sym [x, .func HEnc.pzero.sym []], x),
        (.func HEnc.hadd.sym [x, .func HEnc.hunit.sym []], x),
        (.func HEnc.hadd.sym [.func HEnc.henc.sym [x, z], .func HEnc.henc.sym [y, z]],
          .func HEnc.henc.sym [.func HEnc.padd.sym [x, y], z]),
        (.func HEnc.hdec.sym [.func HEnc.henc.sym [x, .func HEnc.pk.sym [y]], y], x)])

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := EquationalTheory.equations S.sum ++ EquationalTheory.equations S.tally

/-- In a model with the theory, its nine declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ MSum.msum.sym, ρ MSum.tag.sym, ρ HEnc.henc.sym, ρ HEnc.hdec.sym, ρ HEnc.pk.sym,
      ρ HEnc.hadd.sym, ρ HEnc.hunit.sym, ρ HEnc.padd.sym, ρ HEnc.pzero.sym,
      ι.nodup_map
        (l := [MSum.msum.sym, MSum.tag.sym, HEnc.henc.sym, HEnc.hdec.sym, HEnc.pk.sym,
          HEnc.hadd.sym, HEnc.hunit.sym, HEnc.padd.sym, HEnc.pzero.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

variable (S : Symbols TSig)

theorem nodup :
    (((MSum.perSymbol S.sum).entries ++ (HEnc.perSymbol S.tally).entries).map (·.1)).Nodup :=
  S.distinct

/-- **The normalizer**: the union of the two tables. -/
def perSymbol : SymbolNormalizer TSig :=
  SymbolNormalizer.union (MSum.perSymbol S.sum) (HEnc.perSymbol S.tally) (nodup S)

/-- …with its laws from theirs. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) :=
  union_laws (nodup S) (MSum.laws S.sum) (HEnc.laws S.tally)

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: the sum's, which cancels at most to an argument, and
the tally's, whose rule at `hdec` extracts. -/
instance tableParts : TableParts theory where
  parts := [⟨[MSum.msum.sym, MSum.tag.sym], some .nonCancelling⟩,
    ⟨[HEnc.henc.sym, HEnc.hdec.sym, HEnc.pk.sym, HEnc.hadd.sym, HEnc.hunit.sym, HEnc.padd.sym,
      HEnc.pzero.sym], some (.extracting HEnc.hdec.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

/-! ## Each table's laws in the union -/

/-- The sum's rewrite theory. -/
def sumR : RTheory TSig := rtheory _ _ _ (MSum.laws S.sum)

/-- The tally's rewrite theory. -/
def tallyR : RTheory TSig := rtheory _ _ _ (HEnc.laws S.tally)

/-- The sum's symbols. -/
abbrev inSum : TSig.FunSym → Bool := (sumR S).theorySymbol

/-- The tally's symbols. -/
abbrev inTally : TSig.FunSym → Bool := (tallyR S).theorySymbol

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

/-- **The tally's layer-atom law**, in the carrier of a model over the union. -/
theorem tally_layer : (NormalizedEquationalTheory.carrier S D hd).LayerAtomsLaw (inTally S) :=
  ((NormalizedEquationalTheory.tableCarrier S D hd).of_hasEntries (HEnc.laws S.tally)
    (hasEntries_union_right (nodup S))).layerAtomsLaw (HEnc.laws S.tally)

end Model

end Tamalean.Test.Theories.SumTally
