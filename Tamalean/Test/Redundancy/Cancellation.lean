module

public import Tamalean
public import Tamalean.Test.Theories.SumXor
meta import Tamalean
meta import Tamalean.Test.Theories.SumXor

/-!
# Criteria from a table that cancels

Two models over theories they supply (`Test/Theories/SumXor.lean`), whose criteria the frontend
declares from their tables' parts (`emitTheoryParts`), built here by hand:

* **over xor written as a table** (`XorT`): the table's cancelling entry gives the carrier xor's
  facts at its two symbols (`SymbolNormalizer.cancelCarrier_withDestructors`), and with the checks
  the kernel decides, xor's slice (`Xor.slice`), whose order closure gives the built-in criteria;
* **over a sum next to it** (`SumXor`): the sum's slice and xor's unite (`Slice.union`), each with
  its order closure, so the model gets the built-in criteria too.

Both carriers have the construction laws, since every entry of the tables keeps every closed
property (`SymbolNormalizer.keepsB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.Cancellation

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Theories.Xor (xorSymbols)
open Tamalean.Test.Theories.SumXor (XorT.theory XorT.laws XorT.perSymbol laws perSymbol sumR
  sum_layer xor_layer sum_offLayer)

/-! ## xor written as a table -/

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/xor_table.spthy" with_theories [XorT.theory]

namespace XorTable

/-- The pair, with its two projections. -/
def pairingHead : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
    AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **xor's facts**, from the table's cancelling entry and the kernel's checks. -/
theorem xorFacts : Xor.PatternLocal registry Fun.xx Fun.zz (xorSymbols Fun.xx Fun.zz) :=
  .ofCheck (cancelCarrier_withDestructors (XorT.laws theorySymbols) destructors _ _
      (.head _) (.tail _ (.head _)))
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl
    (GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)) (by decide) (by decide)

/-- **xor's slice.** -/
def slice : Slice registry [pairingHead] := Xor.slice xorFacts [pairingHead]

theorem facts : Slice.Facts registry slice.tests.inT where
  split := ⟨_, _, _, _, registry_split⟩
  ok := by decide +kernel
  layer := by
    have he : slice.tests.inT =
        fun f => !(NormalizedEquationalTheory.rtheory theorySymbols).isOpaque f := by
      exact funext (GTermSignature.forall_of_funSymbols (by decide +kernel))
    rw [he]
    exact RTheory.withDestructors_layerAtomsLaw _ destructors _ _
      (NormalizedEquationalTheory.layerAtomsClosed theorySymbols)
  roots := GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)
  readers := by decide +kernel
  commutative := ⟨by decide +kernel⟩

theorem consT : ∀ g, (XorT.perSymbol theorySymbols).isOpaque g = false →
    protocolSig.isDestructor g = false := by
  intro g hg
  have := List.all_eq_true.mp (show protocolSig.funSymbols.all
      (fun f => (XorT.perSymbol theorySymbols).isOpaque f || !protocolSig.isDestructor f) = true
    by decide +kernel) g (GTermSignature.funSymbols_complete _ g)
  simpa [hg] using this

/-- The carrier's construction laws: every entry keeps every closed property. -/
theorem constructionLaws : registry.theory.ConstructionLaws :=
  constructionLaws_withDestructors_of_keeps (XorT.laws theorySymbols) destructors _ _
    (keeps_of_check (XorT.laws theorySymbols) (by decide +kernel)) consT (by decide)

/-- The built-in criteria, from xor's slice. -/
def criteria : RedundancyCriteria registry :=
  slice.criteria facts (xorFacts.toLocal.localOrderClosure [pairingHead]) (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws)

instance : Refutation.Checker.ReductionEvidence criteria :=
  slice.evidence facts (xorFacts.toLocal.localOrderClosure [pairingHead]) (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws) (.ofSplit registry_split)

instance : Refutation.Checker.ReductionEvidenceSound criteria :=
  slice.evidence_sound facts (xorFacts.toLocal.localOrderClosure [pairingHead]) (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws) (.ofSplit registry_split)

/-- The frontend's criteria, from the table's parts. -/
example : HasRedundancyCriteria registry := inferInstance

/-- `d_xx_1` at a fresh name and a key, and `d_xx_0` at a received sum and a key that shares a
summand with it and leaves one. -/
def dxx₁ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.xx 1 (by decide), fun _ => .fresh 0, registry.theory⟩
def dxx₀ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.xx 0 (by decide),
    fun x => [registry.theory.normTerm (.func Fun.xx [.fresh 0, .fresh 1]), .fresh 1].getD x.val
      (.const "undef"), registry.theory⟩

/-- **xor's restriction from the table**: no deconstruction at the second argument of `xx`. -/
example : ¬ normalDeduction slice.tests [dxx₁] := by
  intro h
  have := (h.1 dxx₁ (by simp)).2 Fun.xx 1 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

/-- **Tamarin's xor deconstruction is admitted**: `(~a ⊕ ~b) ⊕ ~b`. -/
example : normalDeduction slice.tests [dxx₀] := by
  refine normalDeduction_singleton.mpr ⟨fun g _ hr => ?_, fun g i hg hi hr => ?_⟩
  · exact absurd hr kdTheoryRule_ne_kuApplyRule
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi hr.symm
    decide +kernel

end XorTable

/-! ## A sum next to it -/

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/sum_xor.spthy"
  with_theories [Tamalean.Test.Theories.SumXor.theory]

namespace SumXor

/-- The pair, with its two projections. -/
def pairingHead : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
    AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **The sum's slice.** -/
def sumSlice : Slice registry [pairingHead] :=
  NonCancelling.slice (sumR theorySymbols).theorySymbol (by decide +kernel)
    ⟨_, _, _, _, registry_split⟩ (sum_offLayer theorySymbols destructors _) [pairingHead]

/-- The model's theory symbols. -/
abbrev inJ : protocolSig.FunSym → Bool :=
  TheoryDeduction.unionInT (sumR theorySymbols).theorySymbol (xorSymbols Fun.xx Fun.zz)

/-- **xor's facts**, from the table's cancelling entry and the kernel's checks. -/
theorem xorFacts : Xor.PatternLocal registry Fun.xx Fun.zz inJ :=
  .ofCheck (cancelCarrier_withDestructors (laws theorySymbols) destructors _ _
      (List.mem_append_right _ (.head _)) (List.mem_append_right _ (.tail _ (.head _))))
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl
    (GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)) (by decide) (by decide)

/-- **xor's slice.** -/
def xorSlice : Slice registry [pairingHead] := Xor.slice xorFacts [pairingHead]

theorem disjoint : ∀ g, sumSlice.tests.inT g = true → xorSlice.tests.inT g = false :=
  GTermSignature.forall_of_funSymbols (by decide +kernel)

/-- **The two slices together**, each with its order closure. -/
def slices : Slice registry [pairingHead] := sumSlice.union xorSlice disjoint

/-- Both theories have an order closure, so the union has one. -/
example : slices.order.isSome := rfl

theorem facts : Slice.Facts registry slices.tests.inT where
  split := ⟨_, _, _, _, registry_split⟩
  ok := by decide +kernel
  layer := (sum_layer theorySymbols destructors _).union (xor_layer theorySymbols destructors _)
  roots := GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)
  readers := by decide +kernel
  commutative := ⟨by decide +kernel⟩

theorem consT : ∀ g, (perSymbol theorySymbols).isOpaque g = false →
    protocolSig.isDestructor g = false := by
  intro g hg
  have := List.all_eq_true.mp (show protocolSig.funSymbols.all
      (fun f => (perSymbol theorySymbols).isOpaque f || !protocolSig.isDestructor f) = true
    by decide +kernel) g (GTermSignature.funSymbols_complete _ g)
  simpa [hg] using this

/-- The carrier's construction laws: every entry keeps every closed property. -/
theorem constructionLaws : registry.theory.ConstructionLaws :=
  constructionLaws_withDestructors_of_keeps (laws theorySymbols) destructors _ _
    (keeps_of_check (laws theorySymbols) (by decide +kernel)) consT (by decide)

/-- The union's order closure. -/
def order : LocalOrderClosure registry slices.tests [pairingHead] :=
  (NonCancelling.localOrderClosure registry.theory (sumR theorySymbols).theorySymbol
      [pairingHead]).union (xorFacts.toLocal.localOrderClosure [pairingHead]) disjoint
    (fun p h => ⟨(sumSlice.notFollows p h).1.1, (sumSlice.notFollows p h).2.1⟩) (fun p h => ⟨(xorSlice.notFollows p h).1.1, (xorSlice.notFollows p h).2.1⟩) sumSlice.onLayer
    xorSlice.onLayer

/-- **Each theory answers at its own symbols**: the union's blocks may have steps some step may
not follow at `xx`, as xor's do, and not at `msum`, as the sum's do not, where the union of two
flags said "yes" at every symbol once one of them did. -/
example : order.unfollowed Fun.xx = true ∧ order.unfollowed Fun.msum = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The criteria, built by hand from the slices. -/
def criteria : RedundancyCriteria registry :=
  slices.criteria facts order (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws)

instance : Refutation.Checker.ReductionEvidence criteria :=
  slices.evidence facts order (by decide +kernel) (.ofCheck (by decide +kernel) constructionLaws)
    (.ofSplit registry_split)

instance : Refutation.Checker.ReductionEvidenceSound criteria :=
  slices.evidence_sound facts order (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws) (.ofSplit registry_split)

/-- The frontend's criteria, from the table's parts. -/
example : HasRedundancyCriteria registry := inferInstance

/-- `d_msum_0` at a fresh name, and `d_xx_1` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩
def dxx₁ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.xx 1 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **Each theory keeps its restriction next to the other**: no deconstruction at the sum, none at
the second argument of `xx`. -/
example : ¬ normalDeduction slices.tests [dmsum] ∧ ¬ normalDeduction slices.tests [dxx₁] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h.1 dmsum (by simp)).2 Fun.msum 0 (by decide) (by decide) rfl
    exact absurd this (by decide +kernel)
  · have := (h.1 dxx₁ (by simp)).2 Fun.xx 1 (by decide) (by decide) rfl
    exact absurd this (by decide +kernel)

end SumXor

end Tamalean.Test.Redundancy.Cancellation
