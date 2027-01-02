module

public import Tamalean
public import Tamalean.Test.Theories.SumTally
meta import Tamalean
meta import Tamalean.Test.Theories.SumTally

/-!
# Criteria per theory: a non-cancelling theory next to an exempt one

A model over `SumTally` (`Test/Theories/SumTally.lean`): a sum and a tag, which cancel at most to
an argument, next to the homomorphic tally, which extracts a plaintext.  The frontend declares its
criteria from the table's parts (`emitTheoryParts`).  Here each theory gives its slice: the sum's
(`NonCancelling.slice`), which admits no deconstruction at its symbols, and the tally's exempt
slice (`Exempt.slice`), which supplies only its layer-atom law and admits every deconstruction at
its symbols.  Their union (`Slice.union`) gives the model normal construction, normal deduction,
pairing, the merges and the commutative criterion (`Slice.deductionCriteria`), with the checker's
evidence.  The sum keeps its restriction next to the exempt tally.  The tally stands in for a
theory without criteria: its own slice, extracting at `hdec`, is tested in `TheoryParts.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.Slices

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.Theories
open Tamalean.Test.Theories.SumTally (sumR tallyR sum_layer tally_layer sum_offLayer)

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/sum_tally.spthy"
  with_theories [Tamalean.Test.Theories.SumTally.theory]

open SumTally

/-- The pair, with its two projections. -/
def pairingHead : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
    AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

theorem commutative : CommutativeDeconstruction.Requirements registry := ⟨by decide +kernel⟩

/-- **The sum's slice.** -/
def sumSlice : Slice registry [pairingHead] :=
  NonCancelling.slice (sumR theorySymbols).theorySymbol (by decide +kernel)
    ⟨_, _, _, _, registry_split⟩ (sum_offLayer theorySymbols destructors _) [pairingHead]

/-- **The tally's exempt slice.** -/
def tallySlice : Slice registry [pairingHead] :=
  Exempt.slice (inE := (tallyR theorySymbols).theorySymbol) (by decide +kernel)
    ⟨_, _, _, _, registry_split⟩ commutative (tally_layer theorySymbols destructors _) [pairingHead]

theorem disjoint : ∀ g, sumSlice.tests.inT g = true → tallySlice.tests.inT g = false :=
  GTermSignature.forall_of_funSymbols (by decide +kernel)

/-- **The two slices together.** -/
def slices : Slice registry [pairingHead] := sumSlice.union tallySlice disjoint

/-- What the criteria need of the registry, for the two theories' symbols: the layer-atom law
from each theory's. -/
theorem facts : Slice.Facts registry slices.tests.inT where
  split := ⟨_, _, _, _, registry_split⟩
  ok := by decide +kernel
  layer := (sum_layer theorySymbols destructors _).union (tally_layer theorySymbols destructors _)
  roots := GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)
  readers := by decide +kernel
  commutative := commutative

/-- The tally has no order closure, so the model gets the criteria up to the commutative one. -/
example : slices.order = none := rfl

/-- The criteria, built by hand from the slices. -/
def criteria : RedundancyCriteria registry :=
  slices.deductionCriteria facts

instance : Refutation.Checker.ReductionEvidence criteria :=
  slices.deductionEvidence facts (.ofSplit registry_split)

instance : Refutation.Checker.ReductionEvidenceSound criteria :=
  slices.deductionEvidence_sound facts (.ofSplit registry_split)

/-- The frontend's criteria, from the table's parts. -/
example : HasRedundancyCriteria registry := inferInstance

/-! ## Each theory's restriction -/

/-- `d_msum_0`, and `d_hdec_0` at a fresh name and a key. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩
def dhdec : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.hdec 0 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The sum keeps its restriction next to the exempt tally**: no deconstruction at the sum. -/
example : ¬ normalDeduction slices.tests [dmsum] := by
  intro h
  have := (h.1 dmsum (by simp)).2 Fun.msum 0 (by decide) (by decide) rfl
  exact absurd this (by decide)

/-- **The tally's steps stay unrestricted**: its deconstructions are admitted. -/
example : normalDeduction slices.tests [dhdec] := by
  refine normalDeduction_singleton.mpr ⟨fun g _ hr => ?_, fun g i hg hi hr => ?_⟩
  · exact absurd hr kdTheoryRule_ne_kuApplyRule
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi hr.symm
    decide +kernel

end Tamalean.Test.Redundancy.Slices
