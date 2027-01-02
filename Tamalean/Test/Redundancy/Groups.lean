module

public import Tamalean
public import Tamalean.Test.Theories.SumGroup
meta import Tamalean
meta import Tamalean.Test.Theories.SumGroup

/-!
# Criteria from a table with a group

Two models over theories they supply (`Test/Theories/SumGroup.lean`), whose criteria the frontend
declares from their tables' parts (`emitTheoryParts`), built here by hand:

* **over an abelian group written as a table** (`GrpT`): the table's group entry gives the carrier
  the group's facts at its three symbols (`SymbolNormalizer.groupCarrier_withDestructors`), and with
  the checks the kernel decides, the group's slice (`Group.slice`);
* **over a sum next to it** (`SumGroup`): the sum's slice and the group's unite (`Slice.union`).

Each gets the built-in criteria from its slices (`Slice.criteria`), with each theory's order
closure and the checker's evidence.  Both carriers have the construction laws, since every entry
of the tables keeps every closed property (`SymbolNormalizer.keepsB`).  The kernel checks the
group's tests on steps: a deconstruction at the product's second argument is ruled out, one that
cancels part of a received product and keeps part of it is admitted, and so is the inverse of a
received product.  Neither reads a term that cannot have a head they admit (`wrongHead`), and the
frontend's criteria close a node that would.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.Groups

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Theories.Group (groupSymbols deduction)
open Tamalean.Test.Theories.SumGroup (GrpT.theory GrpT.laws GrpT.perSymbol laws perSymbol sumR
  sum_layer group_layer sum_offLayer)

/-! ## A group written as a table -/

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/group_table.spthy" with_theories [GrpT.theory]

namespace GroupTable

/-- The pair, with its two projections. -/
def pairingHead : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
    AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **The group's facts**, from the table's group entry and the kernel's checks. -/
theorem groupFacts : Group.PlainLocal registry Fun.gm Fun.gi Fun.gu :=
  .ofCheck (groupCarrier_withDestructors (GrpT.laws theorySymbols) destructors _ _
      rfl rfl rfl)
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl rfl

/-- **The group's slice.** -/
def slice : Slice registry [pairingHead] := Group.slice groupFacts [pairingHead]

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

theorem consT : ∀ g, (GrpT.perSymbol theorySymbols).isOpaque g = false →
    protocolSig.isDestructor g = false := by
  intro g hg
  have := List.all_eq_true.mp (show protocolSig.funSymbols.all
      (fun f => (GrpT.perSymbol theorySymbols).isOpaque f || !protocolSig.isDestructor f) = true
    by decide +kernel) g (GTermSignature.funSymbols_complete _ g)
  simpa [hg] using this

/-- The carrier's construction laws: every entry keeps every closed property. -/
theorem constructionLaws : registry.theory.ConstructionLaws :=
  constructionLaws_withDestructors_of_keeps (GrpT.laws theorySymbols) destructors _ _
    (keeps_of_check (GrpT.laws theorySymbols) (by decide +kernel)) consT (by decide)

/-- The built-in criteria, from the group's slice. -/
def criteria : RedundancyCriteria registry :=
  slice.criteria facts (groupFacts.loc.localOrderClosure [pairingHead]) (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws)

instance : Refutation.Checker.ReductionEvidence criteria :=
  slice.evidence facts (groupFacts.loc.localOrderClosure [pairingHead]) (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws) (.ofSplit registry_split)

instance : Refutation.Checker.ReductionEvidenceSound criteria :=
  slice.evidence_sound facts (groupFacts.loc.localOrderClosure [pairingHead]) (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws) (.ofSplit registry_split)

/-- The frontend's criteria, from the table's parts. -/
example : HasRedundancyCriteria registry := inferInstance

/-- `d_gm_1`, `d_gm_0` at `~a · ~b` with the key `~b⁻¹`, and `d_gi_0` at `~a · ~b`. -/
def dgm₁ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.gm 1 (by decide), fun _ => .fresh 0, registry.theory⟩
def dgm₀ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.gm 0 (by decide),
    fun x => [registry.theory.normTerm (.func Fun.gm [.fresh 0, .fresh 1]),
      registry.theory.normTerm (.func Fun.gi [.fresh 1])].getD x.val (.const "undef"),
    registry.theory⟩
def dgi : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.gi 0 (by decide),
    fun _ => registry.theory.normTerm (.func Fun.gm [.fresh 0, .fresh 1]), registry.theory⟩

/-- **The group's restriction from the table**: no deconstruction at the product's second
argument. -/
example : ¬ normalDeduction slice.tests [dgm₁] := by
  intro h
  have := (h.1 dgm₁ (by simp)).2 Fun.gm 1 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

/-- **A key that cancels part of a received product and keeps part of it is admitted**:
`(~a · ~b) · ~b⁻¹`; so is the inverse of a received product. -/
example : normalDeduction slice.tests [dgm₀] ∧ normalDeduction slice.tests [dgi] := by
  refine ⟨normalDeduction_singleton.mpr ⟨fun g _ hr => ?_, fun g i hg hi hr => ?_⟩,
    normalDeduction_singleton.mpr ⟨fun g _ hr => ?_, fun g i hg hi hr => ?_⟩⟩
  · exact absurd hr kdTheoryRule_ne_kuApplyRule
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi hr.symm
    decide +kernel
  · exact absurd hr kdTheoryRule_ne_kuApplyRule
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi hr.symm
    decide +kernel

/-- **The heads the product's deconstruction reads**: a pair, a name and a metavariable that stands
for an atom are neither a product nor an inverse; an open metavariable and an inverse may be. -/
example :
    let wh := Refutation.Checker.wrongHead registry.theory [Fun.gm, Fun.gi]
    wh [] (.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) = true ∧ wh [] (.fresh 0) = true ∧
      wh [⟨0⟩] (.metaVar ⟨0⟩) = true ∧ wh [] (.metaVar ⟨0⟩) = false ∧
      wh [] (.func Fun.gi [.metaVar ⟨0⟩]) = false := by
  decide +kernel

/-- The patterns that close a context, by name. -/
def closedBy (ctx : Refutation.Checker.Ctx protocolSig) : List String :=
  ((HasRedundancyCriteria.criteria (registry := registry)).patterns.filter
    (·.check (.of ctx) ctx)).map (·.name)

/-- A node of the deconstruction rule of `f` at position `i`, at the patterns `inst`. -/
def deconstructionAt (f : protocolSig.FunSym) (i : Nat) (inst : List protocolSig.GTermPattern)
    (hf : protocolSig.isDestructor f = false := by decide +kernel) :
    Refutation.Checker.Ctx protocolSig :=
  [.node ⟨1⟩ ⟨AttackerRules.kdTheory protocolSig f i hf, inst⟩]

/-- **No deconstruction at the group's symbols reads a pair**, which is never a product, an inverse
or the unit: the frontend's criteria close such a node.  Not one that reads an open term. -/
example :
    let pairP : protocolSig.GTermPattern := .func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]
    "kdUnadmittedPremise" ∈ closedBy (deconstructionAt Fun.gm 0 [pairP, .metaVar ⟨2⟩]) ∧
      "kdUnadmittedPremise" ∈ closedBy (deconstructionAt Fun.gi 0 [pairP]) ∧
      "kdUnadmittedPremise" ∉ closedBy (deconstructionAt Fun.gm 0 [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) := by
  decide +kernel

end GroupTable

/-! ## A sum next to it -/

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/sum_group.spthy"
  with_theories [Tamalean.Test.Theories.SumGroup.theory]

namespace SumGroup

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

/-- **The group's facts**, from the table's group entry and the kernel's checks. -/
theorem groupFacts : Group.PlainLocal registry Fun.gm Fun.gi Fun.gu :=
  .ofCheck (groupCarrier_withDestructors (laws theorySymbols) destructors _ _
      rfl rfl rfl)
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl rfl

/-- **The group's slice.** -/
def groupSlice : Slice registry [pairingHead] := Group.slice groupFacts [pairingHead]

theorem disjoint : ∀ g, sumSlice.tests.inT g = true → groupSlice.tests.inT g = false :=
  GTermSignature.forall_of_funSymbols (by decide +kernel)

/-- **The two slices together**, each with its order closure. -/
def slices : Slice registry [pairingHead] := sumSlice.union groupSlice disjoint

/-- Both theories have an order closure, so the union has one. -/
example : slices.order.isSome := rfl

theorem facts : Slice.Facts registry slices.tests.inT where
  split := ⟨_, _, _, _, registry_split⟩
  ok := by decide +kernel
  layer := (sum_layer theorySymbols destructors _).union (group_layer theorySymbols destructors _)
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
      [pairingHead]).union (groupFacts.loc.localOrderClosure [pairingHead]) disjoint
    (fun p h => ⟨(sumSlice.notFollows p h).1.1, (sumSlice.notFollows p h).2.1⟩) (fun p h => ⟨(groupSlice.notFollows p h).1.1, (groupSlice.notFollows p h).2.1⟩) sumSlice.onLayer
    groupSlice.onLayer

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

/-- `d_msum_0` and `d_gm_1` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩
def dgm₁ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.gm 1 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **Each theory keeps its restriction next to the other.** -/
example : ¬ normalDeduction slices.tests [dmsum] ∧ ¬ normalDeduction slices.tests [dgm₁] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h.1 dmsum (by simp)).2 Fun.msum 0 (by decide) (by decide) rfl
    exact absurd this (by decide +kernel)
  · have := (h.1 dgm₁ (by simp)).2 Fun.gm 1 (by decide) (by decide) rfl
    exact absurd this (by decide +kernel)

end SumGroup

end Tamalean.Test.Redundancy.Groups
