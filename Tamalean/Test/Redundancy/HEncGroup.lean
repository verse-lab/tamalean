module

public import Tamalean
public import Tamalean.Test.Theories.HEncCipher
meta import Tamalean
meta import Tamalean.Test.Theories.HEncCipher

/-!
# Criteria from a table with a group whose atoms merge

A model over the ciphertexts of additively homomorphic encryption over groups
(`Test/Theories/HEncCipher.lean`), which the frontend declares without criteria.  Its table has two
groups: the plaintexts' (`padd`), a plain group, and the ciphertexts' (`hadd`), whose atoms
`henc(m, k)` with one key merge at the sum of their plaintexts.

* The plaintexts' entry gives the carrier the group's facts at `padd`, `pneg`, `pzero`
  (`SymbolNormalizer.groupCarrier_withDestructors`), and the group's slice (`Group.slice`).
* The ciphertexts' entry, with `henc`'s unit rule, gives it the merged group's facts at `hadd`,
  `hneg`, `hzero` and `henc` (`SymbolNormalizer.mergedCarrier_withDestructors`), and the merged group's
  slice (`MergedLocal.slice`).
* The two unite (`Slice.union`), each with its order closure, so the model gets the built-in
  criteria; the carrier has the construction laws, since every entry of the table keeps every
  closed property (`SymbolNormalizer.keepsB`).

The kernel checks the merged group's tests on steps: a deconstruction at the product's second
argument is ruled out; one whose key removes a ciphertext's key and keeps another atom is admitted;
one whose key only adds to a ciphertext's plaintext is not, since the product is a normal
construction, as is one that cancels part of a plaintext; `henc` is a normal construction except
at `pzero`.  No deconstruction at `henc` is admitted, and the criteria's pattern says so
(`kdUnadmittedRule`); they also close one whose application is its own normal form (`kdTrivial`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.HEncGroup

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Theories.Group (groupSymbols mergedSymbols deductionM)
open Tamalean.Test.Theories.HEncCipher (theory laws perSymbol)

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/henc_group.spthy" with_theories [theory]

namespace HEncGroupTable

/-- The pair, with its two projections. -/
def pairingHead : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
    AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **The plaintexts' group's facts**, from the table's entry and the kernel's checks. -/
theorem plainFacts : Group.PlainLocal registry Fun.padd Fun.pneg Fun.pzero :=
  .ofCheck (groupCarrier_withDestructors (laws theorySymbols) destructors _ _ rfl rfl rfl)
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl rfl

/-- **The ciphertexts' merged group's facts**, from the table's entries and the kernel's checks. -/
theorem cipherFacts : Group.MergedLocal registry Fun.hadd Fun.hneg Fun.hzero Fun.henc 2 0 Fun.padd Fun.pneg Fun.pzero :=
  .ofCheck (mergedCarrier_withDestructors (laws theorySymbols) destructors _ _ rfl rfl rfl rfl rfl
      rfl (by decide))
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl rfl rfl (by decide)
    (by decide) (by decide)

/-- **The plaintexts' slice.** -/
def plainSlice : Slice registry [pairingHead] := Group.slice plainFacts [pairingHead]

/-- **The ciphertexts' slice.** -/
def cipherSlice : Slice registry [pairingHead] := cipherFacts.slice [pairingHead]

theorem disjoint : ∀ g, plainSlice.tests.inT g = true → cipherSlice.tests.inT g = false :=
  GTermSignature.forall_of_funSymbols (by decide +kernel)

/-- **The two slices together**, each with its order closure. -/
def slices : Slice registry [pairingHead] := plainSlice.union cipherSlice disjoint

/-- Both theories have an order closure, so the union has one. -/
example : slices.order.isSome := rfl

theorem facts : Slice.Facts registry slices.tests.inT where
  split := ⟨_, _, _, _, registry_split⟩
  ok := by decide +kernel
  layer := by
    have he : slices.tests.inT =
        fun f => !(NormalizedEquationalTheory.rtheory theorySymbols).isOpaque f := by
      exact funext (GTermSignature.forall_of_funSymbols (by decide +kernel))
    rw [he]
    exact RTheory.withDestructors_layerAtomsLaw _ destructors _ _
      (NormalizedEquationalTheory.layerAtomsClosed theorySymbols)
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
  (plainFacts.loc.localOrderClosure [pairingHead]).union
    (cipherFacts.loc.localOrderClosure [pairingHead]) disjoint
    (fun p h => ⟨(plainSlice.notFollows p h).1.1, (plainSlice.notFollows p h).2.1⟩) (fun p h => ⟨(cipherSlice.notFollows p h).1.1, (cipherSlice.notFollows p h).2.1⟩)
    plainSlice.onLayer cipherSlice.onLayer

instance : HasRedundancyCriteria registry where
  criteria := slices.criteria facts order (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws)

instance : Refutation.Checker.ReductionEvidence
    (HasRedundancyCriteria.criteria (registry := registry)) :=
  slices.evidence facts order (by decide +kernel) (.ofCheck (by decide +kernel) constructionLaws)
    (.ofSplit registry_split)

instance : Refutation.Checker.ReductionEvidenceSound
    (HasRedundancyCriteria.criteria (registry := registry)) :=
  slices.evidence_sound facts order (by decide +kernel)
    (.ofCheck (by decide +kernel) constructionLaws) (.ofSplit registry_split)

/-! ## The tests on steps -/

/-- `hadd` of two ciphertexts under the key `~k`. -/
def ct (m : protocolSig.GTerm) : protocolSig.GTerm := .func Fun.henc [m, .fresh 2]

/-- A deconstruction at `hadd`'s argument `idx`, at the received term `t` and the key `k`. -/
def dhadd (idx : Nat) (t k : protocolSig.GTerm) : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.hadd idx (by decide +kernel),
    fun x => [registry.theory.normTerm t, registry.theory.normTerm k].getD x.val (.const "undef"),
    registry.theory⟩

/-- `d_hadd_1`; `d_hadd_0` at `henc(~a, ~k) · ~c` with the key `henc(pneg(~a), ~k)`, and with the
key `henc(~b, ~k)`. -/
def d₁ : GStep protocolSig := dhadd 1 (.fresh 0) (.fresh 1)
def dRemoves : GStep protocolSig :=
  dhadd 0 (.func Fun.hadd [ct (.fresh 0), .fresh 3]) (ct (.func Fun.pneg [.fresh 0]))
def dAdds : GStep protocolSig := dhadd 0 (.func Fun.hadd [ct (.fresh 0), .fresh 3]) (ct (.fresh 1))

/-- **The product's second argument**: no deconstruction there. -/
example : ¬ normalDeduction slices.tests [d₁] := by
  intro h
  have := (h.1 d₁ (by simp)).2 Fun.hadd 1 (by decide) (by decide +kernel) rfl
  exact absurd this (by decide +kernel)

/-- The patterns that close a context, by name. -/
def closedBy (ctx : Refutation.Checker.Ctx protocolSig) : List String :=
  ((HasRedundancyCriteria.criteria (registry := registry)).patterns.filter
    (·.check (.of ctx) ctx)).map (·.name)

/-- A node of the deconstruction rule of `f` at position `i`, at the patterns `inst`. -/
def deconstructionAt (f : protocolSig.FunSym) (i : Nat) (inst : List protocolSig.GTermPattern)
    (hf : protocolSig.isDestructor f = false := by decide +kernel) :
    Refutation.Checker.Ctx protocolSig :=
  [.node ⟨1⟩ ⟨AttackerRules.kdTheory protocolSig f i hf, inst⟩]

/-- **No deconstruction at `henc`, nor at the product's second argument**: the merged group admits
none there, so its pattern test closes those rules whatever they read; `d_hadd_0` stays open. -/
example :
    let open2 : List protocolSig.GTermPattern := [.metaVar ⟨0⟩, .metaVar ⟨1⟩]
    "kdUnadmittedRule" ∈ closedBy (deconstructionAt Fun.henc 0 open2) ∧
      "kdUnadmittedRule" ∈ closedBy (deconstructionAt Fun.henc 1 open2) ∧
      "kdUnadmittedRule" ∈ closedBy (deconstructionAt Fun.hadd 1 open2) ∧
      "kdUnadmittedRule" ∉ closedBy (deconstructionAt Fun.hadd 0 open2) := by
  decide +kernel

/-- **A key that removes a ciphertext's key and keeps another atom is admitted**:
`(henc(~a, ~k) · ~c) · henc(pneg(~a), ~k)`. -/
example : normalDeduction slices.tests [dRemoves] := by
  refine normalDeduction_singleton.mpr ⟨fun g _ hr => ?_, fun g i hg hi hr => ?_⟩
  · exact absurd hr kdTheoryRule_ne_kuApplyRule
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi hr.symm
    decide +kernel

/-- **A key that only adds to a ciphertext's plaintext is not admitted**: the product is a normal
construction. -/
example : ¬ normalDeduction slices.tests [dAdds] := by
  intro h
  have := (h.1 dAdds (by simp)).2 Fun.hadd 0 (by decide) (by decide +kernel) rfl
  exact absurd this (by decide +kernel)

/-- **A product that cancels part of a plaintext is a normal construction**, and so is `henc`
other than at `pzero`. -/
example : slices.tests.normalApp Fun.hadd
      [ct (.func Fun.padd [.fresh 0, .fresh 1]), ct (.func Fun.pneg [.fresh 1])] = true ∧
    slices.tests.normalApp Fun.henc [.fresh 0, .fresh 2] = true ∧
    slices.tests.normalApp Fun.henc [.func Fun.pzero [], .fresh 2] = false := by
  decide +kernel

/-! ## Deconstructions that conclude their own application -/

/-- The criteria's patterns: the merged group's deconstructions rewrite at `hadd` and at `henc`,
so they have `kdTrivial`. -/
example : "kdTrivial" ∈
    (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) := by
  decide +kernel

/-- **`d_henc_0` that reads a fresh name**: `henc` rewrites only at `pzero`, so every instance of
`henc(~a, ?k)` is its own normal form.  Not where the plaintext is open, which may be `pzero`, and
not `d_hadd_0` that reads a fresh name, whose key may cancel it. -/
example : "kdTrivial" ∈ closedBy (deconstructionAt Fun.henc 0 [.fresh 0, .metaVar ⟨1⟩]) ∧
    "kdTrivial" ∉ closedBy (deconstructionAt Fun.henc 0 [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ∧
    "kdTrivial" ∉ closedBy (deconstructionAt Fun.hadd 0 [.fresh 0, .metaVar ⟨1⟩]) := by
  decide +kernel

end HEncGroupTable

end Tamalean.Test.Redundancy.HEncGroup
