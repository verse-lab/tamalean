module

public import Tamalean
public import Tamalean.Test.Theories.HEncGroup
meta import Tamalean
meta import Tamalean.Test.Theories.HEncGroup

/-!
# Criteria from a table with decryption over groups

A model over additively homomorphic encryption over groups with decryption
(`Test/Theories/HEncGroup.lean`), which the frontend declares without criteria.  Its slices:

* the plaintexts' group (`padd`) and the public key (`hpk`), and the ciphertexts' merged group
  (`hadd`, `hneg`, `hzero` and `henc`), united;
* decryption over them (`Slice.over`): the rule `hdec` extracts a plaintext, and what it extracts
  from a ciphertext the attacker built by adding two others is the plaintexts' sum of what it
  extracts from those, made by the plaintexts' closure (`SymbolNormalizer.overLaws_of_entries`).

The model gets the built-in criteria from them, each slice with its order closure.  The kernel
checks that decryption is admitted on a ciphertext and on a sum of two ciphertexts under one key,
which normalizes to one, and on the ciphertexts' unit, and not on a fresh name; that the
merged group keeps its restriction next to decryption; and that the criteria close decryption of a
public key, whose head the carrier keeps, decryption of a decryption of a ciphertext, and a sum
that reads a single public key, whatever its key.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.HEncDec

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Theories.Group (groupSymbols mergedSymbols deductionM)
open Tamalean.Test.Theories.HEncGroup (theory)
open Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption (laws perSymbol decRules)

theorem lookup_hpk {TSig : GTermSignature} (S : Tamalean.Test.Theories.HEncGroup.Symbols TSig) :
    (perSymbol S).lookup S.hpk = some .kept :=
  lookup_of_mem (by simp [perSymbol])

#guard_msgs (drop info) in
tamarin_theory_file "../Spthy/spthy/henc_dec.spthy" with_theories [theory]

namespace HEncDecTable

/-- The pair, with its two projections. -/
def pairingHead : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
    AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **The plaintexts' group's facts.** -/
theorem plainFacts : Group.PlainLocal registry Fun.padd Fun.pneg Fun.pzero :=
  .ofCheck (groupCarrier_withDestructors (laws theorySymbols) destructors _ _ rfl rfl rfl)
    (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl rfl

/-- The carrier's merged group at the ciphertexts. -/
theorem merged : Group.MergedCarrier registry.theory Fun.hadd Fun.hneg Fun.hzero Fun.henc 2 0 Fun.padd Fun.pneg
    Fun.pzero :=
  mergedCarrier_withDestructors (laws theorySymbols) destructors _ _ rfl rfl rfl rfl rfl rfl
    (by decide)

/-- **The ciphertexts' merged group's facts.** -/
theorem cipherFacts : Group.MergedLocal registry Fun.hadd Fun.hneg Fun.hzero Fun.henc 2 0 Fun.padd Fun.pneg Fun.pzero :=
  .ofCheck merged (by decide +kernel) ⟨_, _, _, _, registry_split⟩ rfl rfl rfl rfl
    (by decide) (by decide) (by decide)

/-- The public key is kept. -/
theorem hpk_offLayer : registry.theory.OffLayerArgument (symbolIs (Sig := protocolSig) Fun.hpk) := by
  intro g hg args hargs hoff
  simp only [symbolIs, decide_eq_true_eq] at hg
  subst hg
  have h1 : registry.theory.normTerm (.func Fun.hpk args) = (perSymbol theorySymbols).top Fun.hpk args :=
    normTerm_layer (laws theorySymbols) destructors _ _ (isOpaque_of_lookup (lookup_hpk _)) hargs
  have h2 : (perSymbol theorySymbols).top Fun.hpk args = .func Fun.hpk args :=
    top_kept (lookup_hpk theorySymbols) args
  rw [h1, h2] at hoff
  simp [onLayer, symbolIs] at hoff

theorem hpkOk : NormalConstruction.okB registry (symbolIs (Sig := protocolSig) Fun.hpk) = true := by
  decide +kernel

def plainSlice : Slice registry [pairingHead] := Group.slice plainFacts [pairingHead]
def hpkSlice : Slice registry [pairingHead] :=
  NonCancelling.slice (symbolIs (Sig := protocolSig) Fun.hpk) hpkOk ⟨_, _, _, _, registry_split⟩
    hpk_offLayer [pairingHead]
def cipherSlice : Slice registry [pairingHead] := cipherFacts.slice [pairingHead]

theorem disjoint₁ : ∀ g, plainSlice.tests.inT g = true → hpkSlice.tests.inT g = false :=
  GTermSignature.forall_of_funSymbols (by decide +kernel)
def lowSlice : Slice registry [pairingHead] := plainSlice.union hpkSlice disjoint₁
theorem disjoint₂ : ∀ g, lowSlice.tests.inT g = true → cipherSlice.tests.inT g = false :=
  GTermSignature.forall_of_funSymbols (by decide +kernel)

/-- **The slices below decryption**, united. -/
def base : Slice registry [pairingHead] := lowSlice.union cipherSlice disjoint₂

/-- Their closure on any run. -/
def baseRun : RunClosure registry base.tests [pairingHead] :=
  ((plainFacts.runClosure [pairingHead]).union
      (NonCancelling.runClosure (symbolIs (Sig := protocolSig) Fun.hpk)
        (NormalConstruction.okB_parts hpkOk).1 ⟨_, _, _, _, registry_split⟩
        (fun _ h => NormalConstruction.okB_not_destructor hpkOk h) hpk_offLayer [pairingHead]) disjoint₁
      (fun p h => ⟨(plainSlice.notFollows p h).1.1, (plainSlice.notFollows p h).2.1⟩) (fun p h => ⟨(hpkSlice.notFollows p h).1.1, (hpkSlice.notFollows p h).2.1⟩)
      plainSlice.onLayer hpkSlice.onLayer).union
    (cipherFacts.runClosure [pairingHead]) disjoint₂ (fun p h => ⟨(lowSlice.notFollows p h).1.1, (lowSlice.notFollows p h).2.1⟩)
    (fun p h => ⟨(cipherSlice.notFollows p h).1.1, (cipherSlice.notFollows p h).2.1⟩) lowSlice.onLayer cipherSlice.onLayer

/-- Their order closure. -/
def baseOrder : LocalOrderClosure registry base.tests [pairingHead] :=
  (((plainFacts.loc.localOrderClosure [pairingHead]).union
      (NonCancelling.localOrderClosure registry.theory (symbolIs (Sig := protocolSig) Fun.hpk)
        [pairingHead]) disjoint₁
      (fun p h => ⟨(plainSlice.notFollows p h).1.1, (plainSlice.notFollows p h).2.1⟩) (fun p h => ⟨(hpkSlice.notFollows p h).1.1, (hpkSlice.notFollows p h).2.1⟩)
      plainSlice.onLayer hpkSlice.onLayer).union
    (cipherFacts.loc.localOrderClosure [pairingHead]) disjoint₂
    (fun p h => ⟨(lowSlice.notFollows p h).1.1, (lowSlice.notFollows p h).2.1⟩) (fun p h => ⟨(cipherSlice.notFollows p h).1.1, (cipherSlice.notFollows p h).2.1⟩)
    lowSlice.onLayer cipherSlice.onLayer)

/-- **Decryption's laws over the slices below**, from the table's entries. -/
def decLaws : Extracting.OverLaws registry.theory base.tests Fun.hdec :=
  overLaws_of_entries (laws theorySymbols) destructors _ _ merged rfl (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl lowSlice.onLayer (GTermSignature.forall_of_funSymbols (by decide +kernel)) rfl rfl rfl rfl rfl

/-- **The slices of the model**: decryption over the slices below. -/
def slices : Slice registry [pairingHead] :=
  base.over baseRun baseOrder decLaws rfl (by decide +kernel) ⟨_, _, _, _, registry_split⟩
    (fun _ h => h) (GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel))

/-- The same where the other constructors stay off more symbols than the encryption's, as they do
next to a second theory: here off the pair's too. -/
example : Slice registry [pairingHead] :=
  base.over baseRun baseOrder decLaws rfl (by decide +kernel) ⟨_, _, _, _, registry_split⟩
    (inJ := fun g => slices.tests.inT g || symbolIs Fun.pair g) (fun _ h => by simpa using .inl h)
    (GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel))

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

/-- The model's order closure. -/
def order : LocalOrderClosure registry slices.tests [pairingHead] :=
  Extracting.overOrderClosure base baseRun decLaws rfl (by decide +kernel)
    ⟨_, _, _, _, registry_split⟩ baseOrder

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

/-- `henc(m, hpk(~k))`. -/
def ct (m : protocolSig.GTerm) : protocolSig.GTerm := .func Fun.henc [m, .func Fun.hpk [.fresh 2]]

/-- Decryption at the received term `c` with the key `~k`. -/
def dhdec (c : protocolSig.GTerm) : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.hdec 0 (by decide +kernel),
    fun x => [registry.theory.normTerm c, .fresh 2].getD x.val (.const "undef"), registry.theory⟩

def dCt : GStep protocolSig := dhdec (ct (.fresh 0))
def dSum : GStep protocolSig := dhdec (.func Fun.hadd [ct (.fresh 0), ct (.fresh 1)])
def dUnit : GStep protocolSig := dhdec (.func Fun.hzero [])
def dFresh : GStep protocolSig := dhdec (.fresh 0)

/-- **Decryption is admitted** on a ciphertext, on a sum of two ciphertexts under one key, and on
the ciphertexts' unit. -/
example : normalDeduction slices.tests [dCt] ∧ normalDeduction slices.tests [dSum] ∧
    normalDeduction slices.tests [dUnit] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine normalDeduction_singleton.mpr ⟨fun g _ hr => ?_, fun g i hg hi hr => ?_⟩
    · exact absurd hr kdTheoryRule_ne_kuApplyRule
    · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi hr.symm
      decide +kernel

/-- **Not on a fresh name.** -/
example : ¬ normalDeduction slices.tests [dFresh] := by
  intro h
  have := (h.1 dFresh (by simp)).2 Fun.hdec 0 (by decide) (by decide +kernel) rfl
  exact absurd this (by decide +kernel)

/-! ## Decryption of a public key -/

/-- The patterns that close a context, by name. -/
def closedBy (ctx : Refutation.Checker.Ctx protocolSig) : List String :=
  ((HasRedundancyCriteria.criteria (registry := registry)).patterns.filter
    (·.check (.of ctx) ctx)).map (·.name)

/-- A node of the deconstruction rule of `f` at position `i`, at the patterns `inst`. -/
def deconstructionAt (f : protocolSig.FunSym) (i : Nat) (inst : List protocolSig.GTermPattern)
    (hf : protocolSig.isDestructor f = false := by decide +kernel) :
    Refutation.Checker.Ctx protocolSig :=
  [.node ⟨1⟩ ⟨AttackerRules.kdTheory protocolSig f i hf, inst⟩]

/-- **Decryption that reads a public key concludes its own application**: `hdec` rewrites only at
a ciphertext and at the ciphertexts' unit, and the carrier keeps the head of `hpk(~k)`
(`GTheory.keepsHead`), so `kdTrivial` closes it, whatever the key.  Not where the term read is
open. -/
example : "kdTrivial" ∈
      closedBy (deconstructionAt Fun.hdec 0 [.func Fun.hpk [.fresh 0], .metaVar ⟨1⟩]) ∧
    "kdTrivial" ∉ closedBy (deconstructionAt Fun.hdec 0 [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) := by
  decide +kernel

/-- **Decryption of a decryption concludes its own application**: `hdec(henc(~v, hpk(~s)), ?2)`
normalizes to `~v` or stays as it is, never to a ciphertext or the unit, since `hdec`'s rule gives
back the plaintext nested in its ciphertext pattern, here a fresh name.  Not where the plaintext is
open, which may be a ciphertext. -/
example :
    let c (m : protocolSig.GTermPattern) : protocolSig.GTermPattern :=
      .func Fun.hdec [.func Fun.henc [m, .func Fun.hpk [.fresh 1]], .metaVar ⟨2⟩]
    "kdTrivial" ∈ closedBy (deconstructionAt Fun.hdec 0 [c (.fresh 0), .metaVar ⟨3⟩]) ∧
      "kdTrivial" ∉ closedBy (deconstructionAt Fun.hdec 0 [c (.metaVar ⟨0⟩), .metaVar ⟨3⟩]) := by
  decide +kernel

/-! ## A single atom -/

/-- **No deconstruction of a single atom**: `d_hadd_0` reading `hpk(~0)` is closed whatever its
key, the cancelling `henc(~1, hpk(~2)) · hneg(hpk(~0))` as an open one, and so is `d_hneg_0`
reading it (`kdOnePart`).  Not a sum of two public keys. -/
example :
    let pk (m : Nat) : protocolSig.GTermPattern := .func Fun.hpk [.fresh m]
    let ct : protocolSig.GTermPattern := .func Fun.henc [.fresh 1, pk 2]
    "kdOnePart" ∈ closedBy
        (deconstructionAt Fun.hadd 0 [pk 0, .func Fun.hadd [ct, .func Fun.hneg [pk 0]]]) ∧
      "kdOnePart" ∈ closedBy (deconstructionAt Fun.hadd 0 [pk 0, .metaVar ⟨3⟩]) ∧
      "kdOnePart" ∈ closedBy (deconstructionAt Fun.hneg 0 [pk 0]) ∧
      "kdOnePart" ∉ closedBy
        (deconstructionAt Fun.hadd 0 [.func Fun.hadd [pk 0, pk 1], .metaVar ⟨3⟩]) := by
  decide +kernel

end HEncDecTable

end Tamalean.Test.Redundancy.HEncDec
