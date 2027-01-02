module

public import Tamalean.Metatheory.Theories.Extracting
public import Tamalean.Metatheory.Proof.Checker.RedundancyStack

/-!
# A rule that extracts, over the slices below it

A rule at `d` that extracts an argument, over slices that may cancel: `hdec` over the groups of
homomorphic encryption.  Its tests are `d`'s alone (`atTests`), united with the slices' below
(`Slice.over`).  What it reads of the theory (`OverLaws`): where the rule fires (`Fires`), on terms
of the layer below and `d`'s; and where it fires on what a normal application below made, how that
is made from the application's arguments (`route_ok`).  A part of the route that applies a symbol
below, such as `padd` to the plaintexts extracted from two ciphertexts, is made known by the
closure of the slices below on any run (`RunClosure`), since the run there already holds the
block's earlier steps.

The closure and the order closure are `Extracting`'s blocks (`extBlock`) with that closure for the
applications; at the symbols below, the slices' own.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Extracting
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff)
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **`d`'s tests alone**: a normal application is one where the rule does not fire, and `d`'s
deconstruction at its first argument is admitted where it fires. -/
def atTests (T : GTheory Sig) (d : Sig.FunSym) : TheoryDeduction Sig where
  inT := symbolIs d
  normalApp := extractingNormalApp T (symbolIs d) d
  admits := extractingAdmits T d
  notFollows := []

/-- **The laws of a rule at `d` that extracts, over the tests `B` below it**: the rule fires on
terms of the layer below and `d`'s (`fires`), not on an application of a symbol of `stuck`; and
where it fires on what a normal application below made, `route` says how that is made. -/
structure OverLaws (T : GTheory Sig) (B : TheoryDeduction Sig) (d : Sig.FunSym) where
  route : Sig.FunSym → List Sig.GTerm → List Sig.GTerm → Route Sig
  stuck : Sig.FunSym → Bool
  notB : B.inT d = false
  fires : Fires T (B.union (atTests T d)).inT d
  stuck_spec : ∀ g, stuck g = true → ∀ args keys, (∀ k ∈ keys, T.normTerm k = k) →
    extractingFires T d (T.normTerm (.func g args) :: keys) = false
  route_ok : ∀ g, B.inT g = true → ∀ gargs : List Sig.GTerm,
    gargs.length = Sig.funArity g → (∀ a ∈ gargs, T.normTerm a = a) →
    B.normalApp g gargs = true → ∀ keys : List Sig.GTerm,
    (∀ k ∈ keys, T.normTerm k = k) → keys.length + 1 = Sig.funArity d →
    extractingFires T d (T.normTerm (.func g gargs) :: keys) = true →
    (route g gargs keys).Ok T (B.union (atTests T d)).inT d gargs keys
      (extract T d (T.normTerm (.func g gargs)) keys)

namespace OverLaws

variable {T : GTheory Sig} {B : TheoryDeduction Sig} {d : Sig.FunSym} (L : OverLaws T B d)
include L

theorem disjoint : ∀ g, B.inT g = true → (atTests T d).inT g = false := fun g hg => by
  simp only [atTests, symbolIs, decide_eq_false_iff_not]
  rintro rfl
  rw [L.notB] at hg
  cases hg

theorem inT_d : (B.union (atTests T d)).inT d = true := by
  simp [TheoryDeduction.union, TheoryDeduction.unionInT, atTests, symbolIs]

theorem inB {h : Sig.FunSym} (hh : (B.union (atTests T d)).inT h = true) (hd : h ≠ d) :
    B.inT h = true := by
  simpa [TheoryDeduction.union, TheoryDeduction.unionInT, atTests, symbolIs, hd] using hh

theorem eq_d {h : Sig.FunSym} (hh : (B.union (atTests T d)).inT h = true) (hB : B.inT h = false) :
    h = d := by
  simpa [TheoryDeduction.union, TheoryDeduction.unionInT, atTests, symbolIs, hB] using hh

/-- **What tests that agree with the union say at `d`.** -/
theorem atD (hs : B.NotFollowsIn) {D : TheoryDeduction Sig}
    (hD : D.AgreesOn (B.union (atTests T d))) : AtD T (B.union (atTests T d)).inT d D where
  inT g hg := hD.inT g hg
  normalApp args := by
    rw [hD.normalApp d L.inT_d]
    simp [TheoryDeduction.union, TheoryDeduction.dispatch, L.notB, atTests, extractingNormalApp]
  admits i t keys := by
    rw [hD.admits d L.inT_d]
    simp [TheoryDeduction.union, TheoryDeduction.dispatch, L.notB, atTests]
  notFollows p hp := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := (hD.notFollows p (.inl (by rw [h]; exact L.inT_d))).mp hp
      simp only [TheoryDeduction.union, atTests, List.append_nil] at h1
      have := (hs p h1).1
      rw [h, L.notB] at this
      cases this
    · have h1 := (hD.notFollows p (.inr (by rw [h]; exact L.inT_d))).mp hp
      simp only [TheoryDeduction.union, atTests, List.append_nil] at h1
      have := (hs p h1).2
      rw [h, L.notB] at this
      cases this

end OverLaws

theorem atOnLayer (T : GTheory Sig) (d : Sig.FunSym) : (atTests T d).NormalOnLayer T := by
  intro g args hg _ _ hn
  simp only [atTests, symbolIs, decide_eq_true_eq] at hg
  subst hg
  have he : T.normTerm (.func g args) = .func g args := by
    simpa [atTests, extractingNormalApp, symbolIs, extractingFires] using hn
  rw [he]
  simp [onLayer, atTests, symbolIs]

/-! ## The slice over the slices below -/

section Over

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {heads : List (TransparentHead registry)} (S : Slice registry heads)
  (R : RunClosure registry S.tests heads) {d : Sig.FunSym}
  (L : OverLaws registry.theory S.tests d) (hd : Sig.isDestructor d = false)

/-- **The block of the closure**: the slices' block `below` at their symbols; at `d` where the
rule fires, `extBlock`, whose applications below are made by their closure on any run; otherwise
`coerce` the arguments where needed, then the construction. -/
noncomputable def overBlock
    (below : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig)
    (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) : GDetailedTrace Sig :=
  if S.tests.inT g then below acc g args
  else if extractingFires registry.theory d args then
    match args with
    | c :: keys =>
        extBlock registry (S.tests.union (atTests registry.theory d)).inT d hd L.route
          (coerceTo registry) R.block false acc.length acc.reverse acc c keys
    | [] => []
  else if hg : Sig.isDestructor g = false then
    args.flatMap (coerceTo registry acc) ++ [kuStep registry g hg args]
  else []

/-- **The block of the order closure**: the slices' block `below` at their symbols'
deconstructions; at `d`'s, `extBlock` with `kuOf`, whose applications below are made by their `KU`
closure on any run. -/
noncomputable def overOrderBlock
    (below : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig) (fresh : Bool)
    (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if (theoryDeconstruction? S.tests.inT st.lawfulRule.rule).isSome then below fresh acc st
  else
    extBlock registry (S.tests.union (atTests registry.theory d)).inT d hd L.route
      (kuOf registry heads fresh) (R.kuBlock fresh) fresh acc.length acc.reverse acc
      (registry.theory.normTerm (st.valuation ⟨0⟩))
      (((List.range (Sig.funArity d)).erase 0).map fun k =>
        registry.theory.normTerm (st.valuation ⟨k⟩))

variable
  (hok : NormalConstruction.okB registry (S.tests.union (atTests registry.theory d)).inT = true)
  (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)

include hok hsplit in
/-- **The closure of normal deduction over the slices below.** -/
def overClosure : LocalClosure registry (S.tests.union (atTests registry.theory d)) where
  exists_block {D} hD hl := by
    have hs₁ : S.tests.NotFollowsIn := fun p h => ⟨(S.notFollows p h).1.1, (S.notFollows p h).2.1⟩
    have hs₂ : (atTests registry.theory d).NotFollowsIn := fun _ h => absurd h List.not_mem_nil
    have hDS := hD.trans (.union_left L.disjoint hs₂)
    have hlS := hl.union_left hD L.disjoint (atOnLayer registry.theory d)
    refine ⟨overBlock S R L hd (S.closure.block hDS hlS), ?_⟩
    intro acc t g args hacc hnd hdo hg hlen hargs hnot
    unfold overBlock
    by_cases hS : S.tests.inT g = true
    · rw [ite_eq_left hS]
      exact S.closure.spec hDS hlS hacc hnd hdo hS hlen hargs hnot
    rw [ite_eq_right hS]
    have hgd := L.eq_d hg (by simpa using hS)
    subst hgd
    have hA := L.atD hs₁ hD
    have hco := (NormalConstruction.okB_parts hok).1
    by_cases hf : extractingFires registry.theory g args = true
    · rw [ite_eq_left hf]
      obtain ⟨c, keys, rfl⟩ : ∃ c keys, args = c :: keys := by
        cases args with
        | nil => have := L.fires.arity_d; simp at hlen; omega
        | cons c keys => exact ⟨c, keys, rfl⟩
      dsimp only
      have M := extendsMoves L.inT_d hd hok hA
      obtain ⟨_, _, _, hs⟩ := id hsplit
      obtain ⟨t', h, hx⟩ := extBlock_spec L.fires M hA hl hs
        (NormalConstruction.okB_parts hok).2.1
        (fun g' gargs keys' hgT hgd' hglen hn hDn _ hk hl' hf' => L.route_ok g' (L.inB hgT hgd')
          gargs hglen hn (by rw [← hDS.normalApp g' (L.inB hgT hgd')]; exact hDn) keys' hk hl' hf')
        (fun hcur hi hhT hhd hhlen hbs => R.spec hDS hlS hcur hi (L.inB hhT hhd) hhlen
          fun b hb => ⟨(hbs b hb).1, .inl (hbs b hb).2⟩)
        acc.length acc.reverse (s₀ := t) (le_of_eq (by simp)) (by simpa using hacc)
        (by simpa using hnd) (fun _ h => h) hacc hnd (fun k hk => (hargs k (by simp [hk])).2)
        (by simpa using hlen) ((hargs c (by simp)).2) hf
      exact ⟨t', h, .inl hx⟩
    · rw [ite_eq_right hf, dite_eq_left hd]
      obtain ⟨t₁, h₁, hKU⟩ := Theories.NonCancelling.coerceAll_extends (D := D)
        hco hacc args (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
      obtain ⟨_, _, _, hs⟩ := hsplit
      have hmap : args.map registry.theory.normTerm = args :=
        (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
      obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D)
        (kuApply_mem_of_split hs hd) h₁.criterion hlen (t := t₁)
        (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
        (fun _ => by rw [hmap, hA.normalApp]; simpa using hf)
      exact ⟨t₂, h₁.trans h₂, .inl hres⟩

include hok hsplit in
/-- **The closure of deconstruction before construction over the slices below.** -/
def overOrderClosure (o : LocalOrderClosure registry S.tests heads) :
    LocalOrderClosure registry (S.tests.union (atTests registry.theory d)) heads where
  unfollowed := o.unfollowed
  unfollowed_of p hp := by
    simp only [TheoryDeduction.union, atTests, List.append_nil] at hp
    exact o.unfollowed_of p hp
  exists_block hD hl hsing harg := by
    have hs₁ : S.tests.NotFollowsIn := fun p h => ⟨(S.notFollows p h).1.1, (S.notFollows p h).2.1⟩
    have hs₂ : (atTests registry.theory d).NotFollowsIn := fun _ h => absurd h List.not_mem_nil
    have hAS := TheoryDeduction.AgreesOn.union_left (D₂ := atTests registry.theory d)
      L.disjoint hs₂
    have hDS := hD.trans hAS
    have hlS := hl.union_left hD L.disjoint (atOnLayer registry.theory d)
    refine ⟨overOrderBlock S R L hd (o.block hDS hlS hsing harg), ?_⟩
    intro fresh acc t st g idx hF hacc hk hdo hth hg hi hrule hadm hkeys hcase hnot
    unfold overOrderBlock
    by_cases h1 : S.tests.inT g = true
    · rw [ite_eq_left (theoryDeconstruction?_isSome h1 hi hrule)]
      have hcase₁ := hcase.imp_right fun ⟨hsg, ⟨p, hp, hpg⟩, hk'⟩ =>
        (⟨hsg, ⟨p, (hAS.notFollows p (.inr (hpg ▸ h1))).mp hp, hpg⟩, hk'⟩ :
          o.unfollowed = true ∧ (∃ p ∈ S.tests.notFollows, p.2 = g) ∧ _)
      exact o.spec hDS hlS hsing harg hF hacc hk hdo hth h1 hi hrule hadm hkeys hcase₁ hnot
    have hn : (theoryDeconstruction? S.tests.inT st.lawfulRule.rule).isSome = false := by
      cases hd' : theoryDeconstruction? S.tests.inT st.lawfulRule.rule with
      | none => rfl
      | some p =>
          obtain ⟨g', i'⟩ := p
          obtain ⟨hg', -, hr'⟩ := theoryDeconstruction?_eq_some hd'
          obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hrule.symm.trans hr')
          exact absurd hg' h1
    rw [ite_eq_right (by rw [hn]; exact Bool.false_ne_true)]
    have hgd := L.eq_d hg (by simpa using h1)
    subst hgd
    have hA := L.atD hs₁ hD
    obtain ⟨hku, -⟩ | ⟨-, hs, -⟩ := hcase
    swap
    · simp only [TheoryDeduction.union, atTests, List.append_nil] at hs
      obtain ⟨p, hp, hpg⟩ := hs
      exact absurd (hs₁ p hp).2 (by rw [hpg, L.notB]; exact Bool.false_ne_true)
    have h := hadm g idx (hD.inT g hg) hi hrule
    rw [hA.admits, hth] at h
    simp only [extractingAdmits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.map_map, Function.comp_def, registry.theory.normTerm_idempotent] at h
    obtain ⟨⟨-, rfl⟩, hfire⟩ := h
    have h0 := L.fires.arity_d
    rw [extract_valuation registry.theory h0 st.valuation]
    have hmem : ∀ {k}, k ∈ (List.range (Sig.funArity g)).erase 0 → k < Sig.funArity g ∧ k ≠ 0 :=
      fun hk' => by
        obtain ⟨hne, hr⟩ := List.nodup_range.mem_erase_iff.mp hk'
        exact ⟨List.mem_range.mp hr, hne⟩
    have M := growsMoves L.inT_d h0 hd hok (heads := heads) hA hsing harg hF
    obtain ⟨_, _, _, hs⟩ := id hsplit
    obtain ⟨t', gr, hx⟩ := extBlock_spec L.fires M hA hl hs (NormalConstruction.okB_parts hok).2.1
      (fun g' gargs keys' hgT hgd' hglen hn' hDn _ hk' hl' hf' => L.route_ok g' (L.inB hgT hgd')
        gargs hglen hn' (by rw [← hDS.normalApp g' (L.inB hgT hgd')]; exact hDn) keys' hk' hl' hf')
      (fun hcur hk' hhT hhd hhlen hbs => R.kuSpec hDS hlS hsing harg hF hcur hk' (L.inB hhT hhd)
        hhlen fun b hb => ⟨(hbs b hb).1, .inl (hbs b hb).2⟩)
      acc.length acc.reverse (le_of_eq (by simp)) (by simpa using hacc)
      (by simpa using hk.deduction) (fun _ h => h) hacc hk (fun v hv => by
        obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hv
        exact .inl (hkeys k (hmem hk').1 (hmem hk').2))
      (by simp [List.length_erase_of_mem (List.mem_range.mpr h0)]; omega) (.inl hku) hfire
    exact ⟨t', gr.mono fun h => absurd h Bool.false_ne_true, hx⟩

end Over

/-- **The tests on the patterns of a context at `d`**: no deconstruction at `d` has an admitted
instance but at its first argument, and that one has none on a pattern the rule never fires on. -/
def atPatterns {registry : GRuleRegistry Sig} [RegistryCarrier registry] {B : TheoryDeduction Sig}
    {d : Sig.FunSym} (L : OverLaws registry.theory B d)
    (hroots : registry.theory.OffLayerRoots (B.union (atTests registry.theory d)).inT) :
    NormalDeduction.PatternTests registry (atTests registry.theory d) where
  never := extractingNever d
  unadmitted := extractingUnadmitted (B.union (atTests registry.theory d)).inT L.stuck d
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound {g i} h _ _ := by
    simp only [extractingNever, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h
    simp only [atTests, extractingAdmits, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq]
    rcases h with h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
  unadmitted_sound {g i sorted p tv} hsorted h keys := by
    simp only [extractingUnadmitted, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.or_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have hkn : ∀ k ∈ keys.map registry.theory.normTerm, registry.theory.normTerm k = k := by
      intro k hk
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hk
      exact registry.theory.normTerm_idempotent k'
    have hcn := registry.theory.normTerm_idempotent (p.eval tv)
    have hoff : onLayer (B.union (atTests registry.theory g)).inT
          (registry.theory.normTerm (p.eval tv)) = false →
        extractingFires registry.theory g (registry.theory.normTerm (p.eval tv) ::
          keys.map registry.theory.normTerm) = false := fun ho => by
      cases hf : extractingFires registry.theory g _
      · rfl
      · rw [L.fires.onLayer _ _ hcn hkn hf] at ho
        cases ho
    simp only [atTests, extractingAdmits, decide_true, beq_self_eq_true, Bool.true_and]
    rcases h with hs | h
    · apply hoff
      rcases hsorted p hs with hf | hf <;>
        · revert hf
          cases registry.theory.normTerm (p.eval tv) <;>
            simp [GTerm.IsFresh, GTerm.IsConst, onLayer]
    · cases p with
      | func h ps =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
          rcases h with ⟨hd, hn⟩ | hs
          · exact hoff (by rw [GTermPattern.eval_func]; exact (hroots h hd hn _).1)
          · rw [GTermPattern.eval_func]
            exact L.stuck_spec h hs _ _ hkn
      | _ => cases h
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

section Slice

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {heads : List (TransparentHead registry)}

/-- **The slice of a rule at `d` that extracts, over the slice `S` below it**, with the closure
of `S` on any run (`R`) and its order closure (`o`): `d`'s tests united with `S`'s, the closures
`S`'s at its symbols and `extBlock` at `d`. -/
def _root_.Tamalean.Metatheory.Slice.over (S : Slice registry heads)
    (R : RunClosure registry S.tests heads)
    (o : LocalOrderClosure registry S.tests heads) {d : Sig.FunSym}
    (L : OverLaws registry.theory S.tests d) (hd : Sig.isDestructor d = false)
    (hok : NormalConstruction.okB registry (S.tests.union (atTests registry.theory d)).inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hroots : registry.theory.OffLayerRoots (S.tests.union (atTests registry.theory d)).inT) :
    Slice registry heads where
  tests := S.tests.union (atTests registry.theory d)
  onLayer := S.onLayer.union (atOnLayer registry.theory d)
  notFollows p hp := by
    simp only [TheoryDeduction.union, atTests, List.append_nil] at hp
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := S.notFollows p hp
    exact ⟨⟨by simp [TheoryDeduction.union, TheoryDeduction.unionInT, h₁], h₂⟩,
      by simp [TheoryDeduction.union, TheoryDeduction.unionInT, h₃], h₄⟩
  commutative g hg hU t keys := by
    by_cases hS : S.tests.inT g = true
    · simp only [TheoryDeduction.union, TheoryDeduction.dispatch, hS, ↓reduceIte]
      exact S.commutative g hg hS t keys
    · simp [TheoryDeduction.union, TheoryDeduction.dispatch, hS, atTests, extractingAdmits]
  canonical g args hg ht := by
    by_cases hS : S.tests.inT g = true
    · simp only [TheoryDeduction.union, TheoryDeduction.dispatch, hS, ↓reduceIte]
      exact S.canonical g args hS ht
    · have hgd := L.eq_d hg (by simpa using hS)
      subst hgd
      simp [TheoryDeduction.union, TheoryDeduction.dispatch, hS, atTests, extractingNormalApp,
        extractingFires, ht]
  closure := overClosure S R L hd hok hsplit
  patterns := S.patterns.union (atPatterns L hroots) L.disjoint
    (fun p h => ⟨(S.notFollows p h).1.1, (S.notFollows p h).2.1⟩) (fun _ h => nomatch h)
  order := some (overOrderClosure S R L hd hok hsplit o)
  rewrites := TheoryDeduction.dispatch S.tests.inT S.rewrites constTrue
  rewrites_sound g h hU i t keys hn ha := by
    by_cases hS : S.tests.inT g = true
    · simp only [TheoryDeduction.dispatch, hS, ↓reduceIte] at h
      simp only [TheoryDeduction.union, TheoryDeduction.dispatch, hS, ↓reduceIte] at ha ⊢
      exact S.rewrites_sound g h hS i t keys hn ha
    · simp only [TheoryDeduction.union, TheoryDeduction.dispatch, hS, Bool.false_eq_true,
        ↓reduceIte, atTests] at ha ⊢
      exact extractingAdmits_rewrites registry.theory _ hn ha
  onePart := Refutation.Checker.dispatchGroup S.tests.inT S.onePart constFalse
  onePart_sound G h := by
    simp only [Refutation.Checker.dispatchGroup] at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, Option.all_eq_true] at h1
      refine (S.onePart_sound G h).of_admits fun g hg t keys => ?_
      have hg1 : S.tests.inT g = true := by
        rcases hg with rfl | hg
        · exact h1.1
        · exact h1.2 g hg
      simp [TheoryDeduction.union, TheoryDeduction.dispatch, hg1]
    · split at h
      · simp [constFalse] at h
      · cases h

end Slice

/-! ## `KU` of known terms, and a non-cancelling slice's closure on any run -/

section KnownKU

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {heads : List (TransparentHead registry)}

/-- **`KU` of a known term** grows the run. -/
theorem kuOf_grows (hco : AttackerRules.coerce Sig ∈ registry.rules) {D : TheoryDeduction Sig}
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hcur : GSteps registry initialState cur t)
    (hk : Kept registry D heads fresh cur) {w : Sig.GTerm} (hw : Known t w) :
    ∃ t', Grows registry D heads fresh cur t (kuOf registry heads fresh cur w) t' ∧
      GFact.KU w ∈ t'.persistent := by
  unfold kuOf
  by_cases h : kuConcludedIn cur w = true
  · rw [ite_eq_left h]
    exact ⟨t, Grows.refl hk t, (ku_mem_iff hcur).mpr h⟩
  · rw [ite_eq_right h]
    have hKD : GFact.KD w ∈ t.persistent :=
      hw.resolve_left fun h' => h ((ku_mem_iff hcur).mp h')
    exact DeductionOrder.kuFromKD_spec hsing harg hco hF w cur t hcur hk (Known.normal hcur hw) hKD

/-- **`KU` of known terms**, one after the other, grows the run. -/
theorem kuAll_grows (hco : AttackerRules.coerce Sig ∈ registry.rules) {D : TheoryDeduction Sig}
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) :
    ∀ (vs : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig},
    GSteps registry initialState cur t → Kept registry D heads fresh cur → (∀ v ∈ vs, Known t v) →
    ∃ t', Grows registry D heads fresh cur t (kuAll (kuOf registry heads fresh) cur vs) t' ∧
      ∀ v ∈ vs, GFact.KU v ∈ t'.persistent
  | [], _, t, _, hk, _ => ⟨t, Grows.refl hk t, fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, cur, t, hcur, hk, hK => by
      obtain ⟨t₁, g₁, hv⟩ := kuOf_grows hco hsing harg hF hcur hk (hK v (by simp))
      obtain ⟨t₂, g₂, hvs⟩ := kuAll_grows hco hsing harg hF vs (g₁.steps hcur) g₁.kept
        fun w hw => (hK w (by simp [hw])).mono g₁.le.2
      refine ⟨t₂, g₁.trans g₂, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact g₂.le.2 hv
      · exact hvs w hw

end KnownKU

end Tamalean.Metatheory.Theories.Extracting

namespace Tamalean.Metatheory.Theories.NonCancelling
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The closure of a theory that cancels at most to an argument, on any run**: the construction
where the normal form is on the layer, and otherwise `KU` of the normal form, an argument. -/
def runClosure (inT : Sig.FunSym → Bool) (hco : AttackerRules.coerce Sig ∈ registry.rules)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hnd : ∀ g, inT g = true → Sig.isDestructor g = false)
    (hoff : registry.theory.OffLayerArgument inT) (heads : List (TransparentHead registry)) :
    RunClosure registry (deduction registry.theory inT) heads where
  exists_block := ⟨fun acc g args =>
      if hg : Sig.isDestructor g = false then
        if onLayer inT (registry.theory.normTerm (.func g args)) then
          args.flatMap (coerceTo registry acc) ++ [kuStep registry g hg args]
        else coerceTo registry acc (registry.theory.normTerm (.func g args))
      else [], by
    intro D hD _ acc t g args hacc hnd' hg hlen hargs
    dsimp only
    have hgd := hnd g hg
    rw [dite_eq_left hgd]
    by_cases hon : onLayer inT (registry.theory.normTerm (.func g args)) = true
    · rw [ite_eq_left hon]
      obtain ⟨t₁, h₁, hKU⟩ := coerceAll_extends (D := D) hco hacc args
        (fun v hv => (hargs v hv).2) hnd' (fun _ h => h)
      obtain ⟨_, _, _, hs⟩ := hsplit
      have hmap : args.map registry.theory.normTerm = args :=
        (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
      obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D)
        (kuApply_mem_of_split hs hgd) h₁.criterion hlen (t := t₁)
        (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
        (fun _ => by rw [hD.normalApp g hg, hmap]; exact hon)
      exact ⟨t₂, h₁.trans h₂, hres⟩
    · rw [ite_eq_right hon]
      have hm := hoff g hg args (fun a ha => (hargs a ha).1) (by simpa using hon)
      exact coerceTo_extends (D := D) hco hacc (hargs _ hm).2 hnd' (fun _ h => h)⟩
  exists_kuBlock := ⟨fun fresh acc g args =>
      if hg : Sig.isDestructor g = false then
        if onLayer inT (registry.theory.normTerm (.func g args)) then
          Extracting.kuAll (Extracting.kuOf registry heads fresh) acc args ++
            [kuStep registry g hg args]
        else Extracting.kuOf registry heads fresh acc (registry.theory.normTerm (.func g args))
      else [], by
    intro D hD _ hsg hna fresh acc t g args hF hacc hk hg hlen hargs
    dsimp only
    have hgd := hnd g hg
    rw [dite_eq_left hgd]
    by_cases hon : onLayer inT (registry.theory.normTerm (.func g args)) = true
    · rw [ite_eq_left hon]
      obtain ⟨t₁, g₁, hKU⟩ := Extracting.kuAll_grows hco hsg hna hF args hacc hk
        fun v hv => (hargs v hv).2
      obtain ⟨_, _, _, hs⟩ := hsplit
      have hmap : args.map registry.theory.normTerm = args :=
        (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
      obtain ⟨t₂, e₂, hres⟩ := Extends.construction (D := D)
        (kuApply_mem_of_split hs hgd) g₁.kept.deduction hlen (t := t₁)
        (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
        (fun _ => by rw [hD.normalApp g hg, hmap]; exact hon)
      have g₂ := Grows.of_extends g₁.kept e₂ fun st hst => by
        rw [List.mem_singleton.mp hst]
        exact DeductionOrder.construction_plain (g := g) rfl
      exact ⟨t₂, (g₁.trans g₂).toBy false, hres⟩
    · rw [ite_eq_right hon]
      have hm := hoff g hg args (fun a ha => (hargs a ha).1) (by simpa using hon)
      obtain ⟨t', g', hKU⟩ := Extracting.kuOf_grows hco hsg hna hF hacc hk (hargs _ hm).2
      exact ⟨t', g'.toBy false, hKU⟩⟩

/-- `runClosure`, from normal construction's check of the symbols, as `slice` takes it. -/
def checkedRunClosure (inT : Sig.FunSym → Bool) (hok : NormalConstruction.okB registry inT = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hoff : registry.theory.OffLayerArgument inT) (heads : List (TransparentHead registry)) :
    RunClosure registry (deduction registry.theory inT) heads :=
  runClosure inT (NormalConstruction.okB_parts hok).1 hsplit
    (fun _ h => NormalConstruction.okB_not_destructor hok h) hoff heads

end Tamalean.Metatheory.Theories.NonCancelling
