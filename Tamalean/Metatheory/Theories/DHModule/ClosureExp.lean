module

public import Tamalean.Metatheory.Theories.DHModule.ClosureMult
import Tamalean.Metatheory.Theories.DHModule.Polynomial
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Search.RegistryFacts

/-!
# The closure's core at `exp`, given the closures at `add` and `gmult`

The closure at `exp` of a known group element `b` and a known exponent `e` is proved by induction
on when the run first knew `b` (`expCloses`), as the closure at `neg` is (`negCloses`).  Normal
forms of group elements are compared through their denotations in the free module
(`DHModule.gden`), which determine them (`gden_injective`).

* `b` is `DH-neutral`: so is the target.
* `b` is a base (headed by none of `exp`, `gmult`, `DH-neutral`): the target is `DH-neutral`, `b`,
  or `exp(b, e)`, a normal application.
* `b` the run has as `KD` from a step that is no deconstruction at `exp`: it is read last
  (`readLastAt`).
* Otherwise `b` is the normal form of `exp(x, p)` or `gmult(x, y)`, with arguments the run knew
  earlier (`eparts`).  Then the target is `exp(x, p * e)` (the closure at `mult`, then at `exp` of
  `x`), or `gmult(exp(x, e), exp(y, e))` (the closure at `exp` of `x` and `y`, then at `gmult`).

`DeductionRequirements.holds_iff_exp` is soundness modulo the cores at `add` and `gmult` and what
is left of Gap 2.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)

/-! ## The carrier computes the module -/

section Layers

variable {TSig : GTermSignature}

/-- The module's eight symbols. -/
def ModSym (S : Symbols TSig) (f : TSig.FunSym) : Prop :=
  RingSym S f ∨ f = S.exp ∨ f = S.neutral ∨ f = S.gmult

/-- **A rewrite theory over the module** at `S`: at the module's symbols, which are symbols of
its theory, it normalizes as the module does. -/
structure OverAll (R : RTheory TSig) (S : Symbols TSig) : Prop where
  top : ∀ f args, ModSym S f → R.top f args = top S f args
  inTheory : ∀ f, ModSym S f → R.isOpaque f = false

theorem rtheory_overAll (S : Symbols TSig) : OverAll (rtheory S) S where
  top _ _ _ := rfl
  inTheory f hf := by
    rcases hf with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;>
      simp [rtheory, opaqueGate]

/-- The layer of a model's equations keeps the module. -/
theorem OverAll.withDestructors {R : RTheory TSig} {S : Symbols TSig} (h : OverAll R S)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R) :
    OverAll (RTheory.withDestructors R D hc hd) S where
  top f args hf := by
    show destrTop R D f args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory f hf))]
    exact h.top f args hf
  inTheory f hf := by simp [RTheory.withDestructors, destrOpaque, h.inTheory f hf]

theorem OverAll.toOverRing {R : RTheory TSig} {S : Symbols TSig} (h : OverAll R S) :
    OverRing R S where
  top f args hf := h.top f args (.inl hf)
  inTheory f hf := h.inTheory f (.inl hf)

end Layers

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the module**: it is a rewrite theory's over it. -/
def FullCarrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) : Prop :=
  ∃ R : RTheory Sig.toGTermSignature, T = GTheory.ofRTheory R ∧ OverAll R S

namespace FullCarrier

open Tamalean.Metatheory.Theories.ExpRing (den)

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} (h : FullCarrier T S)
include h

theorem toRing : RingCarrier T S := by
  obtain ⟨R, rfl, hR⟩ := h
  exact ⟨R, rfl, hR.toOverRing⟩

/-- A normal form is canonical for the module's constructor. -/
private theorem canon {t : Sig.GTerm} (ht : T.normTerm t = t) : Canon (top S) t := by
  obtain ⟨R, hT, hR⟩ := h
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      have hsub : ∀ a ∈ args, T.normTerm a = a := fun a ha =>
        T.subtermNormal _ _ ht (.func ha (.refl a))
      refine canon_func.mpr ⟨fun a ha => ih a ha (hsub a ha), ?_⟩
      have h1 : R.top f args = .func f args := by
        have h2 : T.normTerm (.func f args) = R.top f (args.map T.normTerm) := by
          subst hT
          show norm R.top _ = _
          rw [norm_func]
          rfl
        rw [(List.map_congr_left hsub).trans (List.map_id args)] at h2
        exact h2.symm.trans ht
      by_cases hf : ModSym S f
      · rwa [← hR.top f args hf]
      · simp only [ModSym, RingSym, not_or] at hf
        exact top_id S f args (by tauto) (by tauto)

/-- At a symbol of the module, the normal form of an application of normal forms is the module's
constructor's. -/
private theorem normTerm_mod {f : Sig.FunSym} (hf : ModSym S f) {args : List Sig.GTerm}
    (hargs : ∀ a ∈ args, T.normTerm a = a) :
    T.normTerm (.func f args) = top S f args := by
  obtain ⟨R, hT, hR⟩ := h
  have h2 : T.normTerm (.func f args) = R.top f (args.map T.normTerm) := by
    subst hT
    show norm R.top _ = _
    rw [norm_func]
    rfl
  rw [h2, (List.map_congr_left hargs).trans (List.map_id args), hR.top f args hf]

private theorem isGrp {t : Sig.GTerm} (ht : T.normTerm t = t) : IsGrp S t :=
  isGrp_of_canon S (h.canon ht)

private theorem isPoly {t : Sig.GTerm} (ht : T.normTerm t = t) :
    ExpRing.IsPoly S.toRing (top S) t :=
  isPoly_of_canon S (h.canon ht)

/-- `exp` is the scalar action. -/
private theorem gden_exp {b e : Sig.GTerm} (hb : T.normTerm b = b) (he : T.normTerm e = e) :
    gden S (T.normTerm (.func S.exp [b, e])) = den S.toRing e • gden S b := by
  rw [h.normTerm_mod (.inr (.inl rfl)) (by simp [hb, he]), top_exp]
  exact gden_expTop (h.isGrp hb) (h.isPoly he)

/-- `gmult` is the sum. -/
private theorem gden_gmult {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    gden S (T.normTerm (.func S.gmult [a, b])) = gden S a + gden S b := by
  rw [h.normTerm_mod (.inr (.inr (.inr rfl))) (by simp [ha, hb]), top_gmult]
  exact gden_gmultTop (h.isGrp ha) (h.isGrp hb)

/-- `mult` multiplies the polynomials. -/
private theorem den_mult {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    den S.toRing (T.normTerm (.func S.mult [a, b])) = den S.toRing a * den S.toRing b := by
  rw [h.normTerm_mod (.inl (.inr (.inr (.inr (.inl rfl))))) (by simp [ha, hb]), top_mult]
  exact ExpRing.den_rmul (h.isPoly ha) (h.isPoly hb)

theorem normTerm_neutral : T.normTerm (.func S.neutral []) = .func S.neutral [] := by
  rw [h.normTerm_mod (.inr (.inr (.inl rfl))) (by simp)]
  rfl

/-- **Group normal forms are determined by their denotations.** -/
private theorem eq_of_gden {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hd : gden S s = gden S t) : s = t :=
  gden_injective (h.isGrp hs) (h.isGrp ht) hd

/-- The normal form of `exp(b, e)`, for a base `b` and an exponent other than `zero` and `one`,
is the application itself. -/
private theorem normTerm_exp_base {b e : Sig.GTerm} (hb : T.normTerm b = b)
    (he : T.normTerm e = e) (hg : ¬ Spine.IsApp S.gmult b) (hx : ¬ Spine.IsApp S.exp b)
    (hn : b ≠ .func S.neutral []) (h0 : e ≠ .func S.zero []) (h1 : e ≠ .func S.one []) :
    T.normTerm (.func S.exp [b, e]) = .func S.exp [b, e] := by
  rw [h.normTerm_mod (.inr (.inl rfl)) (by simp [hb, he])]
  exact (canon_func.mp (canon_exp_base ⟨h.canon hb, hg, hx, hn⟩ (h.canon he) h0 h1)).2

end FullCarrier

/-! ## The parts of a group element -/

section Parts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)

/-- **The parts of a known application of `exp` or `gmult`** that the run does not have as `KD`
from a step other than a deconstruction at `exp`: it is the normal form of an application of
`exp` or `gmult` to arguments the run knew earlier, those of the first step that knew it. -/
theorem eparts (hexp : C.normal.inT S.exp = true) (hgm : C.normal.inT S.gmult = true)
    {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc)
    {u : Sig.GTerm} (hk : Known t u) (hhead : Spine.IsApp S.exp u ∨ Spine.IsApp S.gmult u)
    (hR : ¬ ReadableAt S.exp acc u) :
    ∃ g args, (g = S.exp ∨ g = S.gmult) ∧ args.length = Sig.funArity g ∧
      u = registry.theory.normTerm (.func g args) ∧
      ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a ∧ kidx acc a < kidx acc u := by
  have hidem := registry.theory.normTerm_idempotent
  obtain ⟨axioms, ps, thys, hs⟩ := C.normal.split
  obtain ⟨j, hj, hki, hjk, hc⟩ := first_knowing ((known_iff hacc).mp hk)
  obtain ⟨s₁, s₂, hs₁, hT⟩ := hacc.decompose hj
  have hth := hT.theory_eq
  have hst : acc[j] ∈ acc := List.getElem_mem hj
  have hu : ∃ f x y, u = .func f [x, y] ∧ (f = S.exp ∨ f = S.gmult) := by
    rcases hhead with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨_, x, y, rfl, .inl rfl⟩
    · exact ⟨_, x, y, rfl, .inr rfl⟩
  obtain ⟨f, x, y, rfl, hf⟩ := hu
  have hon : onLayer C.normal.inT (.func f [x, y]) = true := by
    rcases hf with rfl | rfl <;> simp [onLayer, hexp, hgm]
  have hprem : ∀ v, (GFact.KU v ∈ acc[j].premise ∨ GFact.KD v ∈ acc[j].premise) →
      Known t v ∧ kidx acc v < kidx acc (.func f [x, y]) := by
    intro v hv
    have hv₁ : Known s₁ v :=
      hv.imp (fun h => hT.persistent_premise h rfl) (fun h => hT.persistent_premise h rfl)
    refine ⟨hv₁.imp (fun h => hacc.persistent_of_take hs₁ h rfl)
      (fun h => hacc.persistent_of_take hs₁ h rfl), ?_⟩
    have := kidx_le ((known_iff hs₁).mp hv₁)
    omega
  have hargs : ∀ g, ∃ args : List Sig.GTerm, args.length = Sig.funArity g ∧
      (∀ a ∈ args, registry.theory.normTerm a = a) ∧
      registry.theory.normTerm (.func g args) =
        registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) ∧
      ∀ k (hk : k < args.length), args[k] =
        registry.theory.normTerm (acc[j].valuation ⟨k⟩) := by
    intro g
    refine ⟨(constructionArgs acc[j].valuation g).map registry.theory.normTerm,
      by simp [constructionArgs], fun a ha => ?_,
      registry.theory.normFunc_congr g _ _ (by simp [List.map_map, Function.comp_def, hidem]),
      fun k hk => by simp [constructionArgs]⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
    exact hidem y
  rcases hc with hKU | hKD
  · rcases ku_producer hs hT.rule_mem hKU with hco | hp | hgf | ⟨g, hgd, hr⟩
    · exfalso
      rw [coerce_mem_conclusion hco, GFact.KU.injEq] at hKU
      have h := hT.persistent_premise (coerce_mem_premise hco) rfl
      rw [← hKU] at h
      rw [(known_iff hs₁).mp (.inr h)] at hjk
      cases hjk
    · have := AttackerRules.pub_concludes_const (dt := [acc[j]]) (p := 0) (by simp) hp hKU hT.side
      simp [GTerm.IsConst] at this
    · have hFr := AttackerRules.genFresh_consumes_fresh (dt := [acc[j]]) (p := 0) (by simp) hgf hKU
      have hFrs : GFact.Fr _ ∈ s₁ := hT.premise_avail _ (Multiset.mem_of_mem_filter hFr)
      have := reachable_Fr_isFresh registry C.normal.payload hs₁ hFrs
      simp [GTerm.IsFresh] at this
    · have hu' : GTerm.func f [x, y] =
          registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
        rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hKU
        exact hKU
      obtain ⟨args', hlen', hnorm', hua, hval⟩ := hargs g
      rw [← hua] at hu'
      cases hgT : C.normal.inT g with
      | false =>
          have := (C.normal.roots g hgd hgT args').1
          rw [← hu', hon] at this
          cases this
      | true =>
          have hN1 : registry.theory.normTerm (.func g args') =
              registry.theory.acCanon (.func g args') := by
            have h := (hnd.1 _ hst).1 g hgT hr
            rw [hth] at h
            have hm : (constructionArgs acc[j].valuation g).map registry.theory.normTerm = args' := by
              refine List.ext_getElem (by simp [hlen', constructionArgs]) fun k h1 h2 => ?_
              rw [hval k h2]
              simp [constructionArgs]
            simpa [deduction, normalApp, hm] using h
          obtain ⟨bs, hbs⟩ := registry.theory.acCanon_law.head g args'
          have hfg : f = g := by
            have := hu'.trans (hN1.trans hbs)
            exact (GTerm.func.inj this).1
          subst hfg
          refine ⟨f, args', hf, hlen', hu', fun a ha => ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
          refine ⟨hnorm' _ ha, ?_⟩
          have h := construction_mem_premise hr (hlen' ▸ hk)
          rw [hth] at h
          rw [hval k hk]
          exact hprem _ (.inl h)
  · by_cases hra : ∃ i, acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp i
    · obtain ⟨i, hr⟩ := hra
      have hu' : GTerm.func f [x, y] =
          registry.theory.normTerm (.func S.exp (constructionArgs acc[j].valuation S.exp)) := by
        rw [deconstruction_mem_conclusion hr, hth, GFact.KD.injEq] at hKD
        exact hKD
      obtain ⟨args', hlen', hnorm', hua, hval⟩ := hargs S.exp
      rw [← hua] at hu'
      refine ⟨S.exp, args', .inl rfl, hlen', hu', fun a ha => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      refine ⟨hnorm' _ ha, ?_⟩
      have h := deconstruction_mem_premise hr (hlen' ▸ hk)
      rw [hth] at h
      rw [hval k hk]
      refine hprem _ ?_
      split at h
      · exact .inr h
      · exact .inl h
    · exact absurd ⟨acc[j], hst, hKD, fun i h => hra ⟨i, h⟩⟩ hR

end Parts

/-! ## The closure at `exp` -/

namespace DeductionRequirements

open Tamalean.Metatheory.Theories.ExpRing (den)

omit [Destructors Sig.toGTermSignature] in
/-- The arities of `exp`, `DH-neutral` and `gmult`. -/
theorem arities_exp (S : Symbols Sig.toGTermSignature) :
    Sig.funArity S.exp = 2 ∧ Sig.funArity S.neutral = 0 ∧ Sig.funArity S.gmult = 2 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (hmod : FullCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.normal.inT f = true)
  (hgrp : C.normal.inT S.exp = true ∧ C.normal.inT S.neutral = true ∧
    C.normal.inT S.gmult = true)

variable (registry) in
/-- **The closure at `g`**, on every run that meets the criterion and derives nothing twice. -/
def ClosesAt (g : Sig.FunSym) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction C.tests acc → DerivedOnce acc →
    args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    Closes registry C.tests acc t g args

/-- The closure at a theory symbol from its core. -/
theorem closesAt_of_core {g : Sig.FunSym} (hg : C.normal.inT g = true)
    (hcore : ClosureCoreSwapAt registry C.tests (· = g)) : ClosesAt registry C g :=
  fun hacc hnd honce hlen hargs =>
    closes_of_coreSwapAt C.normal rfl hacc hnd hg hlen hargs honce hcore rfl

include hmod hring hgrp in
/-- **The closure at `exp` of a known group element**, given the closures at `add` and `gmult`:
by induction on when the run first knew the element. -/
theorem expCloses (hadd : AddCloses registry C) (hgm : ClosesAt registry C S.gmult) :
    ∀ (n : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} {b e : Sig.GTerm},
      knownIn (acc.take n) b = true → GSteps registry initialState acc t →
      normalDeduction C.tests acc → DerivedOnce acc → registry.theory.normTerm b = b →
      registry.theory.normTerm e = e → Known t b → Known t e →
      Closes registry C.tests acc t S.exp [b, e] := by
  obtain ⟨hexp, hneu, hgmT⟩ := hgrp
  obtain ⟨hxar, hnar, hgar⟩ := arities_exp S
  obtain ⟨hmar, -⟩ := arities_mult S
  have hidem := registry.theory.normTerm_idempotent
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro acc t b e hkn hacc hnd honce hb he hkb hke
  have hargs : ∀ a ∈ [b, e], registry.theory.normTerm a = a ∧ Known t a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hb, hkb⟩
    · exact ⟨he, hke⟩
  have hlen : [b, e].length = Sig.funArity S.exp := by simp [hxar]
  -- a target that is `DH-neutral`
  have hneutral : registry.theory.normTerm (.func S.exp [b, e]) = .func S.neutral [] →
      Closes registry C.tests acc t S.exp [b, e] := fun h => by
    obtain ⟨blk, t', he', hk'⟩ := closes_of_normal (D := C.tests) (args := []) C.normal rfl hacc
      hnd hneu (by simp [hnar]) (by simp) (normalApp_of_normal hmod.normTerm_neutral)
    exact ⟨blk, t', he', by rw [h]; rwa [hmod.normTerm_neutral] at hk'⟩
  by_cases hb0 : b = .func S.neutral []
  · refine hneutral (hmod.eq_of_gden (hidem _) hmod.normTerm_neutral ?_)
    rw [hmod.gden_exp hb he, hb0, gden_neutral, smul_zero]
  by_cases hbase : ¬ Spine.IsApp S.gmult b ∧ ¬ Spine.IsApp S.exp b
  · -- a base
    by_cases h0 : e = .func S.zero []
    · refine hneutral (hmod.eq_of_gden (hidem _) hmod.normTerm_neutral ?_)
      rw [hmod.gden_exp hb he, h0, gden_neutral, den_zero', zero_smul]
    by_cases h1 : e = .func S.one []
    · have hT : registry.theory.normTerm (.func S.exp [b, e]) = b := by
        refine hmod.eq_of_gden (hidem _) hb ?_
        rw [hmod.gden_exp hb he, h1, den_one', one_smul]
      exact closes_of_known hnd (by rw [hT]; exact hkb)
    exact closes_of_normal C.normal rfl hacc hnd hexp hlen hargs
      (normalApp_of_normal (hmod.normTerm_exp_base hb he hbase.1 hbase.2 hb0 h0 h1))
  have hhead : Spine.IsApp S.exp b ∨ Spine.IsApp S.gmult b := by
    by_cases h : Spine.IsApp S.exp b
    · exact .inl h
    · exact .inr (by by_contra h'; exact hbase ⟨h', h⟩)
  have hon : onLayer C.normal.inT b = true := by
    rcases hhead with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;> simp [onLayer, hexp, hgmT]
  by_cases hR : ReadableAt S.exp acc b
  · -- read last
    obtain ⟨st, hst, hKD, hng⟩ := hR
    exact C.readLastAt hexp hxar hacc hnd honce hb he hon hst hKD hng hkb hke
  obtain ⟨g, args, hg, hl, hbu, hargs'⟩ := eparts C hexp hgmT hacc hnd hkb hhead hR
  have hkle : kidx acc b ≤ n := kidx_le hkn
  -- the closure at `exp` of a part, after any extension of the run
  have ihx : ∀ x, registry.theory.normTerm x = x → Known t x → kidx acc x < kidx acc b →
      ∀ {blk t₁}, Extends registry C.tests acc t blk t₁ → DerivedOnce (acc ++ blk) →
      ∀ {e'}, registry.theory.normTerm e' = e' → Known t₁ e' →
      Closes registry C.tests (acc ++ blk) t₁ S.exp [x, e'] := by
    intro x hx hkx hlt blk t₁ he₁ honce₁ e' he' hke'
    refine ih (kidx acc x) (by omega) ?_ (he₁.steps hacc) he₁.criterion honce₁ hx he'
      (hkx.mono he₁.le.2) hke'
    rw [List.take_append_of_le_length (kidx_le_length acc x)]
    exact kidx_spec ((known_iff hacc).mp hkx)
  rcases hg with rfl | rfl
  · -- `b = exp(x, p)`: the target is `exp(x, p * e)`
    obtain ⟨x, p, rfl⟩ := List.length_eq_two.mp (hl.trans hxar)
    obtain ⟨hxn, hxk, hxlt⟩ := hargs' x (by simp)
    obtain ⟨hpn, hpk, -⟩ := hargs' p (by simp)
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.multCloses hmod.toRing hring hadd (args := [p, e]) hacc hnd
      honce (by simp [hmar])
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨hpn, hpk⟩
        · exact ⟨he, hke⟩)
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := Extends.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ihx x hxn hxk hxlt he₁' honce₁ (hidem _) (hk₁.mono hle₁.2)
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    have hT : registry.theory.normTerm (.func S.exp
        [x, registry.theory.normTerm (.func S.mult [p, e])]) =
        registry.theory.normTerm (.func S.exp [b, e]) := by
      refine hmod.eq_of_gden (hidem _) (hidem _) ?_
      rw [hmod.gden_exp hxn (hidem _), hmod.gden_exp hb he, hbu, hmod.gden_exp hxn hpn,
        hmod.den_mult hpn he, smul_smul, mul_comm]
    rwa [hT] at hk₂
  · -- `b = gmult(x, y)`: the target is `gmult(exp(x, e), exp(y, e))`
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hl.trans hgar)
    obtain ⟨hxn, hxk, hxlt⟩ := hargs' x (by simp)
    obtain ⟨hyn, hyk, hylt⟩ := hargs' y (by simp)
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ihx x hxn hxk hxlt (Extends.refl hnd t) (by simpa using honce)
      he hke
    rw [List.append_nil] at he₁
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := Extends.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ihx y hyn hyk hylt he₁' honce₁ he (hke.mono he₁'.le.2)
    obtain ⟨blk₂', t₂', he₂', hle₂, honce₂⟩ := Extends.filter (he₁'.steps hacc) honce₁ he₂
    obtain ⟨blk₃, t₃, he₃, hk₃⟩ := hgm
      (args := [registry.theory.normTerm (.func S.exp [x, e]),
        registry.theory.normTerm (.func S.exp [y, e])])
      (he₂'.steps (he₁'.steps hacc)) he₂'.criterion honce₂ (by simp [hgar])
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨hidem _, ((hk₁.mono hle₁.2).mono he₂'.le.2)⟩
        · exact ⟨hidem _, hk₂.mono hle₂.2⟩)
    refine ⟨blk₁' ++ (blk₂' ++ blk₃), t₃, he₁'.trans (he₂'.trans he₃), ?_⟩
    have hT : registry.theory.normTerm (.func S.gmult
        [registry.theory.normTerm (.func S.exp [x, e]),
          registry.theory.normTerm (.func S.exp [y, e])]) =
        registry.theory.normTerm (.func S.exp [b, e]) := by
      refine hmod.eq_of_gden (hidem _) (hidem _) ?_
      rw [hmod.gden_gmult (hidem _) (hidem _), hmod.gden_exp hxn he, hmod.gden_exp hyn he,
        hmod.gden_exp hb he, hbu, hmod.gden_gmult hxn hyn, smul_add]
    rwa [hT] at hk₃

include hmod hring hgrp in
/-- **The core at `exp`**, given the closures at `add` and `gmult`. -/
theorem closureCoreSwapAt_exp (hadd : AddCloses registry C) (hgm : ClosesAt registry C S.gmult) :
    ClosureCoreSwapAt registry C.tests (· = S.exp) := by
  obtain ⟨hxar, -, -⟩ := arities_exp S
  intro acc g args hg
  subst hg
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc)
    (g := S.exp) (args := args)
    (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
      args.length = Sig.funArity S.exp ∧
      ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
    (fun _ hacc ⟨hnd, honce, hlen, hargs⟩ => by
      obtain ⟨b, e, rfl⟩ := List.length_eq_two.mp (hlen.trans hxar)
      obtain ⟨hb, hkb⟩ := hargs b (by simp)
      obtain ⟨he, hke⟩ := hargs e (by simp)
      exact C.expCloses hmod hring hgrp hadd hgm acc.length
        (by rw [List.take_length]; exact (known_iff hacc).mp hkb) hacc hnd honce hb he hkb hke)
  exact ⟨blk, fun hacc hnd honce _ hlen hargs _ _ _ _ => hb _ hacc ⟨hnd, honce, hlen, hargs⟩⟩

/-- **No core at a nullary symbol that is its own normal form**: an application of it is
normal. -/
theorem closureCoreSwapAt_const {P : Sig.FunSym → Prop}
    (hP : ∀ g, P g → Sig.funArity g = 0 ∧ registry.theory.normTerm (.func g []) = .func g []) :
    ClosureCoreSwapAt registry C.tests P := by
  intro acc g args hg
  obtain ⟨h0, hn⟩ := hP g hg
  refine ⟨[], fun _ _ _ _ hlen _ _ hN _ _ => ?_⟩
  obtain rfl := List.length_eq_zero_iff.mp (hlen.trans h0)
  exact absurd (normalApp_of_normal hn) (by simpa [deduction] using hN)

/-- **No core at a symbol outside the theory's layer.** -/
theorem closureCoreSwapAt_outside {P : Sig.FunSym → Prop}
    (hP : ∀ g, P g → C.normal.inT g = false) : ClosureCoreSwapAt registry C.tests P := by
  intro acc g args hg
  refine ⟨[], fun _ _ _ hgT _ _ _ _ _ _ => ?_⟩
  have h := hP g hg
  simp only [deduction] at hgT
  rw [h] at hgT
  cases hgT

include hmod hring hgrp in
/-- **The core at every symbol**, from the cores at `add` and `gmult` and at the symbols outside
the module. -/
theorem closureCoreSwap_of_add_gmult (hadd : ClosureCoreSwapAt registry C.tests (· = S.add))
    (hgm : ClosureCoreSwapAt registry C.tests (· = S.gmult))
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => ¬ ModSym S g) :
    ClosureCoreSwap registry C.tests := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  have hgmC : ClosesAt registry C S.gmult := C.closesAt_of_core hgrp.2.2 hgm
  have haddC : AddCloses registry C := C.addCloses_of_core hsyms hadd
  obtain ⟨-, honear⟩ := arities_mult S
  obtain ⟨-, hnar, -⟩ := arities_exp S
  refine C.closureCoreSwap_of_add hmod.toRing hring hadd ?_
  intro acc g args hg
  by_cases hge : g = S.exp
  · exact C.closureCoreSwapAt_exp hmod hring hgrp haddC hgmC acc g args hge
  by_cases hgg : g = S.gmult
  · exact hgm acc g args hgg
  by_cases hgc : g = S.one ∨ g = S.neutral
  · refine C.closureCoreSwapAt_const (P := fun g => g = S.one ∨ g = S.neutral) ?_ acc g args hgc
    rintro g (rfl | rfl)
    · exact ⟨honear, by rw [hmod.normTerm_mod (.inl (.inr (.inr (.inr (.inr rfl))))) (by simp)]; rfl⟩
    · exact ⟨hnar, hmod.normTerm_neutral⟩
  refine h₁ acc g args ?_
  simp only [ModSym, RingSym, not_or] at hgc ⊢
  exact ⟨⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, hgc.1⟩, hge, hgc.2, hgg⟩

include hmod hring hgrp in
/-- **The criteria are a sound optimization, modulo the cores at `add` and `gmult`, Gap 1's core at
the symbols outside the module, and what is left of Gap 2's core.** -/
theorem holds_iff_exp (heads : List (TransparentHead registry))
    (hadd : ClosureCoreSwapAt registry C.tests (· = S.add))
    (hgm : ClosureCoreSwapAt registry C.tests (· = S.gmult))
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => ¬ ModSym S g)
    (h₂ : OrderCoreRest registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl
            (C.closureCoreSwap_of_add_gmult hmod hring hgrp hadd hgm h₁)))
        (orderGap_of_core C.normal rfl
          (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
            C.normal.inT g = true ∧ 0 < Sig.funArity g))
          (fun _ hg _ t keys => admits_one_comm hg t keys)
          (orderCore_of_rest C.normal rfl h₂)) h₃) :=
  C.holds_iff _ _ h₃ hb

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
