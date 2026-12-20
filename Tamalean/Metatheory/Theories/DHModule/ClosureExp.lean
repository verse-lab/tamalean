module

public import Tamalean.Metatheory.Theories.DHModule.ClosureMult
import Tamalean.Metatheory.Theories.DHModule.Polynomial
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Search.RegistryFacts

/-!
# The closure's cores at `exp` and `gmult`, given the closure at `add`

Normal forms of group elements are compared through their denotations in the free module
(`DHModule.gden`), which determine them (`gden_injective`).

**`exp`** (`expCloses`), given the closures at `add` and `gmult`: by induction on when the run
first knew the base `b`, as the closure at `neg` is (`negCloses`).

* `b` is `DH-neutral`: so is the target.
* `b` is a base (headed by none of `exp`, `gmult`, `DH-neutral`): the target is `DH-neutral`, `b`,
  or `exp(b, e)`, a normal application.
* `b` the run has as `KD` from a step that is no deconstruction at `exp`: it is read last
  (`readLastAt`).
* Otherwise `b` is the normal form of `exp(x, p)` or `gmult(x, y)`, with arguments the run knew
  earlier (`eparts`).  Then the target is `exp(x, p * e)` (the closure at `mult`, then at `exp` of
  `x`), or `gmult(exp(x, e), exp(y, e))` (the closure at `exp` of `x` and `y`, then at `gmult`).

**`gmult`** (`prodPowCloses`), given the closure at `add` and its base (`GmultBaseM`): for a list
of powers with exponents known as `KU`, by induction on the weight (`Σ 3^(when the run first knew
it)` over the elements headed by `exp` or `gmult`) of the powers with an exponent other than
`one` (`gweightX`), then on twice that of the others (`gweightO`) plus the length.

* A power of `DH-neutral`, or with exponent `zero`, is dropped.
* An element with exponent `one` that the run has as `KD` from a step that is no deconstruction at
  `gmult` is read last.
* An element the run has as `KD` from deconstructions at `exp` or `gmult` only is replaced by its
  parts (`eparts`): `gmult(x, y)` by the powers of `x` and `y`, `exp(x, p)` by the power of `x`
  with exponent `p * s` (the closure at `mult`).  With exponent `one` the parts of `exp(x, p)`
  are a normal construction's, so `x` is a base: the powers with exponent `one` give no other.
* Otherwise an element the run has as `KD` from another step has its power read last, when the
  run has that power as `KD` from no deconstruction at `gmult`, or can derive it so (`d_exp_0`,
  where the mode may conclude it, `Mode.CanKD`); a power that is a base replaces the element,
  with exponent `one`.  A power the mode may not conclude is known, or built from public names
  (`Mode.free`), and replaces the element, with exponent `one`.
* Powers of a base merge by the closure at `add`; powers of distinct bases are the comb of their
  factors.

What is left is `GmultBaseM`: every element headed by `exp` or `gmult` has a power the run has as
`KD` from a deconstruction at `gmult`; under normal deduction it is `GmultBase`
(`gmultBaseM_plain`).

`DeductionRequirements.holds_iff_gmult` is soundness modulo the core at `add`, `GmultBase` and what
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
its theory, it normalizes as the module does, and `exp` is not associative-commutative. -/
structure OverAll (R : RTheory TSig) (S : Symbols TSig) : Prop where
  top : ∀ f args, ModSym S f → R.top f args = top S f args
  inTheory : ∀ f, ModSym S f → R.isOpaque f = false
  expFree : R.ac.declFor S.exp = none

theorem rtheory_overAll (S : Symbols TSig) : OverAll (rtheory S) S where
  top _ _ _ := rfl
  inTheory f hf := by
    rcases hf with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;>
      simp [rtheory, opaqueGate]
  expFree := by
    have h := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simpa [rtheory, AC.ACSpec.declFor, acSpec] using
      ⟨h.1.2.2.2.2.1, h.2.2.2.1.2.1, Ne.symm h.2.2.2.2.2.1.2⟩

/-- The layer of a model's equations keeps the module. -/
theorem OverAll.withDestructors {R : RTheory TSig} {S : Symbols TSig} (h : OverAll R S)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R) :
    OverAll (RTheory.withDestructors R D hc hd) S where
  top f args hf := by
    show destrTop R D f args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory f hf))]
    exact h.top f args hf
  inTheory f hf := by simp [RTheory.withDestructors, destrOpaque, h.inTheory f hf]
  expFree := h.expFree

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

/-- **The parts of a known application of `exp` or `gmult`** that the run has as `KD` only from
deconstructions at `exp` or `gmult`: it is the normal form of an application of `exp` or `gmult`
to arguments the run knew earlier, those of the first step that knew it, a deconstruction at that
symbol or a normal construction. -/
theorem eparts (hexp : C.normal.inT S.exp = true) (hgm : C.normal.inT S.gmult = true)
    {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc)
    {u : Sig.GTerm} (hk : Known t u) (hhead : Spine.IsApp S.exp u ∨ Spine.IsApp S.gmult u)
    (hR : ∀ st ∈ acc, GFact.KD u ∈ st.conclusion →
      ∃ g i, (g = S.exp ∨ g = S.gmult) ∧ st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i) :
    ∃ g args, (g = S.exp ∨ g = S.gmult) ∧ args.length = Sig.funArity g ∧
      u = registry.theory.normTerm (.func g args) ∧
      ((∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
          ∃ i, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i) ∨
        registry.theory.normTerm (.func g args) = registry.theory.acCanon (.func g args)) ∧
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
          refine ⟨f, args', hf, hlen', hu', .inr hN1, fun a ha => ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
          refine ⟨hnorm' _ ha, ?_⟩
          have h := construction_mem_premise hr (hlen' ▸ hk)
          rw [hth] at h
          rw [hval k hk]
          exact hprem _ (.inl h)
  · obtain ⟨g, i, hg, hr⟩ := hR acc[j] hst hKD
    have hKD₀ := hKD
    have hu' : GTerm.func f [x, y] =
        registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
      rw [deconstruction_mem_conclusion hr, hth, GFact.KD.injEq] at hKD
      exact hKD
    obtain ⟨args', hlen', hnorm', hua, hval⟩ := hargs g
    rw [← hua] at hu'
    refine ⟨g, args', hg, hlen', hu', .inl ⟨acc[j], hst, hKD₀, i, hr⟩, fun a ha => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    refine ⟨hnorm' _ ha, ?_⟩
    have h := deconstruction_mem_premise hr (hlen' ▸ hk)
    rw [hth] at h
    rw [hval k hk]
    refine hprem _ ?_
    split at h
    · exact .inr h
    · exact .inl h

end Parts

/-! ## Products of powers -/

section Products

open Tamalean.Metatheory.Theories.ExpRing (den)

/-- The product of a list of powers. -/
def powExpr (S : Symbols Sig.toGTermSignature) : List (Sig.GTerm × Sig.GTerm) → Sig.GTerm
  | [] => .func S.neutral []
  | e :: L => .func S.gmult [.func S.exp [e.1, e.2], powExpr S L]

/-- **The product of a list of powers**, each a group element and its exponent: the normal form
of its expression. -/
@[irreducible] def powVal (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) : Sig.GTerm :=
  T.normTerm (powExpr S L)

theorem powVal_def (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) : powVal T S L = T.normTerm (powExpr S L) := by
  unfold powVal
  rfl

theorem powVal_normal (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) : T.normTerm (powVal T S L) = powVal T S L := by
  rw [powVal_def, T.normTerm_idempotent]

theorem normal_cons {T : GTheory Sig} {a b : Sig.GTerm} (ha : T.normTerm a = a)
    (hb : T.normTerm b = b) {L : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) :
    ∀ e ∈ (a, b) :: L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨ha, hb⟩
  · exact hL e he

/-- A term headed by `exp` or `gmult`. -/
def IsGApp (S : Symbols Sig.toGTermSignature) (u : Sig.GTerm) : Prop :=
  Spine.IsApp S.exp u ∨ Spine.IsApp S.gmult u

/-- **A term the run has as `KD` from a step that is no deconstruction at `gmult` or `exp`.** -/
def ReadableGrp (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig) (u : Sig.GTerm) :
    Prop :=
  ∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
    (∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.gmult i) ∧
    ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.exp i

open Classical in
/-- The weight of a power: `3^(when the run first knew its element)`, for an element headed by
`exp` or `gmult`. -/
noncomputable def gw (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig)
    (e : Sig.GTerm × Sig.GTerm) : Nat :=
  if IsGApp S e.1 then 3 ^ kidx acc e.1 else 0

/-- The weight of a list of powers. -/
noncomputable def gweight (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig)
    (L : List (Sig.GTerm × Sig.GTerm)) : Nat :=
  (L.map (gw S acc)).sum

variable {S : Symbols Sig.toGTermSignature} {acc : GDetailedTrace Sig}

theorem gw_of_app {u s : Sig.GTerm} (h : IsGApp S u) : gw S acc (u, s) = 3 ^ kidx acc u := by
  unfold gw
  rw [ite_eq_left h]

theorem gw_of_not {u s : Sig.GTerm} (h : ¬ IsGApp S u) : gw S acc (u, s) = 0 := by
  unfold gw
  rw [ite_eq_right h]

theorem gw_le (u s : Sig.GTerm) : gw S acc (u, s) ≤ 3 ^ kidx acc u := by
  unfold gw
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem gweight_cons (e : Sig.GTerm × Sig.GTerm) (L : List (Sig.GTerm × Sig.GTerm)) :
    gweight S acc (e :: L) = gw S acc e + gweight S acc L := by
  simp [gweight]

theorem gweight_perm {L L' : List (Sig.GTerm × Sig.GTerm)} (h : L.Perm L') :
    gweight S acc L = gweight S acc L' :=
  (h.map _).sum_eq

/-- The weight does not change when the run goes on. -/
theorem gweight_append {L : List (Sig.GTerm × Sig.GTerm)}
    (h : ∀ e ∈ L, knownIn acc e.1 = true) (blk : GDetailedTrace Sig) :
    gweight S (acc ++ blk) L = gweight S acc L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      rw [gweight_cons, gweight_cons, ih (fun e' he' => h e' (by simp [he']))]
      unfold gw
      rw [kidx_append (h e (by simp))]

open Classical in
/-- The weight of the powers with an exponent other than `one`. -/
noncomputable def gweightX (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig)
    (L : List (Sig.GTerm × Sig.GTerm)) : Nat :=
  (L.map fun e => if e.2 = .func S.one [] then 0 else gw S acc e).sum

open Classical in
/-- The weight of the powers with exponent `one`. -/
noncomputable def gweightO (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig)
    (L : List (Sig.GTerm × Sig.GTerm)) : Nat :=
  (L.map fun e => if e.2 = .func S.one [] then gw S acc e else 0).sum

open Classical in
theorem gweightX_cons (e : Sig.GTerm × Sig.GTerm) (L : List (Sig.GTerm × Sig.GTerm)) :
    gweightX S acc (e :: L) = (if e.2 = .func S.one [] then 0 else gw S acc e) + gweightX S acc L :=
  by simp [gweightX]

open Classical in
theorem gweightO_cons (e : Sig.GTerm × Sig.GTerm) (L : List (Sig.GTerm × Sig.GTerm)) :
    gweightO S acc (e :: L) = (if e.2 = .func S.one [] then gw S acc e else 0) + gweightO S acc L :=
  by simp [gweightO]

theorem gweightX_perm {L L' : List (Sig.GTerm × Sig.GTerm)} (h : L.Perm L') :
    gweightX S acc L = gweightX S acc L' :=
  (h.map _).sum_eq

theorem gweightO_perm {L L' : List (Sig.GTerm × Sig.GTerm)} (h : L.Perm L') :
    gweightO S acc L = gweightO S acc L' :=
  (h.map _).sum_eq

theorem gweightX_append {L : List (Sig.GTerm × Sig.GTerm)}
    (h : ∀ e ∈ L, knownIn acc e.1 = true) (blk : GDetailedTrace Sig) :
    gweightX S (acc ++ blk) L = gweightX S acc L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      rw [gweightX_cons, gweightX_cons, ih (fun e' he' => h e' (by simp [he']))]
      unfold gw
      rw [kidx_append (h e (by simp))]

theorem gweightO_append {L : List (Sig.GTerm × Sig.GTerm)}
    (h : ∀ e ∈ L, knownIn acc e.1 = true) (blk : GDetailedTrace Sig) :
    gweightO S (acc ++ blk) L = gweightO S acc L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      rw [gweightO_cons, gweightO_cons, ih (fun e' he' => h e' (by simp [he']))]
      unfold gw
      rw [kidx_append (h e (by simp))]

/-- A list of powers of bases weighs nothing. -/
theorem gweightX_zero {L : List (Sig.GTerm × Sig.GTerm)} (h : ∀ e ∈ L, ¬ IsGApp S e.1) :
    gweightX S acc L = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      obtain ⟨u, s⟩ := e
      rw [gweightX_cons, gw_of_not (u := u) (h (u, s) (by simp)),
        ih fun e' he' => h e' (by simp [he'])]
      simp

theorem gweightO_zero {L : List (Sig.GTerm × Sig.GTerm)} (h : ∀ e ∈ L, ¬ IsGApp S e.1) :
    gweightO S acc L = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      obtain ⟨u, s⟩ := e
      rw [gweightO_cons, gw_of_not (u := u) (h (u, s) (by simp)),
        ih fun e' he' => h e' (by simp [he'])]
      simp

/-- **Dropping a power lowers the measure**: the weight of the powers with an exponent other than
`one`, then twice that of the others plus the length. -/
theorem lex_cons (e : Sig.GTerm × Sig.GTerm) (L : List (Sig.GTerm × Sig.GTerm)) :
    gweightX S acc L < gweightX S acc (e :: L) ∨ gweightX S acc L = gweightX S acc (e :: L) ∧
      2 * gweightO S acc L + L.length < 2 * gweightO S acc (e :: L) + (e :: L).length := by
  rw [gweightX_cons, gweightO_cons, List.length_cons]
  split <;> omega

omit [Destructors Sig.toGTermSignature] in
/-- Distinct elements, when no element of the list is that of a later one. -/
theorem nodup_fst {L : List (Sig.GTerm × Sig.GTerm)}
    (h : ∀ e ∈ L, ∀ e' ∈ L.erase e, e'.1 ≠ e.1) : (L.map Prod.fst).Nodup := by
  induction L with
  | nil => simp
  | cons e L ih =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih fun x hx x' hx' => ?_⟩
      · obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
        exact h e (by simp) e' (by simpa using he') heq
      · exact h x (List.mem_cons_of_mem _ hx) x'
          (((List.sublist_cons_self e L).erase x).subset hx')

/-- The denotation of a list of powers. -/
private noncomputable def gsum (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) :=
  (L.map fun e => den S.toRing e.2 • gden S e.1).sum

omit [Destructors Sig.toGTermSignature] in
private theorem gsum_cons (e : Sig.GTerm × Sig.GTerm) (L : List (Sig.GTerm × Sig.GTerm)) :
    gsum S (e :: L) = den S.toRing e.2 • gden S e.1 + gsum S L := by
  simp [gsum]

omit [Destructors Sig.toGTermSignature] in
private theorem gsum_perm {L L' : List (Sig.GTerm × Sig.GTerm)} (h : L.Perm L') :
    gsum S L = gsum S L' :=
  (h.map _).sum_eq

end Products

namespace FullCarrier

open Tamalean.Metatheory.Theories.ExpRing (den)
open Tamalean.Engine.Theories.Xor (encode)

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} (h : FullCarrier T S)
include h

/-- **The denotation of a product of powers.** -/
private theorem gden_powVal : ∀ (L : List (Sig.GTerm × Sig.GTerm)),
    (∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) → gden S (powVal T S L) = gsum S L
  | [], _ => by rw [powVal_def, powExpr, h.normTerm_neutral, gden_neutral]; rfl
  | e :: L, hL => by
      obtain ⟨h1, h2⟩ := hL e (by simp)
      rw [powVal_def, powExpr, T.normFunc_congr S.gmult _
          [T.normTerm (.func S.exp [e.1, e.2]), T.normTerm (powExpr S L)]
          (by simp [T.normTerm_idempotent]),
        h.gden_gmult (T.normTerm_idempotent _) (T.normTerm_idempotent _), h.gden_exp h1 h2,
        ← powVal_def, gden_powVal L (fun e' he' => hL e' (by simp [he'])), gsum_cons]

private theorem powVal_eq_of {L : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) {u : Sig.GTerm}
    (hu : T.normTerm u = u) (hd : gsum S L = gden S u) : powVal T S L = u :=
  h.eq_of_gden (powVal_normal T S L) hu (by rw [h.gden_powVal L hL, hd])

private theorem powVal_eq {L L' : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2)
    (hL' : ∀ e ∈ L', T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) (hd : gsum S L = gsum S L') :
    powVal T S L = powVal T S L' :=
  h.powVal_eq_of hL (powVal_normal T S L') (by rw [h.gden_powVal L' hL', hd])

/-- The product of a permutation of the powers. -/
theorem powVal_perm {L L' : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) (hp : L.Perm L') :
    powVal T S L = powVal T S L' :=
  h.powVal_eq hL (fun e he => hL e (hp.symm.subset he)) (gsum_perm hp)

private theorem den_add {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    den S.toRing (T.normTerm (.func S.add [a, b])) = den S.toRing a + den S.toRing b := by
  rw [h.normTerm_mod (.inl (.inl rfl)) (by simp [ha, hb]), top_add]
  exact den_gmul' a b

theorem normTerm_one : T.normTerm (.func S.one []) = .func S.one [] := by
  rw [h.normTerm_mod (.inl (.inr (.inr (.inr (.inr rfl))))) (by simp)]
  rfl

omit [Destructors Sig.toGTermSignature] h in
/-- A base denotes itself at coefficient `1`. -/
private theorem gden_base {b : Sig.GTerm} (hb : ¬ IsGApp S b) (hn : b ≠ .func S.neutral []) :
    gden S b = Finsupp.single b 1 := by
  have hx : ¬ Spine.IsApp S.exp b := fun h => hb (.inl h)
  rw [gden, ACU.xflat_atom ⟨fun h => hb (.inr h), hn⟩, List.map_singleton, List.sum_singleton,
    fden, fbase_of_not hx, fexp_of_not hx, den_one']

/-- `exp` is no symbol the canonical arrangement reorders. -/
theorem acCanon_exp {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    T.acCanon (.func S.exp [a, b]) = .func S.exp [a, b] := by
  have ha' := T.acCanon_law.normal a
  have hb' := T.acCanon_law.normal b
  rw [ha] at ha'
  rw [hb] at hb'
  obtain ⟨R, rfl, hR⟩ := h
  show AC.acNorm R.ac _ = _
  rw [AC.acNorm_func_id R.ac S.exp [a, b] (.inl hR.expFree)]
  simp only [List.map_cons, List.map_nil]
  rw [show AC.acNorm R.ac a = a from ha', show AC.acNorm R.ac b = b from hb']

/-- **A power of an application of `exp` or `gmult` is no normal form**: a group normal form
headed by `exp` is a factor over a base. -/
theorem exp_not_normal {u s : Sig.GTerm} (hu : IsGApp S u)
    (hn : T.normTerm (.func S.exp [u, s]) = .func S.exp [u, s]) : False := by
  obtain ⟨L, -, hL, -, hL'⟩ := h.isGrp hn
  match L, hL, hL' with
  | [], _, hL' =>
      simp only [encode, Tamalean.Engine.Theories.Xor.zeroT, GTerm.func.injEq] at hL'
      exact S.exp_ne_neutral hL'.1
  | [f], hL, hL' =>
      obtain ⟨b, p, hb, -, -, rfl⟩ := hL f (by simp)
      simp only [encode, Spine.rebuild, List.foldl_nil] at hL'
      unfold mkF at hL'
      split at hL'
      · exact hb.2.2.1 ⟨u, s, hL'.symm⟩
      · obtain ⟨rfl, -⟩ : u = b ∧ s = p := by simpa using hL'
        rcases hu with hu | hu
        · exact hb.2.2.1 hu
        · exact hb.2.1 hu
  | f :: g :: L, _, hL' =>
      rw [← List.dropLast_append_getLast (List.cons_ne_nil g L), ← List.cons_append,
        DHGroup.encode_append_one (List.cons_ne_nil _ _)] at hL'
      exact S.gmult_ne_exp (GTerm.func.inj hL').1.symm

end FullCarrier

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
def ClosesAt (M : Mode registry C.tests) (g : Sig.FunSym) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {args : List Sig.GTerm},
    GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
    args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    M.Closes acc t g args

/-- The closure at a theory symbol from its core. -/
theorem closesAt_of_core {g : Sig.FunSym} (hg : C.normal.inT g = true)
    (hcore : ClosureCoreSwapAt registry C.tests (· = g)) :
    ClosesAt registry C (Mode.plain C.normal rfl) g :=
  fun hacc hnd honce hlen hargs =>
    closes_of_coreSwapAt C.normal rfl hacc hnd hg hlen hargs honce hcore rfl

include hmod hring hgrp in
/-- **The closure at `exp` of a known group element**, given the closures at `add` and `gmult`:
by induction on when the run first knew the element. -/
theorem expCloses {M : Mode registry C.tests} (hadd : AddCloses registry C M)
    (hgm : ClosesAt registry C M S.gmult) :
    ∀ (n : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} {b e : Sig.GTerm},
      knownIn (acc.take n) b = true → GSteps registry initialState acc t →
      M.Inv acc → DerivedOnce acc → registry.theory.normTerm b = b →
      registry.theory.normTerm e = e → Known t b → Known t e →
      M.Closes acc t S.exp [b, e] := by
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
      M.Closes acc t S.exp [b, e] := fun h => by
    obtain ⟨blk, t', he', hk'⟩ := Mode.closes_of_normal (M := M) (args := [])  hacc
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
      exact Mode.closes_of_known hnd (by rw [hT]; exact hkb)
    exact Mode.closes_of_normal hacc hnd hexp hlen hargs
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
    exact C.readLastAt hexp hxar hacc hnd honce hb he hon hst hKD (fun _ => hng 0) hkb hke
  obtain ⟨g, args, hg, hl, hbu, -, hargs'⟩ := eparts C hexp hgmT hacc (M.deduction hnd) hkb hhead
    fun st hst hKD => by
      by_contra hno
      exact hR ⟨st, hst, hKD, fun i h => hno ⟨S.exp, i, .inl rfl, h⟩⟩
  have hkle : kidx acc b ≤ n := kidx_le hkn
  -- the closure at `exp` of a part, after any extension of the run
  have ihx : ∀ x, registry.theory.normTerm x = x → Known t x → kidx acc x < kidx acc b →
      ∀ {blk t₁}, M.Ext acc t blk t₁ → DerivedOnce (acc ++ blk) →
      ∀ {e'}, registry.theory.normTerm e' = e' → Known t₁ e' →
      M.Closes (acc ++ blk) t₁ S.exp [x, e'] := by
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
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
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
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ihx x hxn hxk hxlt (M.refl hnd t) (by simpa using honce)
      he hke
    rw [List.append_nil] at he₁
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ihx y hyn hyk hylt he₁' honce₁ he (hke.mono he₁'.le.2)
    obtain ⟨blk₂', t₂', he₂', hle₂, honce₂⟩ := M.filter (he₁'.steps hacc) honce₁ he₂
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
theorem closureCoreSwapAt_exp (hadd : AddCloses registry C (Mode.plain C.normal rfl))
    (hgm : ClosesAt registry C (Mode.plain C.normal rfl) S.gmult) :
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

/-! ## The closure at `gmult` -/

include hmod hring hgrp in
/-- `one` and `DH-neutral` are known after a construction. -/
theorem constCloses {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc)
    {g : Sig.FunSym} (hg : g = S.one ∨ g = S.neutral) :
    ∃ blk t', M.Ext acc t blk t' ∧ GFact.KU (.func g []) ∈ t'.persistent := by
  obtain ⟨-, hnar, -⟩ := arities_exp S
  obtain ⟨-, honear⟩ := arities_mult S
  have hn : registry.theory.normTerm (.func g []) = .func g [] := by
    rcases hg with rfl | rfl
    · exact hmod.normTerm_one
    · exact hmod.normTerm_neutral
  have hT : C.normal.inT g = true := by
    rcases hg with rfl | rfl
    · exact hring _ (.inr (.inr (.inr (.inr rfl))))
    · exact hgrp.2.1
  obtain ⟨blk, t', he, hk⟩ := M.construct (args := []) hacc hnd
    hT (by rcases hg with rfl | rfl <;> simp [honear, hnar]) (by simp) (normalApp_of_normal hn)
  exact ⟨blk, t', he, by rwa [hn] at hk⟩

/-- **Terms each known after any extension of the run are known together** after one. -/
theorem knowAll {acc : GDetailedTrace Sig} {t : GState Sig} {M : Mode registry C.tests}
    (hnd : M.Inv acc) :
    ∀ xs : List Sig.GTerm, (∀ x ∈ xs, ∀ {blk t₁}, M.Ext acc t blk t₁ →
      ∃ blk' t', M.Ext (acc ++ blk) t₁ blk' t' ∧ Known t' x) →
    ∃ blk t', M.Ext acc t blk t' ∧ ∀ x ∈ xs, Known t' x
  | [], _ => ⟨[], t, M.refl hnd t, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, hx => by
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := knowAll hnd xs (fun y hy => hx y (by simp [hy]))
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := hx x (by simp) he₁
      refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hk₂
      · exact (hk₁ y hy).mono he₂.le.2

variable (registry) in
/-- **What is left of the closure at `gmult`**, the counterpart of the closure at `add`'s base
(`AddBase`): a product of powers of known normal forms, none `DH-neutral` and no exponent `zero`,
with an element headed by `exp` or `gmult`.  Each such element the run has as `KD` from a step
that is no deconstruction at `gmult` or `exp`, its exponent is not `one`, and the run has its
power as `KD` from a deconstruction at `gmult`. -/
def GmultBase : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {L : List (Sig.GTerm × Sig.GTerm)},
    GSteps registry initialState acc t → normalDeduction C.tests acc → DerivedOnce acc →
    (∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
      Known t e.1 ∧ Known t e.2 ∧ e.1 ≠ .func S.neutral [] ∧ e.2 ≠ .func S.zero []) →
    (∃ e ∈ L, IsGApp S e.1) →
    (∀ e ∈ L, IsGApp S e.1 → ReadableGrp S acc e.1 ∧ (e.2 ≠ .func S.one [] ∧
      ∃ st ∈ acc, GFact.KD (registry.theory.normTerm (.func S.exp [e.1, e.2])) ∈ st.conclusion ∧
        ∃ i, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.gmult i)) →
    ∃ blk t', Extends registry C.tests acc t blk t' ∧ Known t' (powVal registry.theory S L)

variable (registry) in
/-- **`GmultBase` under the mode `M`**, with exponents known as `KU`.  Under `Mode.plain` it follows
from `GmultBase` (`gmultBaseM_plain`). -/
def GmultBaseM (M : Mode registry C.tests) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {L : List (Sig.GTerm × Sig.GTerm)},
    GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
    (∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
      Known t e.1 ∧ GFact.KU e.2 ∈ t.persistent ∧ e.1 ≠ .func S.neutral [] ∧
      e.2 ≠ .func S.zero []) →
    (∃ e ∈ L, IsGApp S e.1) →
    (∀ e ∈ L, IsGApp S e.1 → ReadableGrp S acc e.1 ∧ (e.2 ≠ .func S.one [] ∧
      ∃ st ∈ acc, GFact.KD (registry.theory.normTerm (.func S.exp [e.1, e.2])) ∈ st.conclusion ∧
        ∃ i, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.gmult i)) →
    ∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L)

/-- `GmultBase` gives `GmultBaseM` under normal deduction. -/
theorem gmultBaseM_plain (h : GmultBase registry C) :
    GmultBaseM registry C (Mode.plain C.normal rfl) :=
  fun hacc hnd honce hL hex hE =>
    h hacc hnd honce
      (fun e he => ⟨(hL e he).1, (hL e he).2.1, (hL e he).2.2.1, .inl (hL e he).2.2.2.1,
        (hL e he).2.2.2.2⟩) hex hE

omit [Destructors Sig.toGTermSignature] in
/-- Deconstruction rules at two symbols are equal only at one symbol. -/
theorem kdTheoryRule_sym {g g' : Sig.FunSym} {i i' : Nat}
    (h : AttackerRules.kdTheoryRule Sig g i = AttackerRules.kdTheoryRule Sig g' i') : g = g' := by
  have hc := congrArg GProtocolRule.conclusions h
  simp only [AttackerRules.kdTheoryRule, List.cons.injEq, GFact.KD.injEq,
    GTerm.func.injEq, and_true] at hc
  exact hc.1

open Tamalean.Engine.Theories.Xor (encode) in
include hmod hring hgrp in
/-- **The closure at `gmult` of a product of powers**, given the closure at `add` and its base:
by induction on the weight of the powers with an exponent other than `one`, then on twice that of
the others plus the list's length. -/
theorem prodPowCloses {M : Mode registry C.tests} (hadd : AddCloses registry C M)
    (hbase : GmultBaseM registry C M) :
    ∀ (a m : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} {L : List (Sig.GTerm × Sig.GTerm)},
      gweightX S acc L = a → 2 * gweightO S acc L + L.length = m →
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      (∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
        Known t e.1 ∧ GFact.KU e.2 ∈ t.persistent) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L) := by
  have hgrp' := hgrp
  obtain ⟨hexp, -, hgmT⟩ := hgrp'
  obtain ⟨hxar, -, hgar⟩ := arities_exp S
  obtain ⟨hmar, -⟩ := arities_mult S
  have hadar : Sig.funArity S.add = 2 := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
    exact h.1
  have hidem := registry.theory.normTerm_idempotent
  have hone := hmod.normTerm_one
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro acc t L ha hm hacc hnd honce hL
  subst ha hm
  have ih : ∀ {acc' : GDetailedTrace Sig} {t' : GState Sig} {L' : List (Sig.GTerm × Sig.GTerm)},
      (gweightX S acc' L' < gweightX S acc L ∨ gweightX S acc' L' = gweightX S acc L ∧
        2 * gweightO S acc' L' + L'.length < 2 * gweightO S acc L + L.length) →
      GSteps registry initialState acc' t' → M.Inv acc' → DerivedOnce acc' →
      (∀ e ∈ L', registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
        Known t' e.1 ∧ GFact.KU e.2 ∈ t'.persistent) →
      ∃ blk t'', M.Ext acc' t' blk t'' ∧ Known t'' (powVal registry.theory S L') := by
    rintro acc' t' L' (h | ⟨h, h'⟩)
    · exact iha _ h _ rfl rfl
    · exact ihm _ h' h rfl
  have hLn : ∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 :=
    fun e he => ⟨(hL e he).1, (hL e he).2.1⟩
  have hperm : ∀ {L' : List (Sig.GTerm × Sig.GTerm)}, L.Perm L' →
      (∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L')) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L) := by
    rintro L' hp ⟨blk, t', he, hk⟩
    exact ⟨blk, t', he, by rwa [hmod.powVal_perm hLn hp]⟩
  -- the powers after one of them, in a run that goes on
  have hrest : ∀ e ∈ L, ∀ {blk t₁}, M.Ext acc t blk t₁ →
      ∀ x ∈ L.erase e, registry.theory.normTerm x.1 = x.1 ∧
        registry.theory.normTerm x.2 = x.2 ∧ Known t₁ x.1 ∧ GFact.KU x.2 ∈ t₁.persistent := by
    intro e _ blk t₁ he₁ x hx
    obtain ⟨h1, h2, h3, h4⟩ := hL x (List.erase_subset hx)
    exact ⟨h1, h2, h3.mono he₁.le.2, he₁.le.2 h4⟩
  have hrestN : ∀ e ∈ L, ∀ x ∈ L.erase e,
      registry.theory.normTerm x.1 = x.1 ∧ registry.theory.normTerm x.2 = x.2 :=
    fun _ _ x hx => hLn x (List.erase_subset hx)
  have hrestK : ∀ e ∈ L, ∀ x ∈ L.erase e, knownIn acc x.1 = true :=
    fun _ _ x hx => (known_iff hacc).mp (hL x (List.erase_subset hx)).2.2.1
  have hmeas : ∀ e ∈ L,
      gweightX S acc L = gweightX S acc (e :: L.erase e) ∧
        gweightO S acc L = gweightO S acc (e :: L.erase e) ∧
        L.length = (L.erase e).length + 1 := by
    intro e he
    have hp := List.perm_cons_erase he
    exact ⟨gweightX_perm hp, gweightO_perm hp, by rw [hp.length_eq, List.length_cons]⟩
  -- dropping a power lowers the measure
  have hdrop : ∀ e ∈ L, gweightX S acc (L.erase e) < gweightX S acc L ∨
      gweightX S acc (L.erase e) = gweightX S acc L ∧
        2 * gweightO S acc (L.erase e) + (L.erase e).length < 2 * gweightO S acc L + L.length := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hmeas e he
    rw [h1, h2, h3]
    simpa using lex_cons (S := S) (acc := acc) e (L.erase e)
  -- a power of `DH-neutral` or with exponent `zero`: dropped
  by_cases hA : ∃ e ∈ L, e.1 = .func S.neutral [] ∨ e.2 = .func S.zero []
  · obtain ⟨⟨a, b⟩, he, h0⟩ := hA
    refine hperm (List.perm_cons_erase he) ?_
    obtain ⟨blk, t', he', hk⟩ := ih (hdrop _ he) hacc hnd honce (hrest _ he (M.refl hnd t))
    refine ⟨blk, t', he', ?_⟩
    rwa [hmod.powVal_eq (hrestN _ he) (normal_cons (hLn _ he).1 (hLn _ he).2 (hrestN _ he)) (by
      rw [gsum_cons]
      rcases h0 with h0 | h0
      · rw [h0, gden_neutral, smul_zero, zero_add]
      · rw [h0, den_zero', zero_smul, zero_add])] at hk
  push Not at hA
  -- an element with exponent `one` the run has as `KD` from a step that is no deconstruction at
  -- `gmult`: read last
  by_cases hO : ∃ e ∈ L, IsGApp S e.1 ∧ e.2 = .func S.one [] ∧ ∃ st ∈ acc,
      GFact.KD e.1 ∈ st.conclusion ∧
        ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.gmult i
  · obtain ⟨⟨u, s⟩, he, hu, hs1, st, hst, hKD, hng⟩ := hO
    dsimp only at hu hs1 hKD
    subst hs1
    obtain ⟨hun, hsn, hku, -⟩ := hL _ he
    dsimp only at hun hsn hku
    refine hperm (List.perm_cons_erase he) ?_
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih (hdrop _ he) hacc hnd honce (hrest _ he (M.refl hnd t))
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    have hon : onLayer C.normal.inT u = true := by
      rcases hu with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;> simp [onLayer, hexp, hgmT]
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.readLastAt hgmT hgar (he₁'.steps hacc) he₁'.criterion
      honce₁ hun (powVal_normal _ _ _) hon (List.mem_append_left _ hst) hKD (fun _ => hng 0)
      (hku.mono he₁'.le.2) (hk₁.mono hle₁.2)
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rwa [← hmod.powVal_eq_of (normal_cons hun hsn (hrestN _ he)) (hidem _) (by
      rw [hmod.gden_gmult hun (powVal_normal _ _ _), hmod.gden_powVal _ (hrestN _ he), gsum_cons,
        den_one', one_smul])] at hk₂
  push Not at hO
  -- an element the run has as `KD` from deconstructions at `exp` or `gmult` only: its parts
  by_cases hB : ∃ e ∈ L, IsGApp S e.1 ∧ ¬ ReadableGrp S acc e.1
  · obtain ⟨⟨u, s⟩, he, hu, hnr⟩ := hB
    dsimp only at hu hnr
    obtain ⟨hun, hsn, hku, hks⟩ := hL _ he
    dsimp only at hun hsn hku hks
    obtain ⟨hmX, hmO, hml⟩ := hmeas _ he
    refine hperm (List.perm_cons_erase he) ?_
    obtain ⟨g, args, hg, hlg, hbu, hsrc, hargs'⟩ :=
      eparts C hexp hgmT hacc (M.deduction hnd) hku hu
      fun st hst hKD => by
        by_contra hno
        exact hnr ⟨st, hst, hKD, fun i h => hno ⟨S.gmult, i, .inr rfl, h⟩,
          fun i h => hno ⟨S.exp, i, .inl rfl, h⟩⟩
    rcases hg with rfl | rfl
    · -- `u = exp(x, p)`: the power of `x` with exponent `p * s`
      obtain ⟨x, p, rfl⟩ := List.length_eq_two.mp (hlg.trans hxar)
      obtain ⟨hxn, hxk, hxlt⟩ := hargs' x (by simp)
      obtain ⟨hpn, hpk, -⟩ := hargs' p (by simp)
      -- with exponent `one`, the parts are those of a normal construction, over a base
      have hxg : s = .func S.one [] → ¬ IsGApp S x := by
        intro hs1 hx
        rcases hsrc with ⟨st, hst, hKD, i, hr⟩ | hN
        · obtain ⟨i', hr'⟩ := hO _ he hu hs1 st hst hKD
          exact S.gmult_ne_exp (kdTheoryRule_sym (hr'.symm.trans hr))
        · exact hmod.exp_not_normal hx (hN.trans (hmod.acCanon_exp hxn hpn))
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.multCloses hmod.toRing hring hadd (args := [p, s]) hacc hnd
        honce (by simp [hmar])
        (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨hpn, hpk⟩
          · exact ⟨hsn, .inl hks⟩)
      obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
      obtain ⟨blk₁'', t₁'', he₁'', -, honce₁', hKU₁⟩ := M.ext_toKU hacc he₁' honce₁
        (hk₁.mono hle₁.2)
      have h3 : 3 ^ kidx acc x < 3 ^ kidx acc u := Nat.pow_lt_pow_right (by norm_num) hxlt
      have hwx := gw_le (S := S) (acc := acc) x (registry.theory.normTerm (.func S.mult [p, s]))
      have hkn : ∀ y ∈ (x, registry.theory.normTerm (.func S.mult [p, s])) :: L.erase (u, s),
          knownIn acc y.1 = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (known_iff hacc).mp hxk
        · exact hrestK _ he y hy
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
        (by
          rw [gweightX_append hkn, gweightO_append hkn, hmX, hmO, hml, gweightX_cons, gweightO_cons,
            gweightX_cons, gweightO_cons, gw_of_app hu, List.length_cons]
          by_cases hs1 : s = .func S.one []
          · rw [gw_of_not (hxg hs1)]
            split_ifs <;> omega
          · split_ifs <;> omega)
        (he₁''.steps hacc) he₁''.criterion honce₁'
        (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hxn, hidem _, hxk.mono he₁''.le.2, hKU₁⟩
          · exact hrest _ he he₁'' y hy)
      refine ⟨blk₁' ++ blk₁'' ++ blk₂, t₂, he₁''.trans he₂, ?_⟩
      rwa [hmod.powVal_eq (normal_cons hxn (hidem _) (hrestN _ he))
        (normal_cons hun hsn (hrestN _ he)) (by
          rw [gsum_cons, gsum_cons, hbu, hmod.gden_exp hxn hpn, hmod.den_mult hpn hsn, smul_smul,
            mul_comm])] at hk₂
    · -- `u = gmult(x, y)`: the powers of `x` and `y` with exponent `s`
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlg.trans hgar)
      obtain ⟨hxn, hxk, hxlt⟩ := hargs' x (by simp)
      obtain ⟨hyn, hyk, hylt⟩ := hargs' y (by simp)
      have h3 : 3 * 3 ^ kidx acc x ≤ 3 ^ kidx acc u := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hxlt
      have h4 : 3 * 3 ^ kidx acc y ≤ 3 ^ kidx acc u := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hylt
      have h5 := Nat.one_le_pow (kidx acc x) 3 (by norm_num)
      have hwx := gw_le (S := S) (acc := acc) x s
      have hwy := gw_le (S := S) (acc := acc) y s
      obtain ⟨blk, t', he', hk⟩ := ih
        (by
          rw [hmX, hmO, hml]
          simp only [gweightX_cons, gweightO_cons, gw_of_app hu, List.length_cons]
          split_ifs <;> omega)
        (L' := (x, s) :: (y, s) :: L.erase (u, s)) hacc hnd honce
        (by
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact ⟨hxn, hsn, hxk, hks⟩
          · exact ⟨hyn, hsn, hyk, hks⟩
          · exact hrest _ he (M.refl hnd t) z hz)
      refine ⟨blk, t', he', ?_⟩
      rwa [hmod.powVal_eq (normal_cons hxn hsn (normal_cons hyn hsn (hrestN _ he)))
        (normal_cons hun hsn (hrestN _ he)) (by
          rw [gsum_cons, gsum_cons, gsum_cons, hbu, hmod.gden_gmult hxn hyn, smul_add,
            add_assoc])] at hk
  push Not at hB
  by_cases hC : ∃ e ∈ L, IsGApp S e.1
  · have hL' : ∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
        Known t e.1 ∧ GFact.KU e.2 ∈ t.persistent ∧ e.1 ≠ .func S.neutral [] ∧
        e.2 ≠ .func S.zero [] := fun e he =>
      ⟨(hL e he).1, (hL e he).2.1, (hL e he).2.2.1, (hL e he).2.2.2, (hA e he).1, (hA e he).2⟩
    by_cases hX : ∃ e ∈ L, IsGApp S e.1 ∧ e.2 ≠ .func S.one [] ∧
        GFact.KD (registry.theory.normTerm (.func S.exp [e.1, e.2])) ∉ t.persistent ∧
        ¬ M.CanKD t (registry.theory.normTerm (.func S.exp [e.1, e.2]))
    · -- a power the mode may not conclude: the run knows it, or builds it, and it replaces the
      -- element, with exponent `one`
      obtain ⟨⟨u, s⟩, he, hu, hs1, -, hc⟩ := hX
      dsimp only at hu hs1 hc
      obtain ⟨hun, hsn, hku, hks⟩ := hL _ he
      dsimp only at hun hsn hku hks
      have hkR := hrestK _ he
      have h5 := Nat.one_le_pow (kidx acc u) 3 (by norm_num)
      refine hperm (List.perm_cons_erase he) ?_
      have hwu : gden S (registry.theory.normTerm (.func S.exp [u, s])) =
          den S.toRing s • gden S u := hmod.gden_exp hun hsn
      obtain ⟨blk₀, t₀, he₀, hk₀⟩ : ∃ blk₀ t₀, M.Ext acc t blk₀ t₀ ∧
          Known t₀ (registry.theory.normTerm (.func S.exp [u, s])) := by
        by_cases hkw : Known t (registry.theory.normTerm (.func S.exp [u, s]))
        · exact ⟨[], t, M.refl hnd t, hkw⟩
        by_cases hfw : M.Free (registry.theory.normTerm (.func S.exp [u, s]))
        · obtain ⟨blk₀, t₀, he₀, hKU⟩ := M.free (args := [u, s]) hacc hnd hexp (by simp [hxar])
            (by
              intro a ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              exacts [hku, .inl hks]) hfw
          exact ⟨blk₀, t₀, he₀, .inl hKU⟩
        exact absurd (M.canKD hacc hnd hkw hfw) hc
      obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
      have hacc₀ := he₀'.steps hacc
      obtain ⟨blkO, tO, heO, hkO⟩ := C.constCloses hmod hring hgrp hacc₀ he₀'.criterion
        (g := S.one) (.inl rfl)
      obtain ⟨blkO', tO', heO', hleO, honceO⟩ := M.filter hacc₀ honce₀ heO
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
        (L' := (registry.theory.normTerm (.func S.exp [u, s]), .func S.one []) :: L.erase (u, s))
        (by
          refine .inl ?_
          rw [(hmeas _ he).1, gweightX_cons, gweightX_cons, List.append_assoc,
            gweightX_append hkR, gw_of_app hu, ite_eq_right hs1, ite_eq_left rfl]
          omega)
        (heO'.steps hacc₀) heO'.criterion honceO
        (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hidem _, hone, (hk₀.mono hle₀.2).mono heO'.le.2, hleO.2 hkO⟩
          · exact hrest _ he (he₀'.trans heO') y hy)
      refine ⟨blk₀' ++ (blkO' ++ blk₂), t₂, he₀'.trans (heO'.trans he₂), ?_⟩
      rwa [hmod.powVal_eq (normal_cons (hidem _) hone (hrestN _ he))
        (normal_cons hun hsn (hrestN _ he)) (by
          rw [gsum_cons, gsum_cons, den_one', one_smul, hwu])] at hk₂
    by_cases hE : ∀ e ∈ L, IsGApp S e.1 → e.2 ≠ .func S.one [] ∧ ∃ st ∈ acc,
        GFact.KD (registry.theory.normTerm (.func S.exp [e.1, e.2])) ∈ st.conclusion ∧
          ∃ i, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.gmult i
    · exact hbase hacc hnd honce hL' hC (fun e he hu => ⟨hB e he hu, hE e he hu⟩)
    -- a readable element whose power the run has as `KD` from no deconstruction at `gmult`, or
    -- can derive so: the power is read last
    obtain ⟨⟨u, s⟩, he, hu, hwE⟩ : ∃ e ∈ L, IsGApp S e.1 ∧ (e.2 ≠ .func S.one [] →
        (∀ st ∈ acc, GFact.KD (registry.theory.normTerm (.func S.exp [e.1, e.2])) ∈
          st.conclusion → ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.gmult i) ∧
        (GFact.KD (registry.theory.normTerm (.func S.exp [e.1, e.2])) ∉ t.persistent →
          M.CanKD t (registry.theory.normTerm (.func S.exp [e.1, e.2])))) := by
      by_contra hno
      refine hE fun e he hu => ?_
      by_contra hne
      exact hno ⟨e, he, hu, fun h1 => ⟨fun st hst hKD i hr => hne ⟨h1, st, hst, hKD, i, hr⟩,
        fun hK => Classical.byContradiction fun hc => hX ⟨e, he, hu, h1, hK, hc⟩⟩⟩
    have hw1 := fun h => (hwE h).1
    dsimp only at hu hwE hw1
    obtain ⟨hun, hsn, hku, hks⟩ := hL _ he
    dsimp only at hun hsn hku hks
    obtain ⟨st, hst, hKD, hng, hnx⟩ := hB _ he hu
    have hs1' : s ≠ .func S.one [] := fun hs1 => by
      obtain ⟨i, hi⟩ := hO _ he hu hs1 st hst hKD
      exact hng i hi
    have h5 := Nat.one_le_pow (kidx acc u) 3 (by norm_num)
    refine hperm (List.perm_cons_erase he) ?_
    have hon : onLayer C.normal.inT u = true := by
      rcases hu with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;> simp [onLayer, hexp, hgmT]
    have hwu : gden S (registry.theory.normTerm (.func S.exp [u, s])) =
        den S.toRing s • gden S u := hmod.gden_exp hun hsn
    obtain ⟨blk₀, t₀, he₀, honce₀, stc, hstc, hKDc, hngc⟩ : ∃ blk₀ t₀,
        M.Ext acc t blk₀ t₀ ∧ DerivedOnce (acc ++ blk₀) ∧
        ∃ stc ∈ acc ++ blk₀,
          GFact.KD (registry.theory.normTerm (.func S.exp [u, s])) ∈ stc.conclusion ∧
          ∀ i, stc.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.gmult i := by
      have hs1 := hs1'
      by_cases hD1 : kdConcludedIn acc (registry.theory.normTerm (.func S.exp [u, s])) = true
      · obtain ⟨st', hst', hKD'⟩ : ∃ st' ∈ acc,
            GFact.KD (registry.theory.normTerm (.func S.exp [u, s])) ∈ st'.conclusion := by
          simpa [kdConcludedIn] using hD1
        exact ⟨[], t, M.refl hnd t, by simpa using honce, st', by simpa using hst', hKD',
          hw1 hs1 st' hst' hKD'⟩
      -- `d_exp_0`, from `KD` of the element
      have hN' : normalApp registry.theory S.exp [u, s] = false := by
        simp only [normalApp, decide_eq_false_iff_not]
        rw [hmod.acCanon_exp hun hsn]
        exact fun h => hmod.exp_not_normal hu h
      have hr2 : (List.range 2).erase 0 = [1] := by decide
      have hK : GFact.KD (registry.theory.normTerm (.func S.exp [u, s])) ∉ t.persistent :=
        fun h => hD1 ((kd_mem_iff hacc).mp h)
      obtain ⟨st₀, t₀, he₀, hr₀, -, hc₀⟩ := M.dstep (args := [u, s]) hacc hnd hexp
        (by simp [hxar]) (by rw [hxar]; omega)
        (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          exacts [hun, hsn])
        (by simpa using hks) (by simpa [argVal] using kd_mem_of_step hacc hst hKD)
        (by simp [deduction, admits, argsAt, argVal, hxar, hr2, hun, hsn, hon, hN'])
        (by
          intro _ a ha hr hKDa
          simp only [argVal_lt (show 0 < [u, s].length by simp), List.getElem_cons_zero,
            hun] at hKDa
          obtain rfl := kd_unique C.normal hacc honce ha hst hKDa hKD
          exact hnx 0 hr)
        ((hwE hs1).2 hK)
      refine ⟨[st₀], t₀, he₀, derivedOnce_snoc honce fun a ha f hf hfa => hK (by
          rw [(hc₀ f).mp hf] at hfa
          exact kd_mem_of_step hacc ha hfa),
        st₀, List.mem_append_right _ (List.mem_singleton_self _), (hc₀ _).mpr rfl,
        fun i hr => S.gmult_ne_exp (kdTheoryRule_inj (g := S.exp) (i := 0) (by rw [hxar]; omega)
          (hr₀.symm.trans hr)).1.symm⟩
    have hacc₀ := he₀.steps hacc
    have hk₀ : Known t₀ (registry.theory.normTerm (.func S.exp [u, s])) :=
      .inr (kd_mem_of_step hacc₀ hstc hKDc)
    have hkR := hrestK _ he
    by_cases hwg : IsGApp S (registry.theory.normTerm (.func S.exp [u, s]))
    · -- the rest, then the power read last
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih
        (by rw [gweightX_append hkR, gweightO_append hkR]; exact hdrop _ he) hacc₀
        he₀.criterion honce₀ (hrest _ he he₀)
      obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc₀ honce₀ he₁
      have honw : onLayer C.normal.inT (registry.theory.normTerm (.func S.exp [u, s])) = true := by
        rcases hwg with ⟨x, y, hxy⟩ | ⟨x, y, hxy⟩ <;> rw [hxy] <;> simp [onLayer, hexp, hgmT]
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.readLastAt hgmT hgar (he₁'.steps hacc₀) he₁'.criterion
        honce₁ (hidem _) (powVal_normal _ _ _) honw (List.mem_append_left _ hstc) hKDc (fun _ => hngc 0)
        (hk₀.mono he₁'.le.2) (hk₁.mono hle₁.2)
      refine ⟨blk₀ ++ (blk₁' ++ blk₂), t₂, he₀.trans (he₁'.trans he₂), ?_⟩
      rwa [← hmod.powVal_eq_of (normal_cons hun hsn (hrestN _ he)) (hidem _) (by
        rw [hmod.gden_gmult (hidem _) (powVal_normal _ _ _), hwu, hmod.gden_powVal _ (hrestN _ he),
          gsum_cons])] at hk₂
    · -- the power is a base or `DH-neutral`: it replaces the element, with exponent `one`
      obtain ⟨blkO, tO, heO, hkO⟩ := C.constCloses hmod hring hgrp hacc₀ he₀.criterion
        (g := S.one) (.inl rfl)
      obtain ⟨blkO', tO', heO', hleO, honceO⟩ := M.filter hacc₀ honce₀ heO
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
        (L' := (registry.theory.normTerm (.func S.exp [u, s]), .func S.one []) :: L.erase (u, s))
        (by
          refine .inl ?_
          rw [(hmeas _ he).1, gweightX_cons, gweightX_cons, List.append_assoc,
            gweightX_append hkR, gw_of_app hu, ite_eq_right hs1', ite_eq_left rfl]
          omega)
        (heO'.steps hacc₀) heO'.criterion honceO
        (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hidem _, hone, hk₀.mono heO'.le.2, hleO.2 hkO⟩
          · exact hrest _ he (he₀.trans heO') y hy)
      refine ⟨blk₀ ++ (blkO' ++ blk₂), t₂, he₀.trans (heO'.trans he₂), ?_⟩
      rwa [hmod.powVal_eq (normal_cons (hidem _) hone (hrestN _ he))
        (normal_cons hun hsn (hrestN _ he)) (by
          rw [gsum_cons, gsum_cons, den_one', one_smul, hwu])] at hk₂
  push Not at hC
  -- only bases: two powers of the same base merge (the closure at `add`)
  by_cases hF : ∃ e ∈ L, ∃ e' ∈ L.erase e, e'.1 = e.1
  · obtain ⟨⟨b, s⟩, he, ⟨b', s'⟩, he', hbb⟩ := hF
    dsimp only at hbb
    rw [hbb] at he'
    obtain ⟨R, hRdef⟩ : ∃ R, R = (L.erase (b, s)).erase (b, s') := ⟨_, rfl⟩
    have hp : L.Perm ((b, s) :: (b, s') :: R) := by
      rw [hRdef]
      exact (List.perm_cons_erase he).trans (.cons _ (List.perm_cons_erase he'))
    have hRL : ∀ x ∈ R, x ∈ L := fun x hx => by
      rw [hRdef] at hx
      exact List.erase_subset (List.erase_subset hx)
    have hRn : ∀ y ∈ R, registry.theory.normTerm y.1 = y.1 ∧ registry.theory.normTerm y.2 = y.2 :=
      fun y hy => hLn y (hRL y hy)
    refine hperm hp ?_
    obtain ⟨hbn, hsn, hkb, hks⟩ := hL _ he
    obtain ⟨-, hsn', -, hks'⟩ := hL _ (List.erase_subset he')
    dsimp only at hbn hsn hkb hks hsn' hks'
    have hbg : ¬ IsGApp S b := hC _ he
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hadd (args := [s, s']) hacc hnd honce (by simp [hadar])
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨hsn, .inl hks⟩
        · exact ⟨hsn', .inl hks'⟩)
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    obtain ⟨blk₁'', t₁'', he₁'', -, honce₁', hKU₁⟩ := M.ext_toKU hacc he₁' honce₁ (hk₁.mono hle₁.2)
    have hz : ∀ {acc'} {L' : List (Sig.GTerm × Sig.GTerm)}, (∀ e ∈ L', e ∈ L ∨ e.1 = b) →
        gweightX S acc' L' = 0 ∧ gweightO S acc' L' = 0 := fun h =>
      ⟨gweightX_zero fun e he => (h e he).elim (hC e) (· ▸ hbg),
        gweightO_zero fun e he => (h e he).elim (hC e) (· ▸ hbg)⟩
    have hlL : L.length = R.length + 2 := by
      rw [hp.length_eq]
      simp
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
      (L' := (b, registry.theory.normTerm (.func S.add [s, s'])) :: R)
      (by
        obtain ⟨h1, h2⟩ := hz (acc' := acc ++ (blk₁' ++ blk₁''))
          (L' := (b, registry.theory.normTerm (.func S.add [s, s'])) :: R)
          fun e he => (List.mem_cons.mp he).elim (fun h => .inr (h ▸ rfl)) fun h => .inl (hRL e h)
        obtain ⟨h3, h4⟩ := hz (acc' := acc) (L' := L) fun e he => .inl he
        rw [h1, h2, h3, h4, List.length_cons]
        omega)
      (he₁''.steps hacc) he₁''.criterion honce₁'
      (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hbn, hidem _, hkb.mono he₁''.le.2, hKU₁⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL y (hRL y hy)
          exact ⟨h1, h2, h3.mono he₁''.le.2, he₁''.le.2 h4⟩)
    refine ⟨blk₁' ++ blk₁'' ++ blk₂, t₂, he₁''.trans he₂, ?_⟩
    rwa [hmod.powVal_eq (normal_cons hbn (hidem _) hRn)
      (normal_cons hbn hsn (normal_cons hbn hsn' hRn)) (by
        rw [gsum_cons, gsum_cons, gsum_cons, hmod.den_add hsn hsn', add_smul, add_assoc])] at hk₂
  push Not at hF
  -- powers of distinct bases: the comb of their factors
  have hnd₁ := nodup_fst hF
  obtain ⟨Ls, -, hLsF, hLsnd, hLs⟩ := hmod.isGrp (powVal_normal registry.theory S L)
  have hgL : gden S (powVal registry.theory S L) =
      ((L.map fun e => mkF S.exp S.one e.1 e.2).map (fden S)).sum := by
    rw [hmod.gden_powVal L hLn, List.map_map]
    unfold gsum
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    rw [FullCarrier.gden_base (hC e he) (hA e he).1, fden_mkF (fun h => hC e he (.inl h)),
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have hFb : (L.map fun e => mkF S.exp S.one e.1 e.2).map (fbase S.exp) = L.map Prod.fst := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => fbase_mkF (fun h => hC e he (.inl h))
  have hmem : ∀ f ∈ Ls, f ∈ L.map fun e => mkF S.exp S.one e.1 e.2 := by
    intro f hf
    have hff := hLsF f hf
    have hsum : (Ls.map (fden S)).sum =
        ((L.map fun e => mkF S.exp S.one e.1 e.2).map (fden S)).sum := by
      rw [← gden_encode hLsF, ← hLs, hgL]
    have h1 := sum_apply_mem hLsnd hf
    rw [hsum] at h1
    by_cases hB' : fbase S.exp f ∈ (L.map fun e => mkF S.exp S.one e.1 e.2).map (fbase S.exp)
    · obtain ⟨m, hm, hmf⟩ := List.mem_map.mp hB'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hx : ¬ Spine.IsApp S.exp e.1 := fun h => hC e he (.inl h)
      rw [← hmf, sum_apply_mem (by rw [hFb]; exact hnd₁) hm, fexp_mkF hx] at h1
      rw [fbase_mkF hx] at hmf
      have hp : e.2 = fexp S.exp S.one f :=
        ExpRing.den_injective (hmod.isPoly (hLn e he).2) hff.poly h1
      rw [hff.eq, ← hmf, ← hp]
      exact hm
    · rw [sum_apply_not hB'] at h1
      exact absurd h1.symm hff.den_ne_zero
  by_cases hLs0 : Ls = []
  · -- the product is `DH-neutral`
    obtain ⟨blk, t', he, hk⟩ := C.constCloses hmod hring hgrp hacc hnd (g := S.neutral) (.inr rfl)
    refine ⟨blk, t', he, ?_⟩
    rw [hLs, hLs0]
    exact .inl hk
  obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.knowAll (t := t) hnd (L.map fun e => mkF S.exp S.one e.1 e.2) (by
    intro x hx blk t₁ he₁
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hbn, hsn, hkb, hks⟩ := hL e he
    by_cases hs1 : e.2 = .func S.one []
    · refine ⟨[], t₁, M.refl he₁.criterion t₁, ?_⟩
      unfold mkF
      rw [ite_eq_left hs1]
      exact hkb.mono he₁.le.2
    · have hn := hmod.normTerm_exp_base hbn hsn (fun h => hC e he (.inr h))
        (fun h => hC e he (.inl h)) (hA e he).1 (hA e he).2 hs1
      obtain ⟨blk', t', he', hk'⟩ := Mode.closes_of_normal (M := M) (args := [e.1, e.2])
         (he₁.steps hacc) he₁.criterion hexp (by simp [hxar])
        (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨hbn, hkb.mono he₁.le.2⟩
          · exact ⟨hsn, .inl (he₁.le.2 hks)⟩)
        (normalApp_of_normal hn)
      refine ⟨blk', t', he', ?_⟩
      unfold mkF
      rw [ite_eq_right hs1]
      rwa [hn] at hk')
  have hnorm : registry.theory.normTerm (encode S.gmult S.neutral Ls) =
      encode S.gmult S.neutral Ls := by
    rw [← hLs]
    exact powVal_normal _ _ _
  obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.combClosesAt hgmT hgar (he₁.steps hacc) he₁.criterion Ls hLs0
    hnorm (fun x hx => hk₁ x (hmem x hx))
  refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, ?_⟩
  rw [hLs]
  exact hk₂

include hmod hring hgrp in
/-- **The closure at `gmult`**, given the closure at `add` and its base: the product of the two
arguments with exponent `one`. -/
theorem gmultCloses {M : Mode registry C.tests} (hadd : AddCloses registry C M)
    (hbase : GmultBaseM registry C M) : ClosesAt registry C M S.gmult := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨-, -, hgar⟩ := arities_exp S
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hgar)
  obtain ⟨ha, hka⟩ := hargs a (by simp)
  obtain ⟨hb, hkb⟩ := hargs b (by simp)
  have hone := hmod.normTerm_one
  obtain ⟨blk₀, t₀, he₀, hk₀⟩ := C.constCloses hmod hring hgrp hacc hnd (g := S.one) (.inl rfl)
  obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
  obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.prodPowCloses hmod hring hgrp hadd hbase _ _
    (L := [(a, .func S.one []), (b, .func S.one [])]) rfl rfl (he₀'.steps hacc) he₀'.criterion
    honce₀
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨ha, hone, hka.mono he₀'.le.2, hle₀.2 hk₀⟩
      · exact ⟨hb, hone, hkb.mono he₀'.le.2, hle₀.2 hk₀⟩)
  refine ⟨blk₀' ++ blk₁, t₁, he₀'.trans he₁, ?_⟩
  rwa [hmod.powVal_eq_of (normal_cons ha hone (normal_cons hb hone fun _ h => absurd h
      List.not_mem_nil)) (registry.theory.normTerm_idempotent _) (by
    rw [gsum_cons, gsum_cons, hmod.gden_gmult ha hb, den_one', one_smul, one_smul]
    simp [gsum])] at hk₁

include hmod hring hgrp in
/-- **The core at `gmult`**, given the closure at `add` and its base. -/
theorem closureCoreSwapAt_gmult (hadd : AddCloses registry C (Mode.plain C.normal rfl))
    (hbase : GmultBase registry C) :
    ClosureCoreSwapAt registry C.tests (· = S.gmult) := by
  intro acc g args hg
  subst hg
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc)
    (g := S.gmult) (args := args)
    (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
      args.length = Sig.funArity S.gmult ∧
      ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
    (fun _ hacc ⟨hnd, honce, hlen, hargs⟩ =>
      C.gmultCloses hmod hring hgrp hadd (C.gmultBaseM_plain hbase) hacc hnd honce hlen hargs)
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
  have hgmC : ClosesAt registry C (Mode.plain C.normal rfl) S.gmult := C.closesAt_of_core hgrp.2.2 hgm
  have haddC : AddCloses registry C (Mode.plain C.normal rfl) := C.addCloses_of_core hsyms hadd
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

include hmod hring hgrp in
/-- **The core at every symbol**, from the core at `add`, the closure at `gmult`'s base and the
cores at the symbols outside the module. -/
theorem closureCoreSwap_of_add_gmultBase
    (hadd : ClosureCoreSwapAt registry C.tests (· = S.add)) (hbase : GmultBase registry C)
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => ¬ ModSym S g) :
    ClosureCoreSwap registry C.tests := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  exact C.closureCoreSwap_of_add_gmult hmod hring hgrp hadd
    (C.closureCoreSwapAt_gmult hmod hring hgrp (C.addCloses_of_core hsyms hadd) hbase) h₁

include hmod hring hgrp in
/-- **The criteria are a sound optimization, modulo the core at `add`, the closure at `gmult`'s
base, Gap 1's core at the symbols outside the module, and what is left of Gap 2's core.** -/
theorem holds_iff_gmult (heads : List (TransparentHead registry))
    (hadd : ClosureCoreSwapAt registry C.tests (· = S.add)) (hbase : GmultBase registry C)
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => ¬ ModSym S g)
    (h₂ : OrderCoreRest registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl
            (C.closureCoreSwap_of_add_gmultBase hmod hring hgrp hadd hbase h₁)))
        (orderGap_of_core C.normal rfl
          (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
            C.normal.inT g = true ∧ 0 < Sig.funArity g))
          (fun _ hg _ t keys => admits_one_comm hg t keys)
          (orderCore_of_rest C.normal rfl h₂)) h₃) :=
  C.holds_iff _ _ h₃ hb

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
