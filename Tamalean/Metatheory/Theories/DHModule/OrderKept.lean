module

public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
public import Tamalean.Metatheory.Theories.DHModule.ModeKept
public import Tamalean.Metatheory.Theories.DHModule.OrderFresh

/-!
# Gap 2's core from the closures under what the first pass keeps

What is left of Gap 2's core (`OrderCoreRest`) is a deconstruction `d_g_i` the run may not take
as it is: its `KD` premise is known only as `KU` (case (a)), or as `KD` from a `d_g_0` of the run
(case (b)).  The block asked for grows the run as the first pass keeps it and ends with `KU` of
the conclusion `g(σ)↓`.

The step's arguments are known, so the closure at `g` under `Mode.kept` gives a block that grows
the run and ends with the conclusion known, and `KU` of it follows (`Mode.toKU`)
(`DeductionRequirements.orderCoreRest_of_bases`).  Neither case needs more.  In case (a) the
premise is one known term among others.  In case (b) the closure finds the `d_g_0` that
concluded the premise and replaces the premise by its parts (`parts`, `mparts`, `eparts`).
Under `Mode.kept` a deconstruction concludes only a term the run has not as `KU`, and, with fresh
names, only one with a fresh name; one without is built from public names.

The closures under a mode rest on its bases (`DeductionRequirements.Bases`): `AddBase` and
`GmultBase` in the mode's form, and the cases where a deconstruction the closure takes may not
conclude under the mode, a negation (`AddBlockedM`) or a power (`GmultBlockedM`) the run already
has as `KU` or, with fresh names, one without a fresh name.  Normal deduction has neither.
`DeductionRequirements.holds_iff_bases` is soundness modulo `AddBase`, `GmultBase` and the bases
under `DeductionRequirements.kept`, for a theory whose symbols are the module's.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)

/-- **What the first pass keeps, as a mode**, for the module's requirements. -/
def kept (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests) : Mode registry C.tests :=
  Mode.kept C.normal rfl
    (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
      C.normal.inT g = true ∧ 0 < Sig.funArity g)) heads fresh hF

/-- **The bases of the closures under the mode `M`.** -/
structure Bases (M : Mode registry C.tests) : Prop where
  add : AddBaseM M S
  addBlocked : AddBlockedM M S
  gmult : GmultBaseM registry C M
  gmultBlocked : GmultBlockedM registry C M

variable (hmod : FullCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.normal.inT f = true)
  (hgrp : C.normal.inT S.exp = true ∧ C.normal.inT S.neutral = true ∧
    C.normal.inT S.gmult = true)

include hmod hring hgrp in
/-- **The closure at a symbol of the module with arguments**, under a mode, given the bases. -/
theorem closesAt_of_bases {M : Mode registry C.tests} (hB : C.Bases M) {g : Sig.FunSym}
    (hg : ModSym S g)
    (hpos : 0 < Sig.funArity g) : ClosesAt registry C M g := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  have hadd : AddCloses registry C M := fun hacc hnd honce hlen hargs =>
    C.addCloses hmod.toRing.toModule hsyms hB.add hB.addBlocked hacc hnd honce hlen hargs
  have hgm : ClosesAt registry C M S.gmult := C.gmultCloses hmod hring hgrp hadd hB.gmult hB.gmultBlocked
  obtain ⟨-, hneg, hzer⟩ := arities S
  obtain ⟨hxar, hnar, -⟩ := arities_exp S
  obtain ⟨-, honear⟩ := arities_mult S
  intro acc t args hacc hnd honce hlen hargs
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
  · exact hadd hacc hnd honce hlen hargs
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hneg)
    have ha := hargs a (by simp)
    exact C.negCloses hmod.toRing.toModule hsyms M hadd acc.length
      (by rw [List.take_length]; exact (known_iff hacc).mp ha.2) hacc hnd honce ha.1 ha.2
  · exact absurd hzer (by omega)
  · exact C.multCloses hmod.toRing hring hadd hacc hnd honce hlen hargs
  · exact absurd honear (by omega)
  · obtain ⟨b, e, rfl⟩ := List.length_eq_two.mp (hlen.trans hxar)
    obtain ⟨hb, hkb⟩ := hargs b (by simp)
    obtain ⟨he, hke⟩ := hargs e (by simp)
    exact C.expCloses hmod hring hgrp hadd hgm acc.length
      (by rw [List.take_length]; exact (known_iff hacc).mp hkb) hacc hnd honce hb he hkb hke
  · exact absurd hnar (by omega)
  · exact hgm hacc hnd honce hlen hargs

include hmod hring hgrp in
/-- **What is left of Gap 2's core, from the bases under what the first pass keeps**, for a
theory whose symbols are the module's: the closure at the step's symbol on its arguments, then
`KU` of the conclusion. -/
theorem orderCoreRest_of_bases (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g)
    (hbases : ∀ (fresh : Bool) (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests),
      C.Bases (C.kept heads fresh hF)) :
    OrderCoreRest registry C.tests heads := by
  have hidem := registry.theory.normTerm_idempotent
  intro fresh acc st
  by_cases hFF : fresh = true → DeductionOrder.FreshFacts registry C.tests
  swap
  · exact ⟨[], fun hF => absurd hF hFF⟩
  -- a block for the state the run ends in
  obtain ⟨blk, hb⟩ := exists_block_gen (registry := registry) (acc := acc)
    (H := fun t => (C.kept heads fresh hFF).Inv acc ∧ DerivedOnce acc ∧
      ∃ g i, C.tests.inT g = true ∧ i < Sig.funArity g ∧
        st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i ∧
        (∀ k < Sig.funArity g, k ≠ i →
          GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) ∧
        Known t (registry.theory.normTerm (st.valuation ⟨i⟩)))
    (P := fun t blk t' => (C.kept heads fresh hFF).Ext acc t blk t' ∧
      ∀ g i, i < Sig.funArity g → st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i →
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent)
    (fun t hacc ⟨hk, honce, g, i, hg, hi, hr, hkeys, hprem⟩ => by
      set args' := (constructionArgs st.valuation g).map registry.theory.normTerm with hargs'
      have hu : registry.theory.normTerm (.func g (constructionArgs st.valuation g)) =
          registry.theory.normTerm (.func g args') :=
        registry.theory.normFunc_congr g _ _
          (by simp [hargs', List.map_map, Function.comp_def, hidem])
      have hlen : args'.length = Sig.funArity g := by simp [hargs', constructionArgs]
      have hargs : ∀ a ∈ args', registry.theory.normTerm a = a ∧ Known t a := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        simp only [constructionArgs, List.mem_map, List.mem_range] at hb
        obtain ⟨k, hk', rfl⟩ := hb
        refine ⟨hidem _, ?_⟩
        by_cases hki : k = i
        · subst hki
          exact hprem
        · exact .inl (hkeys k hk' hki)
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.closesAt_of_bases hmod hring hgrp (hbases fresh hFF)
        (hsymsT g hg) (by omega) hacc hk honce hlen hargs
      obtain ⟨blk₂, t₂, he₂, hKU, -⟩ := Mode.toKU _ (he₁.steps hacc) he₁.criterion hk₁
      refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, fun g' i' hi' hr' => ?_⟩
      obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hr.symm.trans hr')
      rw [hu]
      exact hKU)
  refine ⟨blk, fun hF hacc hk honce _ hg hi hrule _ hkeys hprem _ _ _ => ?_⟩
  obtain ⟨t', he, hKU⟩ := hb _ hacc ⟨hk, honce, _, _, hg, hi, hrule, hkeys, hprem⟩
  exact ⟨t', he, hKU _ _ hi hrule⟩

include hmod hring hgrp in
/-- **The criteria are a sound optimization, modulo the bases**: `AddBase` and `GmultBase` under
normal deduction, and the bases under what the first pass keeps, for a theory whose symbols are
the module's. -/
theorem holds_iff_bases (heads : List (TransparentHead registry))
    (haddB : AddBase registry C.tests S) (hgmB : GmultBase registry C)
    (hkept : ∀ (fresh : Bool) (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests),
      C.Bases (C.kept heads fresh hF))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g)
    (h₃ : registry.theory.ConstructionLaws) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl
            (C.closureCoreSwap_of_add_gmultBase hmod hring hgrp
              (C.addCore_of_base hmod.toRing
                ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
                haddB)
              hgmB
              (C.closureCoreSwapAt_outside fun g hg => by
                cases h : C.normal.inT g
                · rfl
                · exact absurd (hsymsT g h) hg))))
        (orderGap_of_core C.normal rfl
          (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
            C.normal.inT g = true ∧ 0 < Sig.funArity g))
          (fun _ hg _ t keys => admits_one_comm hg t keys)
          (orderCore_of_rest C.normal rfl
            (C.orderCoreRest_of_bases hmod hring hgrp heads hsymsT hkept))) h₃) :=
  C.holds_iff _ _ h₃ hb

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
