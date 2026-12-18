module

public import Tamalean.Metatheory.Theories.DHModule.ClosureAdd

/-!
# Gap 2's core where the conclusion has no fresh name

With fresh names (`fresh`), a deconstruction whose conclusion has no fresh name may not be taken
as it is (`OrderUsable`).  Its conclusion is built from public names instead
(`DeductionOrder.Grows.ofConstruction`): the arguments are terms of a reachable state, so
constructible, and the carrier's construction laws keep the application's normal form
constructible.  What is left of `OrderCore` (`OrderCoreRest`) asks, with `fresh`, a conclusion
with a fresh name (`orderCore_of_rest`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

section Rest

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)
  (heads : List (TransparentHead registry))

/-- **What is left of Gap 2's core**: `OrderCore` for a deconstruction whose conclusion has a
fresh name, with `fresh`. -/
def OrderCoreRest : Prop :=
  ∀ (fresh : Bool) (acc : GDetailedTrace Sig) (st : GStep Sig),
    ∃ blk : GDetailedTrace Sig, ∀ {t : GState Sig} {g : Sig.FunSym} {i : Nat},
      (fresh = true → DeductionOrder.FreshFacts registry D) →
      GSteps registry initialState acc t → DeductionOrder.Kept registry D heads fresh acc →
      DerivedOnce acc → st.theory = registry.theory → D.inT g = true → i < Sig.funArity g →
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
      (∀ k < Sig.funArity g, k ≠ i →
        GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
      Known t (registry.theory.normTerm (st.valuation ⟨i⟩)) →
      ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
      ¬ OrderUsable registry D fresh acc st g i →
      (fresh = true →
        (registry.theory.normTerm (.func g (constructionArgs st.valuation g))).freshFree =
          false) →
      ∃ t', DeductionOrder.GrowsBy registry D heads true fresh acc t blk t' ∧
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent

variable {registry D heads}

/-- The blocks: with `fresh`, the construction of a conclusion without a fresh name from public
names; otherwise the rest's. -/
noncomputable def freshOrderBlock (hrest : OrderCoreRest registry D heads) (fresh : Bool)
    (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  open Classical in
  if h : fresh = true ∧ ∃ gi : Sig.FunSym × Nat, gi.2 < Sig.funArity gi.1 ∧
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig gi.1 gi.2 ∧
      (registry.theory.normTerm (.func gi.1 (constructionArgs st.valuation gi.1))).freshFree =
        true then
    constructKU registry
      (registry.theory.normTerm (.func h.2.choose.1 (constructionArgs st.valuation h.2.choose.1)))
  else (hrest fresh acc st).choose

/-- **Gap 2's core from what is left of it**: a conclusion without a fresh name is built from
public names. -/
theorem orderCore_of_rest (hn : NormalConstruction.Requirements registry) (hD : D.inT = hn.inT)
    (hrest : OrderCoreRest registry D heads) : OrderCore registry D heads := by
  intro fresh acc st
  refine ⟨freshOrderBlock hrest fresh acc st, ?_⟩
  intro t g i hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk hU
  have hidem := registry.theory.normTerm_idempotent
  unfold freshOrderBlock
  by_cases hff : fresh = true ∧
      (registry.theory.normTerm (.func g (constructionArgs st.valuation g))).freshFree = true
  · have hex : fresh = true ∧ ∃ gi : Sig.FunSym × Nat, gi.2 < Sig.funArity gi.1 ∧
        st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig gi.1 gi.2 ∧
        (registry.theory.normTerm (.func gi.1 (constructionArgs st.valuation gi.1))).freshFree =
          true :=
      ⟨hff.1, (g, i), hi, hrule, hff.2⟩
    rw [dite_eq_left hex]
    -- the construction of the conclusion, at the step's symbol
    have key : ∀ g' : Sig.FunSym, g' = g → ∃ t', DeductionOrder.GrowsBy registry D heads true
        fresh acc t (constructKU registry
          (registry.theory.normTerm (.func g' (constructionArgs st.valuation g')))) t' ∧
        GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
          t'.persistent := by
      rintro g' rfl
      have hFf := hF hff.1
      set args' := (constructionArgs st.valuation g').map registry.theory.normTerm with hargs'
      have hu : registry.theory.normTerm (.func g' (constructionArgs st.valuation g')) =
          registry.theory.normTerm (.func g' args') :=
        registry.theory.normFunc_congr g' _ _
          (by simp [hargs', List.map_map, Function.comp_def, hidem])
      -- the arguments are terms of the state, so constructible
      have hc : (GTerm.func g' args').Constructible := by
        refine GTerm.constructible_func (hn.not_destructor (hD ▸ hg))
          (by simp [hargs', constructionArgs]) ?_
        intro a ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        simp only [constructionArgs, List.mem_map, List.mem_range] at hb
        obtain ⟨k, hk', rfl⟩ := hb
        by_cases hki : k = i
        · subst hki
          rcases hprem with h | h
          · exact hFf.reachable hacc _ (GState.mem_def.mpr (.inr h)) _ (by simp [GFact.terms])
          · exact hFf.reachable hacc _ (GState.mem_def.mpr (.inr h)) _ (by simp [GFact.terms])
        · exact hFf.reachable hacc _ (GState.mem_def.mpr (.inr (hkeys k hk' hki))) _
            (by simp [GFact.terms])
      have hcu : (registry.theory.normTerm (.func g' args')).Constructible :=
        hFf.laws.constructible _ hc.1 hc.2
      have hff' := hff.2
      rw [hu] at hff' ⊢
      obtain ⟨t', gr, hKU⟩ := DeductionOrder.Grows.ofConstruction hFf hk (hidem _) hff' hcu
      exact ⟨t', gr.toBy true, hKU⟩
    exact key _ (kdTheoryRule_inj hex.2.choose_spec.1
      (hex.2.choose_spec.2.1.symm.trans hrule)).1
  · have hex : ¬ (fresh = true ∧ ∃ gi : Sig.FunSym × Nat, gi.2 < Sig.funArity gi.1 ∧
        st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig gi.1 gi.2 ∧
        (registry.theory.normTerm (.func gi.1 (constructionArgs st.valuation gi.1))).freshFree =
          true) := by
      rintro ⟨hf, ⟨g', i'⟩, hi', hrule', hff'⟩
      obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi' (hrule'.symm.trans hrule)
      exact hff ⟨hf, hff'⟩
    rw [dite_eq_right hex]
    exact (hrest fresh acc st).choose_spec hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk
      hU (fun hf => by
        cases h : (registry.theory.normTerm (.func g (constructionArgs st.valuation g))).freshFree
        · rfl
        · exact absurd ⟨hf, h⟩ hff)

end Rest

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (hmod : ModuleCarrier registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)

include hmod hsyms in
/-- **The criteria are a sound optimization, modulo what is left**: the base at `add`, Gap 1's
core at the symbols other than `add`, `neg` and `zero`, and what is left of Gap 2's core. -/
theorem holds_iff_rest (heads : List (TransparentHead registry))
    (hbase : AddBase registry C.tests S)
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => g ≠ S.add ∧ g ≠ S.neg ∧ g ≠ S.zero)
    (h₂ : OrderCoreRest registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl (C.closureCoreSwap_of_base hmod hsyms hbase h₁)))
        (orderGap_of_core C.normal rfl
          (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
            C.normal.inT g = true ∧ 0 < Sig.funArity g))
          (fun _ hg _ t keys => admits_one_comm hg t keys)
          (orderCore_of_rest C.normal rfl h₂)) h₃) :=
  C.holds_iff _ _ h₃ hb

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
