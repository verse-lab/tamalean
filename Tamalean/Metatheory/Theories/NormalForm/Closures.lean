module

public import Tamalean.Metatheory.Theories.NormalForm.ModeKept
public import Tamalean.Metatheory.Theories.NormalForm.OrderRest

/-!
# The criteria from a closure at each symbol, stated once for both modes

What a theory proves for its criteria under Tamarin's normal-form tests is a closure at each of
its symbols with arguments, under a mode (`Mode.ClosesAt`): from a run that keeps the mode and
derives nothing twice, a block under the mode makes the normal form of the symbol applied to known
normal arguments known.  Stated for any mode, it holds under normal deduction (`Mode.plain`) and
under what the first pass keeps (`Requirements.kept`), and the rest is generic:

* the core of the closure of normal deduction, from the closures under `Mode.plain`
  (`Requirements.closureCoreSwap_of_closes`); at a constant that is its own normal form there is
  nothing to close, and none at a symbol off the layer;
* what is left of the core of deconstruction before construction, from the closures under
  `Requirements.kept`: the closure at the step's symbol on its arguments, then `KU` of the
  conclusion (`Requirements.orderCoreRest_of_closes`);
* the criteria and their soundness (`Requirements.closuresCriteria`, `holds_iff_closures`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The closure at `g` under the mode `M`**, on every run that keeps it and derives nothing
twice. -/
def Mode.ClosesAt {D : TheoryDeduction Sig} (M : Mode registry D) (g : Sig.FunSym) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {args : List Sig.GTerm},
    GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
    args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    M.Closes acc t g args

namespace Requirements

variable {singles : List Sig.FunSym} (C : Requirements registry singles)
  (heads : List (TransparentHead registry))

/-- **No core at a symbol off the layer.** -/
theorem closureCoreSwapAt_outside {P : Sig.FunSym → Prop}
    (hP : ∀ g, P g → C.normal.inT g = false) : ClosureCoreSwapAt registry C.tests P := by
  intro acc g args hg
  refine ⟨[], fun _ _ _ hgT _ _ _ _ _ _ => ?_⟩
  have h := hP g hg
  simp only [deduction] at hgT
  rw [h] at hgT
  cases hgT

/-- **No core at a constant that is its own normal form**: its application is normal. -/
theorem closureCoreSwapAt_const {P : Sig.FunSym → Prop}
    (hP : ∀ g, P g → Sig.funArity g = 0 ∧ registry.theory.normTerm (.func g []) = .func g []) :
    ClosureCoreSwapAt registry C.tests P := by
  intro acc g args hg
  obtain ⟨h0, hn⟩ := hP g hg
  refine ⟨[], fun _ _ _ _ hlen _ _ hN _ _ => ?_⟩
  obtain rfl := List.length_eq_zero_iff.mp (hlen.trans h0)
  exact absurd (normalApp_of_normal hn) (by simpa [deduction] using hN)

/-- **The core of the closure of normal deduction, from the closures under normal deduction** at
the symbols with arguments, where the constants of the layer are their own normal forms. -/
theorem closureCoreSwap_of_closes
    (hcl : ∀ g, C.normal.inT g = true → 0 < Sig.funArity g →
      (Mode.plain (D := C.tests) C.normal rfl).ClosesAt g)
    (hconst : ∀ g, C.normal.inT g = true → Sig.funArity g = 0 →
      registry.theory.normTerm (.func g []) = .func g []) :
    ClosureCoreSwap registry C.tests := by
  intro acc g args _
  by_cases hg : C.normal.inT g = true
  swap
  · exact C.closureCoreSwapAt_outside (P := (· = g)) (fun _ h => by
      subst h; simpa using hg) acc g args rfl
  by_cases h0 : Sig.funArity g = 0
  · exact C.closureCoreSwapAt_const (P := (· = g)) (fun _ h => by
      subst h; exact ⟨h0, hconst _ hg h0⟩) acc g args rfl
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc)
    (g := g) (args := args)
    (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
      args.length = Sig.funArity g ∧
      ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
    (fun _ hacc ⟨hnd, honce, hlen, hargs⟩ =>
      hcl g hg (Nat.pos_of_ne_zero h0) hacc hnd honce hlen hargs)
  exact ⟨blk, fun hacc hnd honce _ hlen hargs _ _ _ _ => hb _ hacc ⟨hnd, honce, hlen, hargs⟩⟩

/-- **What is left of the core of deconstruction before construction, from the closures under
what the first pass keeps**: the closure at the step's symbol on its arguments, then `KU` of the
conclusion. -/
theorem orderCoreRest_of_closes
    (hcl : ∀ fresh (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests) g,
      C.normal.inT g = true → 0 < Sig.funArity g → (C.kept heads fresh hF).ClosesAt g) :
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
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hcl fresh hFF g hg (by omega) hacc hk honce hlen hargs
      obtain ⟨blk₂, t₂, he₂, hKU, -⟩ := Mode.toKU _ (he₁.steps hacc) he₁.criterion hk₁
      refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, fun g' i' hi' hr' => ?_⟩
      obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hr.symm.trans hr')
      rw [hu]
      exact hKU)
  refine ⟨blk, fun hF hacc hk honce _ hg hi hrule _ hkeys hprem _ _ _ => ?_⟩
  obtain ⟨t', he, hKU⟩ := hb _ hacc ⟨hk, honce, _, _, hg, hi, hrule, hkeys, hprem⟩
  exact ⟨t', he, hKU _ _ hi hrule⟩

/-- **The closures a theory proves**: at each of its symbols with arguments, under normal
deduction and under what the first pass keeps, and its constants their own normal forms. -/
structure Closures where
  plain : ∀ g, C.normal.inT g = true → 0 < Sig.funArity g → (Mode.plain (D := C.tests) C.normal rfl).ClosesAt g
  kept : ∀ fresh (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests) g,
    C.normal.inT g = true → 0 < Sig.funArity g → (C.kept heads fresh hF).ClosesAt g
  const : ∀ g, C.normal.inT g = true → Sig.funArity g = 0 →
    registry.theory.normTerm (.func g []) = .func g []

variable {C heads}

theorem Closures.closureGap (h : C.Closures heads) : ClosureGap registry C.tests :=
  closureGap_of_core C.normal rfl
    (closureCore_of_swap C.normal rfl (C.closureCoreSwap_of_closes h.plain h.const))

theorem Closures.orderGap (h : C.Closures heads) : OrderGap registry C.tests heads :=
  orderGap_of_core C.normal rfl
    (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
      C.normal.inT g = true ∧ 0 < Sig.funArity g))
    (fun _ hg _ t keys => admits_one_comm hg t keys)
    (orderCore_of_rest C.normal rfl (C.orderCoreRest_of_closes heads h.kept))

variable (C heads)

/-- **The criteria from the closures.** -/
def closuresCriteria (h : C.Closures heads) (h₃ : registry.theory.ConstructionLaws) :
    RedundancyCriteria registry :=
  C.criteria h.closureGap h.orderGap h₃

/-- The checker's evidence for them. -/
@[instance_reducible]
def closuresEvidence (h : C.Closures heads) (h₃ : registry.theory.ConstructionLaws)
    (hm : MergeFacts registry) :
    Refutation.Checker.ReductionEvidence (C.closuresCriteria heads h h₃) :=
  C.evidenceWith heads hm _ _ h₃

theorem closuresEvidence_sound (h : C.Closures heads) (h₃ : registry.theory.ConstructionLaws)
    (hm : MergeFacts registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (C.closuresCriteria heads h h₃) (C.closuresEvidence heads h h₃ hm) :=
  C.evidenceWith_sound heads hm _ _ h₃

/-- **The criteria from the closures are a sound optimization**: a bridgeable formula holds on
every trace exactly when it holds on the traces they keep. -/
theorem holds_iff_closures (h : C.Closures heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry (C.closuresCriteria heads h h₃) :=
  C.holds_iff _ _ h₃ hb

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
