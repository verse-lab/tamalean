module

public import Tamalean.Metatheory.Theories.NormalForm.ModeKept
public import Tamalean.Metatheory.Theories.NormalForm.OrderRest

/-!
# The criteria from a closure at each symbol, stated once for any mode

What a theory proves for its criteria is a closure at each of its symbols with arguments, under any
mode whose theory's tests are its own (`Local.Closures`, `Mode.ClosesAt`): from a run that keeps the
mode and derives nothing twice, a block under the mode makes the normal form of the symbol applied
to known normal arguments known.  The rest is generic:

* the theory's closures in local form, which compose with other theories': of normal deduction, by
  the closure at the symbol under `Mode.plain` (`Local.Closures.localClosure`); of deconstruction
  before construction, by the closure at the step's symbol under `Mode.kept`, then `KU` of the
  conclusion (`Local.Closures.localOrderClosure`);
* for a theory whose symbols are the model's, the criteria and their soundness
  (`Requirements.closuresCriteria`, `holds_iff_closures`), through `LocalClosure.toClosure` and
  `LocalOrderClosure.toOrderClosure`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

namespace Requirements

variable {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)

/-- **No core at a symbol off the layer.** -/
theorem closureCoreSwapAt_outside {P : Sig.FunSym → Prop}
    (hP : ∀ g, P g → C.normal.inT g = false) : ClosureCoreSwapAt registry C.tests P := by
  intro acc g args hg
  refine ⟨[], fun _ _ _ hgT _ _ _ _ _ _ => ?_⟩
  have h := hP g hg
  simp only [deduction] at hgT
  rw [h] at hgT
  cases hgT

end Requirements

namespace Local

variable {nf : List (Sig.FunSym × Sig.FunSym)} (C : Local registry nf)
  (heads : List (TransparentHead registry))

/-- **The closures a theory proves**: at each of its symbols with arguments, under any mode whose
theory's tests are its own; and its constants their own normal forms. -/
structure Closures : Prop where
  closes : ∀ g, C.inT g = true → 0 < Sig.funArity g → ∀ {D : TheoryDeduction Sig}
    (M : Mode registry D C.tests), M.ClosesAt g
  const : ∀ g, C.inT g = true → Sig.funArity g = 0 →
    registry.theory.normTerm (.func g []) = .func g []

variable {C}

/-- **The closure of normal deduction, locally**: the closure at the symbol, or, at a constant,
its construction. -/
def Closures.localClosure (h : C.Closures) : LocalClosure registry C.tests where
  exists_block {D} hA hL := by
    have hcl : ∀ g, C.inT g = true → (Mode.plain C.ok C.split hA hL).ClosesAt g := by
      intro g hg
      by_cases h0 : Sig.funArity g = 0
      · intro hacc hnd _ hlen hargs
        obtain rfl := List.length_eq_zero_iff.mp (hlen.trans h0)
        exact Mode.closes_of_normal hacc hnd hg hlen hargs (normalApp_of_normal (h.const g hg h0))
      · exact h.closes g hg (Nat.pos_of_ne_zero h0) _
    have hb := fun acc g args => exists_block_gen (registry := registry) (acc := acc)
      (H := fun t => normalDeduction D acc ∧ DerivedOnce acc ∧ C.inT g = true ∧
        args.length = Sig.funArity g ∧
        ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
      (P := fun t blk t' => Extends registry D acc t blk t' ∧
        Known t' (registry.theory.normTerm (.func g args)))
      fun _ hacc ⟨hnd, honce, hg, hlen, hargs⟩ => hcl _ hg hacc hnd honce hlen hargs
    exact ⟨fun acc g args => (hb acc g args).choose, fun hacc hnd honce hg hlen hargs _ =>
      (hb _ _ _).choose_spec _ hacc ⟨hnd, honce, hg, hlen, hargs⟩⟩

/-- **The closure of deconstruction before construction, locally**: the closure at the step's
symbol on its arguments, under what the first pass keeps, then `KU` of the conclusion. -/
def Closures.localOrderClosure (h : C.Closures) : LocalOrderClosure registry C.tests heads where
  unfollowed := true
  unfollowed_of _ _ := rfl
  exists_block {D} hA hL hs harg := by
    have hidem := registry.theory.normTerm_idempotent
    have hb := fun fresh acc (st : GStep Sig) =>
      exists_block_gen (registry := registry) (acc := acc)
        (H := fun t => (fresh = true → DeductionOrder.FreshFacts registry D) ∧
          DeductionOrder.Kept registry D heads fresh acc ∧ DerivedOnce acc ∧
          ∃ g i, C.inT g = true ∧ i < Sig.funArity g ∧
            st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i ∧
            (∀ k < Sig.funArity g, k ≠ i →
              GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) ∧
            Known t (registry.theory.normTerm (st.valuation ⟨i⟩)))
        (P := fun t blk t' => DeductionOrder.GrowsBy registry D heads true fresh acc t blk t' ∧
          ∀ g i, i < Sig.funArity g → st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i →
            GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
              t'.persistent)
        fun t hacc ⟨hFF, hk, honce, g, i, hg, hi, hr, hkeys, hprem⟩ => by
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
          let M := Mode.kept C.ok C.split hA hL hs harg heads fresh hFF
          obtain ⟨blk₁, t₁, he₁, hk₁⟩ := h.closes g hg (by omega) M hacc hk honce hlen hargs
          obtain ⟨blk₂, t₂, he₂, hKU, -⟩ := M.toKU (he₁.steps hacc) he₁.criterion hk₁
          refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, fun g' i' hi' hr' => ?_⟩
          obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hr.symm.trans hr')
          rw [hu]
          exact hKU
    refine ⟨fun fresh acc st => (hb fresh acc st).choose, ?_⟩
    intro fresh acc t st g i hF hacc hk honce _ hg hi hrule _ hkeys hcase _
    obtain ⟨t', he, hKU⟩ := (hb fresh acc st).choose_spec _ hacc ⟨hF, hk, honce, g, i, hg, hi,
      hrule, hkeys, hcase.elim (fun h => .inl h.1) fun h => h.2.2⟩
    exact ⟨t', he, hKU g i hi hrule⟩

end Local

namespace Requirements

variable {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)
  (heads : List (TransparentHead registry))

/-- The closure of normal deduction, from the local one. -/
def theoryClosureOf (h : C.toLocal.Closures) : TheoryClosure registry C.tests :=
  h.localClosure.toClosure C.normal.roots.offLayer

/-- The closure of deconstruction before construction, from the local one. -/
def orderClosureOf (h : C.toLocal.Closures) :
    DeductionOrder.OrderClosure registry C.tests heads :=
  (h.localOrderClosure heads).toOrderClosure C.normal.roots.offLayer C.notFollowsOk
    fun _ hg => C.normal.not_argwise hg

/-- **The criteria from the closures.** -/
def closuresCriteria (h : C.toLocal.Closures) (h₃ : FreshNames.Construction registry) :
    RedundancyCriteria registry :=
  C.criteriaWith heads (C.theoryClosureOf h) (C.orderClosureOf heads h) h₃

/-- **The criteria from the closures are a sound optimization**: a bridgeable formula holds on
every trace exactly when it holds on the traces they keep. -/
theorem holds_iff_closures (h : C.toLocal.Closures) (h₃ : FreshNames.Construction registry)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry (C.closuresCriteria heads h h₃) :=
  RedundancyCriteria.holds_iff _ hb

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
