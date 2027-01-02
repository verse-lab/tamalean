module

public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
public import Tamalean.Metatheory.Theories.NormalForm.Closures
public import Tamalean.Metatheory.Theories.TheoryCriteria

/-!
# The criteria over the module from its closures

The closure at each of the module's symbols with arguments is proved once for any mode
(`DeductionLocal.closesAt`), and its constants are their own normal forms, so the module has the
closures the generic criteria take (`NormalForm.Local.Closures`), for every run's tests that
agree with its own at its eight symbols and land off its layer elsewhere.  They give its closures
in local form (`DeductionLocal.localClosure`, `DeductionLocal.localOrderClosure`), which compose
with other theories'.  Under what the first pass keeps, a premise known only as `KU` is one known
term among others, and one known as `KD` from a `d_g_0` is replaced by its parts (`parts`,
`mparts`, `eparts`).  For a theory whose symbols are the module's,
`DeductionRequirements.holds_iff_module` is soundness with no gap left.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The module's eight symbols. -/
def modSymbols (S : Symbols Sig.toGTermSignature) : List Sig.FunSym :=
  [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult]

omit [Destructors Sig.toGTermSignature] in
/-- They are the symbols of `ModSym`. -/
theorem mem_modSymbols {S : Symbols Sig.toGTermSignature} {g : Sig.FunSym} :
    g ∈ modSymbols S ↔ ModSym S g := by
  simp [modSymbols, ModSym, RingSym, or_assoc]

namespace DeductionLocal

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionLocal registry S)

variable (hmod : FullCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.inT f = true)
  (hgrp : C.inT S.exp = true ∧ C.inT S.neutral = true ∧ C.inT S.gmult = true)

include hmod hring hgrp in
/-- **The closure at a symbol of the module with arguments**, under a mode. -/
theorem closesAt {D : TheoryDeduction Sig} {M : Mode registry D C.tests} {g : Sig.FunSym}
    (hg : ModSym S g)
    (hpos : 0 < Sig.funArity g) : M.ClosesAt g := by
  have hsyms : C.inT S.add = true ∧ C.inT S.neg = true ∧ C.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  have hadd : M.ClosesAt S.add := C.addCloses hmod.toRing.toModule.group hsyms (notFollows_group S)
  have hgm : M.ClosesAt S.gmult := C.gmultCloses hmod hring hgrp hadd
  obtain ⟨-, -, hzer⟩ := DeductionRequirements.arities S
  obtain ⟨hxar, hnar, -⟩ := DeductionRequirements.arities_exp S
  obtain ⟨-, honear⟩ := DeductionRequirements.arities_mult S
  intro acc t args hacc hnd honce hlen hargs
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
  · exact hadd hacc hnd honce hlen hargs
  · exact C.negClosesAt hmod.toRing.toModule.group hsyms (notFollows_group S) hadd hacc hnd honce
      hlen hargs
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
/-- **The closures at the module's symbols**, under any mode, for a theory whose symbols are the
module's. -/
theorem closures (hsymsT : ∀ g, C.inT g = true → ModSym S g) : C.Closures where
  closes _ hg hpos _ _ := C.closesAt hmod hring hgrp (hsymsT _ hg) hpos
  const g hg h0 := by
    obtain ⟨har, hnar, hzar⟩ := DeductionRequirements.arities S
    obtain ⟨hxar, hneu, hgar⟩ := DeductionRequirements.arities_exp S
    obtain ⟨hmar, honear⟩ := DeductionRequirements.arities_mult S
    rcases hsymsT g hg with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> try omega
    · exact hmod.toRing.toModule.group.normTerm_zero
    · exact hmod.normTerm_one
    · exact hmod.normTerm_neutral

variable {C} in
include hmod in
/-- The closures, where the theory's symbols are the module's eight. -/
theorem closures_of (hsyms : ∀ g, C.inT g = true ↔ ModSym S g) : C.Closures :=
  C.closures hmod (fun f hf => (hsyms f).2 (.inl hf))
    ⟨(hsyms _).2 (.inr (.inl rfl)), (hsyms _).2 (.inr (.inr (.inl rfl))),
      (hsyms _).2 (.inr (.inr (.inr rfl)))⟩ fun g hg => (hsyms g).1 hg

/-- The pairs that do not follow are of the module's symbols. -/
theorem notFollowsIn (hsyms : ∀ g, C.inT g = true ↔ ModSym S g) : C.tests.NotFollowsIn := by
  intro p hp
  suffices h : ModSym S p.1 ∧ ModSym S p.2 from ⟨(hsyms _).2 h.1, (hsyms _).2 h.2⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h1, h2⟩ := TheoryDeduction.mem_notItself.mp hp
    rw [h2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h <;> rw [h] <;> simp [ModSym, RingSym]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [ModSym, RingSym]

/-- **Additive Diffie–Hellman's closure of normal deduction, locally**: at a registry whose
carrier computes the module and whose theory's symbols are the module's eight, with normal
construction's check at them.  It composes with other theories' (`LocalClosure.union`). -/
def localClosure (hsyms : ∀ g, C.inT g = true ↔ ModSym S g) : LocalClosure registry C.tests :=
  (closures_of hmod hsyms).localClosure

/-- **Additive Diffie–Hellman's closure of deconstruction before construction, locally**, under
the same hypotheses. -/
def localOrderClosure (heads : List (TransparentHead registry))
    (hsyms : ∀ g, C.inT g = true ↔ ModSym S g) : LocalOrderClosure registry C.tests heads :=
  (closures_of hmod hsyms).localOrderClosure heads

end DeductionLocal

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)

variable (hmod : FullCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.normal.inT f = true)
  (hgrp : C.normal.inT S.exp = true ∧ C.normal.inT S.neutral = true ∧
    C.normal.inT S.gmult = true)

/-- **The criteria over the module** for a theory whose symbols are the module's, with no gap
left: the generic criteria from the module's closures. -/
def moduleCriteria (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g)
    (h₃ : FreshNames.Construction registry) : RedundancyCriteria registry :=
  C.closuresCriteria heads (DeductionLocal.closures C.toLocal hmod hring hgrp hsymsT) h₃

/-- **The criteria are a sound optimization** for a theory whose symbols are the module's. -/
theorem holds_iff_module (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g)
    (h₃ : FreshNames.Construction registry) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔
      φ.HoldsNonRedundant registry (C.moduleCriteria hmod hring hgrp heads hsymsT h₃) :=
  C.holds_iff_closures heads _ h₃ hb

/-- **The theory's symbols are the module's**, decided by the kernel at a model. -/
def symbolsOkB : Bool :=
  Sig.funSymbols.all fun g => C.normal.inT g == decide (g ∈ modSymbols S)

theorem inT_iff (h : C.symbolsOkB = true) (g : Sig.FunSym) :
    C.normal.inT g = true ↔ ModSym S g := by
  have hg := List.all_eq_true.mp (show Sig.funSymbols.all _ = true from h) g
    (GTermSignature.funSymbols_complete _ g)
  rw [beq_iff_eq] at hg
  rw [hg, decide_eq_true_iff, mem_modSymbols]

/-- **Deconstruction before construction's requirements** at a model whose theory's symbols are
the module's, which the kernel decides (`symbolsOkB`), from the module's closures. -/
def orderOfCheck (heads : List (TransparentHead registry)) (h : C.symbolsOkB = true) :
    DeductionOrder.Requirements registry heads :=
  let cl := DeductionLocal.closures_of (C := C.toLocal) hmod (C.inT_iff h)
  C.order heads (C.theoryClosureOf cl) (C.orderClosureOf heads cl)

/-- **The criteria the module enables** there, with fresh names' evidence `h₃`. -/
def enabledOfCheck (heads : List (TransparentHead registry)) (h : C.symbolsOkB = true)
    (h₃ : FreshNames.Construction registry) : Enabled registry heads :=
  ⟨C.orderOfCheck hmod heads h, C.fresh h₃⟩

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
