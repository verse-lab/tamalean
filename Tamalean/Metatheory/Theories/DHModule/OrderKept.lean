module

public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
public import Tamalean.Metatheory.Theories.NormalForm.Closures
public import Tamalean.Metatheory.Theories.DHModule.OrderFresh

/-!
# The criteria over the module from its closures

The closure at each of the module's symbols with arguments is proved once for any mode
(`DeductionRequirements.closesAt`), and its constants are their own normal forms, so the module has
the closures the generic criteria take (`NormalForm.Requirements.Closures`).  Under what the first
pass keeps, both cases of Gap 2's core need no more: a premise known only as `KU` is one known
term among others, and one known as `KD` from a `d_g_0` is replaced by its parts (`parts`,
`mparts`, `eparts`).  `DeductionRequirements.holds_iff_module` is soundness, for a theory whose
symbols are the module's, with no gap left.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The module's eight symbols. -/
def modSymbols (S : Symbols Sig.toGTermSignature) : List Sig.FunSym :=
  [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult]

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)

variable (hmod : FullCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.normal.inT f = true)
  (hgrp : C.normal.inT S.exp = true ∧ C.normal.inT S.neutral = true ∧
    C.normal.inT S.gmult = true)

include hmod hring hgrp in
/-- **The closure at a symbol of the module with arguments**, under a mode. -/
theorem closesAt {M : Mode registry C.tests} {g : Sig.FunSym}
    (hg : ModSym S g)
    (hpos : 0 < Sig.funArity g) : ClosesAt registry C M g := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  have hadd : Requirements.AddCloses registry S.toRing C M := fun hacc hnd honce hlen hargs =>
    C.addCloses hmod.toRing.toModule.group hsyms (notFollows_group S) hacc hnd honce hlen hargs
  have hgm : ClosesAt registry C M S.gmult := C.gmultCloses hmod hring hgrp hadd
  obtain ⟨-, hneg, hzer⟩ := arities S
  obtain ⟨hxar, hnar, -⟩ := arities_exp S
  obtain ⟨-, honear⟩ := arities_mult S
  intro acc t args hacc hnd honce hlen hargs
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
  · exact hadd hacc hnd honce hlen hargs
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hneg)
    have ha := hargs a (by simp)
    exact C.negCloses hmod.toRing.toModule.group hsyms (notFollows_group S) M hadd acc.length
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
/-- **The closures at the module's symbols**, under both modes, for a theory whose symbols are
the module's. -/
theorem closures (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g) : C.Closures heads where
  plain _ hg hpos := C.closesAt hmod hring hgrp (hsymsT _ hg) hpos
  kept _ _ _ hg hpos := C.closesAt hmod hring hgrp (hsymsT _ hg) hpos
  const g hg h0 := by
    obtain ⟨har, hnar, hzar⟩ := arities S
    obtain ⟨hxar, hneu, hgar⟩ := arities_exp S
    obtain ⟨hmar, honear⟩ := arities_mult S
    rcases hsymsT g hg with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> try omega
    · exact hmod.toRing.toModule.group.normTerm_zero
    · exact hmod.normTerm_one
    · exact hmod.normTerm_neutral

/-- **The criteria over the module** for a theory whose symbols are the module's, with no gap
left: the generic criteria from the module's closures. -/
def moduleCriteria (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g) (h₃ : registry.theory.ConstructionLaws) :
    RedundancyCriteria registry :=
  C.closuresCriteria heads (C.closures hmod hring hgrp heads hsymsT) h₃

/-- The checker's evidence for them. -/
@[instance_reducible]
def moduleEvidence (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g) (h₃ : registry.theory.ConstructionLaws)
    (hm : MergeFacts registry) :
    Refutation.Checker.ReductionEvidence (C.moduleCriteria hmod hring hgrp heads hsymsT h₃) :=
  C.closuresEvidence heads _ h₃ hm

theorem moduleEvidence_sound (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g) (h₃ : registry.theory.ConstructionLaws)
    (hm : MergeFacts registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (C.moduleCriteria hmod hring hgrp heads hsymsT h₃)
      (C.moduleEvidence hmod hring hgrp heads hsymsT h₃ hm) :=
  C.closuresEvidence_sound heads _ h₃ hm

/-- **The criteria are a sound optimization** for a theory whose symbols are the module's. -/
theorem holds_iff_module (heads : List (TransparentHead registry))
    (hsymsT : ∀ g, C.normal.inT g = true → ModSym S g)
    (h₃ : registry.theory.ConstructionLaws) {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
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
  rw [hg, decide_eq_true_iff]
  simp [modSymbols, ModSym, RingSym, or_assoc]

/-- **The criteria over the module** at a model whose theory's symbols are the module's, which the
kernel decides (`symbolsOkB`). -/
def criteriaOfCheck (heads : List (TransparentHead registry)) (h : C.symbolsOkB = true)
    (h₃ : registry.theory.ConstructionLaws) : RedundancyCriteria registry :=
  C.moduleCriteria hmod (fun f hf => (C.inT_iff h f).2 (.inl hf))
    ⟨(C.inT_iff h _).2 (.inr (.inl rfl)), (C.inT_iff h _).2 (.inr (.inr (.inl rfl))),
      (C.inT_iff h _).2 (.inr (.inr (.inr rfl)))⟩ heads (fun g hg => (C.inT_iff h g).1 hg) h₃

/-- The checker's evidence for them. -/
@[instance_reducible]
def evidenceOfCheck (heads : List (TransparentHead registry)) (h : C.symbolsOkB = true)
    (h₃ : registry.theory.ConstructionLaws) (hm : MergeFacts registry) :
    Refutation.Checker.ReductionEvidence (C.criteriaOfCheck hmod heads h h₃) :=
  C.moduleEvidence hmod _ _ heads _ h₃ hm

theorem evidenceOfCheck_sound (heads : List (TransparentHead registry)) (h : C.symbolsOkB = true)
    (h₃ : registry.theory.ConstructionLaws) (hm : MergeFacts registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (C.criteriaOfCheck hmod heads h h₃) (C.evidenceOfCheck hmod heads h h₃ hm) :=
  C.moduleEvidence_sound hmod _ _ heads _ h₃ hm

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
