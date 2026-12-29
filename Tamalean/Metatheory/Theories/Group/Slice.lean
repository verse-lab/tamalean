module

public import Tamalean.Metatheory.Theories.Group.Order

/-!
# A group's slice

What a group's evidence in local form gives a model over several theories (`slice`): its tests at
its three symbols (`GroupShapes.lean`), its local closure (`Local.localClosure`), its tests on
patterns (`patterns`: no deconstruction at the product's second argument), and its order closure
(`Local.localOrderClosure`).  It composes with any
other theory's slice (`Slice.union`).  What it reads of a registry is the carrier's group at the
three symbols, which a model over a table with a group entry has
(`SymbolNormalizer.groupCarrier_withDestructors`), and checks the kernel decides (`Local.ofCheck`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u : Sig.FunSym}

/-- **What a group's slice reads of a registry**, from the carrier's group and the checks the
kernel decides: normal construction's check of the three symbols (`okB`), the registry's shape,
and their arities. -/
theorem Local.ofCheck (carrier : GroupCarrier registry.theory op i u)
    (hok : NormalConstruction.okB registry (groupSymbols op i u) = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hop : Sig.funArity op = 2) (hi : Sig.funArity i = 1) (hu : Sig.funArity u = 0) :
    Local registry op i u where
  carrier := carrier
  split := hsplit
  payload := (NormalConstruction.okB_parts hok).2.1
  coerce := (NormalConstruction.okB_parts hok).1
  constructors := ⟨NormalConstruction.okB_not_destructor hok (by simp [groupSymbols]),
    NormalConstruction.okB_not_destructor hok (by simp [groupSymbols]),
    NormalConstruction.okB_not_destructor hok (by simp [groupSymbols])⟩
  arity_op := hop
  arity_inv := hi
  arity_one := hu
  kdOp := NormalConstruction.okB_kdTheory_mem hok (by simp [groupSymbols]) _ (by rw [hop]; decide)
  kdInv := NormalConstruction.okB_kdTheory_mem hok (by simp [groupSymbols]) _ (by rw [hi]; decide)

/-- **The tests on the patterns of a context**: the deconstruction rule at the second argument of
the product has no admitted instance. -/
def patterns (op i u : Sig.FunSym) : NormalDeduction.PatternTests registry (deduction op i u) where
  never := neverAdmits op
  unadmitted := constFalse₄
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound {g idx} h t keys := by
    simp only [neverAdmits, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨rfl, hidx⟩ := h
    simp [deduction, admits, hidx]
  unadmitted_sound _ h := absurd h Bool.false_ne_true
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-- **A group's slice.** -/
def slice (C : Local registry op i u) (heads : List (TransparentHead registry)) :
    Slice registry heads where
  tests := deduction op i u
  onLayer := C.carrier.onLayer_of_normalApp C.arity_op C.arity_inv C.arity_one
  notFollows p hp := absurd hp List.not_mem_nil
  commutative g _ _ t keys := by
    simp only [deduction, admits]
    split_ifs <;> simp
  canonical g args hg ht :=
    C.carrier.normalApp_of_normal C.arity_op C.arity_inv C.arity_one g args hg ht
  closure := C.localClosure
  patterns := patterns op i u
  order := some (C.localOrderClosure heads)

end Tamalean.Metatheory.Theories.Group
