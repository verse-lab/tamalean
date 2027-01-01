module

public import Tamalean.Metatheory.Theories.Group.Order
public import Tamalean.Metatheory.Theories.Group.OnePart

/-!
# A group's slice

What a group's evidence in local form gives a model over several theories (`slice`): its tests at
its three symbols (`GroupShapes.lean`), its local closure (`Local.localClosure`), its tests on
patterns (`patterns`: no deconstruction at the product's second argument), its order closure
(`Local.localOrderClosure`), and the inverse as a symbol at which a normal application is its own
normal form (`GroupCarrier.normal_inv`).  It composes with any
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
theorem Local.ofCheck {V : GroupView registry.theory op i u} {D₀ : TheoryDeduction Sig}
    (tests : GroupTests V D₀) (hok : NormalConstruction.okB registry (groupSymbols op i u) = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hop : Sig.funArity op = 2) (hi : Sig.funArity i = 1) (hu : Sig.funArity u = 0) :
    Local registry op i u V D₀ where
  tests := tests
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

/-- **What the plain group's slice reads of a registry**: the carrier's group, and the group's
facts through its view. -/
structure PlainLocal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (op i u : Sig.FunSym) : Prop where
  carrier : GroupCarrier registry.theory op i u
  loc : Local registry op i u carrier.view (deduction op i u)

/-- **The plain group's facts**, from the carrier's group and the checks the kernel decides. -/
theorem PlainLocal.ofCheck (carrier : GroupCarrier registry.theory op i u)
    (hok : NormalConstruction.okB registry (groupSymbols op i u) = true)
    (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hop : Sig.funArity op = 2) (hi : Sig.funArity i = 1) (hu : Sig.funArity u = 0) :
    PlainLocal registry op i u :=
  ⟨carrier, .ofCheck (carrier.plainTests fun he => by rw [he, hop] at hi; cases hi) hok hsplit
    hop hi hu⟩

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
def slice (C : PlainLocal registry op i u) (heads : List (TransparentHead registry)) :
    Slice registry heads where
  tests := deduction op i u
  onLayer := C.carrier.onLayer_of_normalApp C.loc.arity_op C.loc.arity_inv C.loc.arity_one
  notFollows p hp := absurd hp List.not_mem_nil
  commutative g _ _ t keys := by
    simp only [deduction, admits]
    split_ifs <;> simp
  canonical g args hg ht :=
    C.carrier.normalApp_of_normal C.loc.arity_op C.loc.arity_inv C.loc.arity_one g args hg ht
  closure := C.loc.localClosure (.none fun _ hg => hg)
  patterns := patterns op i u
  order := some (C.loc.localOrderClosure heads)
  irreducibleAt := [i]
  irreducibleAt_sound g hg := by
    rw [List.mem_singleton] at hg
    subst g
    refine ⟨by simp [deduction, groupSymbols], fun args hlen hargs hn => ?_⟩
    rw [C.loc.arity_inv] at hlen
    match args, hlen with
    | [a], _ =>
        exact C.carrier.normal_inv (hargs a (by simp)) (by simpa [deduction, normalApp] using hn)
  onePart := Refutation.Checker.groupIs op (some i) u []
  onePart_sound G hG := by
    simp only [Refutation.Checker.groupIs, Bool.and_eq_true, decide_eq_true_eq] at hG
    exact plainOnePart hG.1.1.1 hG.1.1.2 hG.1.2 C.loc.inv_ne_op

end Tamalean.Metatheory.Theories.Group
