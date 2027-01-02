module

public import Tamalean.Metatheory.Theories.Group.Order
public import Tamalean.Metatheory.Theories.Group.OnePart

/-!
# A group's slice

What a group's evidence in local form gives a model over several theories (`slice`): its tests at
its three symbols (`GroupShapes.lean`), its local closure (`Local.localClosure`), its tests on
patterns (`patterns`: no deconstruction at the product's second argument, nor of a term
without a head it reads, `headLaw`), its order closure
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
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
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
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (hop : Sig.funArity op = 2) (hi : Sig.funArity i = 1) (hu : Sig.funArity u = 0) :
    PlainLocal registry op i u :=
  ⟨carrier, .ofCheck (carrier.plainTests fun he => by rw [he, hop] at hi; cases hi) hok hsplit
    hop hi hu⟩

/-- **What the group's deconstructions read** (`readHeads`): `admitsKey` needs an atom of the read
term with coefficient other than `1`, or two atoms, so the term is a product or an inverse; and
`admits` at the inverse reads no atom.  Every term obeys it, normal or not. -/
theorem headLaw (T : GTheory Sig) :
    NormalDeduction.HeadLaw T (deduction op i u) (readHeads op i u) := by
  intro g t keys _ hadm
  simp only [deduction, admits] at hadm
  by_cases hg : g = op
  · subst hg
    simp only [↓reduceIte, Bool.and_eq_true] at hadm
    obtain ⟨-, hk⟩ := hadm
    match keys, hk with
    | [k], hk =>
      by_contra hno
      have hflat : gflat g i u t = ([t], []) ∨ gflat g i u t = ([], []) := by
        match t with
        | .func f [a, b] =>
            have : f ≠ g := by rintro rfl; exact hno ⟨_, _, rfl, by simp [readHeads]⟩
            simp [gflat, this]
        | .func f [a] =>
            have : f ≠ i := by rintro rfl; exact hno ⟨_, _, rfl, by simp [readHeads]⟩
            simp [gflat, this]
        | .func f [] => by_cases hu : f = u <;> simp [gflat, hu]
        | .func f (_ :: _ :: _ :: _) => exact .inl rfl
        | .fresh _ => exact .inl rfl
        | .const _ => exact .inl rfl
      rcases hflat with hf | hf <;> simp [admitsKey, gatoms, gcoefT, hf] at hk
      omega
  · by_cases hi : g = i
    · subst hi
      simp only [hg, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hadm
      match t, hadm.2 with
      | .func f [_, _], h | .func f [_], h | .func f [], h =>
          refine ⟨f, _, rfl, ?_⟩
          simp only [isAtom, Bool.not_eq_false', decide_eq_true_eq] at h
          simp [readHeads, hg, h]
    · simp [hg, hi] at hadm

/-- **The tests on the patterns of a context**: the deconstruction rule at the second argument of
the product has no admitted instance, and none reads a pattern that cannot have a head the group's
deconstruction reads there (`readHeads`, `headLaw`). -/
def patterns (op i u : Sig.FunSym) : NormalDeduction.PatternTests registry (deduction op i u) where
  never := neverAdmits op
  unadmitted := unadmitted registry.theory op i u
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound {g idx} h t keys := by
    simp only [neverAdmits, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨rfl, hidx⟩ := h
    simp [deduction, admits, hidx]
  unadmitted_sound {g idx sorted p tv} hs h keys := by
    simp only [unadmitted, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact NormalDeduction.wrongHead_sound (headLaw _)
      (fun m hm => hs (.metaVar m) (List.mem_filter.mp hm).2) h keys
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
