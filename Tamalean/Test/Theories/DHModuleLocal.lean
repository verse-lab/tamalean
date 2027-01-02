module

public import Tamalean.Test.Theories.DHModuleDeduction

/-!
# Additive Diffie–Hellman's closures at its own symbols

The module's closures in local form (`DHModule.DeductionLocal.localClosure`,
`DHModule.DeductionLocal.localOrderClosure`) read the carrier, normal construction's check at the
module's eight symbols and the registry's shape, and nothing of the model's other symbols but that
no attacker rule takes a union apart.  They are stated here at the module's case study, over tests
whose symbols are the eight, and put next to another theory's (`LocalClosure.union`,
`LocalOrderClosure.union`): at any model, next to any theory with other symbols; at the case study,
normal deduction's next to the theory of the free constructor `sign`, and deconstruction before
construction's next to the theory with no symbol, since it is for runs whose tests have no
argument-wise symbol, as `sign` is.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleLocal

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.DHModule
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.DHModule
  Tamalean.Metatheory.Theories.NormalForm

/-! ## Next to any other theory -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
  (C : DeductionLocal registry S) (hmod : FullCarrier registry.theory S)
  (hsyms : ∀ g, C.inT g = true ↔ ModSym S g)

variable {D₂ : TheoryDeduction Sig} (hdisj : ∀ g, C.inT g = true → D₂.inT g = false)
  (hs₂ : D₂.NotFollowsIn) (on₂ : D₂.NormalOnLayer registry.theory)

/-- **The closure of normal deduction next to another theory's**, with other symbols. -/
example (c₂ : LocalClosure registry D₂) : LocalClosure registry (C.tests.union D₂) :=
  (C.localClosure hmod hsyms).union c₂ hdisj (C.notFollowsIn hsyms) hs₂ C.normalOnLayer on₂

/-- **The closure of deconstruction before construction next to another theory's.** -/
example (heads : List (TransparentHead registry)) (c₂ : LocalOrderClosure registry D₂ heads) :
    LocalOrderClosure registry (C.tests.union D₂) heads :=
  (C.localOrderClosure hmod heads hsyms).union c₂ hdisj (C.notFollowsIn hsyms) hs₂
    C.normalOnLayer on₂

end Model

/-! ## At the case study -/

open Tamalean.Examples.DHModule.Dh Tamalean.Test.Theories.DHModuleDeduction

/-- The module's eight symbols. -/
def inM (g : protocolSig.FunSym) : Bool := decide (g ∈ modSymbols theorySymbols)

/-- **What the module's closures read of the case study's registry**: its eight symbols, the
registry's shape and normal construction's check at them. -/
def loc : DeductionLocal registry theorySymbols :=
  ⟨inM, ⟨_, _, _, registry_split⟩, by decide +kernel⟩

theorem inM_iff (g : protocolSig.FunSym) : loc.inT g = true ↔ ModSym theorySymbols g :=
  decide_eq_true_iff.trans mem_modSymbols

/-- **The closure of normal deduction, locally.** -/
def closure : LocalClosure registry loc.tests := loc.localClosure fullCarrier inM_iff

/-- **The closure of deconstruction before construction, locally.** -/
def orderClosure : LocalOrderClosure registry loc.tests [head] :=
  loc.localOrderClosure fullCarrier [head] inM_iff

/-- The symbol of a second theory: the free constructor `sign`. -/
def inSign (g : protocolSig.FunSym) : Bool := decide (g = Fun.sign)

/-- Its closure of normal deduction. -/
def signClosure : LocalClosure registry (NonCancelling.deduction registry.theory inSign) :=
  NonCancelling.localClosure inSign (by decide +kernel) ⟨_, _, _, registry_split⟩
    (fun g hg => by obtain rfl : g = Fun.sign := of_decide_eq_true hg; decide +kernel)
    fun g hg args _ hoff => by
      obtain rfl : g = Fun.sign := of_decide_eq_true hg
      rw [registry.theory.argwise_sound Fun.sign (by decide +kernel)] at hoff
      simp [onLayer, inSign] at hoff

/-- **The module's closure of normal deduction with that theory's.** -/
example : LocalClosure registry
    (loc.tests.union (NonCancelling.deduction registry.theory inSign)) :=
  closure.union signClosure (GTermSignature.forall_of_funSymbols
      (p := fun g => loc.inT g = true → inSign g = false) (by decide +kernel))
    (loc.notFollowsIn inM_iff) (fun _ h => absurd h List.not_mem_nil) loc.normalOnLayer
    fun _ _ _ _ _ h => h

/-- **The module's closure of deconstruction before construction with that of the theory with no
symbol.** -/
example : LocalOrderClosure registry
    (loc.tests.union (NonCancelling.deduction registry.theory fun _ => false)) [head] :=
  orderClosure.union (NonCancelling.localOrderClosure registry.theory (fun _ => false) [head])
    (fun _ _ => rfl) (loc.notFollowsIn inM_iff) (fun _ h => absurd h List.not_mem_nil)
    loc.normalOnLayer fun _ _ h => absurd h Bool.false_ne_true

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionLocal.localClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionLocal.localClosure

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionLocal.localOrderClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionLocal.localOrderClosure

end Tamalean.Test.Theories.DHModuleLocal
