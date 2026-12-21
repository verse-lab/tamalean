module

public import Tamalean.Metatheory.Theories.NormalForm.GroupSum
public import Tamalean.Metatheory.Theories.DHModule.Group
public import Tamalean.Metatheory.Theories.DHModule.Deduction
public import Tamalean.Metatheory.Theories.NormalForm.OrderRest

/-!
# The criteria with what is left of the module's order core

`holds_iff_rest`: soundness modulo the closure's core at the symbols other than `add`, `neg` and
`zero`, and what is left of Gap 2's core (`NormalForm.OrderCoreRest`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Spec.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]


namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (hmod : ModuleCarrier registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)

include hmod hsyms in
/-- **The criteria are a sound optimization, modulo what is left**: Gap 1's core at the symbols
other than `add`, `neg` and `zero`, and what is left of Gap 2's core. -/
theorem holds_iff_rest (heads : List (TransparentHead registry))
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => g ≠ S.add ∧ g ≠ S.neg ∧ g ≠ S.zero)
    (h₂ : OrderCoreRest registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl (C.closureCoreSwap_of_others hmod.group hsyms (not_single S) h₁)))
        (orderGap_of_core C.normal rfl
          (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
            C.normal.inT g = true ∧ 0 < Sig.funArity g))
          (fun _ hg _ t keys => admits_one_comm hg t keys)
          (orderCore_of_rest C.normal rfl h₂)) h₃) :=
  C.holds_iff _ _ h₃ hb

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
