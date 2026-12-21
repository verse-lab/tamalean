module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theories.NormalForm.Deduction

/-!
# The built-in redundancy criteria over the module

A model over `diffie-hellman-additive` gets the built-in criteria with Tamarin's normal-form tests
(`NormalForm.deduction`), where `add`, `mult`, `exp` and `gmult` are `single`: two
deconstructions in a row at one of them are one, with the product (or sum) of their keys.  The
requirements are the generic ones (`NormalForm.Requirements`); what is about the module is the
closures at its symbols (`ClosureNeg.lean` to `ClosureExp.lean`) and the carrier's construction
laws (`Construction.lean`), from which the criteria are sound with no gap left
(`DeductionRequirements.holds_iff_module`, `OrderKept.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Spec.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The symbols whose deconstruction at the first argument does not follow itself. -/
def single (S : Symbols Sig.toGTermSignature) : List Sig.FunSym := [S.add, S.mult, S.exp, S.gmult]

/-- **What the criteria need of a registry over the module**: the generic requirements, with
`single`. -/
abbrev DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type :=
  NormalForm.Requirements registry (single S)

end Tamalean.Metatheory.Theories.DHModule
