module

public import Tamalean.Metatheory
public import Tamalean.Examples.DHModule.Model

/-!
# The module's law for the swap, on the module's case study

Signed Diffie–Hellman over `diffie-hellman-additive` (`Tamalean/Examples/DHModule/Model.lean`):
its carrier, the layer of its destructor equations and its ground equation over the module, reads
its destructor equations, and its only equations at constructors are the module's and the ground
one (`Tamalean.Metatheory.Theories.DHModule.Swap.destructorNormal_addGround`), with the arguments the frontend
gives the Diffie–Hellman group's law (`destructorLawProofs`).

The law is public (`SwapLaw.lean`); its proof's `Swap.lean`, which brings Mathlib's
`MvPolynomial` notation, is imported by no model.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleSwap

open Tamalean.Metatheory Tamalean.Engine

open Tamalean.Examples.DHModule.Dh in
/-- **The module's case study reads its destructor equations** (`GTheory.DestructorNormal`), the
law the swap of stuck terms, the internal step of the bridge from the textbook attacker, takes as
`DestructorConstructions.Requirements.normal`. -/
example : registry.theory.DestructorNormal destructors :=
  Tamalean.Metatheory.Theories.DHModule.Swap.destructorNormal_addGround _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide) _ _ _
    (by decide)

end Tamalean.Test.Theories.DHModuleSwap
