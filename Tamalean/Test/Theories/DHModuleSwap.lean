module

public import Tamalean.Metatheory
public import Tamalean.Examples.DHModule.Model

/-!
# The module's law for the swap, on the module's case study

Signed Diffie–Hellman over `diffie-hellman-additive` (`Tamalean/Examples/DHModule/Model.lean`):
its carrier, the layer of its destructor equations and its ground equation over the module, reads
its destructor equations, and its only equations at constructors are the module's and the ground
one (`GTheory.destructorNormal_addGround_of_swapAtEach`, from the module's swap law as a
composable theory), with the arguments the frontend gives (`destructorLawProofs`).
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
  GTheory.destructorNormal_addGround_of_swapAtEach _ _ _ _ _ _
    (by exact Tamalean.Spec.GTermSignature.forall_of_funSymbols (by decide +kernel))
    (by decide) (by decide)
    (Tamalean.Metatheory.Theories.NormalizedEquationalTheory.composable _).swapAtEach

end Tamalean.Test.Theories.DHModuleSwap
