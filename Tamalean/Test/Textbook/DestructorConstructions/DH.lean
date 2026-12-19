module

public import Tamalean.Metatheory
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Examples.DH
meta import Tamalean.Metatheory
meta import Tamalean.Test.Semantics.RenamingInvariance
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Examples.DH
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The bridge to the split attacker with destructor constructions over Diffie-Hellman

The group cancels (`(g^a)^(a⁻¹) = g`).  A model over Diffie-Hellman meets the bridge's requirements
(`DestructorConstructions.Requirements`), with or without ground equations: its carrier reads the
destructor equations and has the group's equations and the ground ones at constructors, whose
normalization commutes with the swap (`GTheory.destructorNormal_of_swapAtEach`,
`…_addGround_of_swapAtEach`, from the group's swap law), and the attacker's knowledge comes from the normal-construction evidence the
frontend emits (`DestructorConstructions.KUOrigin.of_normalConstruction`).  The Diffie-Hellman case
study meets them, and `dh.spthy`'s `ni_agreement_init` holds against the split attacker with
destructor constructions.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.DestructorConstructions.DH

open Tamalean.Metatheory Tamalean.Engine

/-! ## Models over Diffie-Hellman

The group cancels (`(g^a)^(a⁻¹) = g`), as xor does, and where the attacker's knowledge comes from
is the normal-construction evidence the frontend emits for the model: `d_exp` gives him the `KD`
of what cancelled (`DestructorConstructions.KUOrigin.of_normalConstruction`).  The carrier reads
the destructor equations, and its only equations at constructors are the group's and the ground
ones (`GTheory.destructorNormal_of_swapAtEach`, `…_addGround_of_swapAtEach`): normalizing at
the group's symbols commutes with the swap. -/

section DH

/-- **The frontend's Diffie-Hellman test model meets the requirements.** -/
def dhgRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Frontend.Builtins.FbDHG.registry where
  destructors := Tamalean.Test.Frontend.Builtins.FbDHG.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_of_swapAtEach _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide)
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.Builtins.FbDHG.registryNormalConstruction

/-- **So does a Diffie-Hellman model with a ground equation**: the layer of its equations over the group. -/
def grdhRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Frontend.GroundEquations.GrDH.registry where
  destructors := Tamalean.Test.Frontend.GroundEquations.GrDH.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_addGround_of_swapAtEach _ _ _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide) (by decide)
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.GroundEquations.GrDH.registryNormalConstruction

open Tamalean.Examples.DH.Dh in
/-- **The Diffie-Hellman case study meets the requirements**: `dh.spthy` over Tamarin's full
Diffie-Hellman theory, with its signature check as a ground equation. -/
def dhRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_addGround_of_swapAtEach _ _ _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide) (by decide)
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction registryNormalConstruction

/-- **`dh.spthy`'s `ni_agreement_init` holds against the split attacker with destructor
constructions**, from the lemma against the registry's (which the case study's lemma, stated against
the textbook attacker, gives by the bridge from it one way), through the bridge, with the
requirements built by hand. -/
theorem dh_ni_agreement_init_full :
    ModuloTheory.Holds Tamalean.Examples.DH.Dh.registry.withDestructorConstructions
      (formula_of% Tamalean.Examples.DH.Dh.Lemmas.ni_agreement_init) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds dhRequirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((Tamalean.Examples.DH.Dh.model_holds_iff (by decide +kernel)).mp
          Tamalean.Examples.DH.Proofs.ni_agreement_init)))

end DH

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.DH.dh_ni_agreement_init_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dh_ni_agreement_init_full

end Tamalean.Test.Textbook.DestructorConstructions.DH
