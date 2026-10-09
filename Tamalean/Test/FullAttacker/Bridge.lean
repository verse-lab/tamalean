import Tamalean.Core
import Tamalean.Examples.Minimal.CertifiedProofs
import Tamalean.Test.Semantics.RenamingInvariance
import Tamalean.Test.FullAttacker.FullRegistry
import Tamalean.Test.Frontend.Builtins

/-!
# The bridge to the full attacker, on MinimalPSK and `minimal.spthy`

The bridge (`Tamalean/Core/FullAttacker/Bridge.lean`): a lemma whose formula is stuck-invariant
holds against the full attacker, which also applies destructors, exactly when it holds against the
registry's attacker, for a model meeting `DestructorConstructions.Requirements`.  What is checked
here:

* **MinimalPSK and the model the `.spthy` reader builds from `minimal.spthy` meet the
  requirements**: the check (`DestructorConstructions.okB`) is decided by the kernel, and the
  normalizer reads the destructor equations because the frontend builds it from them
  (`GTheory.destructorNormal_ofRTheoryCS`);
* **their lemmas hold against the full attacker**: nonce secrecy, injective agreement and the
  others, each from its proof against the registry's attacker, through the bridge; an
  exists-trace lemma's witness against the full attacker gives one against the registry's;
* **what the bridge does not cover**: a Diffie-Hellman model fails the requirements (its normalizer
  is not structural), and the formula "some message received is `sdec('a', 'b')`", which the full
  attacker satisfies and the registry's cannot, fails the side condition.
-/

namespace Tamalean.Test.FullAttacker.Bridge

open Tamalean.Core Tamalean.Examples.Minimal

/-! ## MinimalPSK -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- **MinimalPSK meets the bridge's requirements**: the check is decided by the kernel, and the
frontend's normalizer reads the model's destructor equations. -/
def requirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_ofRTheoryCS _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))

/-- **Nonce secrecy holds against the full attacker**, from its proof against the registry's. -/
theorem nonce_secrecy_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.nonce_secrecy) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    CertifiedProofs.nonce_secrecy

/-- Injective agreement for the initiator, against the full attacker. -/
theorem injective_agreement_A_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.injective_agreement_A) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    CertifiedProofs.injective_agreement_A

/-- Non-injective agreement for the responder, against the full attacker. -/
theorem noninjective_agreement_B_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.noninjective_agreement_B) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    CertifiedProofs.noninjective_agreement_B

/-- A `Running` claim implies the protocol's `Fresh` action, against the full attacker. -/
theorem running_implies_fresh_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.running_implies_fresh) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    CertifiedProofs.running_implies_fresh

/-- Both directions at once: nonce secrecy holds against the full attacker exactly when it holds
against the registry's. -/
example : ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.nonce_secrecy) ↔
    ModuloTheory.Holds registry (formula_of% CertifiedProofs.nonce_secrecy) :=
  ModuloTheory.holds_withDestructorConstructions_iff requirements (by decide)

/-- **An exists-trace lemma**: a witness of `executable` against the full attacker gives one
against the registry's (the converse is the inclusion). -/
example (h : ModuloTheory.Sat registry.withDestructorConstructions
    (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) :
    ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) :=
  ModuloTheory.sat_of_sat_withDestructorConstructions requirements (by decide) h

end MinimalPSK

/-! ## `minimal.spthy`, as the `.spthy` reader states it -/

section Spthy

open Tamalean.Test.Spthy.MinimalExample

/-- The model the reader builds from `minimal.spthy` meets the requirements. -/
def spthyRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_ofRTheoryCS _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))

/-- `minimal.spthy`'s `nonce_secrecy`, against the full attacker. -/
theorem spthy_nonce_secrecy_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% Lemmas.nonce_secrecy) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds spthyRequirements (by decide)
    Tamalean.Test.Spthy.MinimalExample.nonce_secrecy

/-- `minimal.spthy`'s `injective_agreement_A`, against the full attacker. -/
theorem spthy_injective_agreement_A_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% Lemmas.injective_agreement_A) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds spthyRequirements (by decide)
    Tamalean.Test.Spthy.MinimalExample.injective_agreement_A

end Spthy

/-! ## What the bridge does not cover -/

/-- A Diffie-Hellman model fails the requirements: its normalizer is not structural. -/
example : DestructorConstructions.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry
    Tamalean.Test.Frontend.Builtins.FbDHG.destructors = false := by decide +kernel

/-- The model with one rule that logs what it receives meets the requirements… -/
example : DestructorConstructions.okB StuckTerm.registry StuckTerm.destructors = true := by
  decide +kernel

/-- …but "some message received is `sdec('a', 'b')`", which the full attacker satisfies
(`StuckTerm.receivesStuck_full`) and the registry's cannot, names a destructor: it is not
stuck-invariant, and the bridge does not apply to it. -/
example : StuckTerm.receivesStuck.stuckInvariantB = false := by decide

/-! ## Axioms -/

/--
info: 'Tamalean.Test.FullAttacker.Bridge.nonce_secrecy_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy_full

/--
info: 'Tamalean.Test.FullAttacker.Bridge.spthy_injective_agreement_A_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spthy_injective_agreement_A_full

end Tamalean.Test.FullAttacker.Bridge
