module

public import Tamalean.Metatheory
public import Tamalean.Examples.Minimal.CertifiedProofs
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Textbook.DestructorConstructions.Registry
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Test.Semantics.RenamingInvariance
meta import Tamalean.Test.Textbook.DestructorConstructions.Registry
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The bridge to the split attacker with destructor constructions, on MinimalPSK, `minimal.spthy` and
models with ground equations

The bridge (`Tamalean/Metatheory/Textbook/DestructorConstructions/Bridge.lean`): a lemma whose formula is
stuck-invariant holds against the split attacker with destructor constructions, which also applies
destructors, exactly when it holds against the registry's attacker, for a model meeting
`DestructorConstructions.Requirements`.  What is checked here:

* **MinimalPSK and the model the `.spthy` reader builds from `minimal.spthy` meet the
  requirements**: the check (`DestructorConstructions.okB`) is decided by the kernel, the
  normalizer reads the destructor equations because the frontend builds it from them
  (`GTheory.destructorNormal_ofRTheoryCS`), and the attacker's knowledge comes from his
  constructions (`DestructorConstructions.KUOrigin.of_roots`);
* **their lemmas hold against the split attacker with destructor constructions**: nonce secrecy,
  injective agreement and the others, each from the lemma against the registry's attacker, through
  the bridge, applied by hand to these requirements; an exists-trace lemma's witness against the
  split attacker with destructor constructions gives one against the registry's.  The lemmas are
  stated against the textbook attacker in the first place (`model.Holds`, the `.spthy` reader),
  and `certify` crosses the bridge from it itself, with the requirements the frontend declared: here
  the lemma against the registry's attacker is the one the stated lemma gives by that bridge one
  way, taken through this one;
* **so does a model with a ground equation** (`builtins: signing`, whose normalizer collapses
  `verify(sign(m, k), m, pk(k))` to `true`): it meets the requirements
  (`GTheory.destructorNormal_addGround`), and two of its lemmas, proved by `certify`, hold
  against the split attacker with destructor constructions;
* **models over xor and Diffie-Hellman pass the check**: it reads only the rules that conclude
  `KU`, so the theories' deconstruction rules do not fail it;
* **what the bridge does not cover**: the formula "some message received is `sdec('a', 'b')`", which
  the split attacker with destructor constructions satisfies and the registry's cannot, fails the
  side condition.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.DestructorConstructions.Bridge

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal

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
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_ofRTheoryCS _ _ _
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)))

/-- **Nonce secrecy holds against the split attacker with destructor constructions**, from the lemma
against the registry's attacker, which the lemma as `CertifiedProofs` states it, against the
textbook attacker, gives by the bridge from it one way (`TextbookAttacker.holds_of_holds`). -/
theorem nonce_secrecy_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.nonce_secrecy) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((model_holds_iff (by decide +kernel)).mp CertifiedProofs.nonce_secrecy)))

/-- Injective agreement for the initiator, against the split attacker with destructor constructions.
-/
theorem injective_agreement_A_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.injective_agreement_A) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((model_holds_iff (by decide +kernel)).mp CertifiedProofs.injective_agreement_A)))

/-- Non-injective agreement for the responder, against the split attacker with destructor
constructions. -/
theorem noninjective_agreement_B_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.noninjective_agreement_B) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((model_holds_iff (by decide +kernel)).mp CertifiedProofs.noninjective_agreement_B)))

/-- A `Running` claim implies the protocol's `Fresh` action, against the split attacker with
destructor constructions. -/
theorem running_implies_fresh_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.running_implies_fresh) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds requirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((model_holds_iff (by decide +kernel)).mp CertifiedProofs.running_implies_fresh)))

/-- Both directions at once: nonce secrecy holds against the split attacker with destructor
constructions exactly when it holds against the registry's. -/
example : ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% CertifiedProofs.nonce_secrecy) ↔
    ModuloTheory.Holds registry (formula_of% CertifiedProofs.nonce_secrecy) :=
  ModuloTheory.holds_withDestructorConstructions_iff requirements (by decide)

/-- **An exists-trace lemma**: a witness of `executable` against the split attacker with destructor
constructions gives one against the registry's (the converse is the inclusion). -/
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
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_ofRTheoryCS _ _ _
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)))

/-- `minimal.spthy`'s `nonce_secrecy`, against the split attacker with destructor constructions. -/
theorem spthy_nonce_secrecy_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% Lemmas.nonce_secrecy) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds spthyRequirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((Tamalean.Test.Spthy.MinimalExample.model_holds_iff (by decide +kernel)).mp
          Tamalean.Test.Spthy.MinimalExample.nonce_secrecy)))

/-- `minimal.spthy`'s `injective_agreement_A`, against the split attacker with destructor
constructions. -/
theorem spthy_injective_agreement_A_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (formula_of% Lemmas.injective_agreement_A) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds spthyRequirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((Tamalean.Test.Spthy.MinimalExample.model_holds_iff (by decide +kernel)).mp
          Tamalean.Test.Spthy.MinimalExample.injective_agreement_A)))

end Spthy

/-! ## A model with ground equations

`builtins: signing` brings the ground equation `verify(sign(m, k), m, pk(k)) = true`: the
normalizer collapses a valid signature check to `true`, so it is not structural at `verify`, and
the frontend puts its ground equation in the layer of its equations (`RTheory.withDestructors`).  The model
signs fresh messages, and accepts a message with the outcome of its signature check. -/

tamarin_theory SigModel
builtins: signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m) ] --[ Signed(~m, k) ]-> [ Out(<~m, sign(~m, k)>) ]
rule Accept: [ !Ltk(k), In(<m, s>) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

section Ground

open SigModel

/-- The model's normalizer has a ground equation at `verify`, a constructor. -/
example : protocolSig.isDestructor Fun.verify = false := rfl
example : groundRules.rules.map (·.head) = [Fun.verify] := rfl

/-- **The model with a ground equation meets the bridge's requirements**: the check is decided by
the kernel, and the frontend's carrier reads the destructor equations and has only the ground
equation at constructors (`GTheory.destructorNormal_addGround`, its two shape conditions by
`decide`). -/
def sigRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_addGround _ _ _ _ _ _ (by decide) (by decide)
    (fun _ => rfl)
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_addGround _ _ _ _ _ _ (by decide) (by decide) (fun _ => rfl))

/-- Each key is generated once, stated explicitly over the registry's attacker, for the bridge
to be applied by hand below. -/
theorem key_unique :
    ModuloTheory.Holds registry
      (tamarinFormula All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j) := by
  certify

/-- A message is signed under a key generated before, over the registry's attacker too. -/
theorem signed_after_key :
    ModuloTheory.Holds registry
      (tamarinFormula All m k #i. Signed(m, k) @ #i ==> Ex #j. Key(k) @ #j & #j < #i) := by
  certify

/-- **Against the split attacker with destructor constructions**, through the bridge. -/
theorem key_unique_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% key_unique) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds sigRequirements (by decide) key_unique

theorem signed_after_key_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% signed_after_key) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds sigRequirements (by decide)
    signed_after_key

/-- A model with a ground equation and a destructor equation of its own,
`extract(sign(m, k)) = m`, meets the requirements too. -/
example : DestructorConstructions.Requirements Tamalean.Test.Frontend.GroundEquations.GrDestr.registry where
  destructors := Tamalean.Test.Frontend.GroundEquations.GrDestr.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_addGround _ _ _ _ _ _ (by decide) (by decide)
    (fun _ => rfl)
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_addGround _ _ _ _ _ _ (by decide) (by decide) (fun _ => rfl))

end Ground

/-! ## Models over a theory whose constructions cancel

The check reads only the rules that conclude `KU`, so the theory deconstruction rules of xor and
Diffie-Hellman (`d_xor`, `d_exp`), which read `KD`, do not fail it: models over either theory pass
it, with or without a ground equation. -/

example : DestructorConstructions.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry
    Tamalean.Test.Frontend.Builtins.FbDHG.destructors = true := by decide +kernel

example : DestructorConstructions.okB Tamalean.Test.Frontend.Builtins.FbXor.registry
    Tamalean.Test.Frontend.Builtins.FbXor.destructors = true := by decide +kernel

example : DestructorConstructions.okB Tamalean.Test.Frontend.GroundEquations.GrDH.registry
    Tamalean.Test.Frontend.GroundEquations.GrDH.destructors = true := by decide +kernel

/-- Where the attacker's knowledge comes from, over xor: the frontend's evidence for the
normal-construction criterion gives it (`DestructorConstructions.KUOrigin.of_normalConstruction`).
xor cancels, so the attacker can know `senc(m, k)` from `senc(m, k) ⊕ c` and `c`, without knowing
`m` and `k` or having received the encryption; then `d_xor` gives him its `KD`. -/
example : DestructorConstructions.KUOrigin Tamalean.Test.Frontend.Builtins.FbXor.registry :=
  DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.Builtins.FbXor.registryNormalConstruction

/-! ## What the bridge does not cover -/

/-- The model with one rule that logs what it receives meets the requirements… -/
example : DestructorConstructions.okB StuckTerm.registry StuckTerm.destructors = true := by
  decide +kernel

/-- …but "some message received is `sdec('a', 'b')`", which the split attacker with destructor
constructions satisfies (`StuckTerm.receivesStuck_full`) and the registry's cannot, names a
destructor: it is not stuck-invariant, and the bridge does not apply to it. -/
example : StuckTerm.receivesStuck.stuckInvariantB = false := by decide

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.Bridge.nonce_secrecy_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy_full

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.Bridge.spthy_injective_agreement_A_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spthy_injective_agreement_A_full

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.Bridge.key_unique_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms key_unique_full

end Tamalean.Test.Textbook.DestructorConstructions.Bridge
