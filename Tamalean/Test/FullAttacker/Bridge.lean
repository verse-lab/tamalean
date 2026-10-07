import Tamalean.Core
import Tamalean.Examples.Minimal.CertifiedProofs
import Tamalean.Test.Semantics.RenamingInvariance
import Tamalean.Test.FullAttacker.FullRegistry
import Tamalean.Test.Frontend.Builtins
import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Test.Sources.MultisetSources
import Tamalean.Theories.Xor.Swap
import Tamalean.Examples.Xor
import Tamalean.Test.Attacker.XorGap
import Tamalean.Examples.DH

/-!
# The bridge to the full attacker, on MinimalPSK, `minimal.spthy`, and models with ground equations and over multiset union, xor and Diffie-Hellman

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
* **so does a model with a ground equation** (`builtins: signing`, whose normalizer collapses
  `verify(sign(m, k), m, pk(k))` to `true`): it meets the requirements
  (`GTheory.destructorNormal_withGround`), and two of its lemmas, proved by `certify`, hold
  against the full attacker;
* **so do models over multiset union** (`GTheory.destructorNormal_withDestructors_theory`), whose
  two lemmas hold against the full attacker;
* **and models over xor**, whose constructions cancel: the carrier meets the swap's law
  (`Tamalean.Theories.Xor.Swap.destructorNormal`), and the attacker's knowledge comes from the
  normal-construction evidence the frontend emits
  (`DestructorConstructions.KUOrigin.of_normalConstruction`).  The LAK06 case study meets the
  requirements, and its `noninjectiveagreementTAG` holds against the full attacker; so does a
  model with `builtins: xor, signing` (`Tamalean.Theories.Xor.Swap.destructorNormal_withGround`),
  and one of its lemmas holds against the full attacker;
* **and models over Diffie-Hellman**, with or without a ground equation: the carrier meets the
  swap's law (`Tamalean.Theories.DHGroup.Swap.destructorNormal`, `…_withGround`), and the
  knowledge's origin is the normal-construction evidence again.  The Diffie-Hellman case study
  meets the requirements, and `dh.spthy`'s `ni_agreement_init` holds against the full attacker;
* **what the bridge does not cover**: the formula "some message received is `sdec('a', 'b')`",
  which the full attacker satisfies and the registry's cannot, fails the side condition.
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
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_ofRTheoryCS _ _ _
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)))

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
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_ofRTheoryCS _ _ _
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)))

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

/-! ## A model with ground equations

`builtins: signing` brings the ground equation `verify(sign(m, k), m, pk(k)) = true`: the
normalizer collapses a valid signature check to `true`, so it is not structural at `verify`, and
the frontend builds the ground layer over the destructor layer (`RTheory.withGround`).  The model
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
equation at constructors (`GTheory.destructorNormal_withGround`, its two shape conditions by
`decide`). -/
def sigRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_withGround _ _ _ _ _ _ _ (by decide) (by decide)
    (fun _ => rfl)
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_withGround _ _ _ _ _ _ _ (by decide) (by decide) (fun _ => rfl))

/-- Each key is generated once, over the registry's attacker. -/
theorem key_unique :
    tamarinProperty All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j := by
  certify

/-- A message is signed under a key generated before. -/
theorem signed_after_key :
    tamarinProperty All m k #i. Signed(m, k) @ #i ==> Ex #j. Key(k) @ #j & #j < #i := by
  certify

/-- **Against the full attacker**, through the bridge. -/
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
  normal := GTheory.destructorNormal_withGround _ _ _ _ _ _ _ (by decide) (by decide)
    (fun _ => rfl)
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_withGround _ _ _ _ _ _ _ (by decide) (by decide) (fun _ => rfl))

end Ground

/-! ## A model over multiset union

`builtins: multiset`: the normalizer sorts the elements of a union, so the swap is followed by
normalization (`GTerm.swapNorm`), and the union's law is that normalizing at it commutes with the
swap (`RTheory.UnionAt.swap_theory`).  The model is `spthy/multiset_secrecy.spthy`, whose two
lemmas `certify` proves (`Tamalean/Test/Sources/MultisetSources.lean`). -/

section Multiset

open Tamalean.Test.Sources.MultisetSecrecy

/-- **The multiset model meets the bridge's requirements**: the check is decided by the kernel,
and the frontend's carrier reads the destructor equations and has the union as its theory
(`GTheory.destructorNormal_withDestructors_theory`). -/
def msRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
    (RTheory.ofAC_unionAt_of_not_opaque _)
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
      (RTheory.ofAC_unionAt_of_not_opaque _))

/-- The key is secret against the full attacker, through the bridge. -/
theorem ms_key_secret_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% key_secret) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds msRequirements (by decide) key_secret

/-- A name sent only inside a hashed multiset is secret against the full attacker. -/
theorem ms_hashed_secret_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% hashed_secret) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds msRequirements (by decide)
    hashed_secret

/-- A model over multiset union with a ground equation meets the requirements too: the ground
layer over the union's (`GTheory.destructorNormal_withGround_theory`). -/
example : DestructorConstructions.Requirements Tamalean.Test.Sources.GroundUnion.registry where
  destructors := Tamalean.Test.Sources.GroundUnion.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_withGround_theory _ _ _ _ _ _ _ (by decide) (by decide)
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
    (RTheory.ofAC_unionAt_of_not_opaque _)
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_withGround_theory _ _ _ _ _ _ _ (by decide) (by decide)
      (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
      (RTheory.ofAC_unionAt_of_not_opaque _))

end Multiset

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

/-! ## Models over xor

xor cancels (`x ⊕ x = 0`), so the attacker can know `senc(m, k)` from `senc(m, k) ⊕ c` and `c`,
without knowing `m` and `k` or having received the encryption.  Where his knowledge comes from is
then the normal-construction evidence the frontend emits for the model: `d_xor` gives him the
`KD` of the encryption (`DestructorConstructions.KUOrigin.of_normalConstruction`).  The carrier
reads the destructor equations, and its only equations at constructors are xor's, which meet the
swap's law (`Tamalean.Theories.Xor.Swap.destructorNormal`). -/

section Xor

/-- **The frontend's xor test model meets the requirements.** -/
def xorRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Frontend.Builtins.FbXor.registry where
  destructors := Tamalean.Test.Frontend.Builtins.FbXor.destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.Xor.Swap.destructorNormal _ _ _ _ rfl rfl (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.Builtins.FbXor.registryNormalConstruction

/-- **Tamarin's model of the xor deconstruction gap meets the requirements too**
(`Tamalean/Test/Attacker/XorGap.lean`). -/
def pairGapRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Attacker.XorPairGap.registry where
  destructors := Tamalean.Test.Attacker.XorPairGap.destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.Xor.Swap.destructorNormal _ _ _ _ rfl rfl (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Attacker.XorPairGap.registryNormalConstruction

open Tamalean.Examples.Xor.LAK06 in
/-- **The LAK06 case study meets the requirements**: the check is decided by the kernel, the
carrier is the destructor layer over xor, and the knowledge's origin is the model's
normal-construction evidence. -/
def lakRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.Xor.Swap.destructorNormal _ _ _ _ rfl rfl (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction registryNormalConstruction

/-- **LAK06's `noninjectiveagreementTAG` holds against the full attacker**, from its proof against
the registry's, through the bridge: the tag's commitment is matched by the reader's run also when
the attacker applies `fst` and `snd` to terms that are no pairs. -/
theorem lak_noninjectiveagreementTAG_full :
    ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry.withDestructorConstructions
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula :=
  ModuloTheory.holds_withDestructorConstructions_of_holds lakRequirements (by decide)
    Tamalean.Examples.Xor.Lemmas.noninjectiveagreementTAG

/-- Both directions: the lemma holds against the full attacker exactly when it holds against the
registry's. -/
example : ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry.withDestructorConstructions
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula ↔
    ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula :=
  ModuloTheory.holds_withDestructorConstructions_iff lakRequirements (by decide)

end Xor

/-! ## A model over xor with a ground equation

`builtins: xor, signing`: the carrier is the ground layer over the destructor layer over xor, and
xor's law holds there too, since it is stated for every normalizer that is xor's at `⊕` and `0`
(`Tamalean.Theories.Xor.Swap.destructorNormal_withGround`).  The model signs a sum, and accepts a
message with the outcome of its signature check. -/

tamarin_theory XorSig
builtins: xor, signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m), Fr(~r) ] --[ Signed(~m, k) ]->
  [ Out(<~m ⊕ ~r, sign(~m ⊕ ~r, k)>), Out(~r) ]
rule Accept: [ !Ltk(k), In(<m, s>) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

section XorGround

open XorSig

/-- **The model over xor with a ground equation meets the requirements**: the ground layer over
xor reads the destructor equations and has only the ground equation and xor's at constructors,
and the knowledge's origin is the model's normal-construction evidence. -/
def xorSigRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.Xor.Swap.destructorNormal_withGround _ _ _ _ rfl rfl (by decide)
    _ _ _ (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction registryNormalConstruction

/-- Each key is generated once, over the registry's attacker. -/
theorem xs_key_unique :
    tamarinProperty All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j := by
  certify

/-- **Against the full attacker**, through the bridge. -/
theorem xs_key_unique_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% xs_key_unique) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds xorSigRequirements (by decide)
    xs_key_unique

end XorGround

/-! ## Models over Diffie-Hellman

The group cancels (`(g^a)^(a⁻¹) = g`), as xor does, and where the attacker's knowledge comes from
is the normal-construction evidence the frontend emits for the model: `d_exp` gives him the `KD`
of what cancelled (`DestructorConstructions.KUOrigin.of_normalConstruction`).  The carrier reads
the destructor equations, and its only equations at constructors are the group's and the ground
ones (`Tamalean.Theories.DHGroup.Swap.destructorNormal`, `…destructorNormal_withGround`): a
canonical group expression is determined by the coefficients of its atoms, so normalizing at the
group's symbols commutes with the swap. -/

section DH

/-- **The frontend's Diffie-Hellman test model meets the requirements.** -/
def dhgRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Frontend.Builtins.FbDHG.registry where
  destructors := Tamalean.Test.Frontend.Builtins.FbDHG.destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.DHGroup.Swap.destructorNormal _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.Builtins.FbDHG.registryNormalConstruction

/-- **So does a Diffie-Hellman model with a ground equation**: the ground layer over the group. -/
def grdhRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Frontend.GroundEquations.GrDH.registry where
  destructors := Tamalean.Test.Frontend.GroundEquations.GrDH.destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.DHGroup.Swap.destructorNormal_withGround _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide) _ _ _
    (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.GroundEquations.GrDH.registryNormalConstruction

open Tamalean.Examples.DH.DH in
/-- **The Diffie-Hellman case study meets the requirements**: `dh.spthy` over Tamarin's full
Diffie-Hellman theory, with its signature check as a ground equation. -/
def dhRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := Tamalean.Theories.DHGroup.Swap.destructorNormal_withGround _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide) _ _ _
    (by decide)
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction registryNormalConstruction

/-- **`dh.spthy`'s `ni_agreement_init` holds against the full attacker**, from its proof against
the registry's, through the bridge. -/
theorem dh_ni_agreement_init_full :
    ModuloTheory.Holds Tamalean.Examples.DH.DH.registry.withDestructorConstructions
      Tamalean.Examples.DH.Properties.niAgreementInitFormula :=
  ModuloTheory.holds_withDestructorConstructions_of_holds dhRequirements (by decide)
    Tamalean.Examples.DH.Lemmas.ni_agreement_init

end DH

/-! ## What the bridge does not cover -/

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

/--
info: 'Tamalean.Test.FullAttacker.Bridge.key_unique_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms key_unique_full

/--
info: 'Tamalean.Test.FullAttacker.Bridge.ms_key_secret_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ms_key_secret_full

/--
info: 'Tamalean.Test.FullAttacker.Bridge.lak_noninjectiveagreementTAG_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lak_noninjectiveagreementTAG_full

/--
info: 'Tamalean.Test.FullAttacker.Bridge.xs_key_unique_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms xs_key_unique_full

/--
info: 'Tamalean.Test.FullAttacker.Bridge.dh_ni_agreement_init_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dh_ni_agreement_init_full

end Tamalean.Test.FullAttacker.Bridge
