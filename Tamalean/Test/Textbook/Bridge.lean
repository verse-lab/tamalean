module

public import Tamalean.Core
public import Tamalean.Test.FullAttacker.Bridge
public import Tamalean.Test.FullAttacker.DH
public import Tamalean.Test.FullAttacker.Xor
public import Tamalean.Test.FullAttacker.Multiset
meta import Tamalean.Core
meta import Tamalean.Test.FullAttacker.Bridge
meta import Tamalean.Test.FullAttacker.DH
meta import Tamalean.Test.FullAttacker.Xor
meta import Tamalean.Test.FullAttacker.Multiset
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The bridge to the textbook attacker

The textbook attacker has one knowledge fact, `K`, and applies any function symbol
(`GRuleRegistry.textbook`).  A model meets the bridge's requirement when every rule of the split
attacker that is neither one of the shared ones nor a construction rule is derived by applications
and at most one equation of the model (`TextbookAttacker.okB`, decided by the kernel).  The
models without an equational builtin, with ground equations, over Diffie-Hellman and over xor
meet it; a model over multiset union does not, since its attacker extracts the elements of a
union.  Lemmas proved against the full attacker then hold against the textbook attacker, and
the other way round (`ModuloTheory.holds_textbook_iff`).
-/

@[expose] public section

namespace Tamalean.Test.Textbook.Bridge

open Tamalean.Core Tamalean.Examples.Minimal

/-! ## MinimalPSK -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.FullAttacker.Bridge

/-- **MinimalPSK meets the textbook bridge's requirement**, decided by the kernel. -/
theorem ok : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- **Nonce secrecy holds against the textbook attacker**, from the lemma against the full
attacker. -/
theorem nonce_secrecy_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% CertifiedProofs.nonce_secrecy) :=
  (ModuloTheory.holds_textbook_iff ok (by decide)).mpr nonce_secrecy_full

/-- Injective agreement for the initiator, against the textbook attacker. -/
theorem injective_agreement_A_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% CertifiedProofs.injective_agreement_A) :=
  (ModuloTheory.holds_textbook_iff ok (by decide)).mpr injective_agreement_A_full

/-- **Straight from the registry's attacker**, the one the prover searches: the textbook bridge
followed by the full attacker's. -/
example : ModuloTheory.Holds registry.textbook (formula_of% CertifiedProofs.nonce_secrecy) ↔
    ModuloTheory.Holds registry (formula_of% CertifiedProofs.nonce_secrecy) :=
  ModuloTheory.holds_textbook_iff_registry ok requirements (by decide)

/-- **An exists-trace lemma**: a witness against the registry's attacker gives one against the
textbook attacker. -/
example (h : ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) :
    ModuloTheory.Sat registry.textbook (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) :=
  (ModuloTheory.sat_textbook_iff_registry ok requirements (by decide)).mpr h

/-- **A formula with a `KU` action is outside the bridge, and has to be**: `Ex #i. KU('a') @ #i`
has a witness against the full attacker (its `pub` step) and none against the textbook
attacker. -/
example : (TextbookAttacker.kuFormula (Sig := protocolSig) "a").bridgeableB = false := by
  decide +kernel

example : ¬ (ModuloTheory.Sat registry.textbook (TextbookAttacker.kuFormula "a") ↔
    ModuloTheory.Sat registry.withDestructorConstructions (TextbookAttacker.kuFormula "a")) :=
  ModuloTheory.sat_kuFormula_textbook_ne (TextbookAttacker.ok_of_okB ok) "a"

end MinimalPSK

/-! ## `minimal.spthy`, as the `.spthy` reader states it -/

section Spthy

open Tamalean.Test.Spthy.MinimalExample Tamalean.Test.FullAttacker.Bridge

theorem spthyOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- `minimal.spthy`'s `nonce_secrecy`, against the textbook attacker. -/
theorem spthy_nonce_secrecy_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% Lemmas.nonce_secrecy) :=
  (ModuloTheory.holds_textbook_iff spthyOk (by decide)).mpr spthy_nonce_secrecy_full

end Spthy

/-! ## A model with ground equations

`builtins: signing`: the split attacker's rules for `verify` are derived through the ground
equation `verify(sign(m, k), m, pk(k)) = true`. -/

section Ground

open Tamalean.Test.FullAttacker.Bridge.SigModel Tamalean.Test.FullAttacker.Bridge

theorem sigOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- Each key is generated once, against the textbook attacker. -/
theorem key_unique_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% key_unique) :=
  (ModuloTheory.holds_textbook_iff sigOk (by decide)).mpr key_unique_full

end Ground

/-! ## Diffie-Hellman

The split attacker's `d_exp` (from `KD(x^y)` and `KU(y⁻¹)`, `KD(x)`) is derived: the textbook
attacker builds `(x^y)^(y⁻¹)`, which is `x` modulo the group's equations. -/

section DH

theorem dhgOk : TextbookAttacker.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry
    (ModuloTheory.equations Tamalean.Test.Frontend.Builtins.FbDHG.registry) = true := by
  decide +kernel

theorem grdhOk : TextbookAttacker.okB Tamalean.Test.Frontend.GroundEquations.GrDH.registry
    (ModuloTheory.equations Tamalean.Test.Frontend.GroundEquations.GrDH.registry) = true := by
  decide +kernel

open Tamalean.Examples.DH.Dh in
theorem dhOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- **`dh.spthy`'s `ni_agreement_init` holds against the textbook attacker.** -/
theorem dh_ni_agreement_init_textbook :
    ModuloTheory.Holds Tamalean.Examples.DH.Dh.registry.textbook
      (formula_of% Tamalean.Test.FullAttacker.DH.dh_ni_agreement_init_full) :=
  (ModuloTheory.holds_textbook_iff dhOk (by decide)).mpr
    Tamalean.Test.FullAttacker.DH.dh_ni_agreement_init_full

end DH

/-! ## xor

The split attacker's `d_xor` (from `KD(x ⊕ y)` and `KU(y)`, `KD(x)`) is derived: the textbook
attacker builds `(x ⊕ y) ⊕ y`, which is `x` modulo xor's equations. -/

section Xor

theorem xorOk : TextbookAttacker.okB Tamalean.Test.Frontend.Builtins.FbXor.registry
    (ModuloTheory.equations Tamalean.Test.Frontend.Builtins.FbXor.registry) = true := by
  decide +kernel

theorem lakOk : TextbookAttacker.okB Tamalean.Examples.Xor.LAK06.registry
    (ModuloTheory.equations Tamalean.Examples.Xor.LAK06.registry) = true := by
  decide +kernel

/-- **LAK06's `noninjectiveagreementTAG` holds against the textbook attacker.** -/
theorem lak_agreementTAG_textbook :
    ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry.textbook
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula :=
  (ModuloTheory.holds_textbook_iff lakOk (by decide)).mpr
    Tamalean.Test.FullAttacker.Xor.lak_noninjectiveagreementTAG_full

end Xor

/-! ## Multiset union, outside the bridge

The split attacker's `d_mun` extracts an element of a union it knows.  The textbook attacker has
no rule for it: no application of a symbol and equation give an element of a union, so the
requirement fails. -/

open Tamalean.Test.Sources.MultisetSecrecy in
example : TextbookAttacker.okB registry (ModuloTheory.equations registry) = false := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.Bridge.dh_ni_agreement_init_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dh_ni_agreement_init_textbook

/--
info: 'Tamalean.Test.Textbook.Bridge.lak_agreementTAG_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lak_agreementTAG_textbook

end Tamalean.Test.Textbook.Bridge
