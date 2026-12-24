module

public import Tamalean.Metatheory
public import Tamalean.Test.Textbook.DestructorConstructions.Bridge
public import Tamalean.Test.Textbook.DestructorConstructions.DH
public import Tamalean.Test.Textbook.DestructorConstructions.Xor
public import Tamalean.Test.Textbook.DestructorConstructions.Multiset
public import Tamalean.Test.Attacker.UnionGap
public import Tamalean.Test.Redundancy.UnionElements
meta import Tamalean.Metatheory
meta import Tamalean.Test.Textbook.DestructorConstructions.Bridge
meta import Tamalean.Test.Textbook.DestructorConstructions.DH
meta import Tamalean.Test.Textbook.DestructorConstructions.Xor
meta import Tamalean.Test.Textbook.DestructorConstructions.Multiset
meta import Tamalean.Test.Attacker.UnionGap
meta import Tamalean.Test.Redundancy.UnionElements
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The bridge to the textbook attacker

The textbook attacker has one knowledge fact, `K`, and applies any function symbol
(`GRuleRegistry.textbook`).  A model meets the bridge's requirement when every rule of the split
attacker that is neither one of the shared ones nor a construction rule is derived by applications
and at most one equation of the model (`TextbookAttacker.okB`, decided by the kernel).  The
models without an equational builtin, with ground equations, over Diffie-Hellman, over xor and
over multiset union meet it; over a union the textbook attacker takes a union apart, as the split
attacker's `d_union` does over `KD`, and the model meets the union laws too
(`TextbookAttacker.UnionRequirements`).
Lemmas proved on the bridge's internal step with a construction rule for every destructor
(`GRuleRegistry.withDestructorConstructions`) then hold against the textbook attacker, and the
other way round (`ModuloTheory.holds_textbook_iff`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.Bridge

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal

/-! ## MinimalPSK -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Textbook.DestructorConstructions.Bridge

/-- **MinimalPSK meets the textbook bridge's requirement**, decided by the kernel. -/
theorem ok : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- MinimalPSK has no union. -/
theorem noUnions : TextbookAttacker.UnionLaws registry := Or.inl (by decide +kernel)

/-- **Nonce secrecy holds against the textbook attacker**, from the lemma against the split attacker
with destructor constructions. -/
theorem nonce_secrecy_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% CertifiedProofs.nonce_secrecy) :=
  (ModuloTheory.holds_textbook_iff ok noUnions (by decide)).mpr nonce_secrecy_full

/-- Injective agreement for the initiator, against the textbook attacker. -/
theorem injective_agreement_A_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% CertifiedProofs.injective_agreement_A) :=
  (ModuloTheory.holds_textbook_iff ok noUnions (by decide)).mpr injective_agreement_A_full

/-- **Straight from the registry's attacker**, the one the prover searches: the textbook bridge
followed by the way back from the registry with destructor constructions. -/
example : ModuloTheory.Holds registry.textbook (formula_of% CertifiedProofs.nonce_secrecy) ↔
    ModuloTheory.Holds registry (formula_of% CertifiedProofs.nonce_secrecy) :=
  ModuloTheory.holds_textbook_iff_registry ok noUnions requirements (by decide)

/-- **An exists-trace lemma**: a witness against the registry's attacker gives one against the
textbook attacker. -/
example (h : ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) :
    ModuloTheory.Sat registry.textbook (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) :=
  (ModuloTheory.sat_textbook_iff_registry ok noUnions requirements (by decide)).mpr h

/-- **A formula with a `KU` action is outside the bridge, and has to be**: `Ex #i. KU('a') @ #i` has
a witness against the split attacker with destructor constructions (its `pub` step) and none against
the textbook attacker. -/
example : (TextbookAttacker.kuFormula (Sig := protocolSig) "a").bridgeableB = false := by
  decide +kernel

example : ¬ (ModuloTheory.Sat registry.textbook (TextbookAttacker.kuFormula "a") ↔
    ModuloTheory.Sat registry.withDestructorConstructions (TextbookAttacker.kuFormula "a")) :=
  ModuloTheory.sat_kuFormula_textbook_ne (TextbookAttacker.ok_of_okB ok) "a"

/-- **No rule below the textbook attacker concludes `K`**: MinimalPSK's registry, from the split the
frontend proves of every model, the kernel's check agreeing, and its registry with destructor
constructions. -/
theorem noKB : registry.noKB = true := registry_split.noKB

example : registry.noKB = true := by decide +kernel

example : registry.withDestructorConstructions.noKB = true := by
  rw [GRuleRegistry.noKB_withDestructorConstructions]
  exact noKB

/-- **So no state of MinimalPSK's traces holds a `K` fact**, over normal forms and modulo the
equations. -/
example {dt : GDetailedTrace protocolSig} {s : GState protocolSig}
    (h : GSteps registry initialState dt s) : s.NoK :=
  GRuleRegistry.noK_of_reachable noKB h

example {dt : QTrace protocolSig} {s : QState (ModuloTheory.equations registry)}
    (h : QSteps registry.rules _ (qInitialState _) dt s) : s.NoK :=
  GRuleRegistry.qNoK_of_reachable noKB h

end MinimalPSK

/-! ## `minimal.spthy`, as the `.spthy` reader states it -/

section Spthy

open Tamalean.Test.Spthy.MinimalExample Tamalean.Test.Textbook.DestructorConstructions.Bridge

theorem spthyOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- `minimal.spthy`'s `nonce_secrecy`, against the textbook attacker. -/
theorem spthy_nonce_secrecy_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% Lemmas.nonce_secrecy) :=
  (ModuloTheory.holds_textbook_iff spthyOk (Or.inl (by decide +kernel)) (by decide)).mpr
    spthy_nonce_secrecy_full

end Spthy

/-! ## A model with ground equations

`builtins: signing`: the split attacker's rules for `verify` are derived through the ground
equation `verify(sign(m, k), m, pk(k)) = true`. -/

section Ground

open Tamalean.Test.Textbook.DestructorConstructions.Bridge.SigModel Tamalean.Test.Textbook.DestructorConstructions.Bridge

theorem sigOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- Each key is generated once, against the textbook attacker. -/
theorem key_unique_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% key_unique) :=
  (ModuloTheory.holds_textbook_iff sigOk (Or.inl (by decide +kernel)) (by decide)).mpr
    key_unique_full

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
      (formula_of% Tamalean.Test.Textbook.DestructorConstructions.DH.dh_ni_agreement_init_full) :=
  (ModuloTheory.holds_textbook_iff dhOk (Or.inl (by decide +kernel)) (by decide)).mpr
    Tamalean.Test.Textbook.DestructorConstructions.DH.dh_ni_agreement_init_full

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
  (ModuloTheory.holds_textbook_iff lakOk (Or.inl (by decide +kernel)) (by decide)).mpr
    Tamalean.Test.Textbook.DestructorConstructions.Xor.lak_noninjectiveagreementTAG_full

end Xor

/-! ## Multiset union

The split attacker's `d_mun` takes a part out of a union whose `KD` it has; the textbook attacker
takes a part out of a union he knows, `[K(x ++ y)] --> [K(x)]` (`Theories.Multiset.takeApart`,
`d_union` over `K`).  The simulation of the textbook attacker by the split attacker with destructor
constructions needs the union laws (`TextbookAttacker.UnionRequirements`): the decided part, the
normalizer read through the destructor equations, the union a union of the carrier, and a theory
that does not cancel. -/

section Multiset

open Tamalean.Test.Sources.MultisetSecrecy Tamalean.Test.Textbook.DestructorConstructions.Multiset

/-- The textbook attacker of `multiset_secrecy.spthy` takes the union apart: the model's equations
name the multiset theory's symbol as their union symbol. -/
example : ModuloTheory.unions registry = [theorySymbols] := rfl

example : ModuloTheory.unionSymbols registry = [Fun.mun] := by decide +kernel

example : (registry.textbook.rules.map (·.name)).contains "take_apart_mun" = true := by
  decide +kernel

theorem msOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- **`multiset_secrecy.spthy` meets the union laws.** -/
theorem msUnion : TextbookAttacker.UnionRequirements registry destructors where
  ok := by decide +kernel
  normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
    (RTheory.ofAC_unionAt_of_not_opaque _)
  carrier u hu := by
    have h : ModuloTheory.unionSymbols registry = [Fun.mun] := by decide +kernel
    rw [h, List.mem_singleton] at hu
    subst hu
    exact (RTheory.withDestructors_unionAt _ _ _ _ (Tamalean.Metatheory.Theories.Multiset.unionAt _)).carrier
      (RTheory.unionRoots _ (by decide +kernel) _)
  noCancel := GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
    (RTheory.ofAC_unionAt_of_not_opaque _)

/-- **The key is secret against the textbook attacker**, from the lemma against the split attacker
with destructor constructions. -/
theorem ms_key_secret_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% key_secret) :=
  (ModuloTheory.holds_textbook_iff msOk (Or.inr ⟨_, msUnion⟩) (by decide)).mpr ms_key_secret_full

end Multiset

/-! ## The other models over multiset union

The check and the decided part of the union laws (`TextbookAttacker.unionOkB`) hold for the other
models over multiset union: `multiset_forward.spthy`, whose protocol rule takes a union apart,
`union_elements.spthy`, and a model with a ground equation over the union, whose destructor
equation yields a constant.  They meet the union laws too, as `multiset_secrecy.spthy` does. -/

section OtherUnions

open Tamalean.Test.Sources Tamalean.Test.Redundancy

example : TextbookAttacker.okB MultisetForward.registry
      (ModuloTheory.equations MultisetForward.registry) = true ∧
    TextbookAttacker.unionOkB MultisetForward.registry MultisetForward.destructors = true := by
  decide +kernel

example : TextbookAttacker.okB UnionElements.registry
      (ModuloTheory.equations UnionElements.registry) = true ∧
    TextbookAttacker.unionOkB UnionElements.registry UnionElements.destructors = true := by
  decide +kernel

example : TextbookAttacker.okB GroundUnion.registry
      (ModuloTheory.equations GroundUnion.registry) = true ∧
    TextbookAttacker.unionOkB GroundUnion.registry GroundUnion.destructors = true := by
  decide +kernel

/-- `multiset_forward.spthy` meets the union laws. -/
example : TextbookAttacker.UnionLaws MultisetForward.registry :=
  Or.inr ⟨MultisetForward.destructors,
    { ok := by decide +kernel
      normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _)
      carrier := fun u hu => by
        have h : ModuloTheory.unionSymbols MultisetForward.registry = [MultisetForward.Fun.mun] :=
          by decide +kernel
        rw [h, List.mem_singleton] at hu
        subst hu
        exact (RTheory.withDestructors_unionAt _ _ _ _
          (Tamalean.Metatheory.Theories.Multiset.unionAt _)).carrier
          (RTheory.unionRoots _ (by decide +kernel) _)
      noCancel := GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _) }⟩

/-- `union_elements.spthy` meets the union laws. -/
example : TextbookAttacker.UnionLaws UnionElements.registry :=
  Or.inr ⟨UnionElements.destructors,
    { ok := by decide +kernel
      normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _)
      carrier := fun u hu => by
        have h : ModuloTheory.unionSymbols UnionElements.registry = [UnionElements.Fun.mun] :=
          by decide +kernel
        rw [h, List.mem_singleton] at hu
        subst hu
        exact UnionElements.registryUnionElements.carrier
      noCancel := GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _) }⟩

/-- The model with a ground equation over the union meets the union laws: the ground layer over
the union's. -/
example : TextbookAttacker.UnionLaws GroundUnion.registry :=
  Or.inr ⟨GroundUnion.destructors,
    { ok := by decide +kernel
      normal := GTheory.destructorNormal_addGround_theory _ _ _ _ _ _ (by decide) (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _)
      carrier := fun u hu => by
        have h : ModuloTheory.unionSymbols GroundUnion.registry = [GroundUnion.Fun.mun] :=
          by decide +kernel
        rw [h, List.mem_singleton] at hu
        subst hu
        exact GroundUnion.registryUnionElements.carrier
      noCancel := GTheory.noCancel_addGround_theory _ _ _ _ _ _ (by decide) (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _) }⟩

end OtherUnions

/-! ## A hand-built model over multiset union

The textbook attacker takes the rule that takes a union apart from the model's theory alone.  The
registry below has no rule at all, so no union deconstruction either, and its equations are those
of the multiset theory over the union `mun` (`Tamalean.Metatheory.Theories.Multiset.moduloTheory`), which
name `mun` as their union symbol.  The same signature with no equations gets no such rule. -/

namespace HandBuilt

inductive Fun | mun | h
  deriving DecidableEq

/-- A binary `mun`, a unary `h`, and no protocol facts or actions. -/
def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .mun => 2 | .h => 1
  funName | .mun => "mun" | .h => "h"
  funSymbols := [.mun, .h]
  FactSym := Empty
  ActionSym := Empty
  factArity := fun f => f.elim
  actionArity := fun a => a.elim
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName := fun a => a.elim

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig.toGTermSignature := .none _

/-- The symbol of the multiset theory. -/
def theorySymbols : Tamalean.Engine.Theories.Multiset.Symbols sig.toGTermSignature :=
  ⟨.mun, rfl⟩

/-- No rule; its equations are the multiset theory's, its normalizer the multiset normalizer. -/
def registry : GRuleRegistry sig where
  rules := []

instance : ModuloTheory registry := Tamalean.Metatheory.Theories.Multiset.moduloTheory registry theorySymbols

instance : RegistryCarrier registry := ⟨Tamalean.Metatheory.Theories.Multiset.theory sig theorySymbols⟩

instance : LawfulCarrier registry := Tamalean.Metatheory.Theories.Multiset.lawfulCarrier registry rfl rfl

/-- **The textbook attacker takes the union apart**, at the symbol the theory names. -/
example : Theories.Multiset.takeApart sig theorySymbols ∈ registry.textbook.rules :=
  registry.takeApart_mem_textbook (List.mem_singleton_self _)

example : registry.textbook.rules.map (·.name) =
    ["fr", "recv", "isend", "pub", "fresh", "apply_mun", "apply_h", "take_apart_mun"] := by
  decide +kernel

/-- No rule, over the free theory. -/
def freeRegistry : GRuleRegistry sig := { rules := [] }

/-- The free theory's equations, none, with no union symbol (the default). -/
instance : ModuloTheory freeRegistry where
  equations := []

instance : RegistryCarrier freeRegistry := RegistryCarrier.free freeRegistry

instance : LawfulCarrier freeRegistry := LawfulCarrier.ofFree freeRegistry rfl rfl

/-- **Without the multiset theory the textbook attacker takes nothing apart.** -/
example : freeRegistry.textbook.rules.map (·.name) =
    ["fr", "recv", "isend", "pub", "fresh", "apply_mun", "apply_h"] := by
  decide +kernel

end HandBuilt

/-! ## Tamarin's attack over a union, against the textbook attacker

`union_gap.spthy`: the attacker receives `~s ++ 'a'` and takes `~s` out of the union by `d_union`,
so Tamarin's implementation falsifies `secret_s`.  The reader states the lemma against the textbook
attacker, and the attack refutes it there (`secret_s_attack`): the attack is a trace of the split
attacker, which the bridge one way takes to the textbook attacker, whose rule that takes a union
apart takes `~s` out. -/

section UnionGap

open Tamalean.Test.Attacker.UnionGap

theorem ugOk : TextbookAttacker.okB registry (ModuloTheory.equations registry) = true := by
  decide +kernel

/-- `union_gap.spthy` meets the union laws, so the bridge covers it in both directions. -/
example : TextbookAttacker.UnionLaws registry :=
  Or.inr ⟨destructors,
    { ok := by decide +kernel
      normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _)
      carrier := fun u hu => by
        have h : ModuloTheory.unionSymbols registry = [Fun.mun] := by decide +kernel
        rw [h, List.mem_singleton] at hu
        subst hu
        exact registryUnionElements.carrier
      noCancel := GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
        (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))
        (RTheory.ofAC_unionAt_of_not_opaque _) }⟩

/-- **`secret_s` does not hold against the textbook attacker**, by the model's bridge. -/
theorem secret_s_not_textbook :
    ¬ ModuloTheory.Holds registry.textbook (formula_of% Lemmas.secret_s) :=
  fun h => secret_s_attack ((model_holds_iff (by decide +kernel)).mpr h)

end UnionGap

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

/--
info: 'Tamalean.Test.Textbook.Bridge.ms_key_secret_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ms_key_secret_textbook

/--
info: 'Tamalean.Test.Textbook.Bridge.secret_s_not_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret_s_not_textbook

end Tamalean.Test.Textbook.Bridge
