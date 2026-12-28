module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.CertifiedProofs

/-!
# The registry with a construction rule for every destructor

`GRuleRegistry.withDestructorConstructions` (`Tamalean/Metatheory/Textbook/DestructorConstructions/`) adds to a registry the
construction rule of every destructor symbol, Tamarin's `c_sdec`, `c_fst`, …  What is checked here:

* the registry with destructor constructions of MinimalPSK: the three rules it adds (`ku_fst`,
  `ku_snd`, `ku_sdec`) after the registry's rules, which keep their indices; a construction rule for
  every function symbol; its flag, which says it is not constructor-only, and the proof that it is
  not;
* a trace of the split attacker with destructor constructions that is no trace of the registry's: on
  a one-rule model that logs what it receives, the attacker builds the stuck term `sdec('a', 'b')`
  with `ku_sdec` and sends it, a witness the kernel checks (`witness`);
* the inclusion: a trace of the registry is a trace of the registry with destructor constructions,
  so MinimalPSK's `executable` holds for the split attacker with destructor constructions, and an
  attack on the one-rule model is an attack on its registry with destructor constructions, through
  the lemma or by the same witness, whose rule indices are unchanged.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.DestructorConstructions

open Tamalean.Metatheory Tamalean.Engine

/-! ## MinimalPSK's registry with destructor constructions -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- The registry with destructor constructions is the registry's rules, then three destructor
constructions: implicit pairing's projections and the decryption, in the order the model declares
its symbols. -/
example : registry.withDestructorConstructions.rules.length = registry.rules.length + 3 := by
  decide

example : (registry.withDestructorConstructions.rules.drop registry.rules.length).map
    (toString ·.rule) =
    ["ku_fst: [KU(?0)] --[KU(fst(?0))]-> [KU(fst(?0))]",
     "ku_snd: [KU(?0)] --[KU(snd(?0))]-> [KU(snd(?0))]",
     "ku_sdec: [KU(?0), KU(?1)] --[KU(sdec(?0, ?1))]-> [KU(sdec(?0, ?1))]"] := by
  decide +kernel

/-- The registry's rules keep their indices. -/
example : registry.withDestructorConstructions.rules.take registry.rules.length =
    registry.rules :=
  List.take_left' rfl

/-- A construction rule for every function symbol: the registry's for the constructors, the
added ones for the destructors. -/
example : ∀ f : Fun, ∃ lr ∈ registry.withDestructorConstructions.rules,
    lr.rule = AttackerRules.kuApplyRule protocolSig f ∧ lr.role = .attacker :=
  registry.kuApplyRule_mem_withDestructorConstructions rfl

/-- The registry's flag says that it is constructor-only, as the frontend proved once; that of the
registry with destructor constructions says nothing of the kind, and it is not. -/
example : registry.constructorOnly = true := rfl
example : registry.withDestructorConstructions.constructorOnly = false := rfl
example : ¬ registry.withDestructorConstructions.ConstructorOnly :=
  registry.not_constructorOnly_withDestructorConstructions (d := Fun.sdec) rfl

/-- The statements over the registry with destructor constructions are about the registry's
equations. -/
example : ModuloTheory.equations registry.withDestructorConstructions =
    ModuloTheory.equations registry := rfl

/-- `executable` against the registry's attacker, by the trace `certify` builds. -/
theorem executable_registry :
    ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-- **`executable` holds against the split attacker with destructor constructions**: the trace
`certify` built for the registry is a trace of the registry with destructor constructions.  The
inclusion is applied by hand here; on the lemma stated against the textbook attacker, `certify`
applies the bridge from it one way itself (`CertifiedProofs.executable`). -/
theorem executable_full :
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) :=
  ModuloTheory.sat_withDestructorConstructions_of_sat executable_registry

end MinimalPSK

/-! ## A stuck term in a trace

A one-rule model that logs every message it receives.  The registry's attacker sends what it
constructs at constructor symbols, or receives; the split attacker with destructor constructions can
also send the stuck term `sdec('a', 'b')`, which `ku_sdec` builds from the public names `'a'` and
`'b'`. -/

tamarin_theory StuckTerm
builtins: symmetric-encryption
rule Receive: [ In(x) ] --[ Got(x) ]-> [ ]
end

namespace StuckTerm

abbrev Term := protocolSig.GTerm

def a : Term := .const "a"
def b : Term := .const "b"

/-- The stuck term `sdec('a', 'b')`: its equation does not apply, so it is its own normal form. -/
def stuck : Term := .func Fun.sdec [a, b]

example : registry.theory.normTerm stuck = stuck := by decide +kernel

/-- The destructor constructions this model's registry with destructor constructions adds:
decryption and the projections. -/
example : (AttackerRules.destructorConstructions protocolSig).map (·.name) =
    ["ku_fst", "ku_snd", "ku_sdec"] := by decide +kernel

/-- "Some message received is `sdec('a', 'b')`." -/
def receivesStuck : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.and (.action (.ProtoAction .Got [.metaVar ⟨0⟩]) ⟨0⟩)
    (.mEq (.metaVar ⟨0⟩) (.func Fun.sdec [.const "a", .const "b"]))))

/-- The trace: the attacker knows `'a'` and `'b'`, builds `sdec('a', 'b')` with `ku_sdec`, a rule
of the registry with destructor constructions only, sends it, and `Receive` logs it. -/
def stuckTrace : List (Witness.StepD protocolSig) :=
  Witness.ofNamed registry.withDestructorConstructions
    [("pub", [a]), ("pub", [b]), ("ku_sdec", [a, b]), ("isend", [stuck]),
     ("Receive", [stuck])]

/-- **The split attacker with destructor constructions sends a stuck term**: a trace of the registry
with destructor constructions receives `sdec('a', 'b')`, kernel-checked. -/
theorem receivesStuck_full :
    ModuloTheory.Sat registry.withDestructorConstructions receivesStuck := by
  witness stuckTrace

/-- The registry has no `ku_sdec`, so against its attacker the same steps are no trace. -/
example : registry.rules.findIdx (·.name == "ku_sdec") = registry.rules.length := by
  decide +kernel

example : True := by
  fail_if_success
    have : ModuloTheory.Sat registry receivesStuck := by
      witness (Witness.ofNamed registry
        [("pub", [a]), ("pub", [b]), ("ku_sdec", [a, b]), ("isend", [stuck]),
         ("Receive", [stuck])])
  trivial

/-! ## An attack lifted -/

/-- "Nothing is ever received." -/
def neverReceives : TraceFormula protocolSig :=
  .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.neg (.action (.ProtoAction .Got [.metaVar ⟨0⟩]) ⟨0⟩)))

/-- The attacker sends the public name `'a'`. -/
def sendA : List (Witness.StepD protocolSig) :=
  Witness.ofNamed registry [("pub", [a]), ("isend", [a]), ("Receive", [a])]

/-- An attack on the registry. -/
theorem receives : ¬ ModuloTheory.Holds registry neverReceives := by
  witness sendA

/-- **The attack lifts** to the registry with destructor constructions, through the inclusion. -/
example : ¬ ModuloTheory.Holds registry.withDestructorConstructions neverReceives :=
  ModuloTheory.not_holds_withDestructorConstructions_of_not_holds receives

/-- The same witness, unchanged, is an attack on the registry with destructor constructions: its
steps name rules by their index in the registry, which the registry with destructor constructions
keeps. -/
example : ¬ ModuloTheory.Holds registry.withDestructorConstructions neverReceives := by
  witness sendA

end StuckTerm

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.StuckTerm.receivesStuck_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StuckTerm.receivesStuck_full

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.StuckTerm.receives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms StuckTerm.receives

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.executable_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms executable_full

end Tamalean.Test.Textbook.DestructorConstructions
