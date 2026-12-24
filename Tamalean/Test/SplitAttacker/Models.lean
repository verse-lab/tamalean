module

public import Tamalean.Metatheory.SplitAttacker.Statements
public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.SplitAttacker.Checks
public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.Xor.Model
public import Tamalean.Test.Sources.MultisetSources

/-!
# Four generated models, rebuilt as models

MinimalPSK (no builtin), Dh (Diffie–Hellman, with a ground equation), LAK06 (xor) and
MultisetSecrecy (multiset), each written as a `DYModel` from the generated code's protocol rules
and equations.  For each:

* the model's split registry has the generated registry's rules, in the same order;
* the model's equations and unions are the generated registry's;
* the kind check passes, and the theories' attacker rules take the unions apart;
* the model's all-traces statement of a closed formula is the statement the generated lemmas have
  today, `ModuloTheory.Holds registry.textbook φ`, through `SplitAttacker.holds_iff_of_nil`.

The equations are given in the order the generated code has them: the model's own come in the
order it writes them.

Last, MinimalPSK's protocol against an attacker without `pub` is a `Model`, not a `DYModel`: a
model with its own meaning, which the engine proves no lemma of.
-/

namespace Tamalean.Test.SplitAttacker

open Tamalean.Metatheory Tamalean.Engine Tamalean.Spec

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Two registries with the same equations and unions whose protocol rules are the model's give
the model's statement: how a test model's statement is today's generated one. -/
theorem holds_iff_textbook (M : DYModel Sig) (registry : GRuleRegistry Sig)
    [ModuloTheory registry] (hU : SplitAttacker.TakesUnionsApart M)
    (hnil : M.restrictions = [])
    (heq : ModuloTheory.equations registry = M.equations)
    (hu : ModuloTheory.unions registry = SplitAttacker.unions M)
    (hr : registry.protocolRules = M.protocolRules)
    {φ : TraceFormula Sig} (hφ : (φ.toNNF true).closed = true) :
    M.Holds φ ↔ ModuloTheory.Holds registry.textbook φ := by
  rw [SplitAttacker.holds_iff_of_nil M hU hnil hφ]
  have h1 : (SplitAttacker.registry M).textbook.rules = registry.textbook.rules := by
    rw [GRuleRegistry.textbook_rules, GRuleRegistry.textbook_rules,
      SplitAttacker.protocolRules_registry, hr, hu]
    rfl
  have h2 : ModuloTheory.equations (SplitAttacker.registry M).textbook =
      ModuloTheory.equations registry.textbook := heq.symm
  unfold ModuloTheory.Holds
  rw [h1, h2]

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

def M1 : DYModel protocolSig where
  theories :=
    [{ symbols := axioms.map (·.rule.head), equations := axioms.map (SplitAttacker.eqOf ·.rule) }]
  protocolRules := registry.protocolRules
  protocol := by decide +kernel

example : (SplitAttacker.registry M1).rules = registry.rules := by decide +kernel
example : M1.equations = ModuloTheory.equations registry := rfl
example : SplitAttacker.unions M1 = ModuloTheory.unions registry := rfl
example : SplitAttacker.TakesUnionsApart M1 := rfl
example : SplitAttacker.wellKinded M1 = true := by decide +kernel
example {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    M1.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M1 registry rfl rfl rfl rfl rfl hφ

/-! The generated code reads `abbrev registry := SplitAttacker.registry model`.  An instance
declared on the `abbrev` serves a statement over the model's split registry; one declared on a
plain `def` would not be found. -/

abbrev registry1 : GRuleRegistry protocolSig := SplitAttacker.registry M1
instance : RegistryCarrier registry1 := ⟨RegistryCarrier.theory registry⟩
example : Prop := SplitAttacker.Holds M1 .tt

end MinimalPSK

section Dh

open Tamalean.Examples.DH.Dh

def M2 : DYModel protocolSig where
  theories := [Tamalean.Spec.Theories.DHGroup.theory .exp .mult .inv .one .DH_neutral,
    { symbols := axioms.map (·.rule.head) ++ groundRules.rules.map (·.head)
      -- pairing's, then `extract`, `verify` and the `exᵢ`, as `dh.spthy` writes them
      equations := (axioms.take 3).map (SplitAttacker.eqOf ·.rule) ++
        groundRules.rules.map SplitAttacker.eqOf ++ (axioms.drop 3).map (SplitAttacker.eqOf ·.rule) }]
  protocolRules := registry.protocolRules
  protocol := by decide +kernel

example : (SplitAttacker.registry M2).rules = registry.rules := by decide +kernel
example : M2.equations = ModuloTheory.equations registry := rfl
example : SplitAttacker.unions M2 = ModuloTheory.unions registry := rfl
example : SplitAttacker.TakesUnionsApart M2 := rfl
example : SplitAttacker.wellKinded M2 = true := by decide +kernel
example {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    M2.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M2 registry rfl rfl rfl rfl rfl hφ

end Dh

section LAK06

open Tamalean.Examples.Xor.LAK06

def M3 : DYModel protocolSig where
  theories := [Tamalean.Spec.Theories.Xor.theory .xor .zero,
    { symbols := axioms.map (·.rule.head), equations := axioms.map (SplitAttacker.eqOf ·.rule) }]
  protocolRules := registry.protocolRules
  protocol := by decide +kernel

example : (SplitAttacker.registry M3).rules = registry.rules := by decide +kernel
example : M3.equations = ModuloTheory.equations registry := rfl
example : SplitAttacker.unions M3 = ModuloTheory.unions registry := rfl
example : SplitAttacker.TakesUnionsApart M3 := rfl
example : SplitAttacker.wellKinded M3 = true := by decide +kernel
example {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    M3.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M3 registry rfl rfl rfl rfl rfl hφ

end LAK06

section MultisetSecrecy

open Tamalean.Test.Sources.MultisetSecrecy

def M4 : DYModel protocolSig where
  theories := [Tamalean.Spec.Theories.Multiset.theory .mun,
    { symbols := axioms.map (·.rule.head), equations := axioms.map (SplitAttacker.eqOf ·.rule) }]
  protocolRules := registry.protocolRules
  protocol := by decide +kernel

example : (SplitAttacker.registry M4).rules = registry.rules := by decide +kernel
example : M4.equations = ModuloTheory.equations registry := rfl
example : SplitAttacker.unions M4 = ModuloTheory.unions registry := rfl
example : SplitAttacker.TakesUnionsApart M4 := rfl
example : SplitAttacker.wellKinded M4 = true := by decide +kernel
example {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    M4.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M4 registry rfl rfl rfl rfl rfl hφ

end MultisetSecrecy

/-! ## A model with another attacker -/

/-- MinimalPSK's protocol against an attacker without `pub`. -/
def noPub : Model Tamalean.Examples.Minimal.MinimalPSK.protocolSig :=
  { M1.toModel with attacker := M1.attacker.filter (·.rule.name != "pub") }

example : noPub.attacker.length + 1 = M1.attacker.length := by decide +kernel

end Tamalean.Test.SplitAttacker
