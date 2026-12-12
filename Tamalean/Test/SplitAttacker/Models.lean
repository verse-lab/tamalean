module

public import Tamalean.Core.SplitAttacker.Statements
public import Tamalean.Core.SplitAttacker.Bridge
public import Tamalean.Core.SplitAttacker.Checks
public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.Xor.Model
public import Tamalean.Test.Sources.MultisetSources

/-!
# Four generated models, rebuilt as models

MinimalPSK (no builtin), Dh (Diffie–Hellman, with a ground equation), LAK06 (xor) and
MultisetSecrecy (multiset), each written as a `DYModel` from the generated code's protocol rules
and equations.  For each:

* the split model's registry has the generated registry's rules, in the same order;
* the model's equations and union symbols are the generated registry's;
* the kind check passes;
* the model's all-traces statement is the statement the generated lemmas have today,
  `ModuloTheory.Holds registry.textbook φ`, through `SplitAttackerModel.holds_iff_of_nil`.

The equations are given as the generated code has them: destructor equations, then ground ones.

Last, MinimalPSK's protocol against an attacker without `pub` is a `Model`, not a `DYModel`: a
model with its own meaning, which the engine proves no lemma of.
-/

namespace Tamalean.Test.SplitAttacker

open Tamalean.Core Tamalean.Core.SplitAttacker

variable {Sig : GProtocolSignature}

/-- Two registries with the same equations and unions whose protocol rules are the model's give
the model's statement: how a test model's statement is today's generated one. -/
theorem holds_iff_textbook (M : DYModel Sig) (registry : GRuleRegistry Sig)
    [ModuloTheory registry] (hnil : M.restrictions = [])
    (heq : ModuloTheory.equations registry = M.allEquations)
    (hu : ModuloTheory.unions registry = M.unions) (hr : registry.protocolRules = M.rules)
    (φ : TraceFormula Sig) :
    M.Holds φ ↔ ModuloTheory.Holds registry.textbook φ := by
  rw [SplitAttackerModel.holds_iff_of_nil M hnil]
  have h1 : (toSplitAttacker M).registry.textbook.rules = registry.textbook.rules := by
    rw [GRuleRegistry.textbook_rules, GRuleRegistry.textbook_rules,
      SplitAttackerModel.protocolRules_registry, hr, hu]
    rfl
  have h2 : ModuloTheory.equations (toSplitAttacker M).registry.textbook =
      ModuloTheory.equations registry.textbook := heq.symm
  unfold ModuloTheory.Holds
  rw [h1, h2]

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

def M1 : DYModel protocolSig where
  equations := axioms.map (eqOf ·.rule)
  rules := registry.protocolRules
  protocol := by decide +kernel

example : (toSplitAttacker M1).registry.rules = registry.rules := by decide +kernel
example : M1.allEquations = ModuloTheory.equations registry := rfl
example : M1.unions = ModuloTheory.unions registry := rfl
example : (toSplitAttacker M1).wellKinded = true := by decide +kernel
example (φ : TraceFormula protocolSig) : M1.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M1 registry rfl rfl rfl rfl φ

/-! The generated code will read `def split := toSplitAttacker model` and
`abbrev registry := split.registry`.  An instance declared on the `abbrev` serves a statement over
the split model; one declared on a plain `def` would not be found. -/

def split1 : SplitAttackerModel protocolSig := toSplitAttacker M1
abbrev registry1 : GRuleRegistry protocolSig := split1.registry
instance : RegistryCarrier registry1 := ⟨RegistryCarrier.theory registry⟩
example : Prop := split1.Holds .tt

end MinimalPSK

section Dh

open Tamalean.Examples.DH.Dh

def M2 : DYModel protocolSig where
  builtins := [.diffieHellman theorySymbols]
  equations := axioms.map (eqOf ·.rule) ++ groundRules.rules.map eqOf
  rules := registry.protocolRules
  protocol := by decide +kernel

example : (toSplitAttacker M2).registry.rules = registry.rules := by decide +kernel
example : M2.allEquations = ModuloTheory.equations registry := rfl
example : M2.unions = ModuloTheory.unions registry := rfl
example : (toSplitAttacker M2).wellKinded = true := by decide +kernel
example (φ : TraceFormula protocolSig) : M2.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M2 registry rfl rfl rfl rfl φ

end Dh

section LAK06

open Tamalean.Examples.Xor.LAK06

def M3 : DYModel protocolSig where
  builtins := [.xor .xor .zero]
  equations := axioms.map (eqOf ·.rule)
  rules := registry.protocolRules
  protocol := by decide +kernel

example : (toSplitAttacker M3).registry.rules = registry.rules := by decide +kernel
example : M3.allEquations = ModuloTheory.equations registry := rfl
example : M3.unions = ModuloTheory.unions registry := rfl
example : (toSplitAttacker M3).wellKinded = true := by decide +kernel
example (φ : TraceFormula protocolSig) : M3.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M3 registry rfl rfl rfl rfl φ

end LAK06

section MultisetSecrecy

open Tamalean.Test.Sources.MultisetSecrecy

def M4 : DYModel protocolSig where
  builtins := [.multiset theorySymbols]
  equations := axioms.map (eqOf ·.rule)
  rules := registry.protocolRules
  protocol := by decide +kernel

example : (toSplitAttacker M4).registry.rules = registry.rules := by decide +kernel
example : M4.allEquations = ModuloTheory.equations registry := rfl
example : M4.unions = ModuloTheory.unions registry := rfl
example : (toSplitAttacker M4).wellKinded = true := by decide +kernel
example (φ : TraceFormula protocolSig) : M4.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  holds_iff_textbook M4 registry rfl rfl rfl rfl φ

end MultisetSecrecy

/-! ## A model with another attacker -/

/-- MinimalPSK's protocol against an attacker without `pub`. -/
def noPub : Model Tamalean.Examples.Minimal.MinimalPSK.protocolSig :=
  { M1.toModel with attacker := M1.attacker.filter (·.rule.name != "pub") }

example : noPub.attacker.length + 1 = M1.attacker.length := by decide +kernel

end Tamalean.Test.SplitAttacker
