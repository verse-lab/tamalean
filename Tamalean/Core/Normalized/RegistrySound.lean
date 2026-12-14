module

public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Attacker
import Tamalean.Core.Theory.TheorySound
public import Mathlib.Data.List.Basic

/-!
# The registry: the proofs

The congruence and substitution lemmas of `GTermCondition.evalT`, the validity of a registry's
rules, and the registry check that every rule is constructor-only (`GRuleRegistry.ConstructorOnly`,
decided by `constructorOnlyB`), with the proof that a registry built the standard way passes it,
and concludes no `K` (`GRuleRegistry.noKB_of_default`).  The code they are about is in
`Registry.lean`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Spec.Syntax

open Tamalean.Core

namespace GTermCondition

variable {TSig : GTermSignature}

/-- Theory-aware side-condition evaluation.  The condition is checked on the
same normalized term that can enter a trace or state. -/
def evalT {Sig : GProtocolSignature} (T : GTheory Sig)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) : Prop :=
  match c with
  | .isFresh t => (T.normTerm (t.eval tv)).IsFresh
  | .isConst t => (T.normTerm (t.eval tv)).IsConst

instance {Sig : GProtocolSignature} (T : GTheory Sig)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) :
    Decidable (c.evalT T tv) := by
  cases c <;> simp only [evalT] <;> infer_instance

theorem evalT_congr {Sig : GProtocolSignature} (T : GTheory Sig)
    {tv₁ tv₂ : Sig.TermValuation} (c : GTermCondition Sig.toGTermSignature)
    (h : ∀ id ∈ c.metas, tv₁ id = tv₂ id) : c.evalT T tv₁ ↔ c.evalT T tv₂ := by
  cases c with
  | isFresh t => rw [evalT, evalT, GTermPattern.eval_congr t h]
  | isConst t => rw [evalT, evalT, GTermPattern.eval_congr t h]

theorem evalT_subst {Sig : GProtocolSignature} (T : GTheory Sig)
    (σ : TermMetaId → Sig.GTermPattern)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) :
    (c.subst σ).evalT T tv ↔ c.evalT T (fun id => (σ id).eval tv) := by
  cases c <;> simp [subst, evalT, GTermPattern.eval_subst]

end GTermCondition

end Tamalean.Spec.Syntax

namespace Tamalean.Core

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

/-- Every registered rule passes its role's validity check — by construction,
since each `GLawfulProtocolRule` carries the proof. -/
theorem rules_valid (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    ∀ lawfulRule ∈ registry.rules, lawfulRule.rule.valid lawfulRule.role = true :=
  fun lawfulRule _ => lawfulRule.valid

/-! ## Constructor-only registries -/

/-- Every rule of the registry is constructor-only: what `constructorOnlyB` checks. -/
def ConstructorOnly (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ lawfulRule ∈ registry.rules, lawfulRule.rule.constructorOnly = true

/-- **The check is sound**, and complete: it decides `ConstructorOnly`. -/
theorem constructorOnly_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    registry.constructorOnlyB = true ↔ registry.ConstructorOnly := by
  simp [constructorOnlyB, ConstructorOnly]

instance (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Decidable registry.ConstructorOnly :=
  decidable_of_iff _ (constructorOnly_iff registry)

/-- **The registry's flag is sound** (`GRuleRegistry.constructorOnly_sound`). -/
theorem constructorOnly_of_flag {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : registry.constructorOnly = true) : registry.ConstructorOnly :=
  registry.constructorOnly_sound h

/-- A protocol rule is constructor-only by its validity, so a registry whose rules are all
protocol rules is constructor-only.  (An attacker rule need not be; `GProtocolRule.valid`.) -/
theorem rules_constructorOnly_of_protocol {rules : List (GLawfulProtocolRule Sig)}
    (h : ∀ lr ∈ rules, lr.role = .protocol) :
    ∀ lr ∈ rules, lr.rule.constructorOnly = true := by
  intro lr hlr
  have hv := lr.valid
  rw [h lr hlr] at hv
  exact GProtocolRule.constructorOnly_of_valid_protocol hv

end GRuleRegistry

variable {Sig : GProtocolSignature}

/-- **A registry built the standard way is constructor-only** as soon as the rules after the
default attacker are (`AttackerRules.defaultAttackerRules_constructorOnly`). -/
theorem GRuleRegistry.constructorOnly_of_default {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys unions ++ protoRules)
    (hproto : ∀ lr ∈ protoRules, lr.rule.constructorOnly = true) : registry.ConstructorOnly := by
  intro lr hlr
  rw [hrules, List.mem_append] at hlr
  rcases hlr with h | h
  · exact AttackerRules.defaultAttackerRules_constructorOnly Sig axioms thys unions lr h
  · exact hproto lr h

/-- The rule list of a registry built the standard way, with protocol rules after the default
attacker, is constructor-only: the proof of the flag the `tamarin_theory` frontend sets
(`GRuleRegistry.constructorOnly_sound`), whose one obligation, that the rules after the attacker
are protocol rules, it discharges by `decide`. -/
theorem GRuleRegistry.rules_constructorOnly_of_default_protocol
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrole : (protoRules.all fun lr => decide (lr.role = .protocol)) = true) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys unions ++ protoRules,
      lr.rule.constructorOnly = true := by
  intro lr hlr
  rw [List.mem_append] at hlr
  rcases hlr with h | h
  · exact AttackerRules.defaultAttackerRules_constructorOnly Sig axioms thys unions lr h
  · exact GRuleRegistry.rules_constructorOnly_of_protocol
      (fun r hr => of_decide_eq_true (List.all_eq_true.mp hrole r hr)) lr h

/-- **A registry built the standard way concludes no `K`** (`GRuleRegistry.noKB`): the default
attacker does not (`AttackerRules.defaultAttackerRules_noKB`), and a protocol rule does not either
(`GProtocolRule.noKB_of_valid_protocol`). -/
theorem GRuleRegistry.noKB_of_default {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys unions ++ protoRules)
    (hproto : ∀ lr ∈ protoRules, lr.role = .protocol) : registry.noKB = true := by
  rw [GRuleRegistry.noKB, List.all_eq_true, hrules]
  intro lr hlr
  rcases List.mem_append.mp hlr with h | h
  · exact AttackerRules.defaultAttackerRules_noKB Sig axioms thys unions lr h
  · have hv := lr.valid
    rw [hproto lr h] at hv
    exact GProtocolRule.noKB_of_valid_protocol hv

end Tamalean.Core
