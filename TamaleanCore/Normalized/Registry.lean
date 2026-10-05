import TamaleanCore.Theory.Theory
import TamaleanCore.Syntax.Rule

/-!
# The registry

A protocol is its `GRuleRegistry`: the list of its rules (`GLawfulProtocolRule`,
`Rule.lean`) and the equational theory its forward semantics normalizes with (`GTheory`,
`Theory.lean`).  The theory-aware reading of a rule's side conditions,
`GTermCondition.evalT`, needs the theory, so it lives here as well.
-/

namespace TamaleanCore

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

-- ============================================================================
-- The registry
-- ============================================================================

/-- The protocol author supplies this registry explicitly: the value-level list
of rules that constitute the protocol, typically the framework's
`defaultAttackerRules` prepended to the protocol-specific rules.  The forward
semantics and the backward-search lookups are both derived from it. -/
structure GRuleRegistry (Sig : GProtocolSignature) where
  rules : List (GLawfulProtocolRule Sig)
  /-- The equational theory used by the forward semantics.  The identity
  carrier is a default, so existing free-algebra registries remain
  definitionally unchanged. -/
  theory : GTheory Sig := GTheory.free Sig

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

def names (registry : GRuleRegistry Sig) : List String :=
  registry.rules.map (·.name)

/-- Every registered rule passes its role's validity check — by construction,
since each `GLawfulProtocolRule` carries the proof. -/
theorem rules_valid (registry : GRuleRegistry Sig) :
    ∀ lawfulRule ∈ registry.rules, lawfulRule.rule.valid lawfulRule.role = true :=
  fun lawfulRule _ => lawfulRule.valid

end GRuleRegistry

end TamaleanCore
