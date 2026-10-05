import Tamalean.Engine.Normalized.Registry
import Tamalean.Core.Theory.TheorySound

/-!
# The registry: the proofs

The congruence and substitution lemmas of `GTermCondition.evalT`, and the validity of a registry's
rules.  The code they are about is in `Registry.lean`.
-/

namespace Tamalean.Core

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

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

/-- Every registered rule passes its role's validity check — by construction,
since each `GLawfulProtocolRule` carries the proof. -/
theorem rules_valid (registry : GRuleRegistry Sig) :
    ∀ lawfulRule ∈ registry.rules, lawfulRule.rule.valid lawfulRule.role = true :=
  fun lawfulRule _ => lawfulRule.valid

end GRuleRegistry

end Tamalean.Core
