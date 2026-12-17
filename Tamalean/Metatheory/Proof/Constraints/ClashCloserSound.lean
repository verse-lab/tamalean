module

public import Tamalean.Engine.Proof.Constraints.ClashCloser
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound

/-!
# Contradictory equations: the proofs

The soundness of the closer for a contradictory equation modulo the theory, with its examples.  The
code they are about is in `ClashCloser.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A realized constraint cannot be a theory-clashing equation.  The two-valuation form
of `GTheory.clashTerm_sound` is instantiated at the *same* valuation twice — the
equation and the clash test speak about one branch. -/
theorem clashEqConstraint_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    {c : Constraint Sig} (hc : c.holds registry dt tv iv π)
    (hchk : clashEqConstraint registry.theory c = true) : False := by
  cases c with
  | termCondition _
      | node _ _
      | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ =>
      simp [clashEqConstraint] at hchk
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp [clashEqConstraint] at hchk
          | true =>
              cases atom with
              | mEq lhs rhs =>
                  simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                    GTheory.TermEq] at hc
                  exact registry.theory.clashTerm_sound
                    (by simpa [clashEqConstraint] using hchk) tv tv hc
              | action _ _ | tLt _ _ | tEq _ _ => simp [clashEqConstraint] at hchk
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp [clashEqConstraint] at hchk

/-- **Soundness.**  A context carrying a theory-clashing equation has no realization. -/
theorem clashEquation_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : clashEquation registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨c, hcmem, hc⟩ := List.any_eq_true.mp hchk
  exact clashEqConstraint_sound registry dt tv iv (henv _ hcmem) hc

end Tamalean.Metatheory.Refutation.Checker
