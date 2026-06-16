import TamaleanCore.CertCheckSound

/-!
# Disjunctive / conjunctive consequents

The single-action consequent `∃ #j, C @ j` of `checkActionCert` is generalised
to a **consequent tree** built from `∧` and `∨`.  A `Goal` is the property to
establish about a trace once the antecedent `Q @ i` has been observed; a
`GoalCert` is its proof skeleton.  The verified `checkGoal` checks a `GoalCert`
against a `Goal`, and `checkGoal_sound` discharges the corresponding `Prop`.

The design is deliberately **leaf-agnostic in the combinators**: `and`/`or`
soundness never inspects what a leaf means, so new leaf kinds — an action
co-emitted at the antecedent timepoint (`Honest(X) @ i`), or an
attacker-knowledge/`Reveal` reachability for the agreement tier — drop in as new
constructors without touching the `∧`/`∨` proofs.  Today the only leaf is
`reach C` (backward reachability), delegated to `checkActionCert`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- The consequent tree and its certificate
-- ============================================================================

/-- A consequent to establish about a trace (given the antecedent observed at
`i`).  `reach C` is `∃ #j, C @ j`; `and`/`or` are the obvious connectives. -/
inductive Goal (Sig : GProtocolSignature) where
  | reach : GActionPattern Sig → Goal Sig
  | and : Goal Sig → Goal Sig → Goal Sig
  | or : Goal Sig → Goal Sig → Goal Sig

/-- A proof skeleton for a `Goal`.  `orL`/`orR` record *which* disjunct is being
established (only one need be); `andC` pairs proofs of both conjuncts. -/
inductive GoalCert (Sig : GProtocolSignature) where
  | reach : ActionCert Sig → GoalCert Sig
  | andC : GoalCert Sig → GoalCert Sig → GoalCert Sig
  | orL : GoalCert Sig → GoalCert Sig
  | orR : GoalCert Sig → GoalCert Sig

/-- The proposition a `Goal` denotes on a trace under valuation `qv`. -/
def Goal.eval (dt : GDetailedTrace Sig) (qv : Sig.TermValuation) : Goal Sig → Prop
  | .reach C => ∃ k, dt.actionAtIdx (C.eval qv) k
  | .and g₁ g₂ => g₁.eval dt qv ∧ g₂.eval dt qv
  | .or g₁ g₂ => g₁.eval dt qv ∨ g₂.eval dt qv

/-- Verify a `GoalCert` against a `Goal` and antecedent query `Q`: a leaf is the
existing reachability check; `and` needs both branches; `or` needs the chosen
branch. -/
def checkGoal (registry : GRuleRegistry Sig) (Q : GActionPattern Sig) :
    Goal Sig → GoalCert Sig → Bool
  | .reach C, .reach cert => checkActionCert registry C Q cert
  | .and g₁ g₂, .andC c₁ c₂ => checkGoal registry Q g₁ c₁ && checkGoal registry Q g₂ c₂
  | .or g₁ _, .orL c => checkGoal registry Q g₁ c
  | .or _ g₂, .orR c => checkGoal registry Q g₂ c
  | _, _ => false

-- ============================================================================
-- Soundness
-- ============================================================================

/-- A validated `GoalCert` discharges the consequent: once the antecedent
`Q @ i` is observed on a valid trace, the `Goal` holds. -/
theorem checkGoal_sound (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (Q.eval qv) i) :
    ∀ (g : Goal Sig) (cert : GoalCert Sig), checkGoal registry Q g cert = true → g.eval dt qv := by
  intro g
  induction g with
  | reach C =>
    intro cert h
    cases cert with
    | reach c =>
      obtain ⟨k, _, hk, _⟩ := checkActionCert_sound registry C Q c h htr qv hobs
      exact ⟨k, hk⟩
    | andC _ _ => simp [checkGoal] at h
    | orL _ => simp [checkGoal] at h
    | orR _ => simp [checkGoal] at h
  | and g₁ g₂ ih₁ ih₂ =>
    intro cert h
    cases cert with
    | andC c₁ c₂ =>
      simp only [checkGoal, Bool.and_eq_true] at h
      exact ⟨ih₁ c₁ h.1, ih₂ c₂ h.2⟩
    | reach _ => simp [checkGoal] at h
    | orL _ => simp [checkGoal] at h
    | orR _ => simp [checkGoal] at h
  | or g₁ g₂ ih₁ ih₂ =>
    intro cert h
    cases cert with
    | orL c => exact Or.inl (ih₁ c (by simpa [checkGoal] using h))
    | orR c => exact Or.inr (ih₂ c (by simpa [checkGoal] using h))
    | reach _ => simp [checkGoal] at h
    | andC _ _ => simp [checkGoal] at h

end TamaleanCore
