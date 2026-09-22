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

Leaves are `registry.actionAtIdx` — the **registry-aware** occurrence the surface DSL
states, i.e. occurrence of the query's *normalized* instance.  For a syntactic carrier
that is the raw occurrence (`GRuleRegistry.actionAtIdx_iff_of_syntacticMatching`); for a
carrier that folds a model's `equations:` into itself it is the only reading a trace
pins down, and it is what `checkActionCert_sound` now delivers.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- The consequent tree and its certificate
-- ============================================================================

/-- A reachability leaf's relation between its witness timepoint `k` and the
antecedent timepoint `i`.  `free` is unconstrained (`∃ k, C@k`); `le`/`lt` add
`k ≤ i` / `k < i`.  These are discharged from the ordering the certificate
checker exposes (`k ≤ i` always, `k < i` for a chase-rooted certificate). -/
inductive TimeBound where
  | free | le | lt
  deriving DecidableEq, Repr

/-- The certificate condition a bound demands: a strict `lt` requires the
certificate to be chase-rooted (so the consequent is produced *before* `i`); the
others impose nothing. -/
def TimeBound.certOk {Sig : GProtocolSignature} : TimeBound → ActionCert Sig → Bool
  | .lt, cert => cert.all ActionSource.isChase
  | _, _ => true

/-- A consequent to establish about a trace (given the antecedent observed at
`i`).  `reach b C` is `∃ #j, C @ j` optionally constrained by `b` to `j ≤ i` /
`j < i`; `and`/`or` are the obvious connectives. -/
inductive Goal (Sig : GProtocolSignature) where
  | reach : TimeBound → GActionPattern Sig → Goal Sig
  | and : Goal Sig → Goal Sig → Goal Sig
  | or : Goal Sig → Goal Sig → Goal Sig

/-- A proof skeleton for a `Goal`.  `orL`/`orR` record *which* disjunct is being
established (only one need be); `andC` pairs proofs of both conjuncts. -/
inductive GoalCert (Sig : GProtocolSignature) where
  | reach : ActionCert Sig → GoalCert Sig
  | andC : GoalCert Sig → GoalCert Sig → GoalCert Sig
  | orL : GoalCert Sig → GoalCert Sig
  | orR : GoalCert Sig → GoalCert Sig

/-- The proposition a `Goal` denotes on a trace under valuation `qv` and
antecedent timepoint `i`. -/
def Goal.eval (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (qv : Sig.TermValuation) (i : Nat) : Goal Sig → Prop
  | .reach .free C => ∃ k, registry.actionAtIdx dt (C.eval qv) k
  | .reach .le C => ∃ k, registry.actionAtIdx dt (C.eval qv) k ∧ k ≤ i
  | .reach .lt C => ∃ k, registry.actionAtIdx dt (C.eval qv) k ∧ k < i
  | .and g₁ g₂ => g₁.eval registry dt qv i ∧ g₂.eval registry dt qv i
  | .or g₁ g₂ => g₁.eval registry dt qv i ∨ g₂.eval registry dt qv i

/-- Verify a `GoalCert` against a `Goal` and antecedent query `Q`: a leaf is the
existing reachability check, plus the bound's certificate condition; `and` needs
both branches; `or` needs the chosen branch. -/
def checkGoal (registry : GRuleRegistry Sig) (Q : GActionPattern Sig) :
    Goal Sig → GoalCert Sig → Bool
  | .reach b C, .reach cert => checkActionCert registry C Q cert && b.certOk cert
  | .and g₁ g₂, .andC c₁ c₂ => checkGoal registry Q g₁ c₁ && checkGoal registry Q g₂ c₂
  | .or g₁ _, .orL c => checkGoal registry Q g₁ c
  | .or _ g₂, .orR c => checkGoal registry Q g₂ c
  | _, _ => false

-- ============================================================================
-- Soundness
-- ============================================================================

/-- A validated `GoalCert` discharges the consequent: once the antecedent
`Q @ i` is observed on a valid trace, the `Goal` holds (with the witness's
timepoint ordering for a constrained leaf). -/
theorem checkGoal_sound (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : registry.actionAtIdx dt (Q.eval qv) i) :
    ∀ (g : Goal Sig) (cert : GoalCert Sig),
      checkGoal registry Q g cert = true → g.eval registry dt qv i := by
  intro g
  induction g with
  | reach b C =>
    intro cert h
    cases cert with
    | reach c =>
      simp only [checkGoal, Bool.and_eq_true] at h
      obtain ⟨hca, hok⟩ := h
      obtain ⟨k, hle, hact, hlt⟩ := checkActionCert_sound registry C Q c hca htr qv hobs
      cases b with
      | free => exact ⟨k, hact⟩
      | le => exact ⟨k, hact, hle⟩
      | lt => exact ⟨k, hact, hlt hok⟩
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
