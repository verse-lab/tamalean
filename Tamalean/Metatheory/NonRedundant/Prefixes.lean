module

public import Tamalean.Metatheory.NonRedundant.Redundancy
import Tamalean.Metatheory.Normalized.Origination

/-!
# Prefixes of a trace: what they keep

Tamarin's induction (`Tamalean/Metatheory/Search/InductionStepSound.lean`) cuts a trace down to the
shortest prefix that violates a lemma (`shortest_violating`).  What survives the cut:

* the prefix is a valid trace (`GRuleRegistry.detailedTraces_take`) and generates each fresh name
  once (`GDetailedTrace.freshUnique_take`); its actions are the trace's at its positions
  (`GDetailedTrace.actionAtIdx_take`), so they mark positions before its end
  (`NNFFormula.take_marks`), for the lemmas about guards (`GuardedInvarianceSound.lean`);
* a formula that `NNFFormula.safeIn` passes holds on every prefix of a trace it holds on
  (`NNFFormula.evalT_take_of_safeIn`): its universals are guarded, and every existential witness
  lies at or before a time point bound further out.  This is how a restriction that holds on a
  trace holds on the prefix (Tamarin's safety formulas, and more);
* criteria that are prefix-closed keep the prefix (`RedundancyCriteria.PrefixClosed`).  The class
  is evidence about a model's criteria, as the checker's evidence is
  (`Refutation.Checker.ReductionEvidence`): no statement about a model's lemmas reads it.  Every
  built-in package of criteria has an instance
  (`Tamalean/Metatheory/Proof/Checker/RedundancyPrefixClosed.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Criteria that keep prefixes -/

section Criteria

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The criteria keep every prefix of a valid trace they keep.** -/
class RedundancyCriteria.PrefixClosed (R : RedundancyCriteria registry) : Prop where
  take : ∀ dt, registry.ValidTrace dt → R.NonRedundant dt → ∀ n, R.NonRedundant (dt.take n)

namespace RedundancyCriteria

/-- No criterion keeps every trace. -/
instance : (RedundancyCriteria.none (registry := registry)).PrefixClosed :=
  ⟨fun _ _ _ _ => trivial⟩

/-- **A criterion that keeps prefixes, on top of criteria that keep them, keeps them.** -/
theorem PrefixClosed.extend {R : RedundancyCriteria registry} [hR : R.PrefixClosed]
    {S : RedundancyStep registry R.NonRedundant}
    (hS : ∀ dt, registry.ValidTrace dt → R.NonRedundant dt → S.criterion dt →
      ∀ n, S.criterion (dt.take n)) :
    (R.extend S).PrefixClosed :=
  ⟨fun dt hv h n => ⟨hR.take dt hv h.1 n, hS dt hv h.1 h.2 n⟩⟩

end RedundancyCriteria

end Criteria

/-! ## A prefix of a trace -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A prefix of a valid trace is a valid trace. -/
theorem GRuleRegistry.detailedTraces_take {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (h : registry.DetailedTraces dt) (n : Nat) : registry.DetailedTraces (dt.take n) := by
  obtain ⟨s, hs⟩ := h
  rcases Nat.lt_or_ge n dt.length with hlt | hge
  · obtain ⟨s₁, -, h1, -⟩ := hs.decompose hlt
    exact ⟨s₁, h1⟩
  · rw [List.take_of_length_le hge]
    exact ⟨s, hs⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A prefix of a trace that generates each fresh name once does too. -/
theorem GDetailedTrace.freshUnique_take {dt : GDetailedTrace Sig} (h : dt.FreshUnique) (n : Nat) :
    GDetailedTrace.FreshUnique (dt.take n) := by
  rintro t i j ⟨hi, hti⟩ ⟨hj, htj⟩
  simp only [List.length_take] at hi hj
  rw [List.getElem_take] at hti htj
  exact h t i j ⟨by omega, hti⟩ ⟨by omega, htj⟩

/-- An action of a prefix is one of the trace, at a position of the prefix. -/
theorem GDetailedTrace.actionAtIdx_take {dt : GDetailedTrace Sig} {a : GAction Sig} {k m : Nat} :
    GDetailedTrace.actionAtIdx (dt.take m) a k ↔ k < m ∧ dt.actionAtIdx a k := by
  constructor
  · rintro ⟨hk, ha⟩
    simp only [List.length_take] at hk
    rw [List.getElem_take] at ha
    exact ⟨by omega, by omega, ha⟩
  · rintro ⟨hkm, hk, ha⟩
    exact ⟨by simp; omega, by rw [List.getElem_take]; exact ha⟩

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every action of a prefix of length `m` marks a position before `m`.** -/
theorem NNFFormula.take_marks (T : GTheory Sig) (dt : GDetailedTrace Sig) (m : Nat) :
    NNFFormula.Marks T (dt.take m) (· < m) (fun _ => true) :=
  fun _ _ _ _ h => (GDetailedTrace.actionAtIdx_take.mp h).1

/-- Every action passes the test that passes every action. -/
theorem NNFFormula.actionsOk_true : ∀ φ : NNFFormula Sig, φ.actionsOk (fun _ => true) = true
  | .tt | .ff | .atom _ (.action _ _) | .atom _ (.tLt _ _) | .atom _ (.tEq _ _)
  | .atom _ (.mEq _ _) => rfl
  | .and a b | .or a b => by simp only [NNFFormula.actionsOk, NNFFormula.actionsOk_true a,
      NNFFormula.actionsOk_true b,
      Bool.and_self]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.actionsOk, NNFFormula.actionsOk_true b]

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The shortest prefix that violates a property**: where it holds of the empty prefix and not
of the prefix of length `N`, some prefix of length at most `N` violates it, and the prefix one
shorter does not. -/
theorem shortest_violating {P : Nat → Prop} (h0 : P 0) :
    ∀ {N : Nat}, ¬ P N → ∃ n, n + 1 ≤ N ∧ P n ∧ ¬ P (n + 1)
  | 0, hN => absurd h0 hN
  | N + 1, hN => by
      by_cases hP : P N
      · exact ⟨N, Nat.le_refl _, hP, hN⟩
      · obtain ⟨n, hn, h1, h2⟩ := shortest_violating h0 hP
        exact ⟨n, by omega, h1, h2⟩

/-! ## Restrictions on a prefix -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Safe
variable (T : GTheory Sig) (dt : GDetailedTrace Sig)

/-- A time point bounded by another is at or before it. -/
theorem NNFFormula.le_of_boundedBy {i : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation},
      φ.boundedBy i = true → φ.evalT T dt tv iv → ∃ x ∈ φ.freeTimeMetas, x ≠ i ∧ iv i ≤ iv x
  | .atom true (.tLt a x), tv, iv, hb, h => by
      simp only [NNFFormula.boundedBy, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
      obtain ⟨rfl, hx⟩ := hb
      exact ⟨x, by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas],
        hx, Nat.le_of_lt h⟩
  | .atom true (.tEq a b), tv, iv, hb, h => by
      simp only [NNFFormula.boundedBy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, ne_eq] at hb
      simp only [NNFFormula.evalT, FormulaAtom.evalT] at h
      rcases hb with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact ⟨b, by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas],
          hb, Nat.le_of_eq h⟩
      · exact ⟨a, by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas],
          ha, Nat.le_of_eq h.symm⟩
  | .and a b, tv, iv, hb, h => by
      simp only [NNFFormula.boundedBy, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · obtain ⟨x, hx, hxi, hle⟩ := NNFFormula.le_of_boundedBy a hb h.1
        exact ⟨x, by simp [NNFFormula.freeTimeMetas, hx], hxi, hle⟩
      · obtain ⟨x, hx, hxi, hle⟩ := NNFFormula.le_of_boundedBy b hb h.2
        exact ⟨x, by simp [NNFFormula.freeTimeMetas, hx], hxi, hle⟩
  | .exM _ _ body, tv, iv, hb, h => by
      obtain ⟨_, _, h⟩ := h
      exact NNFFormula.le_of_boundedBy body hb h
  | .tt, _, _, hb, _ | .ff, _, _, hb, _ | .atom false _, _, _, hb, _
  | .atom true (.action _ _), _, _, hb, _ | .atom true (.mEq _ _), _, _, hb, _
  | .or _ _, _, _, hb, _ | .allM _ _ _, _, _, hb, _ | .allT _ _, _, _, hb, _
  | .exT _ _, _, _, hb, _ => by simp [NNFFormula.boundedBy] at hb

/-- **A formula that `safeIn` passes holds on every prefix of a trace it holds on**, where its
free time points are before the prefix's end. -/
theorem NNFFormula.evalT_take_of_safeIn {m : Nat} :
    ∀ (φ : NNFFormula Sig) (blockA : List TimeMetaId) {tv : Sig.TermValuation}
      {iv : TimeValuation},
      φ.safeIn blockA = true → (∀ x ∈ φ.freeTimeMetas, iv x < m) → φ.evalT T dt tv iv →
      φ.evalT T (dt.take m) tv iv
  | .tt, _, _, _, _, _, h | .ff, _, _, _, _, _, h => h
  | .atom true a, _, tv, iv, _, hfree, h => by
      cases a with
      | action A j =>
          exact GDetailedTrace.actionAtIdx_take.mpr ⟨hfree j (by simp [NNFFormula.freeTimeMetas,
            FormulaAtom.toTrace, TraceFormula.timeMetas]), h⟩
      | tLt _ _ | tEq _ _ | mEq _ _ => exact h
  | .atom false a, _, tv, iv, _, _, h => by
      cases a with
      | action A j => exact fun h' => h (GDetailedTrace.actionAtIdx_take.mp h').2
      | tLt _ _ | tEq _ _ | mEq _ _ => exact h
  | .and a b, _, tv, iv, hs, hfree, h => by
      simp only [NNFFormula.safeIn, Bool.and_eq_true] at hs
      exact ⟨NNFFormula.evalT_take_of_safeIn a [] hs.1 (fun x hx => hfree x (by simp [NNFFormula.freeTimeMetas, hx])) h.1,
        NNFFormula.evalT_take_of_safeIn b [] hs.2 (fun x hx => hfree x (by simp [NNFFormula.freeTimeMetas, hx])) h.2⟩
  | .or a b, _, tv, iv, hs, hfree, h => by
      simp only [NNFFormula.safeIn, Bool.and_eq_true] at hs
      rcases h with h | h
      · exact .inl (NNFFormula.evalT_take_of_safeIn a [] hs.1
          (fun x hx => hfree x (by simp [NNFFormula.freeTimeMetas, hx])) h)
      · exact .inr (NNFFormula.evalT_take_of_safeIn b [] hs.2
          (fun x hx => hfree x (by simp [NNFFormula.freeTimeMetas, hx])) h)
  | .allM s x body, blockA, tv, iv, hs, hfree, h => fun t ht =>
      NNFFormula.evalT_take_of_safeIn body blockA hs hfree (h t ht)
  | .exM s x body, _, tv, iv, hs, hfree, h => by
      obtain ⟨t, ht, h⟩ := h
      exact ⟨t, ht, NNFFormula.evalT_take_of_safeIn body [] hs hfree h⟩
  | .allT i body, blockA, tv, iv, hs, hfree, h => by
      simp only [NNFFormula.safeIn, Bool.and_eq_true, Bool.or_eq_true] at hs
      intro k
      by_cases hk : k < m
      · refine NNFFormula.evalT_take_of_safeIn body (blockA ++ [i]) hs.2 (fun y hy => ?_) (h k)
        by_cases hyi : y = i
        · subst hyi; simpa [TimeValuation.set] using hk
        · simpa [TimeValuation.set, hyi] using hfree y (by simp [NNFFormula.freeTimeMetas, hy, hyi])
      · exact NNFFormula.evalT_of_allT_unmarked (NNFFormula.take_marks T dt m) (NNFFormula.actionsOk_true body) hs.1
          hfree hk
  | .exT i body, _, tv, iv, hs, hfree, h => by
      simp only [NNFFormula.safeIn, Bool.and_eq_true] at hs
      obtain ⟨k, hk⟩ := h
      obtain ⟨x, hx, hxi, hle⟩ := NNFFormula.le_of_boundedBy T dt body hs.1 hk
      have hkx : k ≤ iv x := by simpa [TimeValuation.set, hxi] using hle
      have hxm : iv x < m := hfree x (by simp [NNFFormula.freeTimeMetas, hx, hxi])
      refine ⟨k, NNFFormula.evalT_take_of_safeIn body [] hs.2 (fun y hy => ?_) hk⟩
      by_cases hyi : y = i
      · subst hyi; simp [TimeValuation.set]; omega
      · simpa [TimeValuation.set, hyi] using hfree y (by simp [NNFFormula.freeTimeMetas, hy, hyi])

end Safe
end Tamalean.Engine
