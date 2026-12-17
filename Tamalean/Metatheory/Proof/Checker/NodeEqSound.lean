module

public import Tamalean.Engine.Proof.Checker.NodeEq
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
public import Tamalean.Metatheory.Proof.Constraints.Extending

/-!
# Two nodes at one time point: the proof

`nodeEq_extends`: one case of `nodeEq s t` holds under the valuations under which the context
does.  The two slots are one time point (`slotClasses_sound`), so every node at `s` and every node
at `t` are one instance (`node_unique`): their rules are equal, which rules out the case with
none, and their parameters' patterns are equal modulo the theory, which is what the one case adds.
So a context realized on a trace realizes that case (`nodeEq_sound`).  The code it is about is in
`NodeEq.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem unorderedPairs_mem {α : Type} {l : List α} {p : α × α}
    (h : p ∈ unorderedPairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [unorderedPairs] at h
  | cons x rest ih =>
      rw [unorderedPairs, List.mem_append] at h
      rcases h with h | h
      · rw [List.mem_map] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- A pair `instancePairs` compares has its first component from the first list and its second
from the second, which is the first when the two slots are one. -/
theorem instancePairs_mem {α : Type} {same : Bool} {xs ys : List α}
    (hsame : same = true → ys = xs) {p : α × α} (h : p ∈ instancePairs same xs ys) :
    p.1 ∈ xs ∧ p.2 ∈ ys := by
  unfold instancePairs at h
  cases same with
  | true =>
      rw [hsame rfl]
      exact unorderedPairs_mem (by simpa using h)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨hx, hy⟩

/-- A node `nodesAt` returns at a slot is a node of the context there. -/
theorem mem_nodesAt {ctx : Ctx Sig} {slot : TimeMetaId} {n : Node Sig}
    (h : n ∈ nodesAt ctx slot) : Constraint.node slot n ∈ ctx := by
  simp only [nodesAt, List.mem_filterMap] at h
  obtain ⟨c, hc, hcn⟩ := h
  cases c with
  | node s n' =>
      simp only at hcn
      split_ifs at hcn with hs
      cases hcn
      subst hs
      exact hc
  | formula _ | termCondition _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ => simp at hcn

theorem mem_nodePairs {ctx : Ctx Sig} {s t : TimeMetaId} {p : Node Sig × Node Sig}
    (h : p ∈ nodePairs ctx s t) :
    Constraint.node s p.1 ∈ ctx ∧ Constraint.node t p.2 ∈ ctx := by
  have hsame : decide (s = t) = true → nodesAt ctx t = nodesAt ctx s := fun hst => by
    rw [of_decide_eq_true hst]
  obtain ⟨h₁, h₂⟩ := instancePairs_mem hsame h
  exact ⟨mem_nodesAt h₁, mem_nodesAt h₂⟩

/-- **Nodes of different rules are at different time points** (`nodesApart`): two nodes at one
time point are one instance (`node_unique`), of one rule. -/
theorem nodesApart_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {s t : TimeMetaId} (h : nodesApart ctx s t = true)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : iv s ≠ iv t := by
  intro hst
  simp only [nodesApart, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨n, hn, m, hm, hne⟩ := h
  exact hne (node_unique (henv _ (mem_nodesAt hn)) (henv _ (mem_nodesAt hm)) hst).1

/-- The equations of two instances of one rule hold when their parameters are equal modulo the
theory. -/
theorem paramEquations_sound (T : GTheory Sig) {tv : Sig.TermValuation} {n₁ n₂ : Node Sig}
    (h : ∀ x ∈ n₁.rule.rule.params,
      T.normTerm ((n₁.σ x).eval tv) = T.normTerm ((n₂.σ x).eval tv))
    {e : Sig.GTermPattern × Sig.GTermPattern} (he : e ∈ n₁.paramEquations n₂) :
    T.normTerm (e.1.eval tv) = T.normTerm (e.2.eval tv) := by
  simp only [Node.paramEquations, List.mem_filterMap] at he
  obtain ⟨x, hx, hxe⟩ := he
  split_ifs at hxe
  cases hxe
  exact h x hx

/-- **`nodeEq`, extending the valuation**: the two slots are one time point, so every pair of a
node at one with a node at the other is one instance (`node_unique`): one rule, which leaves the
case, and equal parameters, so the equations it adds hold under the context's valuations. -/
theorem nodeEq_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {s t : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkNodeEqReduction registry.theory next ctx s t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkNodeEqReduction] at hred
  split_ifs at hred with hst
  -- the two slots are one time point
  have hiv : iv s = iv t := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rcases hst with rfl | hst
    · rfl
    · have hcls := slotClasses_sound registry henv
      have hs := classRep_sound hcls s.val
      have ht := classRep_sound hcls t.val
      rw [hst] at hs
      exact hs.symm.trans ht
  -- every pair is one instance
  have huniq : ∀ p ∈ nodePairs ctx s t, p.1.rule = p.2.rule ∧ ∀ x ∈ p.1.rule.rule.params,
      registry.theory.normTerm ((p.1.σ x).eval tv) =
        registry.theory.normTerm ((p.2.σ x).eval tv) := fun p hp =>
    node_unique (henv _ (mem_nodePairs hp).1) (henv _ (mem_nodePairs hp).2) hiv
  cases hps : nodePairs ctx s t with
  | nil => simp [hps] at hred
  | cons p ps =>
    simp only [hps, Option.some.injEq] at hred
    subst hred
    rw [hps] at huniq
    simp only [nodeEqBranches]
    rw [ite_eq_left (List.all_eq_true.mpr fun q hq => decide_eq_true (huniq q hq).1)]
    refine ⟨_, List.mem_singleton_self _, .append hnext henv fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
    have := paramEquations_sound registry.theory (huniq q hq).2 he
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      GTheory.TermEq] using this

/-- **`nodeEq` soundness**: a realized context has a realized case (`nodeEq_extends`). -/
theorem nodeEq_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} (ctx : Ctx Sig) (s t : TimeMetaId) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkNodeEqReduction registry.theory next ctx s t = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (nodeEq_extends registry hnext hred henv)

end Tamalean.Metatheory.Refutation.Checker
