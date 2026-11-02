module

public import Tamalean.Engine.Proof.Constraints.FreshTwice
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Normalized.FreshnessSound
public import Tamalean.Core.Normalized.ConstraintLanguageSound
public import Tamalean.Core.Normalized.LinearitySound

/-!
# A step that takes one fresh name twice: the proofs

The closer for a step that takes one fresh name at two of its premises (`freshTwiceClash`) is
sound on every valid trace of a registry whose evidence records that only `fr` concludes `Fr`
(`freshTwiceClash_sound`): a node's step consumes each fresh name its `Fr` premises take as
often as they take it (`node_freshTaken_count_le`), and a step consumes a fresh fact at most
once (`fresh_consumed_once`).  The code it is about is in `FreshTwice.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- `filterMap` keeps no more copies of a value than `map` has, when each value it keeps is the
mapped one. -/
private theorem count_filterMap_le {α β : Type _} [BEq β] [LawfulBEq β] {f : α → Option β}
    {g : α → β} (h : ∀ a b, f a = some b → b = g a) (x : β) :
    ∀ l : List α, (l.filterMap f).count x ≤ (l.map g).count x
  | [] => by simp
  | a :: l => by
      have ih := count_filterMap_le h x l
      cases hfa : f a with
      | none =>
          rw [List.filterMap_cons_none hfa, List.map_cons, List.count_cons]
          omega
      | some b =>
          rw [List.filterMap_cons_some hfa, List.map_cons, List.count_cons, List.count_cons,
            h a b hfa]
          omega

/-- **A node's step consumes the fresh names its `Fr` premises take, as often as they take
them**: on a valid trace, a fact `Fr v` that the node's fresh names (`Node.freshTaken`) give,
read under the context's valuation, `k` times, the step consumes at least `k` times. -/
theorem node_freshTaken_count_le (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} (hn : (Constraint.node slot n).holds registry dt tv iv π)
    (v : Sig.GTerm) :
    ∃ h : iv slot < dt.length,
      (n.freshTaken.map fun p => GFact.Fr (registry.theory.normTerm (p.eval tv))).count
          (GFact.Fr v) ≤ (dt[iv slot]'h).linConsumes (GFact.Fr v) := by
  obtain ⟨h, hrule, hag⟩ := hn
  refine ⟨h, ?_⟩
  have hT : (dt[iv slot]'h).theory = registry.theory := registry.step_theory htr h
  -- the node's fresh names, read under the context's valuation, are the step's `Fr` premises
  have hmap : (n.freshTaken.map fun p => GFact.Fr (registry.theory.normTerm (p.eval tv))) =
      n.rule.rule.premises.filterMap fun F => match F with
        | .Fr _ => some (F.evalT registry.theory (dt[iv slot]'h).valuation)
        | _ => none := by
    unfold Node.freshTaken
    rw [List.map_filterMap]
    refine List.filterMap_congr fun F hF => ?_
    cases F with
    | Fr t =>
        have hfact := node_fact registry.theory hag (.Fr t) (Node.mem_params_of_premise hF)
        rw [← hfact]
        simp [GFactPattern.subst, GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms]
    | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ => rfl
  rw [hmap]
  refine Nat.le_trans (count_filterMap_le (g := (·.evalT registry.theory
    (dt[iv slot]'h).valuation)) (fun F b hF => ?_) _ _) (Nat.le_of_eq ?_)
  · cases F <;> simp_all
  · simp only [GStep.linConsumes, filterLinear]
    rw [Multiset.count_filter_of_pos (p := fun f : GFact Sig => f.isPersistent = false) rfl,
      GStep.premise, hrule, hT, Multiset.coe_count]

/-- **The closer for a step that takes one fresh name twice is sound**: on a valid trace of a
registry whose evidence records that only `fr` concludes `Fr`, no valuation realizes a context it
accepts.  The node's step would consume the one fresh fact twice (`node_freshTaken_count_le`, with
the context's definitions read under the valuation, `resolveN_sound`), and a step consumes a
fresh fact at most once (`fresh_consumed_once`). -/
theorem freshTwiceClash_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} (h : freshTwiceClash registry ctx = true) {tv : Sig.TermValuation}
    {iv : TimeValuation} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False := by
  simp only [freshTwiceClash, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨_, hff⟩, ts, hts, hdup⟩ := h
  have hwf := RegistryEvidence.frFromFresh_sound hff
  obtain ⟨c, hc, hcts⟩ := List.mem_filterMap.mp hts
  cases c with
  | node slot n =>
      have hts' : n.freshTaken = ts := by
        simp only at hcts
        split at hcts
        · exact Option.some.inj hcts
        · exact absurd hcts (by simp)
      subst hts'
      have hdefs := ctxDefs_sound registry henv
      -- a term the fresh names take twice, after the definitions
      obtain ⟨a, ha⟩ : ∃ a, 1 < (n.freshTaken.map (resolveN (ctxDefs registry.theory ctx)
          ((ctxDefs registry.theory ctx).length + 1))).count a := by
        rw [List.nodup_iff_count_le_one] at hdup
        exact Classical.not_forall.mp hdup |>.imp fun _ h => Nat.lt_of_not_le h
      let g := fun p : Sig.GTermPattern => GFact.Fr (registry.theory.normTerm (p.eval tv))
      have hcomp : g ∘ resolveN (ctxDefs registry.theory ctx)
          ((ctxDefs registry.theory ctx).length + 1) = g := by
        funext p
        simp only [Function.comp, g, resolveN_sound registry.theory tv hdefs]
      have h2 : 1 < (n.freshTaken.map g).count (g a) := by
        have hle := List.count_le_count_map (f := g) (x := a)
          (l := n.freshTaken.map (resolveN (ctxDefs registry.theory ctx)
            ((ctxDefs registry.theory ctx).length + 1)))
        rw [List.map_map, hcomp] at hle
        omega
      obtain ⟨hlt, hle⟩ := node_freshTaken_count_le registry htr (henv _ hc)
        (registry.theory.normTerm (a.eval tv))
      have hone := fresh_consumed_once hwf htr hfu (registry.theory.normTerm (a.eval tv)) hlt
      exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans hle hone)) (Nat.lt_irrefl 1)
  | formula _ | termCondition _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ =>
      simp at hcts

end Tamalean.Core.Refutation.Checker
