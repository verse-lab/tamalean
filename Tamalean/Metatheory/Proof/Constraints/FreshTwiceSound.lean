module

public import Tamalean.Engine.Proof.Constraints.FreshTwice
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Normalized.FreshnessSound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
public import Tamalean.Metatheory.Normalized.LinearitySound

/-!
# A fresh name taken twice: the proofs

The closer for a fresh name taken twice (`freshTwiceClash`) is sound on every valid trace of a
registry whose evidence records that only `fr` concludes `Fr` (`freshTwiceClash_sound`).  A
node's step consumes each fresh name its `Fr` premises take as often as they take it
(`node_freshTaken_count_le`).  A step consumes a fresh fact at most once (`fresh_consumed_once`),
which refutes one step that takes a name at two premises; two steps that consume one fresh fact
are one step (`fresh_consumed_unique`), which has one rule, and that refutes two steps of
different rules that take one name.  The code it is about is in `FreshTwice.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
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
theorem node_freshTaken_count_le (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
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
    refine List.filterMap_congr rfl fun F hF => ?_
    cases F with
    | Fr t =>
        have hfact := node_fact registry.theory hag (.Fr t) (Node.mem_params_of_premise hF)
        rw [← hfact]
        simp [GFact.subst, GFactPattern.evalT, registry.theory.normFact_eq,
          GFact.eval, GFact.mapTerms]
    | In _ | Out _ | KD _ | KU _ | K _ | ProtoFact _ _ => rfl
  rw [hmap]
  refine Nat.le_trans (count_filterMap_le (g := (·.evalT registry.theory
    (dt[iv slot]'h).valuation)) (fun F b hF => ?_) _ _) (Nat.le_of_eq ?_)
  · cases F <;> simp_all
  · simp only [GStep.linConsumes, filterLinear]
    rw [Multiset.count_filter_of_pos (p := fun f : GFact Sig => f.isPersistent = false) rfl,
      GStep.premise, hrule, hT, Multiset.coe_count]

/-- **A step that takes one fresh name twice has no trace**: on a valid trace of a registry whose
evidence records that only `fr` concludes `Fr`, no valuation realizes a context the closer for it
accepts.  The node's step would consume the one fresh fact twice (`node_freshTaken_count_le`, with
the context's definitions read under the valuation, `resolveN_sound`), and a step consumes a
fresh fact at most once (`fresh_consumed_once`). -/
theorem freshTakenTwiceByStep_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} (h : freshTakenTwiceByStep registry ctx = true) {tv : Sig.TermValuation}
    {iv : TimeValuation} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False := by
  simp only [freshTakenTwiceByStep, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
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
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ =>
      simp at hcts

/-- **A step consumes the fresh names its node takes**: on a valid trace, the fact `Fr v` of a
term of the node's `Fr` premises, read under the context's valuation, is a linear premise of the
step at the node's slot. -/
theorem node_freshTaken_consumed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} (hn : (Constraint.node slot n).holds registry dt tv iv π)
    {a : Sig.GTermPattern} (ha : a ∈ n.freshTaken) :
    ∃ h : iv slot < dt.length,
      GFact.Fr (registry.theory.normTerm (a.eval tv)) ∈ filterLinear (dt[iv slot]'h).premise := by
  obtain ⟨h, hle⟩ := node_freshTaken_count_le registry htr hn (registry.theory.normTerm (a.eval tv))
  refine ⟨h, Multiset.count_pos.mp (Nat.lt_of_lt_of_le ?_ hle)⟩
  exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- A node the closer for two steps of different rules collects is a node of the context. -/
private theorem mem_freshNodes {ctx : Ctx Sig} {n : Node Sig}
    (h : n ∈ ctx.filterMap fun c => match c with
      | .node _ n => if n.freshTaken.isEmpty then none else some n
      | _ => none) : ∃ s, Constraint.node s n ∈ ctx := by
  obtain ⟨c, hc, hcn⟩ := List.mem_filterMap.mp h
  cases c with
  | node s n' =>
      refine ⟨s, ?_⟩
      simp only at hcn
      split at hcn
      · cases hcn
      · obtain rfl := Option.some.inj hcn
        exact hc
  | formula _ | termCondition _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ =>
      simp at hcn

/-- **Two steps of different rules that take one fresh name have no trace**: on a valid trace of
a registry whose evidence records that only `fr` concludes `Fr`, no valuation realizes a context
the closer for them accepts.  Both steps would consume the one fresh fact
(`node_freshTaken_consumed`, with the context's definitions read under the valuation,
`resolveN_sound`), so they are one step (`fresh_consumed_unique`), whose rule is both nodes'. -/
theorem freshTakenByTwoRules_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} (h : freshTakenByTwoRules registry ctx = true) {tv : Sig.TermValuation}
    {iv : TimeValuation} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False := by
  simp only [freshTakenByTwoRules, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.mem_map, List.contains_iff_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨_, hff⟩, _, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, ⟨t, htn, htm⟩, hne⟩ := h
  have hwf := RegistryEvidence.frFromFresh_sound hff
  obtain ⟨s, hs⟩ := mem_freshNodes hn
  obtain ⟨s', hs'⟩ := mem_freshNodes hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp htn
  obtain ⟨b, hb, hab⟩ := List.mem_map.mp htm
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  obtain ⟨hi, hci⟩ := node_freshTaken_consumed registry htr (henv _ hs) ha
  obtain ⟨hj, hcj⟩ := node_freshTaken_consumed registry htr (henv _ hs') hb
  rw [← hres a] at hci
  rw [← hres b, hab] at hcj
  have hij := fresh_consumed_unique hwf htr hfu hi hj hci hcj
  obtain ⟨_, hrn, _⟩ := henv _ hs
  obtain ⟨_, hrm, _⟩ := henv _ hs'
  apply hne
  rw [← hrn, ← hrm]
  simp only [hij]

/-- **The closer for a fresh name taken twice is sound**: on a valid trace of a registry whose
evidence records that only `fr` concludes `Fr`, no valuation realizes a context it accepts, by
one step (`freshTakenTwiceByStep_sound`) or two of different rules
(`freshTakenByTwoRules_sound`). -/
theorem freshTwiceClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} (h : freshTwiceClash registry ctx = true) {tv : Sig.TermValuation}
    {iv : TimeValuation} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact freshTakenTwiceByStep_sound registry htr hfu h henv
  · exact freshTakenByTwoRules_sound registry htr hfu h henv

end Tamalean.Metatheory.Refutation.Checker
