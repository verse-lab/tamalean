module

import Tamalean.Metatheory.Proof.Checker.RenameSound
public import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Normalized.NodeSound

/-!
# The supply of a source's case

A case of a graph source at a use (`GraphSource.caseAt`, `SourceEntry.caseAt`) takes its supply
from the source alone (`GraphSource.caseSupply`): the using context's supply plus the ceiling of
the local names of what the case adds, as the source has it.  The renaming at the use gives a
metavariable of the goal the use's pattern, which is below the supply (`GraphSource.useBelow`),
moves every other one up by the supply, and leaves a variable a binder shadows as it is; so the
renamed constraints are below that supply (`ctxTermCeil_map_rename_le`,
`ctxSlotCeil_map_rename_le`), and it bounds the case (`GraphSource.caseAt_bounds`) without a scan
of the renamed constraints.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A metavariable of a renamed constraint** is one of what the renaming puts for a
metavariable of the constraint, or one of the constraint that a binder of a formula shadows. -/
theorem Constraint.mem_termMetas_rename {c : Constraint Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {m : TermMetaId} (h : m ∈ (c.rename σ ρ).termMetas) :
    ∃ y ∈ c.termMetas, m ∈ (σ y).metas ∨ m = y := by
  cases c with
  | formula φ | solved φ => exact formula_mem_termMetas_subst φ σ ρ h
  | termCondition c =>
      obtain ⟨y, hy, hm⟩ := GTermCondition.mem_metas_subst_of σ c h
      exact ⟨y, hy, .inl hm⟩
  | node s n =>
      simp only [Constraint.rename, Constraint.termMetas, Node.metas, List.mem_flatMap] at h ⊢
      obtain ⟨x, hx, hy⟩ := h
      have hx' : x ∈ n.rule.rule.params := hx
      rw [Node.ofSubst_σ hx'] at hy
      obtain ⟨y, hy', hmy⟩ := GTermPattern.mem_metas_subst_of σ _ hy
      exact ⟨y, ⟨x, hx', hy'⟩, .inl hmy⟩
  | edge | chain | last => simp [Constraint.rename, Constraint.termMetas] at h
  | irreducible p | irreducibleAC p =>
      obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ p h
      exact ⟨y, hy, .inl hm⟩

/-- **A slot of a renamed constraint** is the renaming of a slot of the constraint, or one of the
constraint that a binder of a formula shadows. -/
theorem Constraint.mem_timeMetas_rename {c : Constraint Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {s : TimeMetaId} (h : s ∈ (c.rename σ ρ).timeMetas) :
    ∃ x ∈ c.timeMetas, s = ρ x ∨ s = x := by
  cases c with
  | formula φ | solved φ => exact formula_mem_timeMetas_subst φ σ ρ h
  | termCondition c => simp [Constraint.rename, Constraint.timeMetas] at h
  | node s n =>
      simp only [Constraint.rename, Constraint.timeMetas, List.mem_singleton] at h ⊢
      exact ⟨_, rfl, .inl h⟩
  | edge a k b l | chain a k b l =>
      simp only [Constraint.rename, Constraint.timeMetas, List.mem_cons, List.not_mem_nil,
        or_false] at h ⊢
      rcases h with h | h
      · exact ⟨a, .inl rfl, .inl h⟩
      · exact ⟨b, .inr rfl, .inl h⟩
  | last a =>
      simp only [Constraint.rename, Constraint.timeMetas, List.mem_singleton] at h ⊢
      exact ⟨_, rfl, .inl h⟩
  | irreducible p | irreducibleAC p => simp [Constraint.rename, Constraint.timeMetas] at h

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The term ceiling of a leaf renamed at a use**: a metavariable of the goal becomes the use's
pattern, below the supply `cU`; any other moves up by the supply, below the supply plus the
ceiling of those; and a metavariable a binder shadows stays, one of the goal's, below `G`, or one
of the others. -/
theorem ctxTermCeil_map_rename_le {leaf : Ctx Sig} {θ : TermMetaId → Sig.GTermPattern}
    {goal : List TermMetaId} {cU G : Nat} (ρ : TimeMetaId → TimeMetaId)
    (hθ : ∀ m ∈ goal, ∀ y ∈ (θ m).metas, y.val < cU) (hG : ∀ m ∈ goal, m.val < G) :
    ctxTermCeil (leaf.map (Constraint.rename (useSubst θ goal cU) ρ)) ≤
      max (cU + metaCeil ((leaf.flatMap Constraint.termMetas).filter fun m =>
        !goal.contains m)) G := by
  -- a metavariable of the leaf that is none of the goal's is below the ceiling of those
  have hlocal : ∀ c ∈ leaf, ∀ y ∈ c.termMetas, y ∉ goal →
      y.val < metaCeil ((leaf.flatMap Constraint.termMetas).filter fun m =>
        !goal.contains m) := fun c hc y hy hg =>
    metaCeil_gt (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨c, hc, hy⟩, by simpa using hg⟩)
  refine ctxTermCeil_le_of fun d hd m hm => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  obtain ⟨y, hy, hmy | rfl⟩ := Constraint.mem_termMetas_rename hm
  · by_cases hg : y ∈ goal
    · rw [useSubst_of_mem hg] at hmy
      exact Nat.lt_of_lt_of_le (hθ y hg m hmy)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
    · rw [useSubst_of_not_mem hg] at hmy
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hmy
      subst hmy
      have := hlocal c hc y hy hg
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_max_left _ _)
      show y.val + cU < _
      omega
  · by_cases hg : m ∈ goal
    · exact Nat.lt_of_lt_of_le (hG m hg) (Nat.le_max_right _ _)
    · have := hlocal c hc m hy hg
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_max_left _ _)
      omega

/-- **The slot ceiling of a leaf renamed at a use**: a slot of the goal, below `b`, becomes the
use's, below the supply `sU`; a local one moves from `b` to the supply and up; and a slot a binder
shadows stays, below the leaf's ceiling. -/
theorem ctxSlotCeil_map_rename_le {leaf : Ctx Sig} (σ : TermMetaId → Sig.GTermPattern)
    {ς : TimeMetaId → TimeMetaId} {b sU : Nat}
    (hς : ∀ x : TimeMetaId, x.val < b → (ς x).val < sU) :
    ctxSlotCeil (leaf.map (Constraint.rename σ (useSlots ς b sU))) ≤
      max (sU + (ctxSlotCeil leaf - b)) (ctxSlotCeil leaf) := by
  refine ctxSlotCeil_le_of fun d hd s hs => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  obtain ⟨x, hx, rfl | rfl⟩ := Constraint.mem_timeMetas_rename hs
  · have hlt := slot_lt_ctxSlotCeil hc hx
    refine Nat.lt_of_lt_of_le ?_ (Nat.le_max_left _ _)
    unfold useSlots
    split
    · rename_i hb
      exact Nat.lt_of_lt_of_le (hς x hb) (Nat.le_add_right _ _)
    · show x.val - b + sU < sU + (ctxSlotCeil leaf - b)
      omega
  · exact Nat.lt_of_lt_of_le (slot_lt_ctxSlotCeil hc hx) (Nat.le_max_right _ _)

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The supply raised above a leaf renamed at a use is at most the supply a source gives the
case**, where the use is below the supply. -/
theorem Supply.over_rename_le {next : Supply} {leaf : Ctx Sig}
    {θ : TermMetaId → Sig.GTermPattern} {goal : List TermMetaId} {ς : TimeMetaId → TimeMetaId}
    {b G : Nat} (hθ : ∀ m ∈ goal, ∀ y ∈ (θ m).metas, y.val < next.term)
    (hG : ∀ m ∈ goal, m.val < G)
    (hς : ∀ x : TimeMetaId, x.val < b → (ς x).val < next.slot) :
    (next.over (leaf.map (Constraint.rename (useSubst θ goal next.term)
        (useSlots ς b next.slot)))).term ≤
        max (next.term + metaCeil ((leaf.flatMap Constraint.termMetas).filter fun m =>
          !goal.contains m)) G ∧
      (next.over (leaf.map (Constraint.rename (useSubst θ goal next.term)
        (useSlots ς b next.slot)))).slot ≤
        max (next.slot + (ctxSlotCeil leaf - b)) (ctxSlotCeil leaf) :=
  ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _),
      ctxTermCeil_map_rename_le _ hθ hG⟩,
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _),
      ctxSlotCeil_map_rename_le _ hς⟩⟩

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A case in the extending form stays so under a larger supply.** -/
theorem CaseExtends.raise {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} {tv : Sig.TermValuation} {iv : TimeValuation}
    {c : Supply × Ctx Sig} {S : Supply} (h : CaseExtends registry dt π next tv iv c)
    (hT : c.1.term ≤ S.term) (hS : c.1.slot ≤ S.slot) :
    CaseExtends registry dt π next tv iv (S, c.2) :=
  ⟨Nat.le_trans h.1 hT, Nat.le_trans h.2.1 hS,
    ⟨Nat.le_trans h.2.2.1.1 hT, Nat.le_trans h.2.2.1.2 hS⟩, h.2.2.2⟩

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A use below the supply** (`GraphSource.useBelow`): the use's pattern for each metavariable of
the goal and its slot for each slot of the goal are below the supply. -/
theorem GraphSource.useBelow_spec {g : GraphSource Sig} {next : Supply} {u : EntryUse Sig}
    (h : g.useBelow next u = true) :
    (∀ m ∈ goalMetas g.goal, ∀ y ∈ (u.termOf m).metas, y.val < next.term) ∧
      ∀ x : TimeMetaId, x.val < ctxSlotCeil g.goal → (u.slotOf x).val < next.slot := by
  simp only [GraphSource.useBelow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact ⟨fun m hm y hy => h.1 m.val (lt_ctxTermCeil_of_mem_goalMetas hm) y hy,
    fun x hx => h.2 x.val hx⟩

/-- **The supply of a source's case bounds the case**, where the using context's supply bounds the
context and the use is below it. -/
theorem GraphSource.caseAt_bounds {g : GraphSource Sig} {next : Supply} {ctx : Ctx Sig}
    (hnext : next.Bounds ctx) {u : EntryUse Sig} (hbelow : g.useBelow next u = true)
    (T : GTheory Sig) (leaf : Ctx Sig) :
    (g.caseAt T next ctx u leaf).1.Bounds (g.caseAt T next ctx u leaf).2 := by
  have hle := Supply.over_rename_le (leaf := g.kept leaf) (GraphSource.useBelow_spec hbelow).1
    (fun m hm => lt_ctxTermCeil_of_mem_goalMetas hm) (GraphSource.useBelow_spec hbelow).2
  have hb := hnext.case T ((g.kept leaf).map (g.renameAt next u))
  exact ⟨Nat.le_trans hb.1 hle.1, Nat.le_trans hb.2 hle.2⟩

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

end Tamalean.Metatheory.Refutation.Checker
