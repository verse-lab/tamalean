module

import Tamalean.Metatheory.Search.Invariant.Decompositions
public import Tamalean.Metatheory.Search.Invariant.Pieces

/-!
# Every chain of a context the checker reaches starts at a step that concludes a `KD`

Two reductions add a chain between two positions (`Constraint.chain`), each with the node of the
step it starts at: the case of `solvePremise` on a `KD` premise, a node of `irecv` and the chain
from its conclusion (`kdPremiseBranch`), and a case of `chainStep` that unfolds a chain, a node
of a deconstruction rule (`GProtocolRule.isDeconstruction`) and the chain from its conclusion
(`chainStepAtBranches`).  So every chain of a context the checker reaches starts at the slot of a
node of `irecv` or of a deconstruction rule (`Invariant.chainStarts`), where the seed has no chain
and the cases of the graph sources keep it.

At a solved leaf this is what places a chain that was unfolded on the built trace: the step at
the start of the chain from the unfolding's step is a deconstruction step, and the unfolding's
edge goes into its `KD` premise, the one `Witness.deconKdAt?` reads.

The invariant is one of the framework's (`chainStartsInv`, in the category of chains).  The
pieces that add a chain record the node of the step it starts at (`Piece.Fits`), a case of a
graph source renames a leaf that keeps it, every other piece writes no chain, and the two
rewrites keep a chain and a node's rule (`LocalInv.Rewrites.of_shape`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Renaming makes a chain of a chain, at the renamed slots, and no other constraint one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.rename_eq_chain
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} {c : Constraint Sig}
    {s : TimeMetaId} {k : Nat} {u : TimeMetaId} {l : Nat} (h : c.rename σ ρ = .chain s k u l) :
    ∃ s₀ u₀, c = .chain s₀ k u₀ l ∧ ρ s₀ = s ∧ ρ u₀ = u := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.chain.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **A node of a case's leaf, or of its goal, is a node of the case**, renamed: the source's goal
has no constraint but formulas, sort conditions and normal-form conditions, so it has no node, and
the case leaves out no
node. -/
theorem node_mem_import (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} (hgoal : g.goal.formulasSortsAndNormalB = true) (next : Supply)
    (u : EntryUse Sig) {leaf : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (hn : Constraint.node s n ∈ leaf ++ g.goal) :
    g.renameAt next u (.node s n) ∈ (Piece.imported g next u leaf).denote registry := by
  have hn' : Constraint.node s n ∈ leaf := by
    rcases List.mem_append.mp hn with hn | hn
    · exact hn
    · simpa [Constraint.isFormulaSortOrNormal] using List.all_eq_true.mp hgoal _ hn
  refine List.mem_filter.mpr ⟨List.mem_map_of_mem hn', ?_⟩
  have hno : (g.goal.map (g.renameAt next u)).contains (g.renameAt next u (.node s n)) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have hf := List.all_eq_true.mp hgoal d hd
    cases d with
    | formula φ | termCondition _ | irreducible _ | irreducibleAC _ =>
      simp [GraphSource.renameAt, Constraint.rename] at hde
    | _ => simp [Constraint.isFormulaSortOrNormal] at hf
  rw [hno]
  rfl

/-! ## Contexts whose chains start at the steps that conclude a `KD` -/

/-- **A rule a chain starts at**: `irecv`, or a deconstruction rule. -/
def ChainStartRule (lr : GLawfulProtocolRule Sig) : Prop :=
  lr = AttackerRules.irecv Sig ∨ lr.rule.isDeconstruction = true

/-- **Every chain starts at the slot of a node of `irecv` or of a deconstruction rule.** -/
def ChainStarts (ctx : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.chain s k t l ∈ ctx → ∃ n, Constraint.node s n ∈ ctx ∧ ChainStartRule n.rule

/-- A context without nodes, edges and chains keeps the invariant. -/
theorem chainStarts_of_withoutGraphB {ctx : Ctx Sig}
    (h : ctx.withoutGraphB = true) :
    ChainStarts ctx := fun s k t l hc => by
  have := List.all_eq_true.mp h _ hc
  simp [Constraint.withoutGraph] at this

/-- **The invariant**: a chain is good where a node of a rule a chain starts at is at its start.
It constrains chains. -/
def chainStartsInv : LocalInv Sig where
  Good C c := ∀ s k t l, c = .chain s k t l → ∃ n, Constraint.node s n ∈ C ∧ ChainStartRule n.rule
  mono h hC s k t l hc := by
    obtain ⟨n, hn, hr⟩ := h s k t l hc
    exact ⟨n, hC hn, hr⟩
  cats k := k == .chain
  off {_ c} h s k t l hc := by subst hc; simp [Constraint.cat] at h

theorem holds_chainStartsInv {ctx : Ctx Sig} :
    (chainStartsInv (Sig := Sig)).Holds ctx ↔ ChainStarts ctx :=
  ⟨fun h s k t l hc => h _ hc s k t l rfl, fun h _ hc s k t l he => h s k t l (he ▸ hc)⟩

/-- **Every piece keeps the invariant**: a chain is added with the node of the step it starts
at; a case of a graph source renames a leaf that keeps it with its goal behind it; every other
piece adds no chain. -/
theorem chainStarts_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : chainStartsInv.OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources chainStartsInv := by
  intro p
  cases p
  case chain d t l =>
    intro _ _ _ hf _ _ _ c hc s k t' l' he
    simp only [Piece.denote, List.mem_singleton] at hc
    subst hc
    simp only [Constraint.chain.injEq] at he
    obtain ⟨rfl, -, -, -⟩ := he
    obtain ⟨⟨lr, θ, hn, hr⟩, -⟩ := hf
    exact ⟨_, hn, hr⟩
  case imported g n u leaf =>
    intro _ _ _ hf _ _ hsub c hc s k t l he
    obtain ⟨rfl, hg, cs, hcs, hleaf, -⟩ := hf
    obtain ⟨hgoal, hleaves⟩ := ht g hg
    subst he
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hde
    obtain ⟨m, hm, hr⟩ := hleaves _ _ cs hcs leaf hleaf _ (List.mem_append_left _ hd) s₀ k t₀ l rfl
    exact ⟨_, hsub (node_mem_import registry hgoal _ u hm), hr⟩
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The invariant reads only the graph**: a map that keeps a chain and a node's slot and rule
keeps it. -/
theorem chainStartsInv_keptByShape : (chainStartsInv (Sig := Sig)).KeptByShape := by
  intro f hf C c h s k t l hc
  obtain ⟨n, hn, hr⟩ := h s k t l ((hf.chain c s k t l).mp hc)
  obtain ⟨n', hn', hr'⟩ := hf.node s n
  exact ⟨n', List.mem_map.mpr ⟨_, hn, hn'⟩, hr' ▸ hr⟩

/-- **The invariant reads the graph up to its slots**: the renaming of a slot renames a chain's
start and the slot of the node there alike. -/
theorem chainStartsInv_keptBySlots : (chainStartsInv (Sig := Sig)).KeptBySlots := by
  intro s t C c h u k v l hc
  obtain ⟨u', v', rfl, rfl, rfl⟩ := slotMap_eq_chain hc
  obtain ⟨n, hn, hr⟩ := h u' k v' l rfl
  exact ⟨n, List.mem_map.mpr ⟨_, hn, slotMap_node s t u' n⟩, hr⟩

/-- **Every replacement keeps the invariant**: it adds no chain and keeps every node. -/
theorem chainStarts_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (chainStartsInv (Sig := Sig)).Replaces registry :=
  LocalInv.replaces_of_frame registry ⟨rfl, rfl, rfl⟩ fun h hk s k t l hc => by
    obtain ⟨n, hn, hr⟩ := h s k t l hc
    exact ⟨n, hk _ hn (by simp [Constraint.cat]) (by simp [Constraint.cat]), hr⟩

end Tamalean.Metatheory.Refutation.Search
