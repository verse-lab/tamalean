import Tamalean.Core.Search.Invariant.Decompositions

/-!
# Every chain of a context the checker reaches starts at a step that concludes a `KD`

Two reductions add a chain between two positions (`Constraint.chain`), each with the node of the
step it starts at: the case of `solvePremise` on a `KD` premise, a node of `irecv` and the chain
from its conclusion (`kdPremiseBranch`), and a case of `chainStep` that unfolds a chain, a node
of a deconstruction rule (`GProtocolRule.isDeconstruction`) and the chain from its conclusion
(`chainStepAtBranches`).  So every chain of a context the checker reaches starts at the slot of a
node of `irecv` or of a deconstruction rule (`Reached.chainStarts`), where the seed has no chain
and the source table's leaves keep it (`TableChainStarts`).

At a solved leaf this is what places a chain that was unfolded on the built trace: the step at
the start of the chain from the unfolding's step is a deconstruction step, and the unfolding's
edge goes into its `KD` premise, the one `Witness.deconKdAt?` reads.

The invariant is one of the framework's (`chainStartsInv`, in the category of chains).  The
pieces that add a chain record the node of the step it starts at (`Piece.Fits`), a case of the
source table renames a leaf that keeps it, every other piece writes no chain, and the two
rewrites keep a chain and a node's rule (`LocalInv.Rewrites.of_shape`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- Renaming makes a chain of a chain, at the renamed slots, and no other constraint one. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.rename_eq_chain
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} {c : Constraint Sig}
    {s : TimeMetaId} {k : Nat} {u : TimeMetaId} {l : Nat} (h : c.rename σ ρ = .chain s k u l) :
    ∃ s₀ u₀, c = .chain s₀ k u₀ l ∧ ρ s₀ = s ∧ ρ u₀ = u := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.chain.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **A node of a case of the source table's leaf is a node of the case**, renamed: the entry's
goal has no constraint but formulas and sort conditions, so the case leaves out no node. -/
theorem node_mem_import (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} (hgoal : e.goal.formulasAndSortsB = true) (next : Supply)
    (u : EntryUse Sig) {leaf : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (hn : Constraint.node s n ∈ leaf) :
    e.renameAt next u (.node s n) ∈ (Piece.imported e next u leaf).denote registry := by
  refine List.mem_filter.mpr ⟨List.mem_map_of_mem hn, ?_⟩
  have hno : (e.goal.map (e.renameAt next u)).contains (e.renameAt next u (.node s n)) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨g, hg, hge⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have hf := List.all_eq_true.mp hgoal g hg
    cases g with
    | formula φ | termCondition _ => simp [SourceEntry.renameAt, Constraint.rename] at hge
    | _ => simp [Constraint.isFormulaOrSort] at hf
  rw [hno]
  rfl

/-! ## Contexts whose chains start at the steps that conclude a `KD` -/

/-- **A rule a chain starts at**: `irecv`, or a deconstruction rule. -/
def ChainStartRule (lr : GLawfulProtocolRule Sig) : Prop :=
  lr = AttackerRules.irecv Sig ∨ lr.rule.isDeconstruction = true

/-- **Every chain starts at the slot of a node of `irecv` or of a deconstruction rule.** -/
def ChainStarts (ctx : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.chain s k t l ∈ ctx → ∃ n, Constraint.node s n ∈ ctx ∧ ChainStartRule n.rule

/-- A context without constraints but formulas and sort conditions keeps the invariant. -/
theorem chainStarts_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    ChainStarts ctx := fun s k t l hc => by
  have := List.all_eq_true.mp h _ hc
  simp [Constraint.isFormulaOrSort] at this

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

/-- **The leaves of a source table keep the invariant**, and the entries' goals have no
constraint but formulas, so that a case leaves out none of a leaf's nodes.  The empty table is
so. -/
def TableChainStarts (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ ∀ leaf ∈ e.cases, ChainStarts leaf

/-- **Every piece keeps the invariant**: a chain is added with the node of the step it starts
at; a case of the table renames a leaf that keeps it; every other piece adds no chain. -/
theorem chainStarts_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableChainStarts table) :
    ∀ p : Piece Sig, p.Keeps registry table chainStartsInv := by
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
  case imported e n u leaf =>
    intro _ _ _ hf _ _ hsub c hc s k t l he
    obtain ⟨rfl, he', hleaf, -⟩ := hf
    obtain ⟨hgoal, hleaves⟩ := ht e he'
    subst he
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hde
    obtain ⟨m, hm, hr⟩ := hleaves leaf hleaf s₀ k t₀ l hd
    exact ⟨_, hsub (node_mem_import registry hgoal _ u hm), hr⟩
  all_goals exact Piece.keeps_of_framed registry table rfl

/-- **The invariant reads only the graph**: a map that keeps a chain and a node's slot and rule
keeps it. -/
theorem chainStartsInv_keptByShape : (chainStartsInv (Sig := Sig)).KeptByShape := by
  intro f hf C c h s k t l hc
  obtain ⟨n, hn, hr⟩ := h s k t l ((hf.chain c s k t l).mp hc)
  obtain ⟨n', hn', hr'⟩ := hf.node s n
  exact ⟨n', List.mem_map.mpr ⟨_, hn, hn'⟩, hr' ▸ hr⟩

/-! ## The contexts the checker reaches -/

/-- **Every chain of a context the checker reaches starts at the slot of a node of `irecv` or of
a deconstruction rule** (`ChainStarts`), over a carrier without a table of variants and without
a group, where the seed's chains do and the source table's leaves keep it. -/
theorem Reached.chainStarts {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hseed : ChainStarts ctx₀) (hD : GraphTable D table)
    (ht : TableChainStarts table)
    (h : Reached registry D ctx₀ ctx) : ChainStarts ctx :=
  holds_chainStartsInv.mp (h.holds hv hg hD (chainStarts_keeps registry ht)
    (.of_shape chainStartsInv_keptByShape rfl) (holds_chainStartsInv.mpr hseed))

end Tamalean.Core.Refutation.Search
