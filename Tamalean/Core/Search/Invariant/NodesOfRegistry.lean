import Tamalean.Core.Search.Invariant.NoNormalForm

/-!
# Every node of a context the checker reaches is of a rule of the registry

A reduction that adds a step adds a node of a rule of the registry (`matchedRuleBody`,
`stepRecord`), or of an attacker's rule the checker names: `fr` and `isend` for the premises it
exploits (`exploitAt`), `irecv` for the first step of a chain (`kdPremiseBranch`), `coerce`
(`coerceAtSlot`); the scope asks the registry to have all of these
(`GRuleRegistry.attackerRulesB`).  A substitution, a rewriting or a renaming keeps a node's
rule.  So every node of a context the checker reaches is of a rule of the registry
(`Reached.nodesOfRegistry`), from a seed whose nodes are and a source table whose leaves' nodes
are (`TableNodesOfRegistry`).

The invariant is one of the framework's (`nodesOfRegistryInv`, in the category of nodes): the
pieces that add a node record its rule (`Piece.Fits`), and the two rewrites keep a node's rule
(`LocalInv.Rewrites.of_shape`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The attacker's rules of the registry -/

/-- The registry has the attacker's rules the checker builds nodes of, and the construction rule
of every constructor (`GRuleRegistry.attackerRulesB`). -/
structure AttackerRulesIn (registry : GRuleRegistry Sig) : Prop where
  fr : AttackerRules.fr Sig ∈ registry.rules
  isend : AttackerRules.isend Sig ∈ registry.rules
  irecv : AttackerRules.irecv Sig ∈ registry.rules
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  kuApply : ∀ f, Sig.isDestructor f = false → AttackerRules.kuApplyLawful Sig f ∈ registry.rules

theorem AttackerRulesIn.of_attackerRulesB {registry : GRuleRegistry Sig}
    (h : registry.attackerRulesB = true) : AttackerRulesIn registry := by
  simp only [GRuleRegistry.attackerRulesB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hfr, his⟩, hir⟩, hco⟩, hku⟩ := h
  refine ⟨hfr, his, hir, hco, fun f hf => ?_⟩
  refine hku _ (List.mem_map.mpr ⟨⟨f, ?_⟩, List.mem_attach _ _, rfl⟩)
  exact List.mem_filter.mpr ⟨Sig.funSymbols_complete f, by simp [hf]⟩

/-! ## Contexts whose nodes are of rules of the registry -/

/-- **Every node is of a rule of the registry.** -/
def NodesOfRegistry (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → n.rule ∈ registry.rules

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
has no node. -/
theorem nodesOfRegistry_of_formulasAndSortsB {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : ctx.formulasAndSortsB = true) : NodesOfRegistry registry ctx := fun _ _ hn => by
  simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hn

/-- **The invariant**: a node is good where it is of a rule of the registry.  It constrains
nodes. -/
def nodesOfRegistryInv (registry : GRuleRegistry Sig) : LocalInv Sig :=
  .ofNodes (fun _ _ n => n.rule ∈ registry.rules) fun h _ => h

theorem holds_nodesOfRegistryInv {registry : GRuleRegistry Sig} {ctx : Ctx Sig} :
    (nodesOfRegistryInv registry).Holds ctx ↔ NodesOfRegistry registry ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- **The nodes of the leaves of a source table are of rules of the registry**: of every leaf of
the plan of every entry, which a case renames into the using context.  The empty table is so. -/
def TableNodesOfRegistry (registry : GRuleRegistry Sig) (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NodesOfRegistry registry leaf

/-- The node of a premise's exploitation is of a rule of a registry with the attacker's rules. -/
theorem ExploitNode.rule_mem {registry : GRuleRegistry Sig} (ha : AttackerRulesIn registry)
    {X : Ctx Sig} {s : TimeMetaId} {n : Node Sig} (h : ExploitNode X s n) :
    n.rule ∈ registry.rules := by
  obtain ⟨t, rfl | rfl, -⟩ := h
  · exact ha.isend
  · exact ha.fr

/-- **Every piece keeps the invariant**: a step adds the node of a rule of the registry, or of
`irecv` for a chain, and the nodes of `isend` and `fr` that exploit its premises; a `coerce` is
the attacker's; a case of the table renames a leaf whose nodes are, and keeps their rules; every
other piece adds no node. -/
theorem nodesOfRegistry_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ha : AttackerRulesIn registry)
    (ht : TableNodesOfRegistry registry table) :
    ∀ p : Piece Sig, p.Keeps registry table (nodesOfRegistryInv registry) := by
  intro p
  cases p
  case step lr u off p base =>
    rintro _ _ _ hf _ _ _ c hc s n rfl
    rcases Piece.node_mem_step registry hc with ⟨-, rfl⟩ | h
    · exact hf.1
    · exact h.rule_mem ha
  case recorded lr u off d base =>
    rintro _ _ _ hf _ _ _ c hc s n rfl
    rcases Piece.node_mem_recorded registry hc with ⟨-, rfl⟩ | h
    · rcases hf.2.2.2 with ⟨rfl, -⟩ | ⟨hlr, -⟩
      · exact ha.irecv
      · exact hlr
    · exact h.rule_mem ha
  case coerce t j =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.node.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact ha.coerce
  case imported e n u leaf =>
    rintro _ _ _ hf _ _ _ c hc s n rfl
    obtain ⟨-, he, hleaf, -⟩ := hf
    obtain ⟨s₀, n₀, θ, hn₀, rfl⟩ := Piece.node_mem_imported registry hc
    exact ht e he leaf hleaf s₀ n₀ hn₀
  all_goals exact Piece.keeps_of_framed registry table rfl

/-- **The invariant reads only the graph**: a map that keeps a node's slot and rule keeps it. -/
theorem nodesOfRegistryInv_keptByShape (registry : GRuleRegistry Sig) :
    (nodesOfRegistryInv registry).KeptByShape := by
  intro f hf C c h s n hc
  obtain ⟨n₀, rfl, hr⟩ := hf.node_of c s n hc
  rw [hr]
  exact h s n₀ rfl

/-! ## The contexts the checker reaches -/

/-- **Every node of a context the checker reaches is of a rule of the registry**, from a seed
whose nodes are and a source table whose leaves' nodes are, on a registry with the attacker's
rules, over a carrier without a table of variants and without a group. -/
theorem Reached.nodesOfRegistry {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (ha : registry.attackerRulesB = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hseed : NodesOfRegistry registry ctx₀)
    (hD : GraphTable D table) (ht : TableNodesOfRegistry registry table)
    (h : Reached registry D ctx₀ ctx) : NodesOfRegistry registry ctx :=
  holds_nodesOfRegistryInv.mp (h.holds hv hg hD
    (nodesOfRegistry_keeps registry (.of_attackerRulesB ha) ht)
    (.of_shape (nodesOfRegistryInv_keptByShape registry) rfl) (holds_nodesOfRegistryInv.mpr hseed))

end Tamalean.Core.Refutation.Search
