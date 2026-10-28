import Tamalean.Core.Search.Invariant.NodesOfRegistry

/-!
# Every node covers its rule's parameters

A node's instance lists the pattern of each parameter of its rule, `inst[k]` for the parameter
`⟨k⟩`; a parameter beyond the list stands for itself (`Node.σ`).  So a premise of a node whose
instance is too short can mention a metavariable that its instance does not mention, and that no
substitution of the node changes.  A node whose instance covers its rule's parameters
(`NodeCovers`) has no such premise.  The completeness statements read this of the nodes that
take a fresh name: where the leaf records the consumption of a fresh name under a pattern its
definitions change, the substitution of the definition changes the node that records it
(`not_unrestatedFresh_of_eager`).

A reduction that adds a step adds the node of an instance of its rule (`Node.ofSubst`), whose
instance covers the rule's parameters, or a node of `fr` or `isend` with one pattern for the
rule's one parameter (`exploitAt`).  A renaming rebuilds a node from its instance
(`Constraint.rename`), as a case of a source table does; a substitution and a rewriting change
the patterns of a node's instance, not their number.  So every node of a context the checker
reaches covers its rule's parameters (`Reached.takersCover`), from a seed whose nodes do.  The
invariant is one of the framework's (`takersCoverInv`, in the category of nodes).

#248 stated this for the nodes that take a fresh name only, since a query could apply `f` to
fewer arguments than its arity; the construction step of such a query takes no fresh name, the
premises of `ku_f` being `KU` facts.  With every context well formed, no query does, and the
statement holds of every node.  The names (`TakersCover`, `Reached.takersCover`) are #248's.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Nodes that cover their rule's parameters -/

/-- **The node's instance covers its rule's parameters**: for each parameter `⟨k⟩` of the rule,
`k` is below the length of the instance, which gives the parameter's pattern (`Node.σ`). -/
def NodeCovers (n : Node Sig) : Prop :=
  ∀ m ∈ n.rule.rule.params, m.val < n.inst.length

/-- **Every node covers its rule's parameters.** -/
def TakersCover (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → NodeCovers n

/-- **The node of an instance of a rule covers the rule's parameters**: its instance has a pattern
for each parameter up to the rule's ceiling (`Node.paramCeil`). -/
theorem nodeCovers_ofSubst (lr : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) :
    NodeCovers (Node.ofSubst lr θ) := fun _ hm => by
  simpa [Node.ofSubst] using Node.lt_paramCeil hm

/-- Substituting the instance keeps its length. -/
theorem NodeCovers.subst {n : Node Sig} (h : NodeCovers n) (θ : TermMetaId → Sig.GTermPattern) :
    NodeCovers (n.subst θ) := fun m hm => by
  simpa [Node.subst] using h m hm

/-- Rewriting the instance keeps its length. -/
theorem NodeCovers.replaceP {n : Node Sig} (h : NodeCovers n) (p q : Sig.GTermPattern) :
    NodeCovers (n.replaceP p q) := fun m hm => by
  simpa [Node.replaceP] using h m hm

/-- The node of `isend` that `exploitAt` adds covers its one parameter. -/
theorem nodeCovers_isend (t : Sig.GTermPattern) :
    NodeCovers (⟨AttackerRules.isend Sig, [t]⟩ : Node Sig) := fun m hm => by
  simp only [AttackerRules.isend, List.mem_singleton] at hm
  subst hm
  simp

/-- The node of `fr` that `exploitAt` adds covers its one parameter. -/
theorem nodeCovers_fr (t : Sig.GTermPattern) :
    NodeCovers (⟨AttackerRules.fr Sig, [t]⟩ : Node Sig) := fun m hm => by
  simp only [AttackerRules.fr, List.mem_singleton] at hm
  subst hm
  simp

/-- The node of a premise's exploitation covers its rule's parameter. -/
theorem ExploitNode.covers {X : Ctx Sig} {s : TimeMetaId} {n : Node Sig} (h : ExploitNode X s n) :
    NodeCovers n := by
  obtain ⟨t, rfl | rfl, -⟩ := h
  · exact nodeCovers_isend t
  · exact nodeCovers_fr t

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
has no node. -/
theorem takersCover_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    TakersCover ctx := fun _ _ hn => by
  simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hn

/-! ## The invariant on the framework -/

/-- **The invariant**: a node is good where its instance covers its rule's parameters.  It
constrains nodes. -/
def takersCoverInv : LocalInv Sig :=
  .ofNodes (fun _ _ n => NodeCovers n) fun h _ => h

theorem holds_takersCoverInv {ctx : Ctx Sig} :
    (takersCoverInv (Sig := Sig)).Holds ctx ↔ TakersCover ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- **Every piece keeps the invariant**: every node a piece adds is the node of an instance of its
rule, or of `isend` or `fr` at its one parameter; a case of the table rebuilds every node of its
leaf as the node of an instance of its rule; every other piece adds no node. -/
theorem takersCover_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (table : List (SourceEntry Sig)) : ∀ p : Piece Sig, p.Keeps registry table takersCoverInv := by
  intro p
  cases p
  case step lr u off p base =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    rcases Piece.node_mem_step registry hc with ⟨-, rfl⟩ | h
    · exact nodeCovers_ofSubst _ _
    · exact h.covers
  case recorded lr u off d base =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    rcases Piece.node_mem_recorded registry hc with ⟨-, rfl⟩ | h
    · exact nodeCovers_ofSubst _ _
    · exact h.covers
  case coerce t j =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.node.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact nodeCovers_ofSubst _ _
  case imported e n u leaf =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    obtain ⟨-, -, -, -, -, rfl⟩ := Piece.node_mem_imported registry hc
    exact nodeCovers_ofSubst _ _
  all_goals exact Piece.keeps_of_framed registry table rfl

/-- **Both rewrites keep the invariant**: a substitution and a rewriting change the patterns of a
node's instance, not their number. -/
theorem takersCover_rewrites (registry : GRuleRegistry Sig) :
    (takersCoverInv (Sig := Sig)).Rewrites registry where
  substitute hf h := by
    refine takersCoverInv.holds_append (fun c hc s n hn => ?_) fun d hd s n hn => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨n₀, rfl, rfl⟩ := Constraint.substitute_eq_node hn
      exact (h _ hc₀ s n₀ rfl).subst _
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd] at hn
        cases hn
  normalize _ h c hc s n hn := by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨n₀, rfl, rfl⟩ := Constraint.replaceP_eq_node hn
    exact (h _ hc₀ s n₀ rfl).replaceP _ _

/-! ## The contexts the checker reaches -/

/-- **Every node of a context the checker reaches covers its rule's parameters**, from a seed
whose nodes do, over a carrier without a table of variants and without a group, whatever the
source table: every node a piece adds is the node of an instance of its rule, or a node of `fr` or
`isend` at its one parameter; a substitution and a rewriting keep the length of a node's instance,
and a case of the table rebuilds each node of its leaf as the node of an instance. -/
theorem Reached.takersCover {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hseed : TakersCover ctx₀) (hD : GraphTable D table)
    (h : Reached registry D ctx₀ ctx) : TakersCover ctx :=
  holds_takersCoverInv.mp (h.holds hv hg hD (takersCover_keeps registry table)
    (takersCover_rewrites registry) (holds_takersCoverInv.mpr hseed))

end Tamalean.Core.Refutation.Search
