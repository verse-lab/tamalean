module

import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
public import Tamalean.Metatheory.Search.Invariant.Pieces
import Tamalean.Metatheory.Normalized.NodeSound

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
(`Constraint.rename`), as a case of a graph source does; a substitution changes the patterns of
a node's instance, not their number.  So every node of a context the checker
reaches covers its rule's parameters (`Invariant.takersCover`), from a seed whose nodes do.  The
invariant is one of the framework's (`takersCoverInv`, in the category of nodes).

With every context well formed, no query applies `f` to fewer arguments than its arity, and the
statement holds of every node, not only of the nodes that take a fresh name, after which it is
named.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-- The node of `isend` that `exploitAt` adds covers its one parameter. -/
theorem nodeCovers_isend (t : Sig.GTermPattern) :
    NodeCovers (⟨AttackerRules.isend Sig, [t]⟩ : Node Sig) := fun m hm => by
  simp only [AttackerRules.isend, List.mem_singleton] at hm
  subst hm
  simp

/-- The node of `fr` that `exploitAt` adds covers its one parameter. -/
theorem nodeCovers_fr (t : Sig.GTermPattern) :
    NodeCovers (⟨TextbookAttacker.fr Sig, [t]⟩ : Node Sig) := fun m hm => by
  simp only [TextbookAttacker.fr, List.mem_singleton] at hm
  subst hm
  simp

/-- The node of a premise's exploitation covers its rule's parameter. -/
theorem ExploitNode.covers {X : Ctx Sig} {s : TimeMetaId} {n : Node Sig} (h : ExploitNode X s n) :
    NodeCovers n := by
  obtain ⟨t, rfl | rfl, -⟩ := h
  · exact nodeCovers_isend t
  · exact nodeCovers_fr t

/-- A context without constraints but formulas, sort conditions and last positions
(`Ctx.formulasSortsAndLastB`)
has no node. -/
theorem takersCover_of_withoutGraphB {ctx : Ctx Sig}
    (h : ctx.withoutGraphB = true) :
    TakersCover ctx := fun _ _ hn => by
  simpa [Constraint.withoutGraph] using
    List.all_eq_true.mp h _ hn

/-! ## The invariant on the framework -/

/-- **The invariant**: a node is good where its instance covers its rule's parameters.  It
constrains nodes. -/
def takersCoverInv : LocalInv Sig :=
  .ofNodes (fun _ _ n => NodeCovers n) fun h _ => h

theorem holds_takersCoverInv {ctx : Ctx Sig} :
    (takersCoverInv (Sig := Sig)).Holds ctx ↔ TakersCover ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- **Every piece keeps the invariant**: every node a piece adds is the node of an instance of its
rule, or of `isend` or `fr` at its one parameter; a case of a graph source rebuilds every node of
its leaf as the node of an instance of its rule; every other piece adds no node. -/
theorem takersCover_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) :
    ∀ p : Piece Sig, p.Keeps registry sources takersCoverInv := by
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
  case imported g n u leaf =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    obtain ⟨-, -, -, -, -, rfl⟩ := Piece.node_mem_imported registry hc
    exact nodeCovers_ofSubst _ _
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps the invariant**: it changes the patterns of a node's instance, not
their number. -/
theorem takersCover_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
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
  renameSlot _ h := fun c hc u n hn => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨u', rfl, -⟩ := slotMap_eq_node hn
    exact h _ hc₀ u' n rfl
  drop _ h := LocalInv.drop_of_const (fun h => h) h
  dropSlot _ h := LocalInv.dropSlot_of_const (fun h => h) h

/-- **Every replacement keeps the invariant**: it adds and drops no node. -/
theorem takersCover_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (takersCoverInv (Sig := Sig)).Replaces registry :=
  LocalInv.replaces_of_frame registry ⟨rfl, rfl, rfl⟩ fun h _ => h

end Tamalean.Metatheory.Refutation.Search
