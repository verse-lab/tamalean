module

import Tamalean.Metatheory.Search.Invariant.Unified
public import Tamalean.Metatheory.Search.Invariant.Pieces
public import Tamalean.Metatheory.NonRedundant.DeconstructionFirst

/-!
# Every step without actions that reads or concludes a `KD` is followed by an edge or a chain

A field of the invariant of reached contexts (`Invariant.followed`): every node whose rule logs
no action, and reads or concludes a `KD`, has an edge or a chain from its slot (`Followed`).  The
checker adds a step for an action it observes, a rule that logs it (`solveAction`), or for a
premise, with the edge from the step's conclusion to the premise (`solvePremise`); a recorded
step comes with the chain from its conclusion (`kdPremiseBranch`, `chainStep`); the steps of
`isend` and `fr` that exploit a premise, and a `coerce`, log an action.  So a step without
actions is there for a fact it concludes, which a later step reads.

The field asks this only of the steps that read or conclude a `KD`, since its readers look only
at those: a `KD` the trace read off a leaf concludes is read by a later step
(`SolvedLaid.kd_consumed`); and a step that reads
the `KD` of a variable passes it on (`VariableWalk.forward`).  A protocol rule neither reads nor
concludes a `KD` (Tamarin reserves it for the attacker), so a source may put the step of a
protocol rule without actions in a case with nothing after it: the exposure analysis does, for the
step that took the name.

At a leaf where the check fails on a `KD` of a message variable in a state, this is what leads
from the step whose premise it is to a later step that reads the variable, until a `coerce`,
whose `KU` of it the merges identify with the `KU` the attacker sent it in
(`Search.VariableWalk`).

The invariant is one of the framework's (`followedInv`, in the category of nodes).  A step and a
recorded step say what their case adds with them (`Piece.Fits`); a `coerce` and the exploitations
log an action; a case of a graph source renames a leaf that keeps it with its goal behind it; and
the substitution keeps a node's slot and rule, its edges and its chains
(`LocalInv.Rewrites.of_shape`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The node `n` at `#s` is followed in `C`** where its rule logs no action and reads or
concludes a `KD`: `C` has an edge or a chain from `#s`. -/
def FollowedIn (C : Ctx Sig) (s : TimeMetaId) (n : Node Sig) : Prop :=
  n.rule.rule.actions = [] →
    (DeconstructionFirst.readsKD n.rule.rule || DeconstructionFirst.concludesKD n.rule.rule) =
      true →
    ∃ k t l, Constraint.edge s k t l ∈ C ∨ Constraint.chain s k t l ∈ C

theorem FollowedIn.mono {C D : Ctx Sig} {s : TimeMetaId} {n : Node Sig} (h : FollowedIn C s n)
    (hCD : C ⊆ D) : FollowedIn D s n := fun ha hkd => by
  obtain ⟨k, t, l, h | h⟩ := h ha hkd
  · exact ⟨k, t, l, .inl (hCD h)⟩
  · exact ⟨k, t, l, .inr (hCD h)⟩

/-- **A node of a rule that neither reads nor concludes a `KD` is followed in every context**: a
protocol rule's, since Tamarin reserves `KD` for the attacker. -/
theorem FollowedIn.of_noKD {C : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : (DeconstructionFirst.readsKD n.rule.rule || DeconstructionFirst.concludesKD n.rule.rule) =
      false) : FollowedIn C s n :=
  fun _ hkd => absurd (h.symm.trans hkd) Bool.false_ne_true

/-- **Every node whose rule logs no action, and reads or concludes a `KD`, has an edge or a chain
from its slot.** -/
def Followed (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → FollowedIn ctx s n

/-- A context without constraints but formulas and sort conditions has no node. -/
theorem followed_of_withoutGraphB {ctx : Ctx Sig} (h : ctx.withoutGraphB = true) :
    Followed ctx := fun _ _ hn => by
  simpa [Constraint.withoutGraph] using
    List.all_eq_true.mp h _ hn

/-- **The invariant**: a node is good where it is followed.  It constrains nodes. -/
def followedInv : LocalInv Sig := .ofNodes FollowedIn fun h hC => h.mono hC

theorem holds_followedInv {ctx : Ctx Sig} : (followedInv (Sig := Sig)).Holds ctx ↔ Followed ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- **The node of a premise's exploitation logs an action**: `isend` logs `K`, `fr` logs
`Fresh`. -/
theorem ExploitNode.actions_ne_nil {X : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : ExploitNode X s n) : n.rule.rule.actions ≠ [] := by
  obtain ⟨t, rfl | rfl, -⟩ := h <;> simp [AttackerRules.isend, TextbookAttacker.fr]

/-- **Every piece keeps the invariant**: a step of a rule without actions comes with the edge from
it, a recorded step with the chain from its conclusion; the exploitations and a `coerce` log an
action; a case of a graph source renames a leaf that keeps it with its goal behind it; every other
piece adds no node. -/
theorem followed_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : followedInv.OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources followedInv := by
  intro p
  cases p
  case step lr u off p base =>
    rintro _ _ _ hf _ _ _ c hc s n rfl ha -
    rcases Piece.node_mem_step registry hc with ⟨rfl, rfl⟩ | h
    · obtain ⟨k, t, l, he⟩ := hf.2.2.1 ha
      exact ⟨k, t, l, .inl he⟩
    · exact absurd ha h.actions_ne_nil
  case recorded lr u off d base =>
    rintro _ _ _ hf _ _ _ c hc s n rfl ha -
    rcases Piece.node_mem_recorded registry hc with ⟨rfl, rfl⟩ | h
    · obtain ⟨t, l, hch⟩ := hf.2.2.2.2
      exact ⟨0, t, l, .inr hch⟩
    · exact absurd ha h.actions_ne_nil
  case coerce t j =>
    rintro _ _ _ _ _ _ _ c hc s n rfl ha -
    simp only [Piece.denote, List.mem_singleton, Constraint.node.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    simp [Node.ofSubst, AttackerRules.coerce] at ha
  case imported g n u leaf =>
    rintro _ _ _ hf _ _ hp c hc s n₁ rfl ha hkd
    obtain ⟨-, hg, cs, hcs, hleaf, -⟩ := hf
    obtain ⟨hgoal, hleaves⟩ := ht g hg
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨s₀, n₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_node hde
    obtain ⟨k, t, l, h | h⟩ :=
      hleaves _ _ cs hcs leaf hleaf _ (List.mem_append_left _ hd) s₀ n₀ rfl ha hkd
    · exact ⟨k, _, l, .inl (hp (caseAt_keep hgoal h rfl))⟩
    · exact ⟨k, _, l, .inr (hp (caseAt_keep hgoal h rfl))⟩
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The invariant reads only the graph**: a map that keeps a node's slot and rule, an edge and a
chain keeps it. -/
theorem followedInv_keptByShape : (followedInv (Sig := Sig)).KeptByShape := by
  intro f hf C c h s n hc ha hkd
  obtain ⟨n₀, rfl, hr⟩ := hf.node_of c s n hc
  rw [hr] at ha hkd
  obtain ⟨k, t, l, he | he⟩ := h s n₀ rfl ha hkd
  · exact ⟨k, t, l, .inl (List.mem_map.mpr ⟨_, he, (hf.edge _ s k t l).mpr rfl⟩)⟩
  · exact ⟨k, t, l, .inr (List.mem_map.mpr ⟨_, he, (hf.chain _ s k t l).mpr rfl⟩)⟩

/-- **The invariant reads the graph up to its slots**: the renaming of a slot renames a node's slot
and the start of an edge or a chain from it alike. -/
theorem followedInv_keptBySlots : (followedInv (Sig := Sig)).KeptBySlots := by
  intro s t C c h u n hc ha hkd
  obtain ⟨u', rfl, rfl⟩ := slotMap_eq_node hc
  obtain ⟨k, v, l, he | he⟩ := h u' n rfl ha hkd
  · exact ⟨k, slotTo s t v, l, .inl (List.mem_map.mpr ⟨_, he, slotMap_edge s t u' k v l⟩)⟩
  · exact ⟨k, slotTo s t v, l, .inr (List.mem_map.mpr ⟨_, he, slotMap_chain s t u' k v l⟩)⟩

/-- **Every replacement keeps the invariant**: it adds no node and keeps every edge and chain. -/
theorem followed_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (followedInv (Sig := Sig)).Replaces registry :=
  LocalInv.replaces_of_frame registry ⟨rfl, rfl, rfl⟩ fun h hk s n hc ha hkd => by
    obtain ⟨k, t, l, he | he⟩ := h s n hc ha hkd
    · exact ⟨k, t, l, .inl (hk _ he (by simp [Constraint.cat]) (by simp [Constraint.cat]))⟩
    · exact ⟨k, t, l, .inr (hk _ he (by simp [Constraint.cat]) (by simp [Constraint.cat]))⟩

end Tamalean.Metatheory.Refutation.Search
