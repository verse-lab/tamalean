module

public import Tamalean.Metatheory.Search.Invariant.ChainStarts
import Tamalean.Metatheory.Normalized.DeconChain
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Normalized.NodeNormalSound

/-!
# Every chain of a context the checker reaches runs between two positions that carry `KD`

A chain from conclusion `k` of `#s` to premise `l` of `#t` (`Constraint.chain s k t l`) is
unfolded by `chainStep`, which the checker accepts where the first node the context records at
`#s` has a `KD` conclusion at `k` and the first node at `#t` a `KD` premise at `l`
(`checkChainStepAtReduction`).  The two reductions that add a chain add it between such
positions: the case of `solvePremise` on a `KD` premise adds the chain from the `KD` conclusion of
a node of `irecv` to that premise of the first node at its slot (`kdPremiseBranch`), and a case of
`chainStep` adds the chain from the `KD` conclusion of a node of a deconstruction rule to the
premise the unfolded chain ends at (`chainStepAtBranches`).  So every chain of a context the
checker reaches has a node at its start whose rule concludes a `KD` at the chain's conclusion, and
a node at its end whose rule has a `KD` premise at the chain's premise (`Invariant.chainsAtKD`),
where the seed has no chain and the cases of the graph sources keep it.

The conjunct reads the positions of a node's rule, not of its instance: a substitution does not
change whether a pattern is a `KD`.  At a leaf the leaf test leaves open, the nodes at one slot
are of one rule, so the first nodes at a chain's slots carry `KD` at its positions, and the
checker accepts the chain's next step (`chainAtKD_of_leafCloses`, in `Completeness.lean`).

The invariant is one of the framework's (`chainsAtKDInv`, in the category of chains), as the one
for the chains' starts (`ChainStarts.lean`) is.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Contexts whose chains run between `KD` positions -/

/-- **The rule of the node `n` concludes a `KD` at position `k`.** -/
def ConcludesKDAt (n : Node Sig) (k : Nat) : Prop :=
  ∃ a, n.rule.rule.conclusions[k]? = some (.KD a)

/-- **The rule of the node `n` has a `KD` premise at position `l`.** -/
def KDPremiseAt (n : Node Sig) (l : Nat) : Prop :=
  ∃ u, n.rule.rule.premises[l]? = some (.KD u)

/-- **Every chain runs between positions that carry `KD`**, at nodes of the context: a node at its
start whose rule concludes a `KD` at the chain's conclusion, and a node at its end whose rule has
a `KD` premise at the chain's premise. -/
def ChainsAtKD (ctx : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.chain s k t l ∈ ctx →
    (∃ n, Constraint.node s n ∈ ctx ∧ ConcludesKDAt n k) ∧
      ∃ n, Constraint.node t n ∈ ctx ∧ KDPremiseAt n l

/-- A context without constraints but formulas and sort conditions keeps the invariant. -/
theorem chainsAtKD_of_withoutGraphB {ctx : Ctx Sig} (h : ctx.withoutGraphB = true) :
    ChainsAtKD ctx := fun s k t l hc => by
  have := List.all_eq_true.mp h _ hc
  simp [Constraint.withoutGraph] at this

/-- A node whose premise at `l` is a `KD` has a rule with a `KD` premise there. -/
theorem kdPremiseAt_of_premise? {n : Node Sig} {l : Nat} {u : Sig.GTermPattern}
    (h : n.premise? l = some (.KD u)) : KDPremiseAt n l := by
  unfold Node.premise? at h
  obtain ⟨P, hP, hPu⟩ := Option.map_eq_some_iff.mp h
  cases P <;> simp only [GFact.subst, reduceCtorEq] at hPu
  exact ⟨_, hP⟩

/-- A deconstruction rule has one conclusion, a `KD`. -/
theorem conclusions_of_isDeconstruction {r : GProtocolRule Sig} (h : r.isDeconstruction = true) :
    ∃ ρ, r.conclusions = [.KD ρ] := by
  unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
  split at h
  · split at h
    · rename_i ρ _ heq _
      exact ⟨ρ, heq⟩
    · cases h
  · cases h

/-- A rule a chain starts at concludes a `KD` first. -/
theorem ChainStartRule.concludesKDAt {lr : GLawfulProtocolRule Sig} (h : ChainStartRule lr)
    (θ : TermMetaId → Sig.GTermPattern) : ConcludesKDAt (Node.ofSubst lr θ) 0 := by
  rcases h with rfl | h
  · exact ⟨GTermPattern.x, rfl⟩
  · obtain ⟨ρ, hρ⟩ := conclusions_of_isDeconstruction h
    exact ⟨ρ, by simp [Node.ofSubst, hρ]⟩

/-- **The invariant**: a chain is good where nodes that carry `KD` at its positions are at its
two slots.  It constrains chains. -/
def chainsAtKDInv : LocalInv Sig where
  Good C c := ∀ s k t l, c = .chain s k t l →
    (∃ n, Constraint.node s n ∈ C ∧ ConcludesKDAt n k) ∧ ∃ n, Constraint.node t n ∈ C ∧ KDPremiseAt n l
  mono h hC s k t l hc := by
    obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := h s k t l hc
    exact ⟨⟨n, hC hn, hk⟩, m, hC hm, hl⟩
  cats k := k == .chain
  off {_ c} h s k t l hc := by subst hc; simp [Constraint.cat] at h

theorem holds_chainsAtKDInv {ctx : Ctx Sig} :
    (chainsAtKDInv (Sig := Sig)).Holds ctx ↔ ChainsAtKD ctx :=
  ⟨fun h s k t l hc => h _ hc s k t l rfl, fun h _ hc s k t l he => h s k t l (he ▸ hc)⟩

/-- A node whose premise at `l` reads, in normal form, as a `KD` has a `KD` premise there. -/
theorem kdPremiseAt_of_premiseN? {T : GTheory Sig} {n : Node Sig} {l : Nat}
    {u : Sig.GTermPattern} (h : n.premiseN? T l = some (.KD u)) : KDPremiseAt n l := by
  obtain ⟨P₀, hP₀, hP⟩ := Node.premiseN?_eq h
  obtain ⟨u₀, rfl, -⟩ := GFactPattern.normNode_eq_KD hP.symm
  exact kdPremiseAt_of_premise? hP₀

/-- **Every piece keeps the invariant**: a chain is added from the `KD` conclusion of the node of
the step it starts at, to a `KD` premise of the first node at its end; a case of a graph source
renames a leaf that keeps it with its goal behind it; every other piece adds no chain. -/
theorem chainsAtKD_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : chainsAtKDInv.OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources chainsAtKDInv := by
  intro p
  cases p
  case chain d t l =>
    intro _ _ _ hf _ hctx _ c hc s k t' l' he
    simp only [Piece.denote, List.mem_singleton] at hc
    subst hc
    simp only [Constraint.chain.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨⟨lr, θ, hn, hr⟩, m, w, hm, hmw⟩ := hf
    exact ⟨⟨_, hn, ChainStartRule.concludesKDAt hr θ⟩, m, hctx (mem_nodesAt (List.mem_of_mem_head? hm)),
      kdPremiseAt_of_premiseN? hmw⟩
  case imported g n u leaf =>
    intro _ _ _ hf _ _ hsub c hc s k t l he
    obtain ⟨rfl, hg, cs, hcs, hleaf, -⟩ := hf
    obtain ⟨hgoal, hleaves⟩ := ht g hg
    subst he
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hde
    obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ :=
      hleaves _ _ cs hcs leaf hleaf _ (List.mem_append_left _ hd) s₀ k t₀ l rfl
    exact ⟨⟨_, hsub (node_mem_import registry hgoal _ u hn), hk⟩,
      _, hsub (node_mem_import registry hgoal _ u hm), hl⟩
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The invariant reads only the graph**: a map that keeps a chain and a node's slot and rule
keeps it. -/
theorem chainsAtKDInv_keptByShape : (chainsAtKDInv (Sig := Sig)).KeptByShape := by
  intro f hf C c h s k t l hc
  obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := h s k t l ((hf.chain c s k t l).mp hc)
  obtain ⟨n', hn', hr⟩ := hf.node s n
  obtain ⟨m', hm', hr'⟩ := hf.node t m
  refine ⟨⟨n', List.mem_map.mpr ⟨_, hn, hn'⟩, ?_⟩, m', List.mem_map.mpr ⟨_, hm, hm'⟩, ?_⟩
  · unfold ConcludesKDAt
    rw [hr]
    exact hk
  · unfold KDPremiseAt
    rw [hr']
    exact hl

/-- **The invariant reads the graph up to its slots**: the renaming of a slot renames a chain's
ends and the slots of the nodes there alike. -/
theorem chainsAtKDInv_keptBySlots : (chainsAtKDInv (Sig := Sig)).KeptBySlots := by
  intro s t C c h u k v l hc
  obtain ⟨u', v', rfl, rfl, rfl⟩ := slotMap_eq_chain hc
  obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := h u' k v' l rfl
  exact ⟨⟨n, List.mem_map.mpr ⟨_, hn, slotMap_node s t u' n⟩, hk⟩, m,
    List.mem_map.mpr ⟨_, hm, slotMap_node s t v' m⟩, hl⟩

/-- **Every replacement keeps the invariant**: it adds no chain and keeps every node. -/
theorem chainsAtKD_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (chainsAtKDInv (Sig := Sig)).Replaces registry :=
  LocalInv.replaces_of_frame registry ⟨rfl, rfl, rfl⟩ fun h hk s k t l hc => by
    obtain ⟨⟨n, hn, hkn⟩, m, hm, hlm⟩ := h s k t l hc
    exact ⟨⟨n, hk _ hn (by simp [Constraint.cat]) (by simp [Constraint.cat]), hkn⟩,
      m, hk _ hm (by simp [Constraint.cat]) (by simp [Constraint.cat]), hlm⟩

end Tamalean.Metatheory.Refutation.Search
