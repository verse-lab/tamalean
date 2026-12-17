module

import Tamalean.Metatheory.Search.SteplessSupplied
import Tamalean.Metatheory.Search.AttackerMoves
public import Tamalean.Metatheory.Search.LaidReplay

/-!
# The `KD` premises of a laid leaf's nodes are supplied

The solved check reads a `KD` premise of a step as explained only by an edge or a chain into it,
as Tamarin solves a `KD` premise by a chain (`attackerGoals`).  A chain of a leaf with no open
goal has ended or was unfolded, so a chain into a premise ends in an edge into that premise
(`SolvedLaid.edge_of_chain`): each unfolding starts at a later step, which the edges and the
chains order on the trace (`SolvedLaid.edge_lt`, `SolvedLaid.lt_of_ltIdx`).  So every `KD` premise
of a node has an entry among the leaf's edges, and the replay's hypothesis on them holds
(`SolvedLaid.kdSupplied`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
  {cert : Certificate Sig}

/-- The fallback of `orElse` is none where the whole is. -/
theorem orElse_eq_none_right {α : Type} {o : Option α} {f : Unit → Option α}
    (h : o.orElse f = none) : f () = none := by
  cases o <;> simp_all [Option.orElse]

/-- **A chain into a premise ends in an edge into it**, on a laid leaf whose chains have ended
or were unfolded: by induction on the distance on the trace from the chain's start to its end,
which each unfolding shortens (its edge goes forward, `SolvedLaid.edge_lt`, and the chain from
the step it enters ends where the chain does). -/
theorem SolvedLaid.edge_of_chain (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} (hc : Constraint.chain s k t l ∈ X) :
    ∃ s' k', Constraint.edge s' k' t l ∈ X := by
  suffices H : ∀ m s k, (laidRealization registry X cert).iv t -
      (laidRealization registry X cert).iv s = m → Constraint.chain s k t l ∈ X →
      ∃ s' k', Constraint.edge s' k' t l ∈ X from H _ s k rfl hc
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s k hm hc
    have hunf := hun s k t l hc
    unfold chainUnfolded at hunf
    simp only [Bool.or_eq_true, List.any_eq_true] at hunf
    rcases hunf with he | ⟨c, hcX, hcd⟩
    · exact ⟨s, k, List.contains_iff_mem.mp he⟩
    · cases c with
      | edge s' k' d kd =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcd
          obtain ⟨⟨rfl, rfl⟩, hch⟩ := hcd
          have hch' : Constraint.chain d 0 t l ∈ X := List.contains_iff_mem.mp hch
          have h1 := h.edge_lt hu hcX
          -- the edge's node: the context has one, so its expansion orders the chain's ends
          obtain ⟨n, -, -, -, hn, -⟩ := hu s' k' d kd hcX
          have hany : X.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, hn, rfl⟩
          have h2 : (laidRealization registry X cert).iv d <
              (laidRealization registry X cert).iv t := by
            refine h.lt_of_ltIdx ?_
            unfold readCtx Ctx.expand
            simp only [hany, ↓reduceIte]
            exact List.mem_flatMap.mpr ⟨_, hch', by simp [Constraint.expandOne, Constraint.ltIdx]⟩
          exact ih _ (by omega) d 0 rfl hch'
      | _ => simp at hcd

/-- **Every `KD` premise of a node of a laid leaf has an entry among its edges**, where the
check's condition on attacker facts finds nothing unexplained and the leaf's chains have ended or
were unfolded: the check reads the premise at the step it keeps for the node's class, of the
node's rule (the condition on classes), and finds an edge or a chain into it, at a slot of the
class; a chain ends in an edge (`SolvedLaid.edge_of_chain`).  So the replay's hypothesis on the
`KD` premises holds, with nothing left to supply (`SolvedLaid.kdSupplied`). -/
theorem SolvedLaid.kd_edge_entry (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none)
    {s₀ : TimeMetaId} {m : Checker.Node Sig} (hm : Constraint.node s₀ m ∈ X) {l : Nat}
    {t : Sig.GTermPattern} (hP : m.premise? l = some (.KD t)) :
    ((laidEdges registry X cert).find?
      (·.1 == ((laidRealization registry X cert).iv s₀, l))).isSome = true := by
  -- the premise is a `KD` of the node's rule
  obtain ⟨p, hp, -⟩ : ∃ p, m.rule.rule.premises[l]? = some (.KD p) ∧ p.subst m.σ = t := by
    simp only [Checker.Node.premise?, Option.map_eq_some_iff] at hP
    obtain ⟨P, hP, hPe⟩ := hP
    cases P with
    | KD p => exact ⟨p, hP, by simpa [GFact.subst] using hPe⟩
    | _ => simp [GFact.subst] at hPe
  -- the node's step, and the step the check keeps for its class, of the node's rule
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hm)
  obtain ⟨⟨s, R, n⟩, hx, hxs⟩ := View.exists_distinctSteps_of_mem_steps he
  obtain ⟨hR, -⟩ := sameInstance_of_classFailure h.noClassFailure he hxs rfl
  simp only at hR hxs
  subst hR
  obtain ⟨-, -, hslot, hrep⟩ := View.mem_nodes_of_mem_steps hxs
  simp only at hslot hrep
  -- the check finds an edge or a chain into that premise, at a slot of the class
  rw [explainedFailure_eq, Option.map_eq_none_iff] at hexpl
  have h2 := List.findSome?_eq_none_iff.mp (orElse_eq_none_right hexpl) _ hx
  have hl : (GFactPattern.KD (p.subst n.inst), l) ∈
      (m.rule.rule.premises.map (·.subst n.inst)).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_map, hp]
    rfl
  have h3 := List.findSome?_eq_none_iff.mp h2 _ hl
  simp only at h3
  split at h3
  swap
  · cases h3
  rename_i hlinked
  obtain ⟨c, hc, hcl⟩ := List.any_eq_true.mp hlinked
  -- an edge into the premise, at a slot `t'` of the class
  obtain ⟨s', k', t', he', hcls⟩ : ∃ s' k' t', Constraint.edge s' k' t' l ∈ X ∧
      classRep (slotClasses (readCtx X)) t'.val = classRep (slotClasses (readCtx X)) s₀.val := by
    cases c with
    | edge a b t' l' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcl
        obtain ⟨rfl, hcls⟩ := hcl
        refine ⟨a, b, t', AttackerMoves.edge_mem_readCtx.mp hc, ?_⟩
        rw [hrep, ← hslot]
        exact hcls
    | chain a b t' l' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcl
        obtain ⟨rfl, hcls⟩ := hcl
        obtain ⟨a', b', he'⟩ := h.edge_of_chain hu hun (AttackerMoves.chain_mem_readCtx.mp hc)
        refine ⟨a', b', t', he', ?_⟩
        rw [hrep, ← hslot]
        exact hcls
    | _ => simp at hcl
  -- its entry among the leaf's edges is the premise's
  have hs₀ : s₀ ∈ X.flatMap Constraint.freeSlots :=
    List.mem_flatMap.mpr ⟨_, hm, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
  refine List.find?_isSome.mpr ⟨_, List.mem_filterMap.mpr ⟨_, he', rfl⟩, ?_⟩
  rw [laidRealization_iv hs₀, hcls]
  simp

/-- **The replay's hypothesis on the `KD` premises holds**, with nothing left to supply: every
`KD` premise of a node has an entry among the leaf's edges (`SolvedLaid.kd_edge_entry`). -/
theorem SolvedLaid.kdSupplied (h : SolvedLaid registry X cert) (hu : EdgesUnified registry.theory X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none) :
    KDSupplied registry X cert := by
  intro s₀ m hm l t hP hnone
  have hsome := h.kd_edge_entry hu hun hexpl hm hP
  rw [hnone] at hsome
  cases hsome

end Tamalean.Metatheory.Refutation.SolvedForm
