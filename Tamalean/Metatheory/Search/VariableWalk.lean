module

import Tamalean.Metatheory.Search.ProvenanceMoves
import Tamalean.Metatheory.Search.ProgressMoves
import Tamalean.Metatheory.Search.UnifiedFacts
import Tamalean.Metatheory.Search.RealizationSound
import Tamalean.Metatheory.Search.LayoutSound
public import Tamalean.Metatheory.Search.Invariants
public import Tamalean.Metatheory.NonRedundant.DeconstructionFirst
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Search.EagerMoves
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.OrderMoves
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.Resolution
public import Tamalean.Metatheory.Search.SolvedFormSound
public import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Normalized.NodeNormalSound

/-!
# A `KD` of a message variable at a leaf where the moves that record its way are done

The solved check fails a leaf with a `KD` of a message variable that nothing constrains
(`kdOfVariable`): in a state, as a node's conclusion, or at the start of a chain.  Where the moves
that record where such variables come from are done (`provenanceMoves`), this file shows that the
leaf has a cycle of orderings, so that the leaf test closes it (`cyclicOrder_of_kdOfVariable`).  It
is Meier's argument that a solved system has no deconstruction chain that starts at a message
variable (Tamarin's `hasForbiddenChain`).

**The walk.**  From a step that carries such a variable `x` after the leaf's definitions, modulo
the theory (`x` is a metavariable of the normal form of the step's fact, `Carries`), the walk goes
back along the leaf's orderings, which have no cycle at an open leaf, so the walk ends (`pos`, the
layout's position of a class).  What the leaf links is one modulo the theory, not one pattern: an
edge joins a conclusion and a premise of one value, two nodes of one class have instances of one
value, and a logged `KU` is a step's action of one value; and a variable is carried alike by
patterns of one value (`Carries.of_evalT`).  The model's rules keep every metavariable of a
conclusion in a subterm a premise keeps, below the symbols at which normalization is
argument-wise, or sort it (`GRuleRegistry.argwiseGroundedB`), and normalization invents no name
(`GTheory.NamesKept`), so a conclusion carries `x` only through such a subterm, and the premise
carries it too (`Carries.covered`, `Carries.of_argwiseSubterms`); the check reads a variable it
sorts as constrained.  So a premise of each step on the way carries `x`:
* a premise the check reads by its edge (a protocol fact, an output, a received message, a fresh
  name): its edge, from an earlier step whose conclusion is the premise modulo the theory;
* a `KD` premise: the moves that record the variable's way are done, so an edge leads into it, or
  a chain, which ends in an edge or starts at a `KD` of another such variable;
* a `KU` premise: a `KU` logged before the step (`Invariant.kuPremisesLogged`).
A logged `KU` of a term that carries `x` is the `KU` of `x` itself; or a step of its class logs it
(the check's condition on actions), and concludes it (`GRuleRegistry.kuConcluded`), and the walk
goes on there; or, at a class without a step, the check reads it as settled: concluded by a step,
which the merges, comparing normal forms, put in its class; or an application the criteria split,
whose head is argument-wise, and whose arguments' `KU` the eager splits log before it (or which
the merges merged into an older logging of it).  So the walk ends at the `KU` of `x`, before the
step.

**The cycle.**  Where a node concludes `KD x` modulo the theory (as a step of a chain does, and the
start of every chain, `Invariant.chainStarts`), no ordering move is pending, so the conclusion
comes before every logging of the `KU` of `x` (`ltIdx_of_kdBeforeKuMoves_nil_norm`): with the walk,
a cycle.  The move compares the two in normal form, but is proposed for a `KD` the node concludes
as written; where a node at that slot instead reads `KD x` (`d_exp_0` reading `KD(x)` and
concluding `KD(x^one)`), the argument goes on at that premise, at an earlier class
(`false_of_kdPremise`).  Where `KD x` is in a state, a premise of a step, the moves that record
where `x` comes from are done, so an edge leads into the premise, or a chain, which ends in an
edge into it or waits at a variable (`linked_of_provenance`, `chain_ends`): the edge comes from a
node that concludes `KD x` modulo the theory, and the chain starts at one that concludes the `KD`
of the variable it waits at.  So the argument reads nothing of the rules that read `KD`: it holds
for the criteria with normal deduction too, whose deconstructions of a theory symbol read the `KD`
of a variable and conclude that of an application, and over every carrier whose normal forms
invent no name.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search.VariableWalk
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The leaf -/

/-- The view through which the check reads a leaf, with its nodes' instances. -/
abbrev view (registry : GRuleRegistry Sig) [RegistryCarrier registry] (X : Ctx Sig) : View Sig :=
  View.of registry (readCtx X) (({} : Certificate Sig).withNodes X)

/-- The class of a slot of the leaf. -/
abbrev rep (X : Ctx Sig) (s : TimeMetaId) : Nat := classRep (slotClasses (readCtx X)) s.val

/-- The leaf orders the class `a` before the class `b`. -/
abbrev Ord (X : Ctx Sig) (a b : Nat) : Prop := (a, b) ∈ classOrderings (readCtx X)

/-- The position of a class in the layout of the leaf's classes. -/
def pos (X : Ctx Sig) (a : Nat) : Nat :=
  (layoutOrder (classReps X (slotClasses (readCtx X))) (classEdges (readCtx X))).idxOf a

/-! ## Orderings -/

section Orderings

variable {X : Ctx Sig}

/-- **The layout follows the leaf's orderings**, where they have no cycle. -/
theorem pos_lt (hc : cyclicOrder (readCtx X) = false) {a b : Nat} (h : Ord X a b) :
    pos X a < pos X b :=
  layoutOrder_follows hc (fun _ _ h => mem_classReps_of_classOrderings_readCtx h)
    (List.mem_eraseDups.mpr h)

theorem pos_lt_of_trans (hc : cyclicOrder (readCtx X) = false) {a b : Nat}
    (h : Relation.TransGen (Ord X) a b) : pos X a < pos X b := by
  induction h with
  | single h => exact pos_lt hc h
  | tail _ h ih => exact ih.trans (pos_lt hc h)

theorem pos_le_of_refl (hc : cyclicOrder (readCtx X) = false) {a b : Nat}
    (h : Relation.ReflTransGen (Ord X) a b) : pos X a ≤ pos X b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (pos_lt_of_trans hc h)

/-- An ordering of two slots orders their classes. -/
theorem ord_of_ltIdx {s t : TimeMetaId} (h : Constraint.ltIdx s t ∈ readCtx X) :
    Ord X (rep X s) (rep X t) :=
  mem_classOrderings h

/-- **An edge orders its two slots** in the expansion, which has the edge's node. -/
theorem ltIdx_of_edge {T : GTheory Sig} (hu : EdgesUnified T X) {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.edge s k t l ∈ X) : Constraint.ltIdx s t ∈ readCtx X := by
  obtain ⟨n, -, -, -, hn, -⟩ := hu s k t l h
  exact OrderedIn.mem_expand (.inr ⟨k, l, .inl h⟩) hn

/-- **A chain orders its two slots** in the expansion, which has the chain's start node. -/
theorem ltIdx_of_chain (hc : ChainStarts X) {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.chain s k t l ∈ X) : Constraint.ltIdx s t ∈ readCtx X := by
  obtain ⟨n, hn, -⟩ := hc s k t l h
  exact OrderedIn.mem_expand (.inr ⟨k, l, .inr h⟩) hn

/-- **What orders a context orders its classes**, where it has a node. -/
theorem ord_of_orderedIn {s t u : TimeMetaId} {n : Checker.Node Sig} (hn : Constraint.node u n ∈ X)
    (h : OrderedIn X s t) : Ord X (rep X s) (rep X t) :=
  ord_of_ltIdx (h.mem_expand hn)

/-- An edge of the expansion is one of the context. -/
theorem edge_mem_of_mem_readCtx {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.edge s k t l ∈ readCtx X) : Constraint.edge s k t l ∈ X := by
  rcases Ctx.mem_expand h with h | ⟨_, _, _, _, -, h⟩
  · exact h
  · cases h

/-- A chain of the expansion is one of the context. -/
theorem chain_mem_of_mem_readCtx {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.chain s k t l ∈ readCtx X) : Constraint.chain s k t l ∈ X := by
  rcases Ctx.mem_expand h with h | ⟨_, _, _, _, -, h⟩
  · exact h
  · cases h

end Orderings

/-! ## Metavariables after the definitions -/

/-- A metavariable of a resolved substituted pattern comes from the resolved substitute of one of
the pattern's own. -/
theorem mem_metas_res_subst {v : View Sig} {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    {p : Sig.GTermPattern} (h : m ∈ (v.res (p.subst σ)).metas) :
    ∃ y ∈ p.metas, m ∈ (v.res (σ y)).metas := by
  simp only [View.res] at h ⊢
  rw [resolveN_eq_subst] at h
  obtain ⟨z, hz, hmz⟩ := exists_of_mem_metas_subst _ _ h
  obtain ⟨y, hy, hzy⟩ := exists_of_mem_metas_subst _ _ hz
  refine ⟨y, hy, ?_⟩
  rw [resolveN_eq_subst]
  exact mem_metas_subst_of_mem _ _ hzy hmz

/-- A metavariable of a resolved substituted fact comes from the resolved substitute of one of
the fact's own. -/
theorem mem_metas_resFact_subst {v : View Sig} {σ : TermMetaId → Sig.GTermPattern}
    {m : TermMetaId} {F : GFactPattern Sig} (h : m ∈ (v.resFact (F.subst σ)).metas) :
    ∃ y ∈ F.metas, m ∈ (v.res (σ y)).metas := by
  simp only [View.resFact, resolveFact] at h
  obtain ⟨z, hz, hmz⟩ := GFactPattern.mem_metas_subst_of _ _ h
  obtain ⟨y, hy, hzy⟩ := GFactPattern.mem_metas_subst_of _ _ hz
  refine ⟨y, hy, ?_⟩
  simp only [View.res]
  rw [resolveN_eq_subst]
  exact mem_metas_subst_of_mem _ _ hzy hmz

/-- A metavariable of a resolved substituted action comes from the resolved substitute of one of
the action's own. -/
theorem mem_metas_resAct_subst {v : View Sig} {σ : TermMetaId → Sig.GTermPattern}
    {m : TermMetaId} {A : GActionPattern Sig} (h : m ∈ (v.resAct (A.subst σ)).metas) :
    ∃ y ∈ A.metas, m ∈ (v.res (σ y)).metas := by
  simp only [View.resAct, resolveAct_eq_subst] at h
  obtain ⟨z, hz, hmz⟩ := GActionPattern.mem_metas_subst_of _ _ h
  obtain ⟨y, hy, hzy⟩ := GActionPattern.mem_metas_subst_of _ _ hz
  refine ⟨y, hy, ?_⟩
  simp only [View.res]
  rw [resolveN_eq_subst]
  exact mem_metas_subst_of_mem _ _ hzy hmz

/-- A resolved fact substituted alike at the metavariables of the fact is one fact. -/
theorem resFact_subst_congr {v : View Sig} {σ τ : TermMetaId → Sig.GTermPattern}
    {F : GFactPattern Sig} (h : ∀ y ∈ F.metas, v.res (σ y) = v.res (τ y)) :
    v.resFact (F.subst σ) = v.resFact (F.subst τ) := by
  simp only [View.resFact, resolveFact, GFactPattern.subst_subst]
  refine GFactPattern.subst_congr F fun y hy => ?_
  have := h y hy
  simp only [View.res] at this
  rwa [resolveN_eq_subst, resolveN_eq_subst] at this

/-- A resolved action substituted alike at the metavariables of the action is one action. -/
theorem resAct_subst_congr {v : View Sig} {σ τ : TermMetaId → Sig.GTermPattern}
    {A : GActionPattern Sig} (h : ∀ y ∈ A.metas, v.res (σ y) = v.res (τ y)) :
    v.resAct (A.subst σ) = v.resAct (A.subst τ) := by
  simp only [View.resAct, resolveAct_eq_subst, GActionPattern.subst_subst]
  refine GActionPattern.subst_congr A fun y hy => ?_
  have := h y hy
  simp only [View.res] at this
  rwa [resolveN_eq_subst, resolveN_eq_subst] at this

/-! ## What the walk reads of a leaf -/

/-- **What the walk reads of a leaf** `X`, with the criteria's data `D`: the model's part of the
scope it rests on (a carrier that invents no name in normal form, `GTheory.NamesKept`, and
normalizes constructor terms into constructor terms, `GTheory.ConstructionLaws`; rules that keep
the metavariables of their conclusions in subterms their premises keep, `argwiseGroundedB`, that
log every `KU` they conclude and conclude every `KU` they log), the criteria's merges, transparent
heads at which normalization is argument-wise, and order of deconstruction before construction
without unions, the invariant of reached contexts, the conditions of the check that come before
deconstruction before construction, no pending ordering move, the moves that record where a
variable comes from done, and no cycle of orderings. -/
structure Leaf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (X : Ctx Sig) : Prop where
  names : registry.theory.NamesKept
  laws : registry.theory.ConstructionLaws
  kept : ∃ union : Option Sig.FunSym, (∀ u ∈ union, registry.theory.UnionGate u) ∧
    registry.argwiseGroundedB union = true
  kuLogged : registry.kuLogged
  kuConcluded : registry.kuConcluded
  transparent : ∀ p ∈ D.transparent, registry.theory.argwise p.1 = true
  kuUnique : D.kuUnique = true
  kdBeforeKu : D.kdBeforeKu = true
  unions : D.unions = []
  inv : Invariant registry X
  equations : equationFailure registry (view registry X) (readCtx X) = none
  classes : classFailure registry (view registry X) = none
  unsupplied : unsuppliedOccurrences X = []
  actions : actionGoals registry (view registry X) (readCtx X) = []
  attacker : attackerGoals registry D (view registry X) X
    (({} : Certificate Sig).withNodes X) = []
  splits : eagerSplitMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []
  merges : mergeMoves registry D X (Resolved.of registry (readCtx X)) = []
  orderings : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = []
  provenance : provenanceMoves registry D X = []
  acyclic : cyclicOrder (readCtx X) = false

/-- **A pattern after the definitions, under a valuation, is the pattern under the valuation the
definitions give.** -/
theorem evalT_res (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (θ : Sig.TermValuation)
    (p : Sig.GTermPattern) :
    p.evalT registry.theory (fun m => ((view registry X).res (.metaVar m)).eval θ) =
      ((view registry X).res p).evalT registry.theory θ := by
  simp only [View.res, GTermPattern.evalT]
  rw [resolveN_eq_subst _ _ p, GTermPattern.eval_subst]

/-- A fact after the definitions is the fact with the definitions put in for its metavariables. -/
theorem resFact_eq_subst (v : View Sig) (F : GFactPattern Sig) :
    v.resFact F = F.subst fun m => v.res (.metaVar m) := rfl

/-- The terms of a fact after the definitions are its terms after the definitions. -/
theorem termArgs_resFact (v : View Sig) (F : GFactPattern Sig) :
    (v.resFact F).termArgs = F.termArgs.map v.res := by
  rw [resFact_eq_subst, GFactPattern.termArgs_subst]
  refine List.map_congr_left fun t _ => ?_
  simp only [View.res]
  rw [← resolveN_eq_subst]

namespace Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

theorem shape : Passes ShapeTest.scope X := L.inv.shape

/-- **A sorted parameter of a node is recorded sorted**, on a pattern of its value modulo the
theory after the definitions: the invariant records each side condition over every solution of
the equations, and the definitions give one (`unifies_resolve`). -/
theorem sorted_of_pinned {s : TimeMetaId} {n : Checker.Node Sig} (hn : Constraint.node s n ∈ X)
    {y : TermMetaId} (hy : y ∈ n.rule.rule.pinnedMetas) :
    ∃ q, (Constraint.termCondition (.isFresh q) ∈ X ∨ Constraint.termCondition (.isConst q) ∈ X) ∧
      ∀ θ, ((view registry X).res q).evalT registry.theory θ =
        ((view registry X).res (n.σ y)).evalT registry.theory θ := by
  have hval : ∀ q, (∀ θ, Unifies registry.theory θ X →
      (n.σ y).evalT registry.theory θ = q.evalT registry.theory θ) →
      ∀ θ, ((view registry X).res q).evalT registry.theory θ =
        ((view registry X).res (n.σ y)).evalT registry.theory θ := fun q hu θ => by
    rw [← evalT_res, ← evalT_res]
    exact (hu _ (unifies_resolve L.equations θ)).symm
  rcases GProtocolRule.mem_pinnedMetas hy with hc | hc
  · obtain ⟨-, q, hq, hu⟩ := L.inv.sidesRecorded s n hn _ hc
    exact ⟨q, .inl hq, hval q hu⟩
  · obtain ⟨-, q, hq, hu⟩ := L.inv.sidesRecorded s n hn _ hc
    exact ⟨q, .inr hq, hval q hu⟩

omit L in
/-- The eager moves read the leaf with the check's definitions. -/
theorem resolved_res : (Resolved.of registry (readCtx X)).res = (view registry X).res := by
  rw [Resolved.of_res]
  rfl

/-- **Two facts that every solution of the equations makes one carry the same metavariables after
the definitions**: the definitions give a solution (`unifies_resolve`). -/
theorem carriesF_of_factsUnified {F G : GFactPattern Sig} {m : TermMetaId}
    (h : FactsUnified registry.theory X F G)
    (hc : CarriesF registry.theory m ((view registry X).resFact F)) :
    CarriesF registry.theory m ((view registry X).resFact G) :=
  CarriesF.of_evalT (fun θ => by
    simp only [View.resFact, resolveFact, GFactPattern.evalT_subst]
    exact h _ (unifies_resolve L.equations θ)) hc

/-- **Two facts that every solution of the equations makes one have one value after the
definitions**: the definitions give a solution (`unifies_resolve`). -/
theorem evalT_resFact_of_factsUnified {F G : GFactPattern Sig}
    (h : FactsUnified registry.theory X F G) (θ : Sig.TermValuation) :
    ((view registry X).resFact F).evalT registry.theory θ =
      ((view registry X).resFact G).evalT registry.theory θ := by
  simp only [View.resFact, resolveFact, GFactPattern.evalT_subst]
  exact h _ (unifies_resolve L.equations θ)

/-- **An action to which every solution of the equations gives the normal form of a `KU`** is a
`KU`, of a pattern of the same value after the definitions: the equations have a solution
(`unifies_resolve`), and normalization keeps an action's head. -/
theorem ku_of_actsUnified {t : Sig.GTermPattern} {B : GActionPattern Sig}
    (h : ActsUnified registry.theory X (.KU t) B) :
    ∃ b, B = .KU b ∧ ∀ θ, ((view registry X).res b).evalT registry.theory θ =
      ((view registry X).res t).evalT registry.theory θ := by
  have h₀ := h _ (unifies_resolve L.equations (fun _ => .fresh 0))
  cases B with
  | KU b =>
      refine ⟨b, rfl, fun θ => ?_⟩
      have := h _ (unifies_resolve L.equations θ)
      simp only [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval,
        GAction.mapTerms, GAction.KU.injEq] at this
      rw [← evalT_res, ← evalT_res]
      exact this.symm
  | _ =>
      simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval,
        GAction.mapTerms] at h₀

omit L in
/-- **Two patterns that the check equates have one value after the definitions**
(`equated_iff_eval`). -/
theorem evalT_eq_of_equated {a b : Sig.GTermPattern}
    (h : equated registry (view registry X).defs ((view registry X).defs.length + 1) a b = true)
    (θ : Sig.TermValuation) :
    ((view registry X).res a).evalT registry.theory θ =
      ((view registry X).res b).evalT registry.theory θ :=
  (equated_iff_eval registry _ _ a b).mp h θ

/-- **Two nodes in one class are one rule instance modulo the theory after the definitions**: the
condition on classes and instances (`sameInstance_of_classFailure`). -/
theorem same_class {s s' : TimeMetaId} {n n' : Checker.Node Sig}
    (hn : Constraint.node s n ∈ X) (hn' : Constraint.node s' n' ∈ X) (hr : rep X s = rep X s') :
    n'.rule = n.rule ∧ ∀ y ∈ n.rule.rule.params, ∀ θ,
      ((view registry X).res (n.σ y)).evalT registry.theory θ =
        ((view registry X).res (n'.σ y)).evalT registry.theory θ := by
  have h₁ := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := {}) hn)
  have h₂ := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := {}) hn')
  obtain ⟨hR, hs⟩ := sameInstance_of_classFailure L.classes h₁ h₂ hr
  simp only at hR
  refine ⟨hR.symm, fun y hy θ => ?_⟩
  have hy' : y ∈ n'.rule.rule.params := hR ▸ hy
  rcases hs with hs | hs
  · simp only [sameInstance, List.all_eq_true] at hs
    have := hs y hy
    rw [inst_of_paramPatterns hy, inst_of_paramPatterns hy'] at this
    exact evalT_eq_of_equated this θ
  · simp only [sameInstance, List.all_eq_true] at hs
    have := hs y hy'
    rw [inst_of_paramPatterns hy', inst_of_paramPatterns hy] at this
    exact (evalT_eq_of_equated this θ).symm

/-- A fact of a rule, under the instances of two nodes of one class, has one value after the
definitions. -/
theorem evalT_resFact_of_class {s s' : TimeMetaId} {n n' : Checker.Node Sig}
    (hn : Constraint.node s n ∈ X) (hn' : Constraint.node s' n' ∈ X) (hr : rep X s = rep X s')
    {F : GFactPattern Sig} (hF : ∀ y ∈ F.metas, y ∈ n.rule.rule.params) (θ : Sig.TermValuation) :
    ((view registry X).resFact (F.subst n.σ)).evalT registry.theory θ =
      ((view registry X).resFact (F.subst n'.σ)).evalT registry.theory θ := by
  simp only [View.resFact, resolveFact, GFactPattern.subst_subst, GFactPattern.evalT_subst]
  refine GFactPattern.evalT_congr_normal _ F fun y hy => ?_
  have := (L.same_class hn hn' hr).2 y (hF y hy) θ
  simp only [View.res, GTermPattern.evalT] at this
  rw [resolveN_eq_subst _ _ (n.σ y), resolveN_eq_subst _ _ (n'.σ y)] at this
  exact this

/-- **A fact of one class carries what the same fact of another node of the class carries**, after
the definitions. -/
theorem carriesF_of_class {s s' : TimeMetaId} {n n' : Checker.Node Sig}
    (hn : Constraint.node s n ∈ X) (hn' : Constraint.node s' n' ∈ X) (hr : rep X s = rep X s')
    {F : GFactPattern Sig} (hF : ∀ y ∈ F.metas, y ∈ n.rule.rule.params) {m : TermMetaId}
    (h : CarriesF registry.theory m ((view registry X).resFact (F.subst n.σ))) :
    CarriesF registry.theory m ((view registry X).resFact (F.subst n'.σ)) :=
  CarriesF.of_evalT (L.evalT_resFact_of_class hn hn' hr hF) h

omit L in
/-- **A step the check reads at a class is a node of the leaf in the class**, with the instance
the node gives. -/
theorem node_of_stepsAt {s : TimeMetaId} {x : GLawfulProtocolRule Sig × SolvedForm.Node Sig}
    (hx : x ∈ (view registry X).stepsAt s) :
    ∃ u N, Constraint.node u N ∈ X ∧ rep X u = rep X s ∧
      x = (N.rule, ⟨u, N.rule, paramPatterns N.rule N.σ⟩) := by
  simp only [View.stepsAt, List.mem_filterMap] at hx
  obtain ⟨⟨r, R, u, a⟩, he, hx⟩ := hx
  dsimp only at hx
  split at hx
  · rename_i hr
    cases hx
    obtain ⟨ha, hR, hu, hr'⟩ := View.mem_nodes_of_mem_steps he
    obtain ⟨N, hN, haN⟩ := withNodes_node rfl ha
    simp only at hR hu hr'
    subst hR hu hr'
    refine ⟨a.slot, N, hN, ?_, ?_⟩
    · simp only [beq_iff_eq] at hr
      exact hr
    · simp only at haN
      conv_lhs => rw [haN]
  · cases hx

omit L in
/-- The check reads the step of a class alike at every slot of the class. -/
theorem stepAt_congr {s s' : TimeMetaId} (hr : rep X s = rep X s') :
    (view registry X).stepAt s = (view registry X).stepAt s' := by
  have h : (view registry X).rep s = (view registry X).rep s' := hr
  simp only [View.stepAt, h]

/-- **A pattern of the leaf after the definitions carries only its own metavariables**: it
applies no destructor, and normalization invents no name. -/
theorem mem_metas_of_carries {p : Sig.GTermPattern} (hp : p.passes ShapeTest.scope = true)
    {m : TermMetaId} (h : Carries registry.theory m ((view registry X).res p)) :
    m ∈ ((view registry X).res p).metas :=
  Carries.mem_metas L.names (L.shape.expand.resolveN_constructorOnly registry.theory _
    (GTermPattern.constructorOnly_of_scope hp)) h

/-- **The engine reads a pattern of the leaf after the definitions as its open normal form**
(`normNodeTerm_eq_normPat`). -/
theorem norm_res {p : Sig.GTermPattern} (hp : p.passes ShapeTest.scope = true) :
    normNodeTerm registry.theory ((view registry X).res p) =
      normPat registry.theory ((view registry X).res p) :=
  normNodeTerm_eq_normPat L.names L.laws
    (L.shape.expand.resolveN_constructorOnly registry.theory _
      (GTermPattern.constructorOnly_of_scope hp))
    (GTermPattern.wellFormed_of_scope (L.shape.expand.resolveN registry.theory _ hp))

/-- **A pattern of the leaf of the value of a metavariable after the definitions is read as the
metavariable**, where it carries it. -/
theorem norm_res_of_values {p : Sig.GTermPattern} (hp : p.passes ShapeTest.scope = true)
    {z : TermMetaId}
    (h : ∀ θ, ((view registry X).res p).evalT registry.theory θ =
      (GTermPattern.metaVar z).evalT registry.theory θ) :
    normNodeTerm registry.theory ((view registry X).res p) = .metaVar z := by
  rw [L.norm_res hp, normPat_eq_of_openEq (SolvedForm.openEq_of_evalT_eq h), normPat_metaVar]

end Leaf

/-! ## The goals of a `KD` of a message variable -/

/-- **The variables of the check's goals of a `KD` of a message variable**, as the moves that
record where they come from read them (`provenanceMoves`). -/
def goalVars (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (X : Ctx Sig) :
    List TermMetaId :=
  (SolvedForm.orderGoals registry D (view registry X) X
    (Resolved.of registry (readCtx X))).filterMap fun g => match g with
    | .kdOfVariable t _ =>
        match (view registry X).res t with
        | .metaVar m => some m
        | _ => none
    | _ => none

section Goals

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}

/-- **A variable of these goals is one the leaf sorts neither fresh nor public.** -/
theorem unconstrained_of_mem_goalVars {m : TermMetaId} (h : m ∈ goalVars registry D X) :
    (view registry X).fresh.contains m = false ∧ (view registry X).pub.contains m.val = false := by
  obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp h
  unfold SolvedForm.orderGoals at hg
  split at hg
  · cases hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
      cases hgm
    · obtain ⟨t, s, m', rfl, -, hres, hne⟩ := SolvedForm.mem_kdOfVariableGoals hg
      simp only [hres, Option.some.injEq] at hgm
      subst hgm
      exact hne
  · obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hg
    cases c <;> simp only at hc <;> (try cases hc)
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    unfold chainWaits at hu
    obtain ⟨-, hun⟩ := Option.filter_eq_some_iff.mp hu
    unfold View.unconstrained at hun
    simp only at hgm
    split at hun
    · rename_i m' hm'
      rw [hm'] at hgm
      simp only [Option.some.injEq] at hgm
      subst hgm
      simpa using hun
    · cases hun

/-- **The variable of a `KD` in a state (a premise of a node) or a conclusion of a node is one of
the goals'**, where the leaf sorts it neither fresh nor public. -/
theorem mem_goalVars_of_kd (hen : D.kdBeforeKu = true) {t : Sig.GTermPattern} {s : TimeMetaId}
    {m : TermMetaId}
    (hc : (∃ n, Constraint.node s n ∈ X ∧ GFactPattern.KD t ∈ n.premises) ∨
      ∃ n, Constraint.node s n ∈ X ∧ GFactPattern.KD t ∈ n.conclusions)
    (ht : (view registry X).res t = .metaVar m)
    (hu : (view registry X).fresh.contains m = false ∧
      (view registry X).pub.contains m.val = false) :
    m ∈ goalVars registry D X := by
  refine List.mem_filterMap.mpr ⟨.kdOfVariable t s, ?_, by simp [ht]⟩
  unfold SolvedForm.orderGoals
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rcases hc with ⟨n, hn, hF⟩ | ⟨n, hn, hF⟩
  · exact SolvedForm.kdOfVariableGoals_of_premise hn hF ht hu
  · exact SolvedForm.kdOfVariableGoals_of_conclusion hn hF ht hu

/-- **The variable a chain waits at is one of the goals'.** -/
theorem mem_goalVars_of_waits (hen : D.kdBeforeKu = true) {s t : TimeMetaId} {k l : Nat}
    {u : Sig.GTermPattern} {m : TermMetaId} (hc : Constraint.chain s k t l ∈ readCtx X)
    (hw : chainWaits (view registry X) s k = some u) (hu : (view registry X).res u = .metaVar m) :
    m ∈ goalVars registry D X := by
  refine List.mem_filterMap.mpr ⟨.kdOfVariable u s, ?_, by simp [hu]⟩
  unfold SolvedForm.orderGoals
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hc, by simp [hw]⟩)

/-- A premise of a node is at one of the leaf's premise positions. -/
theorem mem_nodePremisePositions {p : TimeMetaId} {N : Checker.Node Sig} {l : Nat}
    {F : GFactPattern Sig} (hN : Constraint.node p N ∈ X) (hl : N.premise? l = some F) :
    (p, l, F) ∈ nodePremisePositions X := by
  have hmem : (F, l) ∈ N.premises.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr
      (by simpa [Checker.Node.premises, Checker.Node.premise?, List.getElem?_map] using hl)
  exact List.mem_flatMap.mpr ⟨_, hN, List.mem_map.mpr ⟨_, hmem, rfl⟩⟩

end Goals

namespace Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

/-- **A `KD` premise that carries a variable of the goals has an edge or a chain into it**: the
moves that record where the variable comes from are done. -/
theorem linked_of_provenance {p : TimeMetaId} {N : Checker.Node Sig} {l : Nat}
    {w : Sig.GTermPattern} {m : TermMetaId} (hN : Constraint.node p N ∈ X)
    (hl : N.premise? l = some (.KD w)) (hm : m ∈ goalVars registry D X)
    (hc : m ∈ ((view registry X).resFact (.KD w)).metas) :
    ∃ s k t, (Constraint.edge s k t l ∈ readCtx X ∨ Constraint.chain s k t l ∈ readCtx X) ∧
      rep X t = rep X p := by
  have h := L.provenance
  unfold provenanceMoves at h
  simp only at h
  split at h
  · rename_i hemp
    exact absurd hm (by
      rw [show goalVars registry D X = [] from List.isEmpty_iff.mp hemp]
      exact List.not_mem_nil)
  have hn := List.filterMap_eq_nil_iff.mp h _ (mem_nodePremisePositions hN hl)
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, ite_eq_right_iff,
    reduceCtorEq, imp_false, not_and, Bool.not_eq_false] at hn
  have hlinked := hn ⟨trivial, List.any_eq_true.mpr ⟨m, hc, List.contains_iff_mem.mpr hm⟩⟩
  obtain ⟨c, hc', hcl⟩ := List.any_eq_true.mp hlinked
  cases c <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl
  · rename_i s k t l'
    obtain ⟨rfl, ht⟩ := hcl
    exact ⟨s, k, t, .inl hc', ht⟩
  · rename_i s k t l'
    obtain ⟨rfl, ht⟩ := hcl
    exact ⟨s, k, t, .inr hc', ht⟩

/-- **A premise the check reads by its edge has an edge into it** (`unsuppliedOccurrences`). -/
theorem edge_of_byEdge {p : TimeMetaId} {N : Checker.Node Sig} {l : Nat} {F : GFactPattern Sig}
    (hN : Constraint.node p N ∈ X) (hl : N.premise? l = some F) (hb : byEdge F = true) :
    ∃ s k t, Constraint.edge s k t l ∈ X ∧ rep X t = rep X p := by
  have h := L.unsupplied
  unfold unsuppliedOccurrences at h
  have hpos : (p, l, F) ∈ (nodePremisePositions X).filter fun (_, _, P) => byEdge P :=
    List.mem_filter.mpr ⟨mem_nodePremisePositions hN hl, hb⟩
  simp only at h
  split at h
  · rename_i hemp
    exact absurd hpos (by rw [List.isEmpty_iff.mp hemp]; exact List.not_mem_nil)
  have hn := List.filterMap_eq_nil_iff.mp h _ hpos
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false] at hn
  have hn' := List.contains_iff_mem.mp (not_not.mp hn)
  unfold edgeTargets at hn'
  obtain ⟨c, hc, hct⟩ := List.mem_filterMap.mp hn'
  cases c <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hct
  rename_i s k t l'
  obtain ⟨ht, rfl⟩ := hct
  refine ⟨s, k, t, hc, ?_⟩
  simp only [rep, Search.slotClasses_readCtx]
  exact ht

/-- **A `KU` logged at a class without a step is settled**, as the check reads it
(`kuStanding`). -/
theorem settled_of_logged {b : Sig.GTermPattern} {j : TimeMetaId}
    (hb : Constraint.observed (.KU b) j ∈ readCtx X) (hs : (view registry X).stepAt j = none) :
    kuStanding registry (fun f n => D.transparent.contains (f, n) || D.unions.contains f)
      (view registry X) (readCtx X) (({} : Certificate Sig).withNodes X) ensureFuel
      ((view registry X).res b) = .settled := by
  have h := L.attacker
  unfold attackerGoals at h
  have hb' : Constraint.formula (.atom true (.action (.KU b) j)) ∈ X :=
    mem_of_mem_expand_atom (fun _ _ => nofun) hb
  have hn := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 _ hb'
  simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Option.toList_eq_nil_iff] at hn
  unfold standingGoal at hn
  split at hn
  · assumption
  · cases hn

/-- **A `KU` logged at a class with a step is one its steps log** (`logsAction`). -/
theorem logs_of_stepAt {b : Sig.GTermPattern} {j : TimeMetaId}
    {x : GLawfulProtocolRule Sig × SolvedForm.Node Sig}
    (hb : Constraint.observed (.KU b) j ∈ readCtx X) (hs : (view registry X).stepAt j = some x) :
    ∃ y ∈ (view registry X).stepsAt j, logsAction registry (view registry X) y.1 y.2 (.KU b) = true := by
  have hb' : Constraint.formula (.atom true (.action (.KU b) j)) ∈ readCtx X := hb
  have hn := List.filterMap_eq_nil_iff.mp L.actions _ hb'
  simp only [hs] at hn
  split at hn
  · rename_i hany
    exact List.any_eq_true.mp hany
  · cases hn

/-- **A sort condition of the leaf is met after the definitions**: the check's condition on
equations and sorts, tested first. -/
theorem sortMet_of_mem {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ readCtx X) : sortMet (view registry X) c = true := by
  have h := L.equations
  unfold equationFailure at h
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
  have := h _ hc
  simp only at this
  split at this
  · assumption
  · cases this

/-- **A variable of the goals is in no sort condition of the leaf**, after the definitions: one
the leaf sorts fresh is among the variables `freshMetasR` closes, one it sorts public among
`publicVars`, and a sort condition of an application fails the condition on sorts. -/
theorem not_mem_sorted {m : TermMetaId} (hm : m ∈ goalVars registry D X) {p : Sig.GTermPattern}
    (hc : Constraint.termCondition (.isFresh p) ∈ readCtx X ∨
      Constraint.termCondition (.isConst p) ∈ readCtx X)
    (hp : m ∈ ((view registry X).res p).metas) : False := by
  obtain ⟨hfr, hpub⟩ := unconstrained_of_mem_goalVars hm
  rcases hc with hc | hc
  · have hs := L.sortMet_of_mem hc
    cases p with
    | metaVar x =>
        cases hr : (view registry X).res (.metaVar x) with
        | metaVar m' =>
            rw [hr] at hp
            simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hp
            subst hp
            have hx : x ∈ freshMetas (readCtx X) := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
            have : m ∈ (view registry X).fresh := by
              simp only [view, View.of, freshMetasR, closeUnderDefs]
              refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨x, hx, ?_⟩)
              simp only [View.res, view, View.of] at hr
              rw [hr]
            exact absurd (List.contains_iff_mem.mpr this) (by rw [hfr]; decide)
        | func f as => simp [sortMet, hr] at hs
        | fresh _ | const _ => rw [hr] at hp; simp at hp
    | func f as =>
        have : (view registry X).res (.func f as) = .func f (as.map (view registry X).res) := by
          simp only [View.res]
          rw [resolveN_eq_subst, GTermPattern.subst_func]
          exact congrArg _ (List.map_congr_left fun a _ => (resolveN_eq_subst _ _ a).symm)
        simp [sortMet, this] at hs
    | fresh a =>
        have : (view registry X).res (.fresh a) = .fresh a := by
          simp only [View.res]; rw [resolveN_eq_subst]; rfl
        rw [this] at hp; simp at hp
    | const a =>
        have : (view registry X).res (.const a) = .const a := by
          simp only [View.res]; rw [resolveN_eq_subst]; rfl
        rw [this] at hp; simp at hp
  · have hs := L.sortMet_of_mem hc
    simp only [sortMet] at hs
    split at hs
    · rename_i m' hm'
      rw [hm'] at hp
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hp
      subst hp
      have : (view registry X).pub.contains m.val = true := hs
      rw [hpub] at this
      cases this
    · rename_i hm'
      rw [hm'] at hp
      simp at hp
    · cases hs

omit L in
/-- **A conclusion of a step the check reads at a class is a conclusion of a node there**, after
the definitions, in normal form. -/
theorem conclusion_of_view {u : TimeMetaId} {N : Checker.Node Sig} {G : GFactPattern Sig}
    (h : ((view registry X).conclusions N.rule ⟨u, N.rule, paramPatterns N.rule N.σ⟩).contains G
      = true) :
    ∃ k C, N.conclusion? k = some C ∧ (view registry X).normFact C = G := by
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  obtain ⟨k, hk, hkC⟩ := List.getElem_of_mem hC₀
  refine ⟨k, C₀.subst N.σ, by
    simp only [Checker.Node.conclusion?, List.getElem?_eq_getElem hk, hkC, Option.map_some], ?_⟩
  congr 1
  exact GFactPattern.subst_congr C₀ fun m hm =>
    (inst_of_paramPatterns (Checker.Node.mem_params_of_conclusion (n := N) hC₀ m hm)).symm

end Leaf

/-! ## The `KU` of a variable before a step -/

/-- **The leaf logs the `KU` of `m` at a class it orders before the class `a`**, after the
definitions. -/
def KUBefore (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (m : TermMetaId) (a : Nat) : Prop :=
  ∃ b j, Constraint.observed (.KU b) j ∈ readCtx X ∧ (view registry X).res b = .metaVar m ∧
    Relation.TransGen (Ord X) (rep X j) a

/-- **The leaf logs the `KU` of `m` at the class `a`, or at a class it orders before it.** -/
def KUAtOrBefore (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (m : TermMetaId) (a : Nat) : Prop :=
  ∃ b j, Constraint.observed (.KU b) j ∈ readCtx X ∧ (view registry X).res b = .metaVar m ∧
    Relation.ReflTransGen (Ord X) (rep X j) a

section Before

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {X : Ctx Sig} {m : TermMetaId}

theorem KUBefore.trans {a b : Nat} (h : KUBefore registry X m a)
    (hab : Relation.TransGen (Ord X) a b) : KUBefore registry X m b := by
  obtain ⟨u, j, hu, hm, hj⟩ := h
  exact ⟨u, j, hu, hm, hj.trans hab⟩

theorem KUBefore.atOrBefore {a : Nat} (h : KUBefore registry X m a) :
    KUAtOrBefore registry X m a := by
  obtain ⟨u, j, hu, hm, hj⟩ := h
  exact ⟨u, j, hu, hm, hj.to_reflTransGen⟩

theorem KUAtOrBefore.before {a b : Nat} (h : KUAtOrBefore registry X m a) (hab : Ord X a b) :
    KUBefore registry X m b := by
  obtain ⟨u, j, hu, hm, hj⟩ := h
  exact ⟨u, j, hu, hm, Relation.TransGen.tail' hj hab⟩

theorem KUAtOrBefore.trans {a b : Nat} (h : KUAtOrBefore registry X m a)
    (hab : Relation.ReflTransGen (Ord X) a b) : KUAtOrBefore registry X m b := by
  obtain ⟨u, j, hu, hm, hj⟩ := h
  exact ⟨u, j, hu, hm, hj.trans hab⟩

end Before

/-- **What the walk shows of the premises of the nodes at `#p`**, for the variable `m`: a premise
that carries `m` after the definitions, modulo the theory (`CarriesF`), has the `KU` of `m` logged
before the class of `#p`. -/
def PremisesWalk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (m : TermMetaId) (p : TimeMetaId) :
    Prop :=
  ∀ N l F, Constraint.node p N ∈ X → N.premise? l = some F →
    CarriesF registry.theory m ((view registry X).resFact F) → KUBefore registry X m (rep X p)

/-- **What the walk shows of the conclusions of the nodes at `#p`**: one that carries `m` has the
`KU` of `m` logged before the class of `#p`. -/
def OutputsWalk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (m : TermMetaId) (p : TimeMetaId) :
    Prop :=
  ∀ N k F, Constraint.node p N ∈ X → N.conclusion? k = some F →
    CarriesF registry.theory m ((view registry X).resFact F) → KUBefore registry X m (rep X p)

/-- **What the walk shows of the `KU` logged at `#p`**: one whose term carries `m` has the `KU` of
`m` logged at the class of `#p` or before it. -/
def LoggedWalk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (m : TermMetaId) (p : TimeMetaId) :
    Prop :=
  ∀ b, Constraint.observed (.KU b) p ∈ readCtx X →
    Carries registry.theory m ((view registry X).res b) → KUAtOrBefore registry X m (rep X p)

/-- The fact `KD t` or `KU t` after the definitions carries what `t` does. -/
theorem carriesF_KD {T : GTheory Sig} {v : View Sig} {m : TermMetaId} {t : Sig.GTermPattern} :
    CarriesF T m (v.resFact (.KD t)) ↔ Carries T m (v.res t) := by
  unfold CarriesF
  rw [termArgs_resFact]
  simp [GFactPattern.termArgs]

theorem carriesF_KU {T : GTheory Sig} {v : View Sig} {m : TermMetaId} {t : Sig.GTermPattern} :
    CarriesF T m (v.resFact (.KU t)) ↔ Carries T m (v.res t) := by
  unfold CarriesF
  rw [termArgs_resFact]
  simp [GFactPattern.termArgs]

/-- A metavariable of the resolved fact `KU t` or `KD t` is one of the resolved `t`. -/
theorem metas_resFact_KU (v : View Sig) (t : Sig.GTermPattern) :
    (v.resFact (.KU t)).metas = (v.res t).metas := by
  simp only [View.resFact, resolveFact, GFact.subst, GFactPattern.metas_KU, View.res]
  rw [← resolveN_eq_subst]

theorem metas_resFact_KD (v : View Sig) (t : Sig.GTermPattern) :
    (v.resFact (.KD t)).metas = (v.res t).metas := by
  simp only [View.resFact, resolveFact, GFact.subst, GFactPattern.metas_KD, View.res]
  rw [← resolveN_eq_subst]

theorem resFact_KD (v : View Sig) (t : Sig.GTermPattern) :
    v.resFact (.KD t) = .KD (v.res t) := by
  simp only [View.resFact, resolveFact, GFact.subst, View.res]
  rw [← resolveN_eq_subst]

theorem resFact_KU (v : View Sig) (t : Sig.GTermPattern) :
    v.resFact (.KU t) = .KU (v.res t) := by
  simp only [View.resFact, resolveFact, GFact.subst, View.res]
  rw [← resolveN_eq_subst]

theorem resAct_KU (v : View Sig) (t : Sig.GTermPattern) :
    v.resAct (.KU t) = .KU (v.res t) := by
  simp only [View.resAct, resolveAct_eq_subst, GAction.subst, View.res]
  rw [← resolveN_eq_subst]

/-- A resolved application is the application of the resolved arguments. -/
theorem res_func (v : View Sig) (f : Sig.FunSym) (as : List Sig.GTermPattern) :
    v.res (.func f as) = .func f (as.map v.res) := by
  simp only [View.res]
  rw [resolveN_eq_subst, GTermPattern.subst_func]
  exact congrArg _ (List.map_congr_left fun a _ => (resolveN_eq_subst _ _ a).symm)

/-- **A metavariable of a pattern is in the pattern substituted where its substitute has it.** -/
theorem mem_metas_resFact_subst_of {v : View Sig} {σ : TermMetaId → Sig.GTermPattern}
    {m y : TermMetaId} {F : GFactPattern Sig} (hy : y ∈ F.metas)
    (hm : m ∈ (v.res (σ y)).metas) : m ∈ (v.resFact (F.subst σ)).metas := by
  have hres : ∀ q : Sig.GTermPattern, (v.res q).metas = (q.subst fun m =>
      resolveN v.defs (v.defs.length + 1) (.metaVar m)).metas := fun q => by
    simp only [View.res]; rw [resolveN_eq_subst]
  have key : ∀ q : Sig.GTermPattern, y ∈ q.metas →
      m ∈ ((q.subst σ).subst fun m => resolveN v.defs (v.defs.length + 1) (.metaVar m)).metas :=
    fun q hq => by
      rw [GTermPattern.subst_subst]
      refine mem_metas_subst_of_mem _ _ hq ?_
      rw [← hres]
      exact hm
  simp only [View.resFact, resolveFact]
  cases F with
  | In t | Out t | Fr t | KD t | KU t | K t =>
      simp only [GFact.subst, GFactPattern.metas_In, GFactPattern.metas_Out,
        GFactPattern.metas_Fr, GFactPattern.metas_KD, GFactPattern.metas_KU, GFactPattern.metas_K] at hy ⊢
      exact key t hy
  | ProtoFact f args =>
      simp only [GFact.subst, GFactPattern.metas_ProtoFact, List.mem_flatMap,
        List.map_map, List.mem_map] at hy ⊢
      obtain ⟨a, ha, hya⟩ := hy
      exact ⟨_, ⟨a, ha, rfl⟩, key a hya⟩

/-- The same, for an action. -/
theorem mem_metas_resAct_subst_of {v : View Sig} {σ : TermMetaId → Sig.GTermPattern}
    {m y : TermMetaId} {A : GActionPattern Sig} (hy : y ∈ A.metas)
    (hm : m ∈ (v.res (σ y)).metas) : m ∈ (v.resAct (A.subst σ)).metas := by
  have hres : ∀ q : Sig.GTermPattern, (v.res q).metas = (q.subst fun m =>
      resolveN v.defs (v.defs.length + 1) (.metaVar m)).metas := fun q => by
    simp only [View.res]; rw [resolveN_eq_subst]
  have key : ∀ q : Sig.GTermPattern, y ∈ q.metas →
      m ∈ ((q.subst σ).subst fun m => resolveN v.defs (v.defs.length + 1) (.metaVar m)).metas :=
    fun q hq => by
      rw [GTermPattern.subst_subst]
      refine mem_metas_subst_of_mem _ _ hq ?_
      rw [← hres]
      exact hm
  simp only [View.resAct, resolveAct_eq_subst]
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GAction.subst, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at hy ⊢
      exact key t hy
  | ProtoAction f args =>
      simp only [GAction.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.map_map, List.mem_map] at hy ⊢
      obtain ⟨a, ha, hya⟩ := hy
      exact ⟨_, ⟨a, ha, rfl⟩, key a hya⟩

/-- A logged `KU` the merges read is in their records, in normal form. -/
theorem mem_loggedN_of {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {a : Sig.GTermPattern}
    {s : TimeMetaId} (h : Constraint.observed (.KU a) s ∈ readCtx ctx) :
    ((Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res a), a,
      s) ∈ (Resolved.of registry (readCtx ctx)).loggedN :=
  List.mem_map.mpr ⟨_, mem_logged_of h, rfl⟩

/-- **A `KD` concluded at `#i` comes before a `KU` logged at `#j` of the same normal form after
the definitions**, where no ordering move is pending and the logged term is no non-transparent
application (`ltIdx_of_kdBeforeKuMoves_nil`, comparing in normal form as the moves do), or a node
at `#i` reads the `KD` of the logged term after the definitions: the move then orders only a
conclusion that is that term as written. -/
theorem ltIdx_of_kdBeforeKuMoves_nil_norm {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx)) = [])
    {u a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : ctx.hasConclusion (.KD u) i = true)
    (hj : Constraint.observed (.KU a) j ∈ readCtx ctx)
    (hua : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res a) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u))
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx ctx)).res a) = false)
    (hij : i ≠ j) :
    Constraint.ltIdx i j ∈ readCtx ctx ∨
      ctx.hasPremise (.KD ((Resolved.of registry (readCtx ctx)).res a)) i = true := by
  have hk : ((Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u),
      u, i, false) ∈ kdRecords (Resolved.of registry (readCtx ctx)) ctx :=
    kdRecords_of_conclusion hc
  unfold kdBeforeKuMoves at h
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
  have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
  simp only [hnt, hua, Bool.not_false, ↓reduceIte] at hl
  have hn := List.filterMap_eq_nil_iff.mp hl _ (List.mem_filter.mpr ⟨hk, rfl⟩)
  simp only at hn
  split at hn
  · rename_i hcond
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false,
      false_or] at hcond
    rcases hcond with heq | hcont
    · exact absurd heq hij
    · exact .inl (List.contains_iff_mem.mp hcont)
  · split at hn
    · rename_i hmis
      simp only [Bool.and_eq_true] at hmis
      exact .inr hmis.2
    · cases hn

namespace Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

/-- **No class is ordered before itself**, where the orderings have no cycle. -/
theorem not_trans_self {a : Nat} (h : Relation.TransGen (Ord X) a a) : False :=
  Nat.lt_irrefl _ (pos_lt_of_trans L.acyclic h)

/-- **Two loggings of one `KU` after the definitions, in normal form, are in one class**: the
merges are done (`Resolved.loggedN`). -/
theorem rep_eq_of_logged {r a a' : Sig.GTermPattern} {s s' : TimeMetaId}
    (h : (r, a, s) ∈ (Resolved.of registry (readCtx X)).loggedN)
    (h' : (r, a', s') ∈ (Resolved.of registry (readCtx X)).loggedN) : rep X s = rep X s' := by
  have hm := L.merges
  unfold mergeMoves at hm
  simp only [L.kuUnique, ↓reduceIte, List.append_eq_nil_iff, List.map_eq_nil_iff] at hm
  have hpairs := hm.1
  -- one of the two is the older
  have key : ∀ {a a' : Sig.GTermPattern} {s s' : TimeMetaId},
      (r, a, s) ∈ (Resolved.of registry (readCtx X)).loggedN →
      (r, a', s') ∈ (Resolved.of registry (readCtx X)).loggedN → s.val < s'.val →
      rep X s = rep X s' := by
    intro a a' s s' h h' hlt
    obtain ⟨tₒ, o, hmem, hle, hmin, hcases⟩ := mergePairs_oldest (ctx := readCtx X) h h' hlt
    rcases hcases with hcases | hcases
    · rw [hpairs] at hcases; cases hcases
    have ho' : rep X o = rep X s' := classRep_eq_of_eqIdx (List.contains_iff_mem.mp hcases)
    rcases Nat.lt_or_ge o.val s.val with hos | hos
    · obtain ⟨tₒ', o', hmem', hle', -, hcases'⟩ :=
        mergePairs_oldest (ctx := readCtx X) hmem h hos
      have : o.val ≤ o'.val := hmin _ _ hmem' (by omega)
      have hoo : o' = o := TimeMetaId.eq_of_val_eq (by omega)
      subst hoo
      rcases hcases' with hcases' | hcases'
      · rw [hpairs] at hcases'; cases hcases'
      exact ((classRep_eq_of_eqIdx (List.contains_iff_mem.mp hcases') :
        rep X o' = rep X s)).symm.trans ho'
    · have : o = s := TimeMetaId.eq_of_val_eq (by omega)
      subst this
      exact ho'
  rcases Nat.lt_trichotomy s.val s'.val with hlt | heq | hgt
  · exact key h h' hlt
  · rw [show s = s' from TimeMetaId.eq_of_val_eq heq]
  · exact (key h' h hgt).symm

/-- **A conclusion `KD` of a variable, of a node, after a logging of its `KU` closes a cycle**:
the conclusion has the variable's normal form after the definitions, so where no ordering move is
pending it comes before the logging (`ltIdx_of_kdBeforeKuMoves_nil_norm`), unless a node at its
slot reads the `KD` of the variable, as a premise (`hprem`): there the ordering move is not
proposed, since the conclusion is the variable only modulo the theory (`exp(?z, one)` of
`d_exp_0` reading `KD(?z)`). -/
theorem false_of_recorded {u b : Sig.GTermPattern} {i j : TimeMetaId} {z : TermMetaId}
    (hc : X.hasConclusion (.KD u) i = true)
    (hu : normNodeTerm registry.theory ((view registry X).res u) = .metaVar z)
    (hb : Constraint.observed (.KU b) j ∈ readCtx X) (hbz : (view registry X).res b = .metaVar z)
    (hji : Relation.TransGen (Ord X) (rep X j) (rep X i))
    (hprem : ∀ N l, Constraint.node i N ∈ X → N.premise? l = some (.KD (.metaVar z)) → False) :
    False := by
  have hij : i ≠ j := by
    rintro rfl
    exact L.not_trans_self hji
  have hres := resolved_res (registry := registry) (X := X)
  rcases ltIdx_of_kdBeforeKuMoves_nil_norm L.kdBeforeKu L.orderings hc hb
      (by
        change normNodeTerm registry.theory _ = normNodeTerm registry.theory _
        rw [hres, hbz, hu, normNodeTerm_metaVar])
      (by rw [hres, hbz]; rfl) hij with hlt | hp
  · exact L.not_trans_self (Relation.TransGen.head (ord_of_ltIdx hlt) hji)
  · rw [hres, hbz] at hp
    unfold Ctx.hasPremise at hp
    obtain ⟨c, hcX, hcp⟩ := List.any_eq_true.mp hp
    cases c <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcp
    rename_i s N
    obtain ⟨rfl, hcont⟩ := hcp
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp (List.contains_iff_mem.mp hcont)
    exact hprem N l hcX (by rwa [← Checker.Node.premise?_eq_getElem?] at hl)

omit L in
/-- The step the check reads at a class is one of its steps there. -/
theorem mem_stepsAt_of_stepAt {s : TimeMetaId} {x : GLawfulProtocolRule Sig × SolvedForm.Node Sig}
    (h : (view registry X).stepAt s = some x) : x ∈ (view registry X).stepsAt s := by
  simp only [View.stepAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, R, u, a⟩, hf, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hf
  have hr := List.find?_some hf
  simp only [View.stepsAt, List.mem_filterMap]
  exact ⟨_, hmem, by simp only at hr ⊢; rw [hr]; rfl⟩

omit L in
/-- The value of `KD a` is that of `KD b` exactly where `a`'s is `b`'s. -/
theorem evalT_of_KD {T : GTheory Sig} {a b : Sig.GTermPattern}
    (h : ∀ θ, (GFactPattern.KD a).evalT T θ = (GFactPattern.KD b).evalT T θ)
    (θ : Sig.TermValuation) :
    a.evalT T θ = b.evalT T θ := by
  have := h θ
  simp only [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    GFact.KD.injEq] at this
  exact this

/-- **A chain that waits at a variable, at a leaf where the walk holds at its start, closes a
cycle**: a node at its start concludes the `KD` of the variable modulo the theory
(`Invariant.chainStarts`), the walk gives the variable's `KU` before it, and a node at the start
that reads the `KD` of a variable of the goals closes a cycle (`hprem`). -/
theorem false_of_waits {s t : TimeMetaId} {k l : Nat} {u : Sig.GTermPattern}
    (hout : ∀ m ∈ goalVars registry D X, OutputsWalk registry X m s)
    (hprem : ∀ z ∈ goalVars registry D X, ∀ N l, Constraint.node s N ∈ X →
      N.premise? l = some (.KD (.metaVar z)) → False)
    (hc : Constraint.chain s k t l ∈ X) (hw : chainWaits (view registry X) s k = some u) :
    False := by
  have hw' := hw
  unfold chainWaits at hw'
  obtain ⟨hst, hun⟩ := Option.filter_eq_some_iff.mp hw'
  unfold chainStartTerm? at hst
  obtain ⟨x, hx, hxu⟩ := Option.bind_eq_some_iff.mp hst
  obtain ⟨u₁, N₁, hN₁, hu₁, rfl⟩ := node_of_stepsAt (mem_stepsAt_of_stepAt hx)
  simp only at hxu
  split at hxu
  · rename_i t' hk
    simp only [Option.some.injEq] at hxu
    subst hxu
    obtain ⟨C₀, hC₀, hC₀e⟩ := Option.map_eq_some_iff.mp hk
    -- the variable
    unfold View.unconstrained at hun
    split at hun
    · rename_i z hz
      have hzg : z ∈ goalVars registry D X :=
        mem_goalVars_of_waits L.kdBeforeKu (Ctx.mem_expand_of_mem hc rfl) hw hz
      -- the start's node, which concludes the variable's `KD` modulo the theory
      obtain ⟨n₀, hn₀, -⟩ := L.inv.chainStarts s k t l hc
      obtain ⟨hR, -⟩ := L.same_class hN₁ hn₀ hu₁
      have hC₀' : n₀.rule.rule.conclusions[k]? = some C₀ := by rw [hR]; exact hC₀
      have hparams := Checker.Node.mem_params_of_conclusion (n := N₁) (List.mem_of_getElem? hC₀)
      have hsub : C₀.subst N₁.σ = GFactPattern.KD t' := by
        rw [← hC₀e]
        exact GFactPattern.subst_congr C₀ fun m hm => (inst_of_paramPatterns (hparams m hm)).symm
      have hval : ∀ θ, ((view registry X).resFact (C₀.subst n₀.σ)).evalT registry.theory θ =
          (GFactPattern.KD (.metaVar z)).evalT registry.theory θ := fun θ => by
        rw [← L.evalT_resFact_of_class hN₁ hn₀ hu₁ hparams θ, hsub, resFact_KD, hz]
      have hconc : n₀.conclusion? k = some (C₀.subst n₀.σ) := by
        simp only [Checker.Node.conclusion?, hC₀', Option.map_some]
      have hcarry : CarriesF registry.theory z ((view registry X).resFact (C₀.subst n₀.σ)) :=
        CarriesF.of_evalT (fun θ => (hval θ).symm)
          ⟨.metaVar z, by simp [GFactPattern.termArgs], carries_metaVar.mpr rfl⟩
      obtain ⟨b, j, hb, hbz, hj⟩ := hout z hzg n₀ k _ hn₀ hconc hcarry
      cases C₀ with
      | KD c =>
          have hcv : ∀ θ, ((view registry X).res (c.subst n₀.σ)).evalT registry.theory θ =
              (GTermPattern.metaVar z).evalT registry.theory θ := by
            refine evalT_of_KD fun θ => ?_
            have := hval θ
            rwa [GFact.subst, resFact_KD] at this
          have hcp : (c.subst n₀.σ).passes ShapeTest.scope = true := by
            have := Checker.Node.conclusion?_passes (L.shape _ hn₀) hconc
            simpa [GFact.subst] using this
          exact L.false_of_recorded (AttackerMoves.hasConclusion_of_conclusion? hn₀ hconc)
            (L.norm_res_of_values hcp hcv) hb hbz hj (hprem z hzg)
      | _ => simp [GFact.subst] at hsub
    · cases hun
  · cases hxu

/-- **A chain ends in an edge into its premise, or a chain into it waits at a variable**, which
starts before the premise: an open leaf passes the check's condition on chains
(`chainSettled`), so each chain has ended or was unfolded. -/
theorem chain_ends : ∀ (n : Nat) {s t : TimeMetaId} {k l : Nat},
    pos X (rep X t) - pos X (rep X s) ≤ n → Constraint.chain s k t l ∈ X →
    (∃ s₁ k₁, Constraint.edge s₁ k₁ t l ∈ X) ∨
      ∃ s₂ k₂ t₂ l₂ u, Constraint.chain s₂ k₂ t₂ l₂ ∈ X ∧
        chainWaits (view registry X) s₂ k₂ = some u ∧
        Relation.TransGen (Ord X) (rep X s₂) (rep X t) := by
  intro n
  induction n with
  | zero =>
      intro s t k l hn hc
      have := pos_lt L.acyclic (ord_of_ltIdx (ltIdx_of_chain L.inv.chainStarts hc))
      omega
  | succ n ih =>
      intro s t k l hn hc
      have hset : chainSettled D.kdBeforeKu (view registry X) (readCtx X) s k t l = true := by
        have h := L.attacker
        unfold attackerGoals at h
        have hn' := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 _ hc
        simp only [Option.toList_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false] at hn'
        exact not_not.mp hn'
      unfold chainSettled at hset
      rcases Bool.or_eq_true_iff.mp hset with hu | hw
      · unfold Search.chainUnfolded at hu
        rcases Bool.or_eq_true_iff.mp hu with he | he
        · exact .inl ⟨s, k, edge_mem_of_mem_readCtx (List.contains_iff_mem.mp he)⟩
        · obtain ⟨c, hc', hcd⟩ := List.any_eq_true.mp he
          cases c <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hcd
          rename_i s' k' d l'
          obtain ⟨⟨rfl, rfl⟩, hcd⟩ := hcd
          have hed := edge_mem_of_mem_readCtx hc'
          have hcd' := chain_mem_of_mem_readCtx (List.contains_iff_mem.mp hcd)
          have h₁ := pos_lt L.acyclic (ord_of_ltIdx (ltIdx_of_edge L.inv.edgesUnified hed))
          have h₂ := pos_lt L.acyclic (ord_of_ltIdx (ltIdx_of_chain L.inv.chainStarts hcd'))
          rcases ih (by omega) hcd' with h | ⟨s₂, k₂, t₂, l₂, u, h2, hw, htr⟩
          · exact .inl h
          · exact .inr ⟨s₂, k₂, t₂, l₂, u, h2, hw, htr⟩
      · simp only [Bool.and_eq_true] at hw
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hw.2
        exact .inr ⟨s, k, t, l, u, hc, hu,
          .single (ord_of_ltIdx (ltIdx_of_chain L.inv.chainStarts hc))⟩

omit L in
/-- **A variable of the goals is its own value after the definitions**: the definitions resolve a
pattern to a pattern they leave alone (`resolveN_ctxDefs_resolveN`). -/
theorem res_metaVar_of_goal {m : TermMetaId} (hm : m ∈ goalVars registry D X) :
    (view registry X).res (.metaVar m) = .metaVar m := by
  obtain ⟨g, -, hgm⟩ := List.mem_filterMap.mp hm
  cases g with
  | kdOfVariable t _ =>
      simp only at hgm
      split at hgm
      · rename_i m' hm'
        simp only [Option.some.injEq] at hgm
        subst hgm
        have h := resolveN_ctxDefs_resolveN registry.theory (readCtx X) t
        simp only [View.res, view, View.of] at hm' ⊢
        rw [hm'] at h
        exact h
      · cases hgm
  | _ => simp at hgm

/-- **A `KD` of a variable of the goals in the state of a step closes a cycle**, where the walk
holds at the earlier classes (`hw`): the moves that record where the variable comes from are
done, so an edge or a chain leads into the premise (`linked_of_provenance`); a chain ends in an
edge into it, or a chain into it waits at a variable (`chain_ends`, `false_of_waits`); and an edge
into it comes from a node that concludes the `KD` of the variable modulo the theory, before which
the walk logs the variable's `KU` (`false_of_recorded`).  Where a node at that slot reads the `KD`
of the variable, the argument goes on there, at an earlier class.  What reads the `KD` (a
`coerce`, a destruction, a theory's deconstruction) does not matter. -/
theorem false_of_kdPremise : ∀ (n : Nat) {p : TimeMetaId} {N : Checker.Node Sig} {l : Nat}
    {w : Sig.GTermPattern} {m : TermMetaId}, pos X (rep X p) < n →
    (∀ m' ∈ goalVars registry D X, ∀ q, pos X (rep X q) < pos X (rep X p) →
      OutputsWalk registry X m' q) →
    Constraint.node p N ∈ X → N.premise? l = some (.KD w) →
    (view registry X).res w = .metaVar m → m ∈ goalVars registry D X → False := by
  intro n
  induction n with
  | zero => intro p N l w m hp; exact absurd hp (Nat.not_lt_zero _)
  | succ n ih =>
  intro p N l w m hp hw hN hl hwm hm
  -- an edge into the premise, from a node that concludes the `KD` of the variable
  have viaEdge : ∀ s k t, Constraint.edge s k t l ∈ X → rep X t = rep X p → False := by
    intro s k t he ht
    obtain ⟨n₁, n₂, G₁, G₂, hn₁, hn₂, hG₁, hG₂, hu⟩ := L.inv.edgesUnified s k t l he
    obtain ⟨P₀, hP₀, hP₀e⟩ := premise?_eq hl
    obtain ⟨P₀', hP₀', rfl⟩ := premise?_eq hG₂
    obtain ⟨hR, -⟩ := L.same_class hN hn₂ ht.symm
    rw [hR, hP₀] at hP₀'
    cases hP₀'
    have hst : Ord X (rep X s) (rep X p) := by
      rw [← ht]
      exact ord_of_ltIdx (ltIdx_of_edge L.inv.edgesUnified he)
    have hsp := pos_lt L.acyclic hst
    have hval : ∀ θ, ((view registry X).resFact G₁).evalT registry.theory θ =
        (GFactPattern.KD (.metaVar m)).evalT registry.theory θ := fun θ => by
      rw [L.evalT_resFact_of_factsUnified hu θ, ← L.evalT_resFact_of_class hN hn₂ ht.symm
        (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP₀)) θ, ← hP₀e, resFact_KD,
        hwm]
    cases G₁ with
    | KD u =>
        have huv : ∀ θ, ((view registry X).res u).evalT registry.theory θ =
            (GTermPattern.metaVar m).evalT registry.theory θ := by
          refine evalT_of_KD fun θ => ?_
          have := hval θ
          rwa [resFact_KD] at this
        have hcarry : CarriesF registry.theory m ((view registry X).resFact (.KD u)) :=
          carriesF_KD.mpr (Carries.of_evalT (fun θ => (huv θ).symm) (carries_metaVar.mpr rfl))
        obtain ⟨b, j, hb, hbm, hj⟩ := hw m hm s hsp n₁ k _ hn₁ hG₁ hcarry
        have hup : u.passes ShapeTest.scope = true := by
          have := Checker.Node.conclusion?_passes (L.shape _ hn₁) hG₁
          simpa using this
        exact L.false_of_recorded (AttackerMoves.hasConclusion_of_conclusion? hn₁ hG₁)
          (L.norm_res_of_values hup huv) hb hbm hj fun N' l' hN' hl' =>
            ih (by omega) (fun m' hm' q hq => hw m' hm' q (by omega)) hN' hl'
              (res_metaVar_of_goal hm) hm
    | _ =>
        have h₀ := hval (fun _ => .const "")
        simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
          GFact.mapTerms, View.resFact, resolveFact, GFact.subst] at h₀
  obtain ⟨s, k, t, hlink, ht⟩ := L.linked_of_provenance hN hl hm
    (by rw [metas_resFact_KD, hwm]; simp)
  rcases hlink with he | hc
  · exact viaEdge s k t (edge_mem_of_mem_readCtx he) ht
  · rcases L.chain_ends _ (Nat.le_refl _) (chain_mem_of_mem_readCtx hc) with
      ⟨s₁, k₁, he⟩ | ⟨s₂, k₂, t₂, l₂, u, hc₂, hw₂, htr⟩
    · exact viaEdge s₁ k₁ t he ht
    · rw [ht] at htr
      have hlt := pos_lt_of_trans L.acyclic htr
      exact L.false_of_waits (fun m' hm' => hw m' hm' s₂ hlt)
        (fun z hz N' l' hN' hl' => ih (by omega) (fun m' hm' q hq => hw m' hm' q (by omega))
          hN' hl' (res_metaVar_of_goal hz) hz) hc₂ hw₂


end Leaf

/-- An application's arguments a map fixes are fixed by it one by one. -/
theorem map_fixed_of_mem {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: l, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact map_fixed_of_mem h.2 a ha

/-- An action the context lists as observed is one it observes. -/
theorem observed_of_mem_observedList {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (h : (A, s) ∈ observedList ctx) : Constraint.observed A s ∈ ctx := by
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp h
  split at hce
  · cases hce
    exact hc
  · cases hce

/-- The pattern under which the eager splits split a logged `KU` recorded as `t` and resolving to
`r` (`eagerSplitMoves`). -/
def splitPat (t r : Sig.GTermPattern) : Sig.GTermPattern :=
  match t with
  | .func _ _ => t
  | _ => r

namespace Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

omit L in
/-- A pattern after the definitions, with a substitution put in, is the pattern with the
substitution after the definitions put in. -/
theorem res_subst (v : View Sig) (p : Sig.GTermPattern) (σ : TermMetaId → Sig.GTermPattern) :
    v.res (p.subst σ) = p.subst fun y => v.res (σ y) := by
  simp only [View.res]
  rw [resolveN_eq_subst, GTermPattern.subst_subst]
  refine GTermPattern.subst_congr p fun y _ => ?_
  rw [← resolveN_eq_subst]

/-- **A conclusion that carries a variable of the goals has a premise that carries it**: the
rules keep every metavariable of a conclusion in a subterm a premise keeps, or sort it
(`GProtocolRule.argwiseGrounded`); the conclusion carries the variable through such a subterm,
since normalization invents no name (`Carries.covered`), and so does the premise
(`Carries.of_argwiseSubterms`); and the leaf sorts no variable of the goals (`not_mem_sorted`). -/
theorem outputs_of_premises {m : TermMetaId} {p : TimeMetaId} (hm : m ∈ goalVars registry D X)
    (hp : PremisesWalk registry X m p) : OutputsWalk registry X m p := by
  intro N k F hN hk hF
  obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_eq hk
  obtain ⟨union, hgate, hkept⟩ := L.kept
  have hlr := L.inv.nodesOfRegistry p N hN
  have hcov := List.all_eq_true.mp hkept _ hlr
  unfold GProtocolRule.argwiseGrounded at hcov
  have hCcov := List.all_eq_true.mp hcov C₀ (List.mem_of_getElem? hC₀)
  -- the shape of the node's facts
  have hnp := Node.passes_iff.mp (L.shape _ hN)
  have hrule := GProtocolRule.passes_iff.mp hnp.1
  have hσ := Node.σ_passes (L.shape _ hN)
  set τ : TermMetaId → Sig.GTermPattern := fun y => (view registry X).res (N.σ y) with hτ
  have hτp : SubstPasses ShapeTest.scope τ := fun y =>
    L.shape.expand.resolveN registry.theory _ (hσ y)
  -- a term of the conclusion carries the variable
  obtain ⟨c', hc', hcm⟩ := hF
  rw [termArgs_resFact, GFactPattern.termArgs_subst, List.map_map] at hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  simp only [Function.comp_apply] at hcm
  rw [res_subst] at hcm
  have hcP : c.passes ShapeTest.scope = true := by
    have := hrule.2.2.1 C₀ (List.mem_of_getElem? hC₀)
    exact passes_of_mem_termArgs this hc
  obtain ⟨q, hqk, hqm⟩ := Carries.covered L.names c
    (GTermPattern.constructorOnly_of_scope (GTermPattern.passes_subst hτp c hcP))
    (List.all_eq_true.mp hCcov c hc) hcm
  rcases GProtocolRule.argwiseKept_cases hqk with ⟨P, hP, a, ha, hqa⟩ | ⟨y, rfl, hy⟩
  · -- a premise keeps it: the premise carries the variable
    have haP : a.passes ShapeTest.scope = true :=
      passes_of_mem_termArgs (hrule.1 P hP) ha
    have hca := Carries.of_argwiseSubterms hgate a (GTermPattern.wellFormed_of_scope haP) hqa hqm
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hP
    refine hp N l (P.subst N.σ) hN
      (by simp only [Checker.Node.premise?, hl, Option.map_some])
      ⟨(view registry X).res (a.subst N.σ), ?_, ?_⟩
    · rw [termArgs_resFact, GFactPattern.termArgs_subst, List.map_map]
      exact List.mem_map_of_mem ha
    · rw [res_subst]
      exact hca
  · -- a side condition sorts it: the leaf sorts a pattern of its value
    simp only [GTerm.subst] at hqm
    obtain ⟨q', hq', hv⟩ := L.sorted_of_pinned hN hy
    have hq'p : q'.passes ShapeTest.scope = true := by
      rcases hq' with hq' | hq' <;>
        · have := L.shape _ hq'
          simpa [Checker.Constraint.passes, GTermCondition.passes] using this
    have hmq := L.mem_metas_of_carries hq'p (Carries.of_evalT (fun θ => (hv θ).symm) hqm)
    rcases hq' with hq' | hq'
    · exact (L.not_mem_sorted hm (.inl (Ctx.mem_expand_of_mem hq' rfl)) hmq).elim
    · exact (L.not_mem_sorted hm (.inr (Ctx.mem_expand_of_mem hq' rfl)) hmq).elim

/-- **A premise that carries a variable of the goals has its `KU` logged before its step**, where
the walk holds at the earlier classes: an edge into the premise, from a step whose conclusion is
the premise modulo the theory after the definitions; for a `KD` premise, an edge or a chain,
which ends in such an edge or waits at a variable, a cycle; for a `KU` premise, its logging
before the step. -/
theorem premises_step {p : TimeMetaId}
    (ih : ∀ m' ∈ goalVars registry D X, ∀ q, pos X (rep X q) < pos X (rep X p) →
      OutputsWalk registry X m' q ∧ LoggedWalk registry X m' q)
    {m : TermMetaId} (hm : m ∈ goalVars registry D X) : PremisesWalk registry X m p := by
  intro N l F hN hl hF
  -- an edge into the premise, from a step whose conclusion carries the variable
  have viaEdge : ∀ s k t, Constraint.edge s k t l ∈ X → rep X t = rep X p →
      KUBefore registry X m (rep X p) := by
    intro s k t he ht
    obtain ⟨n₁, n₂, G₁, G₂, hn₁, hn₂, hG₁, hG₂, hu⟩ := L.inv.edgesUnified s k t l he
    obtain ⟨P₀, hP₀, rfl⟩ := premise?_eq hl
    obtain ⟨P₀', hP₀', rfl⟩ := premise?_eq hG₂
    obtain ⟨hR, -⟩ := L.same_class hN hn₂ ht.symm
    rw [hR, hP₀] at hP₀'
    cases hP₀'
    have h₂ := L.carriesF_of_class hN hn₂ ht.symm
      (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP₀)) hF
    have hcarry : CarriesF registry.theory m ((view registry X).resFact G₁) :=
      L.carriesF_of_factsUnified (fun θ hθ => (hu θ hθ).symm) h₂
    have hst : Ord X (rep X s) (rep X t) := ord_of_ltIdx (ltIdx_of_edge L.inv.edgesUnified he)
    rw [ht] at hst
    exact ((ih m hm s (pos_lt L.acyclic hst)).1 n₁ k G₁ hn₁ hG₁ hcarry).trans (.single hst)
  cases F with
  | KU t =>
      obtain ⟨B, j, hB, hu, ho⟩ := L.inv.kuPremisesLogged p N hN l t hl
      obtain ⟨b, rfl, hbt⟩ := L.ku_of_actsUnified hu
      have hjp := ord_of_orderedIn hN ho
      have hb : Constraint.observed (.KU b) j ∈ readCtx X := Ctx.mem_expand_of_mem hB rfl
      rw [carriesF_KU] at hF
      exact ((ih m hm j (pos_lt L.acyclic hjp)).2 b hb
        (Carries.of_evalT (fun θ => (hbt θ).symm) hF)).before hjp
  | KD w =>
      have hwp : w.passes ShapeTest.scope = true := by
        have := Checker.Node.premise?_passes (L.shape _ hN) hl
        simpa using this
      have hFm : m ∈ ((view registry X).resFact (.KD w)).metas := by
        rw [metas_resFact_KD]
        exact L.mem_metas_of_carries hwp (carriesF_KD.mp hF)
      obtain ⟨s, k, t, hlink, ht⟩ := L.linked_of_provenance hN hl hm hFm
      rcases hlink with he | hc
      · exact viaEdge s k t (edge_mem_of_mem_readCtx he) ht
      · rcases L.chain_ends _ (Nat.le_refl _) (chain_mem_of_mem_readCtx hc) with
          ⟨s₁, k₁, he⟩ | ⟨s₂, k₂, t₂, l₂, u, hc₂, hw, htr⟩
        · exact viaEdge s₁ k₁ t he ht
        · rw [ht] at htr
          have hlt := pos_lt_of_trans L.acyclic htr
          exact (L.false_of_waits (fun m' hm' => (ih m' hm' s₂ hlt).1)
            (fun z hz N' l' hN' hl' => L.false_of_kdPremise _ (Nat.lt_succ_self _)
              (fun m' hm' q hq => (ih m' hm' q (by omega)).1) hN' hl'
              (res_metaVar_of_goal hz) hz) hc₂ hw).elim
  | In t =>
      obtain ⟨s, k, t', he, ht⟩ := L.edge_of_byEdge hN hl rfl
      exact viaEdge s k t' he ht
  | Out t =>
      obtain ⟨s, k, t', he, ht⟩ := L.edge_of_byEdge hN hl rfl
      exact viaEdge s k t' he ht
  | Fr t =>
      obtain ⟨s, k, t', he, ht⟩ := L.edge_of_byEdge hN hl rfl
      exact viaEdge s k t' he ht
  | ProtoFact f args =>
      obtain ⟨s, k, t', he, ht⟩ := L.edge_of_byEdge hN hl rfl
      exact viaEdge s k t' he ht
  | K t =>
      obtain ⟨s, k, t', he, ht⟩ := L.edge_of_byEdge hN hl rfl
      exact viaEdge s k t' he ht

/-- **The criteria split a logged `KU` of a transparent application, or merged it into an older
logging**: the eager splits are done. -/
theorem split_or_merged {r t : Sig.GTermPattern} {j : TimeMetaId}
    (h : (r, t, j) ∈ (Resolved.of registry (readCtx X)).logged)
    (hta : transparentApp registry D r = true) :
    splitDone (Resolved.of registry (readCtx X)).res (readCtx X)
        (Resolved.of registry (readCtx X)).logged (splitPat t r) j = true ∨
      kuMergedAway registry D (readCtx X) t j = true := by
  have hsp := L.splits
  unfold eagerSplitMoves at hsp
  have hne : (D.transparent.isEmpty && D.unions.isEmpty) = false := by
    cases h' : D.transparent with
    | nil =>
        cases r <;> simp [transparentApp, h'] at hta
    | cons _ _ => rfl
  simp only [readCtx_idem, hne, Bool.false_eq_true, ↓reduceIte] at hsp
  have hn := List.filterMap_eq_nil_iff.mp hsp _ h
  simp only [hta, ↓reduceIte, ite_eq_right_iff, reduceCtorEq, imp_false] at hn
  rcases Bool.eq_false_or_eq_true (kuMergedAway registry D (readCtx X) t j) with hB | hB
  · exact .inr hB
  · left
    simp only [hB, Bool.not_false, Bool.and_true] at hn
    cases t <;> simpa [splitPat] using hn

/-- **A `KU` logged at a class whose term carries a variable of the goals has the `KU` of the
variable logged at the class or before it**, where the walk holds at the earlier classes and at
the conclusions and actions of the class: a step of the class logs it, and the walk goes on at its
action; or, at a class without a step, the check reads it as settled: a step concludes it, whose
logging the merges put in the class, which then has a step; the criteria split it, and its
arguments' `KU` are logged before it, or it was merged into an older logging in the class. -/
theorem logged_step {m : TermMetaId} {n : Nat}
    (hlow : ∀ q, pos X (rep X q) < n → LoggedWalk registry X m q)
    (hout : ∀ q, pos X (rep X q) = n → OutputsWalk registry X m q) :
    ∀ (v : Nat) (j : TimeMetaId), j.val ≤ v → pos X (rep X j) = n →
      LoggedWalk registry X m j := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ihv =>
  intro j hjv hjn b hb hbm
  by_cases hres : (view registry X).res b = .metaVar m
  · exact ⟨b, j, hb, hres, .refl⟩
  have hbp : b.passes ShapeTest.scope = true := L.shape.expand _ hb
  cases hst : (view registry X).stepAt j with
  | some x =>
      -- a step of the class logs it
      obtain ⟨y, hy, hlogs⟩ := L.logs_of_stepAt hb hst
      obtain ⟨u, N, hN, hu, rfl⟩ := node_of_stepsAt hy
      obtain ⟨P, hP, hPe⟩ := List.any_eq_true.mp hlogs
      split at hPe
      · rename_i eqs heqs
        cases P with
        | KU p₀ =>
            simp only [GAction.subst, actionArgEquations, Option.some.injEq] at heqs
            subst heqs
            simp only [List.all_cons, List.all_nil, Bool.and_true] at hPe
            have hpar : p₀.subst (⟨u, N.rule, paramPatterns N.rule N.σ⟩ : SolvedForm.Node Sig).inst =
                p₀.subst N.σ :=
              GTermPattern.subst_congr p₀ fun y hy => inst_of_paramPatterns
                (Checker.Node.mem_params_of_action (n := N) hP y (by simpa using hy))
            rw [hpar] at hPe
            have heq := evalT_eq_of_equated (registry := registry) (X := X) hPe
            -- the rule concludes the `KU` it logs, and the conclusion carries the variable
            have hKU := L.kuConcluded _ (L.inv.nodesOfRegistry _ _ hN) p₀ hP
            obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hKU
            have hconc : N.conclusion? k = some ((GFactPattern.KU p₀).subst N.σ) := by
              simp only [Checker.Node.conclusion?, hk, Option.map_some]
            have hun : pos X (rep X u) = n := by rw [hu]; exact hjn
            have := hout u hun N k _ hN hconc (by
              simp only [GFact.subst]
              exact carriesF_KU.mpr (Carries.of_evalT (fun θ => (heq θ).symm) hbm))
            rw [← hu]
            exact this.atOrBefore
        | _ => simp [GAction.subst, actionArgEquations] at heqs
      · cases hPe
  | none =>
      have hset := L.settled_of_logged hb hst
      by_cases hcon : (view registry X).concluded (.KU ((view registry X).res b)) = true
      · -- a step concludes it: the merges put its logging in a class with a step
        exfalso
        rw [View.of_concluded] at hcon
        obtain ⟨⟨s₁, R₁, a₁⟩, hd, hcd⟩ := List.any_eq_true.mp hcon
        simp only at hcd
        obtain ⟨r₁, hr₁⟩ := View.mem_steps_of_mem_distinctSteps hd
        obtain ⟨ha₁, hR₁, -, -⟩ := View.mem_nodes_of_mem_steps hr₁
        obtain ⟨N₁, hN₁, haN⟩ := withNodes_node rfl ha₁
        simp only at hR₁ haN hN₁
        subst hR₁
        rw [haN] at hcd
        obtain ⟨k, C, hk, hC⟩ := conclusion_of_view hcd
        obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_eq hk
        have hconc : N₁.conclusion? k = some (C₀.subst N₁.σ) := hk
        cases C₀ with
        | KU c₀ =>
            simp only [GFact.subst, View.normFact, resFact_KU, GFactPattern.normNode,
              GFact.KU.injEq, show (view registry X).theory = registry.theory from rfl] at hC
            have hcp : (c₀.subst N₁.σ).passes ShapeTest.scope = true := by
              have := Checker.Node.conclusion?_passes (L.shape _ hN₁) hconc
              simpa [GFact.subst] using this
            have hlog := L.kuLogged _ (L.inv.nodesOfRegistry _ _ hN₁) c₀ (List.mem_of_getElem? hC₀)
            obtain ⟨B₁, hB₁, hu₁⟩ := L.inv.actionsUnified _ _ hN₁ _ (List.mem_map_of_mem hlog)
            obtain ⟨b₁, rfl, hb₁⟩ := L.ku_of_actsUnified hu₁
            have hb₁p : b₁.passes ShapeTest.scope = true := by
              simpa using L.shape.observed hB₁
            -- the merges read the two loggings alike: one normal form after the definitions
            have hl₁ := mem_loggedN_of (registry := registry) (ctx := X)
              (Ctx.mem_expand_of_mem hB₁ rfl)
            have hl := mem_loggedN_of (registry := registry) (ctx := X) hb
            have hnorm : (Resolved.of registry (readCtx X)).norm
                ((Resolved.of registry (readCtx X)).res b₁) =
                (Resolved.of registry (readCtx X)).norm
                  ((Resolved.of registry (readCtx X)).res b) := by
              change normNodeTerm _ _ = normNodeTerm _ _
              rw [resolved_res, L.norm_res hb₁p, ← hC, L.norm_res hcp,
                normPat_eq_of_openEq (SolvedForm.openEq_of_evalT_eq hb₁)]
            rw [hnorm] at hl₁
            have hrep := L.rep_eq_of_logged hl hl₁
            have hsome := stepAt_isSome_of_node (registry := registry) (cert := {}) hN₁
            rw [← stepAt_congr hrep, hst] at hsome
            cases hsome
        | _ => simp [GFact.subst, View.normFact, View.resFact, resolveFact,
            GFactPattern.normNode] at hC
      · have hrs : recordedStanding (view registry X) (readCtx X) (({} : Certificate Sig).withNodes X)
            (.KU ((view registry X).res b)) = .unexplained := by
          simp [recordedStanding, hcon]
        rw [show ensureFuel = 63 + 1 from rfl, kuStanding, hrs] at hset
        simp only at hset
        split at hset
        · rename_i c hc
          rw [hc] at hbm
          exact absurd hbm not_carries_const
        · rename_i m' hm'
          rw [hm'] at hbm
          have := carries_metaVar.mp hbm
          subst this
          exact absurd hm' hres
        · rename_i f args hfa
          split at hset
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨hsplit, -⟩, -⟩ := hcond
            -- a logging before `#j` of the `KU` of a pattern that carries the variable
            have viaBefore : ∀ a : Sig.GTermPattern,
                kuLoggedBefore (readCtx X) (Resolved.of registry (readCtx X)).logged
                  ((Resolved.of registry (readCtx X)).res a) j = true →
                Carries registry.theory m ((view registry X).res a) →
                  KUAtOrBefore registry X m (rep X j) := by
              intro a hk hma
              obtain ⟨⟨r', b', q⟩, hq, hqe⟩ := List.any_eq_true.mp hk
              simp only [Bool.and_eq_true, beq_iff_eq] at hqe
              obtain ⟨hr', hlt⟩ := hqe
              obtain ⟨hobs, hr''⟩ := mem_logged (registry := registry) (ctx := X) hq
              have hqj := ord_of_ltIdx (List.contains_iff_mem.mp hlt)
              have hbq : (view registry X).res b' = (view registry X).res a := by
                rw [← resolved_res, ← hr'', hr']
              exact (hlow q (hjn ▸ pos_lt L.acyclic hqj) b' hobs (by rw [hbq]; exact hma)).trans
                (.single hqj)
            have htr : D.transparent.contains (f, args.length) = true := by
              simpa [L.unions] using hsplit
            have hargf : registry.theory.argwise f = true :=
              L.transparent _ (List.contains_iff_mem.mp htr)
            have hta : transparentApp registry D (.func f args) = true := by
              simp only [transparentApp, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
              exact ⟨⟨(f, args.length), List.contains_iff_mem.mp htr, rfl, rfl⟩, hargf⟩
            obtain hsd | hmer := L.split_or_merged (mem_logged_of (registry := registry) (ctx := X) hb)
              (by rw [resolved_res, hfa]; exact hta)
            · -- split: its arguments' `KU` are logged before it
              cases b with
              | func g bs =>
                  simp only [splitPat, splitDone, List.all_eq_true] at hsd
                  rw [res_func] at hfa hbm
                  simp only [GTerm.func.injEq] at hfa
                  obtain ⟨rfl, rfl⟩ := hfa
                  obtain ⟨_, ha', hma⟩ := (carries_func_argwise hargf).mp hbm
                  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha'
                  exact viaBefore a₀ (hsd a₀ ha₀) hma
              | metaVar x =>
                  simp only [splitPat] at hsd
                  rw [resolved_res, hfa] at hsd
                  simp only [splitDone, List.all_eq_true] at hsd
                  have hidem : (view registry X).res ((view registry X).res (.metaVar x)) =
                      (view registry X).res (.metaVar x) :=
                    resolveN_ctxDefs_resolveN registry.theory (readCtx X) _
                  rw [hfa, res_func, GTerm.func.injEq] at hidem
                  have hfix := map_fixed_of_mem hidem.2
                  rw [hfa] at hbm
                  obtain ⟨a, ha, hma⟩ := (carries_func_argwise hargf).mp hbm
                  have hka := hsd a ha
                  rw [← resolved_res] at hka
                  exact viaBefore a hka (by rw [hfix a ha]; exact hma)
              | fresh _ | const _ =>
                  simp only [View.res] at hfa
                  rw [resolveN_eq_subst] at hfa
                  cases hfa
            · -- merged into an older logging of the class
              have key : ∀ (A : GActionPattern Sig) (i : TimeMetaId) (t' : Sig.GTermPattern),
                  (A, i) ∈ observedList (readCtx X) → A = .KU t' → i.val < j.val →
                  Constraint.eqIdx i j ∈ readCtx X →
                  Carries registry.theory m ((view registry X).res t') →
                  KUAtOrBefore registry X m (rep X j) := by
                intro A i t' hAi hA hij hcont hcar
                subst hA
                have hobs : Constraint.observed (.KU t') i ∈ readCtx X :=
                  observed_of_mem_observedList hAi
                have hrep : rep X i = rep X j := classRep_eq_of_eqIdx hcont
                have := ihv i.val (by omega) i (Nat.le_refl _) (by rw [hrep]; exact hjn) t'
                  hobs hcar
                rw [← hrep]
                exact this
              unfold kuMergedAway at hmer
              simp only [readCtx_idem, L.kuUnique, Bool.true_and, Bool.and_eq_true,
                Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hmer
              obtain ⟨-, hor⟩ := hmer
              have from_older : ∀ t', t' ∈ (observedList (readCtx X)).filterMap (fun x =>
                    match x.1 with
                    | GActionPattern.KU t' =>
                        if decide (x.2.val < j.val) = true ∧
                            (readCtx X).contains (Constraint.eqIdx x.2 j) = true then some t'
                        else none
                    | _ => none) →
                  Carries registry.theory m ((view registry X).res t') →
                  KUAtOrBefore registry X m (rep X j) := by
                intro t' ht' hres'
                obtain ⟨⟨A, i⟩, hAi, hAt⟩ := List.mem_filterMap.mp ht'
                cases A with
                | KU t'' =>
                    simp only at hAt
                    split at hAt
                    · rename_i hc
                      cases hAt
                      simp only [decide_eq_true_eq] at hc
                      exact key _ i t' hAi rfl hc.1 (List.contains_iff_mem.mp hc.2) hres'
                    · cases hAt
                | _ => simp at hAt
              rcases hor with h | ⟨t', h, he⟩
              · exact from_older b (List.contains_iff_mem.mp h) hbm
              · -- the merges read the two logged terms in one normal form: they have one value
                obtain ⟨⟨A, i⟩, hAi, hAt⟩ := List.mem_filterMap.mp h
                have hobs : Constraint.observed (.KU t') i ∈ readCtx X := by
                  cases A with
                  | KU t'' =>
                      simp only at hAt
                      split at hAt
                      · cases hAt
                        exact observed_of_mem_observedList hAi
                      · cases hAt
                  | _ => simp at hAt
                refine from_older t' h (Carries.of_evalT (fun θ => ?_) hbm)
                have := congrArg (fun x => registry.theory.normTerm (x.eval θ)) he
                simp only [resolveNorm, normTerm_eval_normNodeTerm] at this
                exact this.symm

          · cases hset
        · cases hset

end Leaf

/-- **The destruction shape**: no action, the one conclusion `KD ρ`, and the one `KD` premise
`c`. -/
theorem destruction?_spec {r : GProtocolRule Sig} {c ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern} (h : DeconstructionFirst.destruction? r = some (c, keys, ρ)) :
    r.actions = [] ∧ r.conclusions = [.KD ρ] ∧
      r.premises.filterMap DeconstructionFirst.kdArg? = [c] := by
  unfold DeconstructionFirst.destruction? at h
  split at h
  · rename_i hcond
    split at h
    · rename_i ρ' c' hconc hkd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
      exact ⟨hcond.1.1, hconc, hkd⟩
    · cases h
  · cases h

namespace Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

/-- **The walk**: at every slot, for every variable of the goals, the premises, conclusions and
actions that carry the variable have its `KU` logged before the slot's class, and the `KU`
logged there whose term carries it have its `KU` logged at the class or before it.  By induction
on the layout's position of the class: the premises of a class read the earlier classes, its
conclusions and actions its premises, and its loggings its conclusions and actions and the earlier
classes. -/
theorem walk : ∀ (n : Nat) (m : TermMetaId), m ∈ goalVars registry D X → ∀ p : TimeMetaId,
    pos X (rep X p) < n →
      PremisesWalk registry X m p ∧ OutputsWalk registry X m p ∧ LoggedWalk registry X m p := by
  intro n
  induction n with
  | zero => intro m _ p hp; exact absurd hp (Nat.not_lt_zero _)
  | succ n ih =>
      intro m hm p hp
      rcases Nat.lt_or_ge (pos X (rep X p)) n with hlt | hge
      · exact ih m hm p hlt
      have hpn : pos X (rep X p) = n := by omega
      have hprem : ∀ m' ∈ goalVars registry D X, ∀ q, pos X (rep X q) = n →
          PremisesWalk registry X m' q := fun m' hm' q hq =>
        L.premises_step (fun m'' hm'' q' hq' =>
          ⟨(ih m'' hm'' q' (by omega)).2.1, (ih m'' hm'' q' (by omega)).2.2⟩) hm'
      have hout : ∀ m' ∈ goalVars registry D X, ∀ q, pos X (rep X q) = n →
          OutputsWalk registry X m' q := fun m' hm' q hq =>
        L.outputs_of_premises hm' (hprem m' hm' q hq)
      exact ⟨hprem m hm p hpn, hout m hm p hpn,
        L.logged_step (fun q hq => (ih m hm q hq).2.2) (hout m hm) p.val p (Nat.le_refl _)
          hpn⟩

theorem walk_at {m : TermMetaId} (hm : m ∈ goalVars registry D X) (p : TimeMetaId) :
    PremisesWalk registry X m p ∧ OutputsWalk registry X m p ∧ LoggedWalk registry X m p :=
  L.walk _ m hm p (Nat.lt_succ_self _)

/-- **A chain of the leaf has ended or was unfolded, or it waits at a variable** (the check's
condition on chains, `chainSettled`). -/
theorem chain_settled {s t : TimeMetaId} {k l : Nat} (hc : Constraint.chain s k t l ∈ X) :
    Search.chainUnfolded (readCtx X) s k t l = true ∨
      (chainWaits (view registry X) s k).isSome = true := by
  have h := L.attacker
  unfold attackerGoals at h
  have hn := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 _ hc
  simp only [Option.toList_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false] at hn
  have hset := not_not.mp hn
  unfold chainSettled at hset
  rcases Bool.or_eq_true_iff.mp hset with h | h
  · exact .inl h
  · simp only [Bool.and_eq_true] at h
    exact .inr h.2

omit L in
/-- The layout's position of a class is at most the number of classes it lays out. -/
theorem pos_le (a : Nat) :
    pos X a ≤ (layoutOrder (classReps X (slotClasses (readCtx X)))
      (classEdges (readCtx X))).length :=
  List.idxOf_le_length

/-- **A `KD` of a message variable is no failure of a leaf where the moves that record its way are
done**: from each of the check's goals of it, the walk closes a cycle. -/
theorem false_of_orderFailure {t : Sig.GTermPattern} {s : TimeMetaId}
    (hf : orderFailure registry D (view registry X) X
      (Resolved.of registry (readCtx X)) = some (.normalForm (.kdOfVariable t s))) : False := by
  rw [orderFailure_eq] at hf
  simp only [L.kdBeforeKu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, L.orderings,
    List.head?_nil, Option.map_none] at hf
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp hf
  cases heq
  rcases orElse_eq_some_cases hg with hg | ⟨-, hg⟩
  · cases hg
  rcases orElse_eq_some_cases hg with hg | ⟨-, hg⟩
  · -- a `KD` in a state (a premise of a node), or a conclusion of a node
    obtain ⟨t', s', m, heq, hc, hres, hne⟩ := SolvedForm.kdVarFailureIn_eq_some hg
    simp only [NormalFormFailure.kdOfVariable.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hm : m ∈ goalVars registry D X := mem_goalVars_of_kd L.kdBeforeKu hc hres hne
    -- a premise that reads the `KD` of a variable of the goals closes a cycle
    have hprem : ∀ z ∈ goalVars registry D X, ∀ (q : TimeMetaId) N l, Constraint.node q N ∈ X →
        N.premise? l = some (.KD (.metaVar z)) → False := fun z hz q N l hN hl =>
      L.false_of_kdPremise _ (Nat.lt_succ_self _) (fun m' hm' q' _ => (L.walk_at hm' q').2.1)
        hN hl (res_metaVar_of_goal hz) hz
    rcases hc with ⟨n, hn, hF⟩ | hc
    · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hF
      rw [← Checker.Node.premise?_eq_getElem?] at hl
      exact L.false_of_kdPremise _ (Nat.lt_succ_self _) (fun m' hm' q _ => (L.walk_at hm' q).2.1)
        hn hl hres hm
    · obtain ⟨n, hn, hF⟩ := hc
      obtain ⟨C₀, hC₀, hC₀e⟩ := List.mem_map.mp hF
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hC₀
      have hk' : n.conclusion? k = some (.KD t) := by
        simp only [Checker.Node.conclusion?, hk, Option.map_some, hC₀e]
      obtain ⟨b, j, hb, hbm, htr⟩ := (L.walk_at hm s).2.1 n k _ hn hk'
        (carriesF_KD.mpr (by rw [hres]; exact carries_metaVar.mpr rfl))
      exact L.false_of_recorded (AttackerMoves.hasConclusion_of_mem hn hF)
        (by rw [hres, normNodeTerm_metaVar]) hb hbm htr (hprem m hm s)
  · -- a chain that waits at a variable
    obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some hg
    cases c <;> simp only at hcv <;> (try cases hcv)
    obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hcv
    cases hut
    exact L.false_of_waits (fun m' hm' => (L.walk_at hm' _).2.1)
      (fun z hz N l hN hl => L.false_of_kdPremise _ (Nat.lt_succ_self _)
        (fun m' hm' q _ => (L.walk_at hm' q).2.1) hN hl (res_metaVar_of_goal hz) hz)
      (chain_mem_of_mem_readCtx hc) hu

end Leaf

/-! ## The leaf the check fails on a `KD` of a message variable -/

/-- **The conditions of the check before a `KD` of a message variable pass**, where the check
fails a leaf on one, with a certificate without instances of its own. -/
theorem passes_of_kdOfVariable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {X : Ctx Sig} {next : Supply} {t : Sig.GTermPattern}
    {s : TimeMetaId}
    (h : firstFailure registry D lemmas X {} next = some (.normalForm (.kdOfVariable t s))) :
    equationFailure registry (view registry X) (readCtx X) = none ∧
    classFailure registry (view registry X) = none ∧
    supplyFailure (view registry X) X = none ∧
    actionFailure registry (view registry X) (readCtx X) = none ∧
    explainedFailure registry D (view registry X) X
      (({} : Certificate Sig).withNodes X) = none ∧
    pairingFailure registry D (readCtx X) (Resolved.of registry (readCtx X)) = none ∧
    mergeFailure registry D (view registry X) X (Resolved.of registry (readCtx X)) =
      none ∧
    orderFailure registry D (view registry X) X (Resolved.of registry (readCtx X)) =
      some (.normalForm (.kdOfVariable t s)) := by
  unfold firstFailure at h
  dsimp only at h
  rcases firstOf_cons_eq_some_iff.mp h with h₀ | ⟨h₀, h⟩
  · obtain ⟨g, hg⟩ := equationFailure_eq_some h₀; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₁ | ⟨h₁, h⟩
  · rcases classFailure_eq_some h₁ with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, hg⟩ <;> cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₂ | ⟨-, h⟩
  · obtain ⟨_, _, hg⟩ := layoutFailure_eq_some h₂; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₃ | ⟨-, h⟩
  · obtain ⟨_, hg⟩ := instanceFailure_eq_some h₃; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₄ | ⟨h₄, h⟩
  · obtain ⟨_, hg⟩ := supplyFailure_eq_some h₄; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₅ | ⟨h₅, h⟩
  · obtain ⟨_, hg⟩ := actionFailure_eq_some h₅; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₆ | ⟨h₆, h⟩
  · obtain ⟨_, hg⟩ := explainedFailure_eq_some h₆; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₇ | ⟨-, h⟩
  · obtain ⟨_, hg⟩ := formulaFailure_eq_some h₇; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₈ | ⟨-, h⟩
  · rcases firstOf_cons_eq_some_iff.mp h₈ with h₉ | ⟨h₉, h₈⟩
    · rw [pairingFailure_eq] at h₉
      split at h₉
      · cases h₉
      · obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp h₉; cases hg
    rcases firstOf_cons_eq_some_iff.mp h₈ with h₁₀ | ⟨h₁₀, h₈⟩
    · rw [mergeFailure_eq] at h₁₀
      obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp h₁₀; cases hg
    rcases firstOf_cons_eq_some_iff.mp h₈ with h₁₁ | ⟨-, h₈⟩
    · exact ⟨h₀, h₁, h₄, h₅, h₆, h₉, h₁₀, h₁₁⟩
    · simp [firstOf] at h₈
  · rcases firstOf_cons_eq_some_iff.mp h with h₁₂ | ⟨-, h⟩
    · obtain ⟨_, hg⟩ := traceFailure_eq_some h₁₂; cases hg
    · simp [firstOf] at h

/-- **A leaf where the check fails on a `KD` of a message variable, and where the moves that record
where such variables come from are done, has a cycle of orderings**, which the leaf test closes:
the walk (`Leaf.false_of_orderFailure`), on a model whose carrier invents no name in normal form
(`GTheory.NamesKept`) and normalizes constructor terms into such terms
(`GTheory.ConstructionLaws`), whose rules keep the metavariables of their conclusions in subterms
their premises keep (`argwiseGroundedB`, through the carrier's union if it has one), log every
`KU` they conclude and conclude every `KU` they log, with criteria that merge two loggings of one
`KU`, split only heads at which normalization is argument-wise, order deconstruction before
construction and have no unions, at a leaf that keeps the invariant of reached contexts, with a
certificate without instances of its own.  It reads nothing of the rules that read `KD`, so the
criteria with normal deduction (`Builtin.criteria`) meet its hypotheses on the criteria as the
built-in ones do. -/
theorem cyclicOrder_of_kdOfVariable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {X : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (hnames : registry.theory.NamesKept) (hlaws : registry.theory.ConstructionLaws)
    (hkept : ∃ union : Option Sig.FunSym, (∀ u ∈ union, registry.theory.UnionGate u) ∧
      registry.argwiseGroundedB union = true)
    (hku : registry.kuLogged) (hkc : registry.kuConcluded)
    (htr : ∀ p ∈ D.transparent, registry.theory.argwise p.1 = true)
    (hkuU : D.kuUnique = true) (hunions : D.unions = [])
    (hinv : Invariant registry X) (hcert : cert.nodes = [])
    (hf : firstFailure registry D lemmas X cert next = some (.normalForm (.kdOfVariable t s)))
    (hprov : provenanceMoves registry D X = []) :
    cyclicOrder (readCtx X) = true := by
  obtain ⟨nodes⟩ := cert
  simp only at hcert
  subst hcert
  obtain ⟨heq, hcl, hsup, hact, hexp, hpair, hmerge, hord⟩ := passes_of_kdOfVariable hf
  have hen : D.kdBeforeKu = true := by
    rw [orderFailure_eq] at hord
    cases h : D.kdBeforeKu
    · simp [h] at hord
    · rfl
  have horder : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [] := by
    rw [orderFailure_eq] at hord
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hord
    obtain ⟨g, hg, heq'⟩ := Option.map_eq_some_iff.mp hord
    cases heq'
    rcases orElse_eq_some_cases hg with hg | ⟨hnone, -⟩
    · obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp hg; cases hg
    · exact List.head?_eq_none_iff.mp (Option.map_eq_none_iff.mp hnone)
  have hunsup : unsuppliedOccurrences X = [] := by
    unfold supplyFailure supplyGoals unsuppliedGoals at hsup
    simp only [Option.map_eq_none_iff, List.head?_eq_none_iff, List.append_eq_nil_iff,
      List.map_eq_nil_iff] at hsup
    exact hsup.1.1
  have hactions : actionGoals registry (view registry X) (readCtx X) = [] := by
    unfold actionFailure at hact
    simpa only [Option.map_eq_none_iff, List.head?_eq_none_iff] using hact
  have hattacker : attackerGoals registry D (view registry X) X
      (({} : Certificate Sig).withNodes X) = [] := by
    unfold explainedFailure at hexp
    simpa only [Option.map_eq_none_iff, List.head?_eq_none_iff] using hexp
  have hsplits : eagerSplitMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [] := by
    rw [pairingFailure_eq] at hpair
    split at hpair
    · rename_i hemp
      unfold eagerSplitMoves
      simp [hemp]
    · exact List.head?_eq_none_iff.mp (Option.map_eq_none_iff.mp hpair)
  have hmerges : mergeMoves registry D X (Resolved.of registry (readCtx X)) = [] := by
    rw [mergeFailure_eq] at hmerge
    have := Option.map_eq_none_iff.mp hmerge
    cases h : (mergeMoves registry D X (Resolved.of registry (readCtx X))).head? with
    | none => exact List.head?_eq_none_iff.mp h
    | some r => rw [h] at this; cases this
  cases hc : cyclicOrder (readCtx X)
  · exact (Leaf.false_of_orderFailure
      { names := hnames, laws := hlaws, kept := hkept, kuLogged := hku, kuConcluded := hkc,
        transparent := htr, kuUnique := hkuU, kdBeforeKu := hen, unions := hunions, inv := hinv,
        equations := heq, classes := hcl, unsupplied := hunsup, actions := hactions,
        attacker := hattacker, splits := hsplits, merges := hmerges, orderings := horder,
        provenance := hprov, acyclic := hc } hord).elim
  · rfl

end Tamalean.Metatheory.Refutation.Search.VariableWalk
