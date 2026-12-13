module

public import Tamalean.Core.Search.Invariants
public import Tamalean.Core.Search.Invariant.NoLast
public import Tamalean.Core.Search.Invariant.Solved
import Tamalean.Core.Proof.Checker.RenameSound
import Tamalean.Core.Search.Invariant.Decompositions
import Tamalean.Core.Search.Invariant.InstanceSim
import Tamalean.Core.Search.CaseParts
import Tamalean.Core.Proof.Sources.GraphSourcesSound
import Tamalean.Core.Search.NormalHeads

/-!
# Premise sources keep the invariant

Tamarin precomputes a source for every protocol fact as well as for the attacker's `KU` goals
(`protoGoals`, `lib/theory/src/Theory/Constraint/Solver/Sources.hs:404-407`): the goal is a premise
of some step, and each case is a step that concludes the fact, with its own premises solved.  The
frontend's table of premise goals is that source here, one entry per premise of a rule
(`Search.unfoldPremiseEntry`), and it reaches the checker as premise sources
(`SourceEntry.graphSourcesWithPremises`): `solvePremise` takes the cases of the first premise
source that applies at the premise (`graphPremiseCases?`).

This module brings such sources into the completeness statements' scope, in three parts.

* **The decomposition.**  A case of the plan checker is a case of an action source, a case of a
  premise source (`PremiseImported`), or a case of the checker (`checkReductionFromG_cases`), so an
  invariant holds of every context the checker reaches where every piece keeps it and every case
  of a premise source does (`Reached.holdsP`, in `Invariant/Replacements.lean`).

* **The invariant.**  The goal of a premise source is a node, the step whose premise the source
  solves (`Search.premiseGoal`: the rule's node with a metavariable for each parameter), and the
  goal itself does not keep the invariant: its actions are observed nowhere, and its side
  conditions are recorded nowhere.  A use puts a case in front of a context that has the goal's
  node, renamed, and keeps the invariant there, so the node's actions and side conditions are
  the using context's own.  So a premise source keeps the invariant
  (`GraphSource.PremiseKeepsInvariant`) where each case keeps it with the goal's **body** behind it
  (`GraphSource.premiseBody`, `premiseRest`: the node's side conditions and its actions at its
  slot, `nodeBody` without the node).  A case at a use then keeps the invariant in front of the
  using context (`PremiseUse.invariant`, `PremiseImported.invariant`): each constraint the case
  adds is the renaming of one of the leaf, and what makes it good in the leaf with the body behind
  it is renamed into the case, is the goal's node, which the using context has, or is a part of the
  body, whose counterpart the using context records for the node it has (an observed action, a
  side condition), up to every solution of its equations.

* **Progress.**  Each case of a premise source has a step at a slot of its own
  (`GraphSource.PremiseCasesFresh`): a node, which a use moves above the using context's supply,
  so the search accepts `solvePremise` there whoever solves it
  (`AttackerMoves.accept_solvePremise`).

**A table of premise goals of the scope** (`PremiseTableScope`): the kernel checks each entry
(`SourceEntry.premiseScopeB`), its plan from the goal with the body behind it among them, which
returns the entry's leaves with the body behind them, each without the sort conditions of the body,
which a case does not add again (`leafWithBody`): the same constraints.  The leaves are then contexts the checker
reaches from the body, which keeps the invariant by the checks (`Invariant.premiseSeed`), so each
case keeps it with the body behind it (`PremiseTableScope.premiseKeepsInvariant`), and brings its
normal-form conditions at heads where the carrier keeps a normal application under renaming
(`PremiseTableScope.headsKept`), as the scope asks of every source it admits.  An entry whose
plan rewrites the goal's node (a substitution into one of its metavariables), or reads its
actions or side conditions, fails the check, and the graph scope does not admit it.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The goal of a premise source and its body -/

/-- **The side conditions and actions of the node `n` at `#s`**: its body without the node
(`nodeBody`). -/
def premiseRest (n : Node Sig) (s : TimeMetaId) : Ctx Sig :=
  n.sides.map .termCondition ++ n.actions.map (Constraint.observed · s)

theorem nodeBody_eq_cons_premiseRest (n : Node Sig) (s : TimeMetaId) :
    nodeBody n s = .node s n :: premiseRest n s := rfl

/-- **The body of a premise source's goal**: where the goal is a node, its side conditions and
its actions at its slot (`premiseRest`); nothing otherwise. -/
def _root_.Tamalean.Core.Refutation.Checker.GraphSource.premiseBody (g : GraphSource Sig) :
    Ctx Sig :=
  match g.goal with
  | [.node s n] => premiseRest n s
  | _ => []

/-- **A premise source keeps the invariant**: it solves a premise, its goal is the node of a
rule with a metavariable for each parameter (`Search.premiseGoal`), each case it gives has a
node at a slot of its own (`GraphSource.PremiseCasesFresh`), each case, with the goal's
body behind it (`GraphSource.premiseBody`), keeps the invariant, and, over a carrier with the
certificate's laws, each case brings its normal-form conditions at heads where the carrier keeps a
normal application under renaming (`GraphSource.HeadsKept`).  The counterpart of
`GraphSource.KeepsInvariant` for an action source, whose goal keeps the invariant by itself.  An
entry of a table of premise goals of the scope is one
(`PremiseTableScope.premiseKeepsInvariant`). -/
structure _root_.Tamalean.Core.Refutation.Checker.GraphSource.PremiseKeepsInvariant
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] (g : GraphSource Sig) : Prop where
  /-- It solves a premise. -/
  premise : g.premise ≠ none
  /-- Its goal is the node of a rule at a slot, with a metavariable for each parameter. -/
  goal : ∃ s lr, g.goal = [.node s (Node.ofSubst lr .metaVar)]
  /-- Every case has a node at a slot of its own. -/
  fresh : g.PremiseCasesFresh
  /-- Every case, with the goal's body behind it, keeps the invariant. -/
  keeps : ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs,
    Invariant registry (leaf ++ g.premiseBody)
  /-- **Every case brings its normal-form conditions at heads where the carrier keeps a normal
  application under renaming, or at the heads of the goal's own conditions**
  (`GraphSource.HeadsKept`), over a carrier whose tables of variants have their laws and the law
  at the heads of their normal-form patterns (the certificate's `tables` and `heads`), as an action
  source's (`GraphSource.KeepsInvariant.headsKept`).  The goal is a node, which has no
  normal-form condition, so its heads are none.  An entry of a table of premise goals of the scope
  has it by its certificate (`PremiseTableScope.headsKept`). -/
  headsKept : TableLaws registry → registry.theory.TableHeadsKept → g.HeadsKept registry.theory

/-- **A graph source the scope admits**: an action source whose cases keep the invariant with its
goal behind them (`GraphSource.KeepsInvariant`), or a premise source whose cases keep it with the
goal's body behind them (`GraphSource.PremiseKeepsInvariant`); either brings the normal-form
conditions of its cases at heads where the carrier keeps a normal application under renaming, over
a carrier with the certificate's laws (`GraphSource.InScope.headsKept`). -/
def _root_.Tamalean.Core.Refutation.Checker.GraphSource.InScope (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (g : GraphSource Sig) : Prop :=
  g.KeepsInvariant registry ∨ g.PremiseKeepsInvariant registry

section InScope

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {g : GraphSource Sig}

/-- An action source the scope admits keeps the invariant with its goal behind its cases. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.InScope.keepsInvariant
    (h : g.InScope registry) (hp : g.premise = none) : g.KeepsInvariant registry :=
  Or.elim h id fun h => absurd hp h.premise

/-- A premise source the scope admits keeps the invariant with its goal's body behind its cases. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.InScope.premiseKeepsInvariant
    (h : g.InScope registry) (hp : g.premise ≠ none) : g.PremiseKeepsInvariant registry :=
  Or.elim h (fun h => absurd h.action hp) id

/-- An action source the scope admits records a step at its goal's slot in every case. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.InScope.recordsGoalStep
    (h : g.InScope registry) (hp : g.premise = none) : g.RecordsGoalStep :=
  (h.keepsInvariant hp).toRecordsGoalStep

/-- Every case of a premise source the scope admits has a node at a slot of its own. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.InScope.premiseCasesFresh
    (h : g.InScope registry) : g.PremiseCasesFresh := fun hp =>
  (h.premiseKeepsInvariant hp).fresh hp

/-- **A graph source the scope admits brings its normal-form conditions at heads where the carrier
keeps a normal application under renaming, or at its goal's heads** (`GraphSource.HeadsKept`),
over a carrier whose tables have their laws and the law at the heads of their normal-form
patterns: an action source and a premise source alike. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.InScope.headsKept
    (h : g.InScope registry) (ht : TableLaws registry) (hT : registry.theory.TableHeadsKept) :
    g.HeadsKept registry.theory :=
  Or.elim h (fun h => h.headsKept ht hT) fun h => h.headsKept ht hT

end InScope

/-! ## The node of a premise goal -/

namespace Node

/-- A number below a rule's ceiling is at most one of its parameters. -/
theorem exists_param_of_lt_paramCeil {lr : GLawfulProtocolRule Sig} {k : Nat}
    (hk : k < Node.paramCeil lr) : ∃ x ∈ lr.rule.params, k ≤ x.val := by
  unfold Node.paramCeil at hk
  generalize lr.rule.params = l at hk
  induction l with
  | nil => simp at hk
  | cons m ms ih =>
      simp only [List.foldr_cons] at hk
      by_cases h : k < m.val + 1
      · exact ⟨m, List.mem_cons_self, by omega⟩
      · obtain ⟨x, hx, hle⟩ := ih (by omega)
        exact ⟨x, List.mem_cons_of_mem _ hx, hle⟩

/-- **The node of a premise goal gives each metavariable itself.** -/
theorem ofSubst_metaVar_σ (lr : GLawfulProtocolRule Sig) (m : TermMetaId) :
    (Node.ofSubst lr .metaVar).σ m = .metaVar m := by
  by_cases h : m.val < Node.paramCeil lr
  · simp [Node.σ, Node.ofSubst, List.getD_eq_getElem?_getD, h]
  · simp [Node.σ, Node.ofSubst, List.getD_eq_getElem?_getD, h]

/-- Two instances of a rule that agree below its ceiling are one node. -/
theorem ofSubst_congr {lr : GLawfulProtocolRule Sig} {θ θ' : TermMetaId → Sig.GTermPattern}
    (h : ∀ k < Node.paramCeil lr, θ ⟨k⟩ = θ' ⟨k⟩) :
    Node.ofSubst lr θ = Node.ofSubst lr θ' := by
  simp only [Node.ofSubst, Node.mk.injEq, true_and]
  exact List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

end Node

/-! ## A case of a premise source at a use -/

section Transport

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {g : GraphSource Sig}
  {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig} {s₀ : TimeMetaId}
  {lr : GLawfulProtocolRule Sig}

/-- **The renaming of a premise goal's node at a use is the use's**: the node's slot and every
metavariable of its instance are the goal's, below its ceilings, where the renaming at a use is
the use's (`useSubst`, `useSlots`). -/
theorem renameAt_premiseGoal (hg0 : g.goal = [.node s₀ (Node.ofSubst lr .metaVar)]) :
    g.renameAt next u (.node s₀ (Node.ofSubst lr .metaVar)) =
      (Constraint.node s₀ (Node.ofSubst lr .metaVar)).rename u.termOf u.slotOf := by
  have hmem : Constraint.node s₀ (Node.ofSubst lr .metaVar) ∈ g.goal := by
    rw [hg0]; exact List.mem_singleton_self _
  have hslot : s₀.val < ctxSlotCeil g.goal :=
    slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas])
  have hterm : ∀ k < Node.paramCeil lr, (⟨k⟩ : TermMetaId) ∈ goalMetas g.goal := fun k hk => by
    obtain ⟨x, hx, hkx⟩ := Node.exists_param_of_lt_paramCeil hk
    have hxm : x ∈ (Constraint.node s₀ (Node.ofSubst lr .metaVar)).termMetas := by
      simp only [Constraint.termMetas, Node.metas, List.mem_flatMap, Node.ofSubst_metaVar_σ,
        GTermPattern.metas_metaVar, List.mem_singleton]
      exact ⟨x, hx, rfl⟩
    have := le_ctxTermCeil_of_mem hmem hxm
    refine mem_goalMetas.mpr ⟨⟨_, hmem, ?_⟩, by simp only; omega⟩
    simp only [Constraint.renamedMetas, List.mem_flatMap, List.mem_range, Node.ofSubst_metaVar_σ,
      GTermPattern.metas_metaVar, List.mem_singleton]
    exact ⟨k, hk, rfl⟩
  simp only [GraphSource.renameAt, Constraint.rename, Constraint.node.injEq]
  refine ⟨by simp [useSlots, hslot], Node.ofSubst_congr fun k hk => ?_⟩
  simp [Node.ofSubst_metaVar_σ, useSubst_of_mem (hterm k hk)]

/-- **The goal's node, renamed at a use, is the using context's**, where the goal occurs there
(`GraphSource.goalAt`): the check finds a node of the goal among the context's nodes. -/
theorem renameAt_premiseGoal_mem (hg0 : g.goal = [.node s₀ (Node.ofSubst lr .metaVar)])
    (hgoalAt : g.goalAt registry ctx u = true) :
    g.renameAt next u (.node s₀ (Node.ofSubst lr .metaVar)) ∈ ctx := by
  rw [renameAt_premiseGoal hg0]
  have hmem : Constraint.node s₀ (Node.ofSubst lr .metaVar) ∈ g.goal := by
    rw [hg0]; exact List.mem_singleton_self _
  have h2 := (GraphSource.found_of_goalAt hgoalAt hmem fun _ h => by cases h).2
  simp only [Constraint.rename, Constraint.foundInCtx, Constraint.isNode, ↓reduceIte,
    List.contains_iff_mem] at h2
  simpa only [Constraint.rename] using h2

/-- **A constraint of a leaf, renamed at a use, is the case's or the using context's**: the case
leaves out only the goal's node, renamed, which the using context has
(`renameAt_premiseGoal_mem`). -/
theorem renameAt_mem_premiseImport (hg0 : g.goal = [.node s₀ (Node.ofSubst lr .metaVar)])
    (hgoalAt : g.goalAt registry ctx u = true) {c : Constraint Sig} (hc : c ∈ leaf)
    (hs : c.isSolved = false := by rfl) :
    g.renameAt next u c ∈ (Piece.imported g next u leaf).denote registry ++ ctx := by
  have hs' : (g.renameAt next u c).isSolved = false := by
    cases c <;> simp_all [GraphSource.renameAt, Constraint.rename, Constraint.isSolved]
  cases hin : (g.goal.map (g.renameAt next u)).contains (g.renameAt next u c)
  · exact List.mem_append_left _
      (List.mem_filter.mpr ⟨List.mem_map_of_mem hc, by rw [hin, hs']; rfl⟩)
  · rw [hg0] at hin
    simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] at hin
    exact List.mem_append_right _ (hin ▸ renameAt_premiseGoal_mem hg0 hgoalAt)

/-- **A constraint of the case is a constraint of the leaf, renamed.** -/
theorem mem_premiseImport {d : Constraint Sig}
    (hd : d ∈ (Piece.imported g next u leaf).denote registry) :
    ∃ c ∈ leaf, g.renameAt next u c = d := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  exact ⟨c, hc, rfl⟩

/-- **A constraint of the goal's body**: a side condition of the node, or an action of it
observed at its slot. -/
theorem mem_premiseRest {n : Node Sig} {s : TimeMetaId} {c : Constraint Sig}
    (h : c ∈ premiseRest n s) :
    (∃ d ∈ n.sides, c = .termCondition d) ∨
      ∃ A ∈ n.actions, c = Constraint.observed A s := by
  simp only [premiseRest, List.mem_append, List.mem_map] at h
  rcases h with ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩
  · exact .inl ⟨d, hd, rfl⟩
  · exact .inr ⟨A, hA, rfl⟩

theorem premiseBody_eq (hg0 : g.goal = [.node s₀ (Node.ofSubst lr .metaVar)]) :
    g.premiseBody = premiseRest (Node.ofSubst lr .metaVar) s₀ := by
  simp [GraphSource.premiseBody, hg0]

/-- **A constraint of the leaf with the body behind it that no part of the body can be** (a node,
an edge, a chain, an equation, an ordering, a normal-form condition) is the leaf's. -/
theorem mem_leaf_of_mem_premiseBody {n : Node Sig} {s : TimeMetaId} {c : Constraint Sig}
    (h : c ∈ leaf ++ premiseRest n s)
    (hc : ∀ d, c ≠ .termCondition d) (ha : ∀ A s', c ≠ Constraint.observed A s') :
    c ∈ leaf := by
  rcases List.mem_append.mp h with h | h
  · exact h
  · rcases mem_premiseRest h with ⟨d, -, rfl⟩ | ⟨A, -, rfl⟩
    · exact absurd rfl (hc d)
    · exact absurd rfl (ha A s)

/-- **A solution of the case in front of the using context solves the leaf with the body behind
it, through the renaming**: the body has no equation, and each equation of the leaf, renamed, is
the case's (`renameAt_mem_premiseImport`). -/
theorem unifies_premiseImport {T : GTheory Sig}
    (hg0 : g.goal = [.node s₀ (Node.ofSubst lr .metaVar)])
    (hgoalAt : g.goalAt registry ctx u = true) {θ : Sig.TermValuation}
    (hθ : Unifies T θ ((Piece.imported g next u leaf).denote registry ++ ctx)) :
    Unifies T (fun m => (useSubst u.termOf (goalMetas g.goal) next.term m).eval θ)
      (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀) := fun a b hm => by
  have hl : Constraint.formula (.atom true (.mEq a b)) ∈ leaf :=
    mem_leaf_of_mem_premiseBody hm (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed] at h)
  have := hθ _ _ (renameAt_mem_premiseImport (next := next) hg0 hgoalAt hl)
  rwa [GTermPattern.evalT_subst, GTermPattern.evalT_subst] at this

/-- **A use of a premise source at a premise of a context, as the invariant reads it**: the goal is
the node of a rule with a metavariable for each parameter, it occurs in the context at the use
(`GraphSource.goalAt`), the renaming at the use means what it says for every constraint of the
leaf but the goal's own, which the case leaves out (`Constraint.renameSafe`, which
`GraphSource.casesSafe` checks), and the use's patterns pass
the shape tests of the scope, as the patterns of the node it matched do. -/
structure PremiseUse (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) (leaf : Ctx Sig)
    (s₀ : TimeMetaId) (lr : GLawfulProtocolRule Sig) : Prop where
  /-- The goal is the node of a rule with a metavariable for each parameter. -/
  goal : g.goal = [.node s₀ (Node.ofSubst lr .metaVar)]
  /-- The goal occurs in the context at the use. -/
  goalAt : g.goalAt registry ctx u = true
  /-- The renaming at the use means what it says for every constraint of the leaf but the
  goal's own. -/
  safe : ∀ c ∈ leaf, (g.goal.contains c || c.renameSafe registry.theory
    (useSubst u.termOf (goalMetas g.goal) next.term)
    (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) (knownMetasAt g.goal ctx u.termOf)) = true
  /-- The use's patterns pass the shape tests of the scope. -/
  passes : SubstPasses ShapeTest.scope u.termOf

namespace PremiseUse

variable (h : PremiseUse registry g next ctx u leaf s₀ lr)
include h

/-- A constraint of the leaf, renamed, is the case's or the using context's. -/
theorem mem {c : Constraint Sig} (hc : c ∈ leaf) (hs : c.isSolved = false := by rfl) :
    c.rename (useSubst u.termOf (goalMetas g.goal) next.term)
        (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) ∈
      (Piece.imported g next u leaf).denote registry ++ ctx :=
  renameAt_mem_premiseImport h.goal h.goalAt hc hs

/-- The goal's node, renamed, is the using context's. -/
theorem goal_mem :
    Constraint.node (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s₀)
      (Node.ofSubst lr fun m => ((Node.ofSubst lr .metaVar).σ m).subst
        (useSubst u.termOf (goalMetas g.goal) next.term)) ∈ ctx :=
  renameAt_premiseGoal_mem (next := next) h.goal h.goalAt

/-- A solution of the case in front of the context solves the leaf with the body behind it. -/
theorem unifies {T : GTheory Sig} {θ : Sig.TermValuation}
    (hθ : Unifies T θ ((Piece.imported g next u leaf).denote registry ++ ctx)) :
    Unifies T (fun m => (useSubst u.termOf (goalMetas g.goal) next.term m).eval θ)
      (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀) :=
  unifies_premiseImport h.goal h.goalAt hθ

/-- **The shape tests**: a constraint of the case renames one of the leaf by patterns that pass. -/
theorem shape (hL : Passes ShapeTest.scope (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : Passes ShapeTest.scope ctx) :
    Passes ShapeTest.scope ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨c, hc, rfl⟩ := mem_premiseImport hd
    refine Constraint.passes_rename (fun m => ?_) _ c (hL c (List.mem_append_left _ hc))
    unfold useSubst
    split
    · exact h.passes m
    · rfl
  · exact hctx d hd

omit h in
/-- **Nodes of the registry**: a node of the case is one of the leaf, renamed, of its rule. -/
theorem nodesOfRegistry
    (hL : NodesOfRegistry registry (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : NodesOfRegistry registry ctx) :
    NodesOfRegistry registry ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s n hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨s₁, n₁, θ, hn₁, rfl⟩ := Piece.node_mem_imported registry hn
    exact hL s₁ n₁ (List.mem_append_left _ hn₁)
  · exact hctx s n hn

omit h in
/-- **Instances cover their rules' parameters**: a node of the case is an instance of its rule. -/
theorem takersCover (hctx : TakersCover ctx) :
    TakersCover ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s n hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨-, -, θ, -, rfl⟩ := Piece.node_mem_imported registry hn
    exact nodeCovers_ofSubst _ θ
  · exact hctx s n hn

/-- **Side conditions recorded**: a node of the case renames one of the leaf, whose side
conditions the leaf, or the goal's body, records; one the leaf records is renamed into the case,
and one of the body is a side condition of the goal's node, which the using context records for
the node it has, up to every solution of its equations. -/
theorem sidesRecorded
    (hL : SelfSided registry.theory (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : SelfSided registry.theory ctx) :
    SelfSided registry.theory ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s n hn
  rcases List.mem_append.mp hn with hn | hn
  swap
  · exact (hctx s n hn).mono fun _ hd => List.mem_append_right _ hd
  obtain ⟨c, hc, hce⟩ := mem_premiseImport hn
  obtain ⟨s₁, m₀, rfl, -, rfl⟩ := Constraint.rename_eq_node hce
  have hgs := hctx _ _ h.goal_mem
  intro sc hsc
  have hm := hL s₁ m₀ (List.mem_append_left _ hc) sc hsc
  rcases sc with (q | q) <;> cases q <;> simp only [SideRecorded] at hm ⊢
  all_goals
    rename_i x
    obtain ⟨-, q, hq, hu⟩ := hm
    have hp : x ∈ m₀.rule.rule.params :=
      Node.mem_params_of_side (n := m₀) hsc x (by simp [GTermCondition.metas])
    refine ⟨by simpa [Node.ofSubst] using Node.lt_paramCeil hp, ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · refine ⟨q.subst (useSubst u.termOf (goalMetas g.goal) next.term), h.mem hq,
        fun θ hθ => ?_⟩
      rw [Node.ofSubst_σ hp, GTermPattern.evalT_subst, GTermPattern.evalT_subst]
      exact hu _ (h.unifies hθ)
    · rcases mem_premiseRest hq with ⟨d, hd, hde⟩ | ⟨A, -, hA⟩
      · obtain ⟨sc', hsc', rfl⟩ := List.mem_map.mp hd
        have hgc := hgs sc' hsc'
        rcases sc' with (p' | p') <;> cases p' <;>
          simp only [GTermCondition.subst, Constraint.termCondition.injEq, reduceCtorEq,
            GTermCondition.isFresh.injEq, GTermCondition.isConst.injEq, SideRecorded] at hde hgc
        rename_i y
        subst hde
        obtain ⟨-, q'', hq'', hu''⟩ := hgc
        have hy : y ∈ lr.rule.params := Node.mem_params_of_side
          (n := Node.ofSubst lr .metaVar) hsc' y (by simp [GTermCondition.metas])
        refine ⟨q'', List.mem_append_right _ hq'', fun θ hθ => ?_⟩
        rw [Node.ofSubst_σ hp, GTermPattern.evalT_subst, hu _ (h.unifies hθ),
          ← GTermPattern.evalT_subst]
        rw [Node.ofSubst_σ hy] at hu''
        exact hu'' θ (hθ.mono fun _ hd => List.mem_append_right _ hd)
      · simp [Constraint.observed] at hA

/-- **An action of the goal's node, observed in its body, is observed by the using context** at
the node it has, up to every solution of the context's equations: the context keeps the
invariant. -/
theorem goalAction (hctx : ActionsUnified registry.theory ctx) {A : GActionPattern Sig}
    (hA : A ∈ (Node.ofSubst lr .metaVar).actions) :
    ∃ B, Constraint.observed B (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s₀) ∈ ctx ∧
      ActsUnified registry.theory ctx (A.subst (useSubst u.termOf (goalMetas g.goal) next.term))
        B := by
  have hacts : (Node.ofSubst lr fun m => ((Node.ofSubst lr .metaVar).σ m).subst
      (useSubst u.termOf (goalMetas g.goal) next.term)).actions =
      (Node.ofSubst lr .metaVar).actions.map
        (·.subst (useSubst u.termOf (goalMetas g.goal) next.term)) :=
    Node.actions_rename (Node.ofSubst lr .metaVar) _
  exact hctx _ _ h.goal_mem _ (by rw [hacts]; exact List.mem_map_of_mem hA)

/-- **Edges joined and actions observed**: a node and an edge of the case rename the leaf's,
whose ends are nodes of the leaf, renamed into the case or the goal's node, which the using
context has; an action of a node of the case is observed where the leaf observes it, renamed, or,
where the goal's body observes it, where the using context observes the action of the node it has
(`goalAction`). -/
theorem unifiedIn
    (hL : UnifiedIn registry.theory (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀)
      (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : UnifiedIn registry.theory ctx ctx) :
    UnifiedIn registry.theory ((Piece.imported g next u leaf).denote registry ++ ctx)
      ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  refine unifiedIn_append.mpr ⟨⟨fun s k t l he => ?_, fun s n hn => ?_⟩,
    hctx.mono fun _ hd => List.mem_append_right _ hd⟩
  · obtain ⟨c, hc, hce⟩ := mem_premiseImport he
    obtain ⟨s₁, t₁, rfl, rfl, rfl⟩ := rename_eq_edge hce
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hL.1 s₁ k t₁ l (List.mem_append_left _ hc)
    have hn := mem_leaf_of_mem_premiseBody hn (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed] at h)
    have hn' := mem_leaf_of_mem_premiseBody hn' (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed] at h)
    refine ⟨_, _, F.subst (useSubst u.termOf (goalMetas g.goal) next.term),
      G.subst (useSubst u.termOf (goalMetas g.goal) next.term), h.mem hn, h.mem hn', ?_, ?_,
      fun θ hθ => ?_⟩
    · rw [Node.conclusion?_rename, hF]; rfl
    · rw [Node.premise?_rename, hG]; rfl
    · rw [GFactPattern.evalT_subst, GFactPattern.evalT_subst]
      exact hu _ (h.unifies hθ)
  · obtain ⟨c, hc, hce⟩ := mem_premiseImport hn
    obtain ⟨s₁, m₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_node hce
    intro A hA
    rw [Node.actions_rename] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
    obtain ⟨B, hB, hu⟩ := hL.2 s₁ m₀ (List.mem_append_left _ hc) A₀ hA₀
    rcases List.mem_append.mp hB with hB | hB
    · refine ⟨B.subst (useSubst u.termOf (goalMetas g.goal) next.term), h.mem hB,
        fun θ hθ => ?_⟩
      rw [GActionPattern.evalT_subst, GActionPattern.evalT_subst]
      exact hu _ (h.unifies hθ)
    · rcases mem_premiseRest hB with ⟨d, -, hd⟩ | ⟨A', hA', hA'e⟩
      · simp [Constraint.observed] at hd
      · simp only [Constraint.observed, Constraint.formula.injEq, NNFFormula.atom.injEq,
          FormulaAtom.action.injEq, true_and] at hA'e
        obtain ⟨rfl, rfl⟩ := hA'e
        obtain ⟨B'', hB'', hu''⟩ := h.goalAction hctx.2 hA'
        refine ⟨B'', List.mem_append_right _ hB'', fun θ hθ => ?_⟩
        rw [GActionPattern.evalT_subst, hu _ (h.unifies hθ), ← GActionPattern.evalT_subst]
        exact hu'' θ (hθ.mono fun _ hd => List.mem_append_right _ hd)

/-- **What orders the leaf with the body behind it orders the case in front of the using
context**, renamed: the body has no ordering, edge or chain. -/
theorem orderedIn {j s : TimeMetaId}
    (ho : OrderedIn (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀) j s) :
    OrderedIn ((Piece.imported g next u leaf).denote registry ++ ctx)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot j)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s) := by
  rcases ho with ho | ⟨k, l, ho | ho⟩
  · exact .inl (h.mem (mem_leaf_of_mem_premiseBody ho (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed, Constraint.ltIdx] at h)))
  · exact .inr ⟨k, l, .inl (h.mem (mem_leaf_of_mem_premiseBody ho (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed] at h)))⟩
  · exact .inr ⟨k, l, .inr (h.mem (mem_leaf_of_mem_premiseBody ho (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed] at h)))⟩

/-- **`KU` premises logged before their node**: a node of the case renames one of the leaf, whose
`KU` premises the leaf logs before it, or the goal's body, whose actions the using context
observes at the node it has (`goalAction`), ordered as the leaf orders them (`orderedIn`). -/
theorem kuPremisesLogged
    (hL : KUPremisesLogged registry.theory (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : KUPremisesLogged registry.theory ctx) (hact : ActionsUnified registry.theory ctx) :
    KUPremisesLogged registry.theory ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s n hn
  rcases List.mem_append.mp hn with hn | hn
  swap
  · exact (hctx s n hn).mono fun _ hd => List.mem_append_right _ hd
  obtain ⟨c, hc, hce⟩ := mem_premiseImport hn
  obtain ⟨s₁, m₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_node hce
  intro l t₁ hl
  rw [Node.premise?_rename] at hl
  obtain ⟨G, hG, hGt⟩ := Option.map_eq_some_iff.mp hl
  cases G with
  | KU t =>
      simp only [GFactPattern.subst, GFactPattern.KU.injEq] at hGt
      subst hGt
      obtain ⟨B, j, hB, hu, ho⟩ := hL s₁ m₀ (List.mem_append_left _ hc) l t hG
      rcases List.mem_append.mp hB with hB | hB
      · refine ⟨B.subst (useSubst u.termOf (goalMetas g.goal) next.term), _, h.mem hB,
          fun θ hθ => ?_, h.orderedIn ho⟩
        have := hu _ (h.unifies hθ)
        rw [← GActionPattern.evalT_subst, ← GActionPattern.evalT_subst] at this
        exact this
      · rcases mem_premiseRest hB with ⟨d, -, hd⟩ | ⟨A', hA', hA'e⟩
        · simp [Constraint.observed] at hd
        · simp only [Constraint.observed, Constraint.formula.injEq, NNFFormula.atom.injEq,
            FormulaAtom.action.injEq, true_and] at hA'e
          obtain ⟨rfl, rfl⟩ := hA'e
          obtain ⟨B'', hB'', hu''⟩ := h.goalAction hact hA'
          refine ⟨B'', _, List.mem_append_right _ hB'', fun θ hθ => ?_, h.orderedIn ho⟩
          have := hu _ (h.unifies hθ)
          rw [← GActionPattern.evalT_subst, ← GActionPattern.evalT_subst] at this
          exact this.trans (hu'' θ (hθ.mono fun _ hd => List.mem_append_right _ hd))
  | _ => simp [GFactPattern.subst] at hGt

/-- **Normal-form conditions as the checker writes them**: a condition of the case renames one of
the leaf, which is so, and the check at the use gives each of its metavariables a pattern with
normal-form instances under normal values (`PremiseUse.safe`, `Constraint.renameSafe`): the goal,
a node, has no normal-form condition whose metavariables the check could take as known
(`knownMetasAt`), and is no condition of the leaf either. -/
theorem normalConditions
    (hL : NormalConditions registry.theory (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : NormalConditions registry.theory ctx) :
    NormalConditions registry.theory ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨c, hc, rfl⟩ := mem_premiseImport hd
    have h₀ := hL c (List.mem_append_left _ hc)
    have hs := h.safe c hc
    have hknown : knownMetasAt g.goal ctx u.termOf = [] := by
      rw [h.goal]
      simp [knownMetasAt, irreducibles]
    cases c with
    | irreducible q =>
        rw [show g.goal.contains (.irreducible q) = false by rw [h.goal]; simp, Bool.false_or,
          hknown] at hs
        simp only [Constraint.renameSafe, List.contains_nil, Bool.false_or] at hs
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at h₀
        show Constraint.normalShapedB _ (Constraint.irreducible (q.subst _)) = true
        simp only [Constraint.normalShapedB, Bool.and_eq_true]
        exact ⟨h₀.1, appliedNormalB_subst _ h₀.2 fun m hm => List.all_eq_true.mp hs m hm⟩
    | irreducibleAC q =>
        rw [show g.goal.contains (.irreducibleAC q) = false by rw [h.goal]; simp, Bool.false_or,
          hknown] at hs
        simp only [Constraint.renameSafe, List.contains_nil, Bool.false_or] at hs
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at h₀
        show Constraint.normalShapedB _ (Constraint.irreducibleAC (q.subst _)) = true
        simp only [Constraint.normalShapedB, Bool.and_eq_true]
        exact ⟨h₀.1, appliedNormalB_subst _ h₀.2 fun m hm => List.all_eq_true.mp hs m hm⟩
    | _ => rfl
  · exact hctx d hd

/-- **Chains start at deconstructions**: a chain of the case renames one of the leaf, whose start
is a node of the leaf, renamed with its rule. -/
theorem chainStarts
    (hL : ChainStarts (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : ChainStarts ctx) :
    ChainStarts ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s k t l hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c, hc', hce⟩ := mem_premiseImport hc
    obtain ⟨s₁, t₁, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hce
    obtain ⟨n, hn, hr⟩ := hL s₁ k t₁ l (List.mem_append_left _ hc')
    exact ⟨_, h.mem (mem_leaf_of_mem_premiseBody hn (fun _ h => by cases h)
      (fun _ _ h => by simp [Constraint.observed] at h)), hr⟩
  · obtain ⟨n, hn, hr⟩ := hctx s k t l hc
    exact ⟨n, List.mem_append_right _ hn, hr⟩

/-- **Chains run between `KD` positions**: a chain of the case renames one of the leaf, whose ends
are nodes of the leaf, renamed with their rules. -/
theorem chainsAtKD
    (hL : ChainsAtKD (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : ChainsAtKD ctx) :
    ChainsAtKD ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s k t l hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c, hc', hce⟩ := mem_premiseImport hc
    obtain ⟨s₁, t₁, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hce
    obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := hL s₁ k t₁ l (List.mem_append_left _ hc')
    exact ⟨⟨_, h.mem (mem_leaf_of_mem_premiseBody hn (fun _ h => by cases h)
        (fun _ _ h => by simp [Constraint.observed] at h)), hk⟩,
      _, h.mem (mem_leaf_of_mem_premiseBody hm (fun _ h => by cases h)
        (fun _ _ h => by simp [Constraint.observed] at h)), hl⟩
  · obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := hctx s k t l hc
    exact ⟨⟨n, List.mem_append_right _ hn, hk⟩, m, List.mem_append_right _ hm, hl⟩

/-- **Steps without actions followed**: a node of the case renames one of the leaf, which the leaf
follows by an edge or a chain, renamed into the case. -/
theorem followed (hL : Followed (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : Followed ctx) :
    Followed ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro s n hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨c, hc, hce⟩ := mem_premiseImport hn
    obtain ⟨s₁, m₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_node hce
    intro ha hkd
    obtain ⟨k, t, l, he | he⟩ := hL s₁ m₀ (List.mem_append_left _ hc) ha hkd
    · exact ⟨k, _, l, .inl (h.mem (mem_leaf_of_mem_premiseBody he (fun _ h => by cases h)
        (fun _ _ h => by simp [Constraint.observed] at h)))⟩
    · exact ⟨k, _, l, .inr (h.mem (mem_leaf_of_mem_premiseBody he (fun _ h => by cases h)
        (fun _ _ h => by simp [Constraint.observed] at h)))⟩
  · exact (hctx s n hn).mono fun _ hd => List.mem_append_right _ hd

/-- **An invariant of formulas whose test a capture-free substitution keeps**: a formula of the
case renames one of the leaf, capture-free (`PremiseUse.safe`). -/
theorem ofFormulas {ok : NNFFormula Sig → Bool} {hatom : ∀ b a, ok (.atom b a) = true}
    (hsubst : ∀ {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
      {ρ : TimeMetaId → TimeMetaId}, φ.captureFree σ ρ = true → ok φ = true →
        ok (φ.subst σ ρ) = true)
    (hL : (LocalInv.ofFormulas ok hatom).Holds
      (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : (LocalInv.ofFormulas ok hatom).Holds ctx) :
    (LocalInv.ofFormulas ok hatom).Holds
      ((Piece.imported g next u leaf).denote registry ++ ctx) := by
  intro d hd φ hφ
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨c, hc, rfl⟩ := mem_premiseImport hd
    cases c with
    | formula ψ =>
        simp only [GraphSource.renameAt, Constraint.rename, Constraint.formula.injEq] at hφ
        subst hφ
        have hs := h.safe _ hc
        rw [show g.goal.contains (.formula ψ) = false by rw [h.goal]; simp, Bool.false_or] at hs
        simp only [Constraint.renameSafe] at hs
        exact hsubst hs (hL _ (List.mem_append_left _ hc) ψ rfl)
    | _ => simp [GraphSource.renameAt, Constraint.rename] at hφ
  · exact hctx d hd φ hφ

/-- **The case keeps the invariant in front of the using context**, field by field: a constraint
of the case renames one of the leaf, and what makes it good in the leaf with the goal's body
behind it is renamed into the case, is the goal's node, which the using context has, or is a part
of the body, whose counterpart the using context records for the node it has. -/
theorem invariant (hL : Invariant registry (leaf ++ premiseRest (Node.ofSubst lr .metaVar) s₀))
    (hctx : Invariant registry ctx) :
    Invariant registry ((Piece.imported g next u leaf).denote registry ++ ctx) :=
  have dL := decidedIn_false_of_adjEdges hL.decidedFormulas hL.noAdjacency
  have dctx := decidedIn_false_of_adjEdges hctx.decidedFormulas hctx.noAdjacency
  have dC := holds_decidedInv.mp (h.ofFormulas (fun hcf hok => decidedOK_subst hcf hok)
    (holds_decidedInv.mpr dL) (holds_decidedInv.mpr dctx))
  have hU := h.unifiedIn ⟨hL.edgesUnified, hL.actionsUnified⟩
    ⟨hctx.edgesUnified, hctx.actionsUnified⟩
  { shape := h.shape hL.shape hctx.shape
    nodesOfRegistry := PremiseUse.nodesOfRegistry hL.nodesOfRegistry hctx.nodesOfRegistry
    takersCover := PremiseUse.takersCover hctx.takersCover
    sidesRecorded := h.sidesRecorded hL.sidesRecorded hctx.sidesRecorded
    actionsUnified := hU.2
    edgesUnified := hU.1
    kuPremisesLogged := h.kuPremisesLogged hL.kuPremisesLogged hctx.kuPremisesLogged
      hctx.actionsUnified
    normalConditions := h.normalConditions hL.normalConditions hctx.normalConditions
    chainStarts := h.chainStarts hL.chainStarts hctx.chainStarts
    chainsAtKD := h.chainsAtKD hL.chainsAtKD hctx.chainsAtKD
    followed := h.followed hL.followed hctx.followed
    guardedUniversals := guardedIn_iff.mp (holds_guardedInv.mp
      (h.ofFormulas (fun hcf hok => (universalsDecided_subst hcf false).trans hok)
        (holds_guardedInv.mpr (guardedIn_iff.mpr hL.guardedUniversals))
        (holds_guardedInv.mpr (guardedIn_iff.mpr hctx.guardedUniversals))))
    guardsArgwise := (holds_guardsArgwiseInv.mp
      (h.ofFormulas (fun hcf hok => argwiseOK_subst hcf hok)
        (holds_guardsArgwiseInv.mpr
          ⟨hL.guardsArgwise, guardedIn_iff.mpr hL.guardedUniversals⟩)
        (holds_guardsArgwiseInv.mpr
          ⟨hctx.guardsArgwise, guardedIn_iff.mpr hctx.guardedUniversals⟩))).1
    decidedFormulas := dC.weaken
    noAdjacency := adjEdges_eq_nil_of_decided dC
    bindersOccur := holds_bindersInv.mp
      (h.ofFormulas (fun hcf hok => (bindersOccur_subst hcf).trans hok)
        (holds_bindersInv.mpr hL.bindersOccur) (holds_bindersInv.mpr hctx.bindersOccur)) }

end PremiseUse

end Transport

/-! ## A case of a premise source the scope admits keeps the invariant -/

/-- **A use at a premise binds patterns that pass a test where the context does**: it matches the
goal's node against the first node at the premise's slot, whose instance passes the test. -/
theorem useAtPremise?_passes {P : ShapeTest Sig} {ctx : Ctx Sig} (hctx : Passes P ctx)
    {g : GraphSource Sig} {n : Node Sig} {t : TimeMetaId} {l : Nat} {u : EntryUse Sig}
    (hn : (nodesAt ctx t).head? = some n) (hu : g.useAtPremise? n t l = some u) :
    SubstPasses P u.termOf := by
  unfold GraphSource.useAtPremise? at hu
  split at hu
  · split at hu
    · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
      exact (matchTermPatList_passes hσ (Node.passes_iff.mp (head_nodesAt_passes hctx hn)).2
        nofun).toSubst
    · cases hu
  · cases hu

/-- **A case of a premise source the scope admits keeps the invariant in front of the using
context**, over every carrier: the source keeps the invariant with its goal's body behind its
cases (`GraphSource.PremiseKeepsInvariant`), the check at the use gives what the case's transport
reads (`PremiseUse.invariant`), and the checker writes the case in normal form, which keeps the
invariant (`Respelled.case`, `Invariant.respells`). -/
theorem PremiseImported.invariant {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)}
    (hD : ∀ g ∈ sources, g.InScope registry) {next : Supply} {ctx : Ctx Sig}
    {c : Supply × Ctx Sig} (h : PremiseImported registry sources next ctx c)
    (hctx : Invariant registry ctx) : Invariant registry c.2 := by
  obtain ⟨g, hg, n, t, l, u, cs, leaf, hn, hu, hcs, hleaf, happ, rfl⟩ := h
  have hP := (hD g hg).premiseKeepsInvariant (GraphSource.premise_ne_none_of_useAtPremise? hu)
  obtain ⟨s₀, lr, hg0⟩ := hP.goal
  simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
  have hU : PremiseUse registry g next ctx u leaf s₀ lr :=
    { goal := hg0
      goalAt := happ.1.1
      safe := fun c hc => List.all_eq_true.mp (List.all_eq_true.mp happ.2 leaf hleaf) c hc
      passes := useAtPremise?_passes hctx.shape hn hu }
  have hL := hP.keeps u ctx cs hcs leaf hleaf
  rw [premiseBody_eq hg0] at hL
  simp only [GraphSource.caseAt]
  exact .ofConjunction <| (Invariant.respells registry).respell (Respelled.case _ next _ ctx)
    (hU.invariant hL hctx).toConjunction

/-- **The invariant holds at every context the checker reaches** from a seed that keeps it, where
every graph source of the data is one the scope admits (`GraphSource.InScope`): its action sources
keep it with their goals behind their cases, as for `Reached.invariantOn`, and a case of its
premise sources keeps it in front of the using context (`PremiseImported.invariant`), where the
tables of variants have their laws (`TableLaws`), over every carrier: one run of the generic
theorem (`Reached.holdsP`), the invariant kept respelled (`Invariant.respells`). -/
theorem Reached.invariantInScope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (ht : TableLaws registry) (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true) (hsv : registry.sidesOnVariablesB = true)
    (hku : E.kuLogged = true) (hD : ∀ g ∈ D.graphSources, g.InScope registry)
    (hseed : Invariant registry ctx₀) (h : Reached registry D ctx₀ ctx) :
    Invariant registry ctx :=
  have hA : ∀ g ∈ D.graphSources.filter (·.premise.isNone), g.KeepsInvariant registry :=
    fun g hg => by
      obtain ⟨hg, hp⟩ := List.mem_filter.mp hg
      exact (hD g hg).keepsInvariant (Option.isNone_iff_eq_none.mp hp)
  .ofConjunction (h.holdsP ht
    (fun p => Piece.Keeps.ofActionSources (Invariant.keeps registry hrules
      (.of_attackerRulesB ha) hsv hku ht.tablesPass ht.normalApplied
      (GraphSource.KeepsInvariant.onSources hA) p))
    (Invariant.rewrites registry) (Invariant.replaces registry) (Invariant.marks registry)
    (Invariant.respells registry)
    (fun hp hc => (hp.invariant hD (.ofConjunction hc)).toConjunction)
    hseed.toConjunction)

/-! ## What the statements take of the contexts the checker reaches

Three conclusions of the generic theorem on the contexts the checker reaches (`Reached.holdsP`),
each stated for any carrier: the proofs give them where the tables of variants have their laws
(`TableLaws`), which the carrier's certificate holds (`CarrierCertificate.tables`), for every
carrier, the checker writing what it adds in normal form (`Invariant.respells`):
`Reached.invariantInScope`, `Reached.noLast`, `Reached.holds_seed_withoutLast`.  Every proof of
the completeness statements reads them through the certificate (`CarrierCertificate.invariant`,
`CarrierCertificate.noLast`, `CarrierCertificate.seedRealized`).  Each admits premise sources
beside action sources. -/

/-- **Every context the checker reaches keeps the invariant**, from a seed that keeps it, on a
registry whose rules pass the shape tests of the scope, with the attacker's rules, whose side
conditions are sort conditions on variables, with evidence that every rule concluding a `KU` logs
it, where every graph source of the data is one the scope admits (`GraphSource.InScope`): the
conclusion of `Reached.invariantInScope`, for any carrier. -/
def InvariantOnReached (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ (E : RegistryEvidence registry) {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig},
    RulesPass ShapeTest.scope registry → registry.attackerRulesB = true →
    registry.sidesOnVariablesB = true → E.kuLogged = true →
    (∀ g ∈ D.graphSources, g.InScope registry) → Invariant registry ctx₀ →
    @Reached Sig registry _ E D ctx₀ ctx → Invariant registry ctx

/-- **Every context the checker reaches from a seed without a last position has none**, where
the cases of the data's graph sources have none: the conclusion of `Reached.noLast`, for any
carrier. -/
def NoLastOnReached (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ (E : RegistryEvidence registry) {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig},
    (∀ g ∈ D.graphSources, g.CasesNoLast) →
    NoLast ctx₀ → @Reached Sig registry _ E D ctx₀ ctx → NoLast ctx

/-- **A realization of a context the checker reaches, its last positions aside, realizes the
seed but its last positions**: the conclusion of `Reached.holds_seed_withoutLast`, for any
carrier. -/
def SeedRealizedOnReached (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ (E : RegistryEvidence registry) {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig},
    @Reached Sig registry _ E D ctx₀ ctx →
    ∀ {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
      {π : Nat → Nat → Option (Nat × Nat)},
      (∀ c ∈ ctx, c.isLast = false → c.holds registry dt tv iv π) →
      ∃ tv' : Sig.TermValuation, ∀ c ∈ ctx₀, c.isLast = false → c.holds registry dt tv' iv π

/-- **Every context the checker reaches from a seed without records of opened existentials keeps
the invariant of the records** (`solvedInv`): the conclusion of `Reached.holds_solvedInv`, for any
carrier. -/
def SolvedOnReached (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ (E : RegistryEvidence registry) {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig},
    (∀ c ∈ ctx₀, c.isSolved = false) → @Reached Sig registry _ E D ctx₀ ctx →
      (solvedInv registry).Holds ctx

/-- **Where the tables of variants have their laws, every context the checker reaches keeps the
invariant** (`Reached.invariantInScope`), over every carrier: Diffie–Hellman's with a layer of a
model's equations, WireGuard's among them, whose laws the frontend proves
(`{registry}_tableLaws`). -/
theorem TableLaws.invariantOnReached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TableLaws registry) : InvariantOnReached registry :=
  fun E _ _ _ hrules ha hsv hku hD hseed h =>
    @Reached.invariantInScope Sig registry _ E _ _ _ ht hrules ha hsv hku hD hseed h

/-- **Where the tables of variants have their laws, no context the checker reaches from a seed
without a last position has one** (`Reached.noLast`), over every carrier. -/
theorem TableLaws.noLastOnReached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TableLaws registry) : NoLastOnReached registry :=
  fun E _ _ _ hsrc h₀ h => @Reached.noLast Sig registry _ E _ _ _ ht hsrc h₀ h

/-! ## A table of premise goals of the scope -/

/-- **The goal of a premise entry with its body keeps the invariant**: the node of a rule of the
registry with a metavariable for each parameter, its side conditions recorded and its actions
observed (`nodeBody`), where the rule has no `KU` premise, and logs an action or neither reads nor
concludes a `KD`, as every protocol rule does. -/
theorem Invariant.premiseSeed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hrules : RulesPass ShapeTest.scope registry) (hsv : registry.sidesOnVariablesB = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    (hku : ∀ P ∈ lr.rule.premises, ∀ t, P ≠ .KU t)
    (hfol : lr.rule.actions = [] →
      (DeconstructionFirst.readsKD lr.rule || DeconstructionFirst.concludesKD lr.rule) = false)
    (s : TimeMetaId) : Invariant registry (nodeBody (Node.ofSubst lr .metaVar) s) := by
  have hn : (Node.ofSubst lr (.metaVar : TermMetaId → Sig.GTermPattern)).passes
      ShapeTest.scope = true :=
    Node.passes_ofSubst (hrules lr hlr) fun _ => rfl
  have hnode : ∀ {s' : TimeMetaId} {n : Node Sig},
      Constraint.node s' n ∈ nodeBody (Node.ofSubst lr .metaVar) s →
        s' = s ∧ n = Node.ofSubst lr .metaVar := by
    intro s' n h
    simpa [nodeBody, Constraint.observed] using h
  have hoff : ∀ c ∈ nodeBody (Node.ofSubst lr .metaVar) s, (c.cat == .formula) = false :=
    fun c hc => by rcases cat_nodeBody hc with h | h | h <;> simp [h]
  have hno : ∀ c ∈ nodeBody (Node.ofSubst lr .metaVar) s,
      c.cat ≠ .normal ∧ c.cat ≠ .chain :=
    fun c hc => by rcases cat_nodeBody hc with h | h | h <;> simp [h]
  have hdec : DecidedIn registry.theory false (nodeBody (Node.ofSubst lr .metaVar) s) :=
    holds_decidedInv.mp fun c hc => (decidedInv registry.theory false).off (hoff c hc)
  exact
    { shape := nodeBody_passes hn s
      nodesOfRegistry := fun _ _ h => by obtain ⟨-, rfl⟩ := hnode h; exact hlr
      takersCover := fun _ _ h => by obtain ⟨-, rfl⟩ := hnode h; exact nodeCovers_ofSubst _ _
      sidesRecorded := fun _ _ h => by
        obtain ⟨-, rfl⟩ := hnode h
        exact NodeSidesWritten.recorded (nodeSidesWritten_nodeBody (onVariable_of_mem hsv hlr)
          (fun c hc m hm => by
            simpa [Node.ofSubst] using Node.lt_paramCeil
              (Node.mem_params_of_side (n := Node.ofSubst lr .metaVar) hc m hm)) s)
      actionsUnified := (unifiedIn_nodeBody (T := registry.theory) fun _ hc => hc).2
      edgesUnified := (unifiedIn_nodeBody (T := registry.theory) fun _ hc => hc).1
      kuPremisesLogged := fun _ _ h l t hl => by
        obtain ⟨-, rfl⟩ := hnode h
        rw [Node.premise?_ofSubst] at hl
        obtain ⟨P, hP, hPt⟩ := Option.map_eq_some_iff.mp hl
        cases P with
        | KU t' => exact absurd rfl (hku _ (List.mem_of_getElem? hP) t')
        | _ => simp [GFactPattern.subst] at hPt
      normalConditions := fun c hc => Constraint.normalShapedB_of_cat _ (hno c hc).1
      chainStarts := fun _ _ _ _ h => absurd rfl (hno _ h).2
      chainsAtKD := fun _ _ _ _ h => absurd rfl (hno _ h).2
      followed := fun _ _ h ha hkd => by
        obtain ⟨-, rfl⟩ := hnode h
        exact absurd ((hfol ha).symm.trans hkd) Bool.false_ne_true
      guardedUniversals := guardedIn_iff.mp (holds_guardedInv.mp fun c hc =>
        guardedInv.off (hoff c hc))
      guardsArgwise := (holds_guardsArgwiseInv.mp fun c hc =>
        (guardsArgwiseInv registry.theory).off (hoff c hc)).1
      decidedFormulas := hdec.weaken
      noAdjacency := adjEdges_eq_nil_of_decided hdec
      bindersOccur := holds_bindersInv.mp fun c hc => bindersInv.off (hoff c hc) }

/-- An open leaf of an entry without seeds is one of the leaves the plan checker returns for
it. -/
theorem _root_.Tamalean.Core.Refutation.Checker.SourceEntry.mem_leafCtxs_of_mem_cases
    {e : SourceEntry Sig} (h₀ : e.seeds = []) {leaf : Ctx Sig} (h : leaf ∈ e.cases) :
    leaf ∈ e.leafCtxs := by
  obtain ⟨⟨l, b⟩, hl, hlb⟩ := List.mem_filterMap.mp h
  cases b
  · cases hlb
    simp only [SourceEntry.unseed, h₀, List.isEmpty_nil, ite_true]
    exact List.mem_map_of_mem hl
  · cases hlb

/-- **The goal of a premise entry, as the scope asks it** (`SourceEntry.premiseScopeB`): one node,
with a metavariable for each parameter of its rule (`Search.premiseGoal`), of a rule of the registry
that has no `KU` premise and logs an action or neither reads nor concludes a `KD`, as every
protocol rule does, so that the goal with its body keeps the invariant (`Invariant.premiseSeed`). -/
def _root_.Tamalean.Core.Refutation.Checker.SourceEntry.premiseGoalB
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] (e : SourceEntry Sig) : Bool :=
  match e.goal with
  | [.node _ n] => decide (n.inst = (Node.ofSubst n.rule .metaVar).inst) &&
      decide (n.rule ∈ registry.rules) &&
      n.rule.rule.premises.all (fun P => match P with | .KU _ => false | _ => true) &&
      (!n.rule.rule.actions.isEmpty ||
        !(DeconstructionFirst.readsKD n.rule.rule || DeconstructionFirst.concludesKD n.rule.rule))
  | _ => false

/-- **The body of a premise entry's goal**: the side conditions and actions of its node
(`premiseRest`); nothing for another entry. -/
def _root_.Tamalean.Core.Refutation.Checker.SourceEntry.premiseBody (e : SourceEntry Sig) :
    Ctx Sig :=
  match e.goal with
  | [.node s n] => premiseRest n s
  | _ => []

/-- **A leaf with the goal's body behind it, as the plan checker writes it from the goal with the
body**: the leaf without the sort conditions the body has, which a case does not add again
(`dropKnownSorts`), and the body behind it.  It has the constraints of the leaf and the body
(`mem_leafWithBody`). -/
def leafWithBody (body leaf : Ctx Sig) : Ctx Sig :=
  leaf.filter (fun c => !(c.isSort && body.contains c)) ++ body

theorem mem_leafWithBody {body leaf : Ctx Sig} {c : Constraint Sig} :
    c ∈ leafWithBody body leaf ↔ c ∈ leaf ++ body := by
  simp only [leafWithBody, List.mem_append, List.mem_filter]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · by_cases hb : (c.isSort && body.contains c) = true
      · exact .inr (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hb).2)
      · refine .inl ⟨h, ?_⟩
        cases hcs : c.isSort <;> simp_all
    · exact .inr h

/-- **An entry of a premise goal is in the scope, as one test**, with the criteria data `D` the
table is computed with: no seeds; a premise goal (`SourceEntry.premise?`,
`SourceEntry.premiseGoalB`);
no leaf closed in Lean's context; the plan's data pass the shape tests of the scope; every case
has a node at a slot from the goal's ceiling up (`GraphSource.PremiseCasesFresh`); and **the
plan checker returns the entry's leaves with the goal's body behind them, from the goal with the
body behind it** (`SourceEntry.premiseBody`), the kernel's verdict on the entry's plan a second
time.  The checker does not add again a sort condition the body has, so each leaf comes without
those (`leafWithBody`).  An entry whose plan substitutes into a metavariable of the goal's node,
or reads its actions or side conditions, fails the last test, and the scope does not admit it. -/
def _root_.Tamalean.Core.Refutation.Checker.SourceEntry.premiseScopeB
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig)
    (e : SourceEntry Sig) : Bool :=
  e.seeds.isEmpty && e.premise?.isSome && e.premiseGoalB registry && e.closed.isEmpty &&
    e.plan.dataPasses .noDestructor && e.plan.dataPasses (.concrete GTerm.unprimed) &&
    e.plan.dataPasses .wellFormed &&
    e.cases.all (fun leaf => leaf.any fun c => match c with
      | .node s _ => decide (ctxSlotCeil e.goal ≤ s.val)
      | _ => false) &&
    decide (checkLeafPlan registry D (e.goal ++ e.premiseBody) e.plan =
      some (e.leafCtxs.map (leafWithBody e.premiseBody)))

/-- **A table of premise goals of the scope**, computed with the criteria data `D`, data without
graph sources, under the checks as the registry's evidence, where every rule concluding a `KU`
logs it: every entry passes the test of the scope (`SourceEntry.premiseScopeB`).  Its entries, as
premise sources (`SourceEntry.graphSourcesWithPremises`), keep the invariant
(`PremiseTableScope.premiseKeepsInvariant`).  The empty table is one. -/
structure PremiseTableScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (table : List (SourceEntry Sig)) : Prop where
  /-- Every rule concluding a `KU` logs it, as in the model (`ModelScope.kuLogged`). -/
  kuLogged : registry.kuLoggedB = true
  /-- The table is computed without graph sources. -/
  noSources : D.graphSources = []
  /-- Every entry passes the test of the scope. -/
  entries : ∀ e ∈ table, e.premiseScopeB registry D = true

section PremiseTableScope

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {table : List (SourceEntry Sig)}

/-- **What the test of the scope says of an entry of a premise goal**, as Props. -/
theorem _root_.Tamalean.Core.Refutation.Checker.SourceEntry.premiseScopeB_spec
    {e : SourceEntry Sig} (h : e.premiseScopeB registry D = true) :
    e.seeds = [] ∧ e.premise?.isSome = true ∧ e.closed = [] ∧
      e.plan.dataPasses ShapeTest.scope = true ∧
      (∀ leaf ∈ e.cases, ∃ s n, Constraint.node s n ∈ leaf ∧
        ctxSlotCeil e.goal ≤ s.val) ∧
      checkLeafPlan registry D (e.goal ++ e.premiseBody) e.plan =
        some (e.leafCtxs.map (leafWithBody e.premiseBody)) ∧
      ∃ s lr, e.goal = [.node s (Node.ofSubst lr .metaVar)] ∧ lr ∈ registry.rules ∧
        (∀ P ∈ lr.rule.premises, ∀ t, P ≠ .KU t) ∧
        (lr.rule.actions = [] →
          (DeconstructionFirst.readsKD lr.rule || DeconstructionFirst.concludesKD lr.rule) =
            false) := by
  simp only [SourceEntry.premiseScopeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hp⟩, hg⟩, hc⟩, hnd⟩, hun⟩, hwf⟩, hfr⟩, hchk⟩ := h
  refine ⟨List.isEmpty_iff.mp hs, hp, List.isEmpty_iff.mp hc,
    LeafPlan.dataPasses_scope hnd hun hwf, fun leaf hl => ?_, hchk, ?_⟩
  · obtain ⟨c, hc, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfr leaf hl)
    cases c with
    | node s n => exact ⟨s, n, hc, of_decide_eq_true hd⟩
    | _ => cases hd
  · unfold SourceEntry.premiseGoalB at hg
    split at hg
    · rename_i s n hgoal
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, List.all_eq_true] at hg
      obtain ⟨⟨⟨hinst, hlr⟩, hku⟩, hfol⟩ := hg
      have hn : n = Node.ofSubst n.rule .metaVar := by
        cases n with
        | mk r i => simp only at hinst; subst hinst; rfl
      refine ⟨s, n.rule, by rw [hgoal, ← hn], hlr, fun P hP t hPt => ?_, fun ha => ?_⟩
      · have := hku P hP
        rw [hPt] at this
        cases this
      · rcases hfol with h | h
        · exact absurd ha h
        · simpa using h
    · cases hg

/-- **The entries of a table of premise goals of the scope bring conditions at heads where the law
holds**, as premise sources or action sources, over a carrier whose tables have their laws and
the law at the heads of their normal-form patterns: each entry's leaves, with the goal's body
behind them, are the plan checker's from the goal with its body, without graph sources
(`SourceEntry.premiseScopeB`), a start without normal-form conditions: a node, its side conditions
and its actions (`checkLeafPlan_normalHeads`). -/
theorem PremiseTableScope.headsKept (hp : PremiseTableScope registry D table)
    (ht : TableLaws registry) (hT : registry.theory.TableHeadsKept) {e : SourceEntry Sig}
    (he : e ∈ table) (premise : Option Nat) :
    (e.toGraphSource premise).HeadsKept registry.theory := by
  obtain ⟨-, -, -, hd, -, hchk, s, lr, hgoal, -, -, -⟩ :=
    SourceEntry.premiseScopeB_spec (hp.entries e he)
  have hrest : e.premiseBody = premiseRest (Node.ofSubst lr .metaVar) s := by
    simp [SourceEntry.premiseBody, hgoal]
  refine SourceEntry.headsKept_of_leaves (fun l hl c hc => ?_) premise
  refine checkLeafPlan_normalHeads (H := e.goal.normalHeads) ht hT
    (fun g hg => by rw [hp.noSources] at hg; nomatch hg) hd hchk (fun c hc => ?_)
    (leafWithBody e.premiseBody l) (List.mem_map_of_mem hl) c
    (mem_leafWithBody.mpr (List.mem_append_left _ hc))
  rw [hrest, hgoal] at hc
  simp only [premiseRest, List.mem_append, List.mem_singleton, List.mem_map] at hc
  rcases hc with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact .inl trivial

/-- **An entry of a table of premise goals of the scope, as a premise source, keeps the
invariant** (`GraphSource.PremiseKeepsInvariant`), on a registry with the hypotheses of
`Reached.invariantOn`, where every context the checker reaches keeps it (`InvariantOnReached`, the
carrier's certificate): its leaves with the goal's body behind them are contexts the checker
reaches from the goal with its body (the second plan check of `SourceEntry.premiseScopeB`), which
keeps the invariant by the checks (`Invariant.premiseSeed`), without graph sources; and they
bring their normal-form conditions at heads where the law holds (`PremiseTableScope.headsKept`). -/
theorem PremiseTableScope.premiseKeepsInvariant (ht : PremiseTableScope registry D table)
    (hinv : InvariantOnReached registry) (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true) (hsv : registry.sidesOnVariablesB = true)
    {e : SourceEntry Sig} (he : e ∈ table) :
    (e.toGraphSource e.premise?).PremiseKeepsInvariant registry := by
  obtain ⟨hs, hp, -, hd, hfr, hchk, s, lr, hgoal, hlr, hku, hfol⟩ :=
    SourceEntry.premiseScopeB_spec (ht.entries e he)
  have hrest : e.premiseBody = premiseRest (Node.ofSubst lr .metaVar) s := by
    simp [SourceEntry.premiseBody, hgoal]
  have hcases : ∀ u ctx cs, (e.toGraphSource e.premise?).cases u ctx = some cs → cs = e.cases :=
    fun u ctx cs h => by
      simp only [SourceEntry.toGraphSource] at h
      split at h
      · exact (Option.some.inj h).symm
      · cases h
  refine
    { premise := fun h => by
        have h' : e.premise? = none := h
        rw [h'] at hp
        cases hp
      goal := ⟨s, lr, hgoal⟩
      fresh := fun _ u ctx cs hcs leaf hl => hfr leaf (hcases u ctx cs hcs ▸ hl)
      keeps := fun u ctx cs hcs leaf hl => ?_
      headsKept := fun htl hT => ht.headsKept htl hT he _ }
  have hl : leaf ∈ e.cases := hcases u ctx cs hcs ▸ hl
  have hbody : (e.toGraphSource e.premise?).premiseBody =
      premiseRest (Node.ofSubst lr .metaVar) s :=
    premiseBody_eq hgoal
  rw [hbody, ← hrest]
  have hr := checkLeafPlan_reached hd hchk (leafWithBody e.premiseBody leaf)
    (List.mem_map_of_mem (f := leafWithBody e.premiseBody)
      (SourceEntry.mem_leafCtxs_of_mem_cases hs hl))
  have hI := hinv _ hrules ha hsv ht.kuLogged
    (fun g hg => by rw [ht.noSources] at hg; nomatch hg) (by
      rw [hgoal, hrest]
      exact Invariant.premiseSeed hrules hsv hlr hku hfol s) hr
  -- the leaf with the body behind it has the constraints of what the checker reaches
  exact .ofConjunction <| (Invariant.respells registry).respell
    ⟨fun c hc => ⟨c, mem_leafWithBody.mp hc, .inl rfl⟩,
      fun c hc => ⟨c, mem_leafWithBody.mpr hc, .inl rfl⟩⟩ hI.toConjunction

/-- **The cases of an entry of a table of premise goals of the scope have no last position**: its
leaves with the goal's body behind them are contexts the checker reaches from the goal with its
body, which has none, where no context the checker reaches from a seed without one has one
(`NoLastOnReached`, the carrier's certificate). -/
theorem PremiseTableScope.casesNoLast (ht : PremiseTableScope registry D table)
    (hnl : NoLastOnReached registry) {e : SourceEntry Sig} (he : e ∈ table) :
    (e.toGraphSource e.premise?).CasesNoLast := by
  obtain ⟨hs, -, -, hd, -, hchk, s, lr, hgoal, -, -, -⟩ :=
    SourceEntry.premiseScopeB_spec (ht.entries e he)
  intro u ctx cs hcs leaf hl
  have hl : leaf ∈ e.cases := by
    simp only [SourceEntry.toGraphSource] at hcs
    split at hcs
    · exact (Option.some.inj hcs) ▸ hl
    · cases hcs
  have hr := checkLeafPlan_reached hd hchk (leafWithBody e.premiseBody leaf)
    (List.mem_map_of_mem (f := leafWithBody e.premiseBody)
      (SourceEntry.mem_leafCtxs_of_mem_cases hs hl))
  have h₀ : NoLast (e.goal ++ e.premiseBody) := fun t ht' => by
    simp [hgoal, SourceEntry.premiseBody, premiseRest, Constraint.observed] at ht'
  exact fun t ht' => hnl _ (fun g hg => by rw [ht.noSources] at hg; nomatch hg) h₀ hr t
    (mem_leafWithBody.mpr (List.mem_append_left _ ht'))

end PremiseTableScope

end Tamalean.Core.Refutation.Search
