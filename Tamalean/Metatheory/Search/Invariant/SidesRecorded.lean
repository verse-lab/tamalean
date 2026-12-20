module

import Tamalean.Metatheory.Proof.Checker.RenameSound
import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
public import Tamalean.Metatheory.Search.Invariant.Pieces
public import Tamalean.Metatheory.Search.Invariant.Unifiers
public import Tamalean.Metatheory.Normalized.NodeSound
public import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Search.Invariant.Decompositions
import Tamalean.Metatheory.Search.Invariant.Shape
import Tamalean.Metatheory.Search.Invariant.Unified
import Tamalean.Metatheory.Search.SolvedFormSound

/-!
# Every side condition of a node of a context the checker reaches is recorded

A reduction that adds a node of a rule with side conditions adds them next to it, as sort
conditions of the instance (`matchedRuleBody`, `nodeBody`); the other nodes it adds are of rules
without side conditions: `fr`, `isend`, `irecv`, `coerce`, and the deconstruction rules a chain's
step adds (`GProtocolRule.isDeconstruction`).  Every side condition of a rule of the registry is a
sort condition on a variable (`GRuleRegistry.sidesOnVariablesB`): the condition of the node is the
sort of one parameter's pattern.  So every node of a context the checker reaches has its side
conditions recorded (`Invariant.sidesRecorded`), from a seed without nodes and graph sources whose
cases have theirs recorded, with their goal behind them, and whose goals have no node.

A side condition is recorded **over every solution of the context's equations** modulo the
carrier's theory (`Unifies`, as the edges and the actions are, `Invariant/Unified.lean`): the
context has a sort condition of its kind on a pattern to which every solution gives the normal form
of the parameter's pattern (`SideRecorded`).  A substitution and a renaming rewrite a
node's instance and the sort conditions alike, and keep every normal form under the solutions of
the case.  `sortVariants` replaces a sort condition by the one on a variant's result, which every
solution of the case gives the normal form of the condition's term (`ReplaceFits.sortsKept`).  At a
leaf that passes the solved check's condition on equations, the definitions are such a solution,
and over a carrier that commutes with its constructors the two patterns are one after the
definitions (`SelfSided.sidesRecorded`): the form the progress lemmas read (`SidesRecorded`).
Over every carrier they are one at a leaf in normal form where the search has no move, which the
progress lemmas are about (`sidesRecorded_of_eager`, in `Completeness.lean`): the definitions
leave the parameter's pattern alone, and the recorded pattern, a name or a metavariable after
them, is the open normal form of both.

The invariant is one of the framework's (`sidesRecordedInv`, in the category of nodes): a node is
good where its side conditions are recorded in the context, and every piece that adds a node adds
its side conditions next to it, as written (`NodeSidesWritten`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Side conditions recorded -/

/-- **The side condition `c` of the node's rule is written in `X`**: it is a sort condition on a
parameter the instance covers, and `X` has the sort condition of that parameter's pattern.  A
piece that adds a node writes them so. -/
def SideWritten (X : Ctx Sig) (n : Node Sig) : GTermCondition Sig.toGTermSignature → Prop
  | .isFresh (.metaVar m) =>
      m.val < n.inst.length ∧ Constraint.termCondition (.isFresh (n.σ m)) ∈ X
  | .isConst (.metaVar m) =>
      m.val < n.inst.length ∧ Constraint.termCondition (.isConst (n.σ m)) ∈ X
  | _ => False

/-- **Every side condition of the node's rule is written in `X`.** -/
def NodeSidesWritten (X : Ctx Sig) (n : Node Sig) : Prop :=
  ∀ c ∈ n.rule.rule.sideConditions, SideWritten X n c

/-- **The side condition `c` of the node's rule is recorded in `X`, modulo the theory `T`**: it
is a sort condition on a parameter the instance covers, and `X` has a sort condition of its kind
on a pattern to which every solution of `X`'s equations (`Unifies`) gives the normal form of that
parameter's pattern. -/
def SideRecorded (T : GTheory Sig) (X : Ctx Sig) (n : Node Sig) :
    GTermCondition Sig.toGTermSignature → Prop
  | .isFresh (.metaVar m) =>
      m.val < n.inst.length ∧ ∃ q, Constraint.termCondition (.isFresh q) ∈ X ∧
        ∀ θ, Unifies T θ X → (n.σ m).evalT T θ = q.evalT T θ
  | .isConst (.metaVar m) =>
      m.val < n.inst.length ∧ ∃ q, Constraint.termCondition (.isConst q) ∈ X ∧
        ∀ θ, Unifies T θ X → (n.σ m).evalT T θ = q.evalT T θ
  | _ => False

/-- **Every side condition of the node's rule is recorded in `X`**, modulo the theory. -/
def NodeSidesIn (T : GTheory Sig) (X : Ctx Sig) (n : Node Sig) : Prop :=
  ∀ c ∈ n.rule.rule.sideConditions, SideRecorded T X n c

/-- **Every node of `X` has its side conditions recorded in `X`**, modulo the theory: the field of
the invariant (`Invariant.sidesRecorded`). -/
def SelfSided (T : GTheory Sig) (X : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ X → NodeSidesIn T X n

/-- **Every node's side conditions are recorded** as sort conditions of the context, on patterns
that are the side conditions' after the context's definitions: the form the progress lemmas read
of a solved leaf (`SelfSided.sidesRecorded`). -/
def SidesRecorded (T : GTheory Sig) (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → ∀ c ∈ n.sides, ∃ q,
    Constraint.termCondition (sortOn c q) ∈ ctx ∧
      resolveN (ctxDefs T (readCtx ctx)) ((ctxDefs T (readCtx ctx)).length + 1) q =
        resolveN (ctxDefs T (readCtx ctx)) ((ctxDefs T (readCtx ctx)).length + 1)
          (condPattern c)

/-- **A side condition written is recorded**, on the parameter's pattern itself. -/
theorem SideWritten.recorded {T : GTheory Sig} {X : Ctx Sig} {n : Node Sig}
    {c : GTermCondition Sig.toGTermSignature} (h : SideWritten X n c) : SideRecorded T X n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideWritten, SideRecorded] at h ⊢ <;>
    exact ⟨h.1, _, h.2, fun _ _ => rfl⟩

theorem NodeSidesWritten.recorded {T : GTheory Sig} {X : Ctx Sig} {n : Node Sig}
    (h : NodeSidesWritten X n) : NodeSidesIn T X n :=
  fun c hc => (h c hc).recorded

theorem SideWritten.mono {X Y : Ctx Sig} {n : Node Sig} {c : GTermCondition Sig.toGTermSignature}
    (h : SideWritten X n c) (hXY : ∀ d ∈ X, d ∈ Y) : SideWritten Y n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideWritten] at h ⊢ <;>
    exact ⟨h.1, hXY _ h.2⟩

theorem NodeSidesWritten.mono {X Y : Ctx Sig} {n : Node Sig} (h : NodeSidesWritten X n)
    (hXY : ∀ d ∈ X, d ∈ Y) : NodeSidesWritten Y n :=
  fun c hc => (h c hc).mono hXY

/-- A context with more constraints records what a smaller one does: it has its sort conditions,
and its solutions are some of the smaller one's (`Unifies.mono`). -/
theorem SideRecorded.mono {T : GTheory Sig} {X Y : Ctx Sig} {n : Node Sig}
    {c : GTermCondition Sig.toGTermSignature} (h : SideRecorded T X n c)
    (hXY : ∀ d ∈ X, d ∈ Y) : SideRecorded T Y n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at h ⊢
  all_goals
    obtain ⟨hm, q, hq, hu⟩ := h
    exact ⟨hm, q, hXY _ hq, fun θ hθ => hu θ (hθ.mono hXY)⟩

/-- **A side condition recorded stays recorded where each constraint is as the case of
`substituteSlot` writes it**: the map keeps a sort condition and every equation of terms. -/
theorem SideRecorded.map_slotMap {T : GTheory Sig} {X : Ctx Sig} {n : Node Sig}
    {c : GTermCondition Sig.toGTermSignature} (h : SideRecorded T X n c) (s t : TimeMetaId) :
    SideRecorded T (X.map (slotMap s t)) n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at h ⊢
  all_goals
    obtain ⟨hm, q, hq, hu⟩ := h
    exact ⟨hm, q, List.mem_map.mpr ⟨_, hq, slotMap_termCondition s t _⟩,
      fun θ hθ => hu θ (unifies_map_slotMap.mp hθ)⟩

theorem NodeSidesIn.mono {T : GTheory Sig} {X Y : Ctx Sig} {n : Node Sig} (h : NodeSidesIn T X n)
    (hXY : ∀ d ∈ X, d ∈ Y) : NodeSidesIn T Y n :=
  fun c hc => (h c hc).mono hXY

/-- A node of a rule without side conditions has them written everywhere. -/
theorem nodeSidesWritten_of_nil {X : Ctx Sig} {n : Node Sig}
    (h : n.rule.rule.sideConditions = []) : NodeSidesWritten X n := by
  intro c hc
  rw [h] at hc
  cases hc

/-- A context without constraints but formulas, sort conditions and last positions
(`Ctx.formulasSortsAndLastB`)
has no node. -/
theorem selfSided_of_withoutGraphB {T : GTheory Sig} {ctx : Ctx Sig}
    (h : ctx.withoutGraphB = true) : SelfSided T ctx := fun _ _ hn => by
  simpa [Constraint.withoutGraph] using
    List.all_eq_true.mp h _ hn

/-! ## At a solved leaf -/

/-- The condition `c` on the pattern `q`, after the definitions, is met where `c` is, if `q` and
`c`'s term are one after them: `sortMet` reads the term after the definitions only. -/
theorem sortMet_sortOn {v : SolvedForm.View Sig} {c : GTermCondition Sig.toGTermSignature}
    {q : Sig.GTermPattern} (h : v.res q = v.res (condPattern c)) :
    SolvedForm.sortMet v (sortOn c q) = SolvedForm.sortMet v c := by
  cases c <;> simp only [sortOn, SolvedForm.sortMet, condPattern] at h ⊢ <;> rw [h]

/-- **At a leaf that passes the condition on equations, every node's side conditions are recorded
on patterns that are theirs after the definitions**, over a carrier that commutes with its
constructors and at a leaf that passes the scope's shape tests: the resolution solves the leaf's
equations (`unifies_resolve`), so a recorded condition's pattern and the parameter's have one
normal form after the definitions under every valuation, and two patterns without destructors
with one normal form under every valuation are one (`GTermPattern.eq_of_evalT_eq`). -/
theorem SelfSided.sidesRecorded {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : SolvedForm.Certificate Sig} (hs : SelfSided registry.theory ctx)
    (h : SolvedForm.equationFailure registry (SolvedForm.View.of registry (readCtx ctx) cert)
      (readCtx ctx) = none)
    (hT : registry.theory.NormArgwiseOnConstructors) (hsh : Passes ShapeTest.scope ctx) :
    SidesRecorded registry.theory ctx := by
  have hres : ∀ (θ : Sig.TermValuation) (p : Sig.GTermPattern),
      p.evalT registry.theory
          (fun m => ((SolvedForm.View.of registry (readCtx ctx) cert).res (.metaVar m)).eval θ) =
        ((SolvedForm.View.of registry (readCtx ctx) cert).res p).evalT registry.theory θ :=
      fun θ p => by
    simp only [SolvedForm.View.res, GTermPattern.evalT]
    rw [resolveN_eq_subst _ _ p, GTermPattern.eval_subst]
  have hco : ∀ p : Sig.GTermPattern, p.passes ShapeTest.scope = true →
      ((SolvedForm.View.of registry (readCtx ctx) cert).res p).constructorOnly = true := fun p hp =>
    hsh.expand.resolveN_constructorOnly registry.theory _ (GTermPattern.constructorOnly_of_scope hp)
  intro s n hn c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  have hrec := hs s n hn c₀ hc₀
  have hσ := Node.σ_passes (hsh _ hn)
  rcases c₀ with (p | p) <;> cases p <;> simp only [SideRecorded] at hrec
  all_goals
    rename_i m
    obtain ⟨-, q, hq, hu⟩ := hrec
    refine ⟨q, hq, ?_⟩
    show (SolvedForm.View.of registry (readCtx ctx) cert).res q =
      (SolvedForm.View.of registry (readCtx ctx) cert).res (n.σ m)
    have hqp : q.passes ShapeTest.scope = true := hsh _ hq
    exact GTermPattern.eq_of_evalT_eq hT (hco q hqp) (hco _ (hσ m)) fun θ => by
      rw [← hres, ← hres]
      exact (hu _ (SolvedForm.unifies_resolve h θ)).symm

/-! ## A rewriting of the instances -/

/-- The pattern of a parameter of a node whose instance is rewritten pattern by pattern is the
rewritten pattern, where the instance covers it. -/
theorem σ_map_inst {n : Node Sig} {g : Sig.GTermPattern → Sig.GTermPattern} {m : TermMetaId}
    (hm : m.val < n.inst.length) : ({ n with inst := n.inst.map g } : Node Sig).σ m = g (n.σ m) :=
        by
  simp [Node.σ, List.getD_eq_getElem?_getD, hm]

/-- **A map of the constraints that rewrites every instance and every sort condition by one
rewriting of patterns, with equations `Y` in front,** keeps the nodes' side conditions recorded,
where every solution of the case solves the context's equations and the rewriting keeps every
normal form under it, as a substitution does. -/
theorem SelfSided.map {T : GTheory Sig} {X Y : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    {g : Sig.GTermPattern → Sig.GTermPattern}
    (hnode : ∀ c s n', f c = .node s n' →
      ∃ n, c = .node s n ∧ n' = { n with inst := n.inst.map g })
    (hfresh : ∀ p, f (.termCondition (.isFresh p)) = .termCondition (.isFresh (g p)))
    (hconst : ∀ p, f (.termCondition (.isConst p)) = .termCondition (.isConst (g p)))
    (hg : ∀ θ, Unifies T θ (Y ++ X.map f) →
      Unifies T θ X ∧ ∀ p, (g p).evalT T θ = p.evalT T θ)
    (h : SelfSided T X) : ∀ s n', Constraint.node s n' ∈ X.map f →
      NodeSidesIn T (Y ++ X.map f) n' := by
  intro s n' hn' c hc
  obtain ⟨c₀, hc₀, he⟩ := List.mem_map.mp hn'
  obtain ⟨n₀, rfl, rfl⟩ := hnode c₀ s n' he
  have := h _ n₀ hc₀ c hc
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
  all_goals
    obtain ⟨hm, q, hq, hu⟩ := this
    refine ⟨by simpa using hm, g q, ?_, fun θ hθ => ?_⟩
    · first
        | (rw [← hfresh]; exact List.mem_append_right _ (List.mem_map_of_mem hq))
        | (rw [← hconst]; exact List.mem_append_right _ (List.mem_map_of_mem hq))
    · rw [σ_map_inst hm, (hg θ hθ).2, (hg θ hθ).2]
      exact hu θ (hg θ hθ).1

/-! ## The nodes the pieces add -/

/-- **The node of an instance of a rule whose side conditions are on variables has them
written** where the sort conditions of the instance are. -/
theorem nodeSidesWritten_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} {X : Ctx Sig}
    (hv : ∀ c ∈ lr.rule.sideConditions, c.onVariable = true)
    (hX : ∀ c ∈ lr.rule.sideConditions, Constraint.termCondition (c.subst θ) ∈ X) :
    NodeSidesWritten X (Node.ofSubst lr θ) := by
  intro c hc
  have hvc := hv c hc
  have hm := hX c hc
  rcases c with (q | q) <;> cases q <;> simp only [GTermCondition.onVariable] at hvc <;>
    cases hvc <;> simp only [SideWritten]
  all_goals
    rename_i m
    have hp : m ∈ lr.rule.params :=
      Node.mem_params_of_side (n := Node.ofSubst lr θ) hc m (by simp [GTermCondition.metas])
    refine ⟨by simpa [Node.ofSubst] using Node.lt_paramCeil hp, ?_⟩
    rw [Node.ofSubst_σ hp]
    simpa [GTermCondition.subst] using hm

/-- **A node with its sort conditions and actions has its side conditions written**, where they
are on parameters its instance covers. -/
theorem nodeSidesWritten_nodeBody {n : Node Sig}
    (hv : ∀ c ∈ n.rule.rule.sideConditions, c.onVariable = true)
    (hlen : ∀ c ∈ n.rule.rule.sideConditions, ∀ m ∈ c.metas, m.val < n.inst.length)
    (p : TimeMetaId) : NodeSidesWritten (nodeBody n p) n := by
  intro c hc
  have hvc := hv c hc
  have hl := hlen c hc
  have hm : Constraint.termCondition (c.subst n.σ) ∈ nodeBody n p :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hc)))
  rcases c with (q | q) <;> cases q <;> simp only [GTermCondition.onVariable] at hvc <;>
    cases hvc <;> simp only [SideWritten]
  all_goals
    rename_i m
    exact ⟨hl m (by simp [GTermCondition.metas]), by simpa [GTermCondition.subst] using hm⟩

/-- The node of a premise's exploitation has its side conditions written where its side
conditions and actions are: `isend` has none, and the one of `fr` is on its parameter. -/
theorem ExploitNode.sides {X C : Ctx Sig} {s : TimeMetaId} {n : Node Sig} (h : ExploitNode X s n)
    (hX : X ⊆ C) : NodeSidesWritten C n := by
  obtain ⟨t, rfl | rfl, hsub⟩ := h
  · exact nodeSidesWritten_of_nil rfl
  · exact (nodeSidesWritten_nodeBody (by simp [TextbookAttacker.fr, GTermCondition.onVariable])
      (by simp [TextbookAttacker.fr, GTermCondition.metas, GTermPattern.x_id]) s).mono
      fun _ hc => hX (hsub hc)

/-- A deconstruction rule has no side condition. -/
theorem sideConditions_of_isDeconstruction {r : GProtocolRule Sig} (h : r.isDeconstruction = true) :
    r.sideConditions = [] := by
  unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact hc.1.2
  · cases h

/-- The side conditions of the rules of a registry that passes its check are on variables. -/
theorem onVariable_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : registry.sidesOnVariablesB = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules) :
    ∀ c ∈ lr.rule.sideConditions, c.onVariable = true := by
  simp only [GRuleRegistry.sidesOnVariablesB, List.all_eq_true] at h
  exact h lr hlr

/-! ## The cases of a graph source -/

/-- **A sort condition of a case at a use is one the case adds or one of the using context**:
where the case leaves it out as the goal's, or where it is the goal's own, the goal has it, and
the goal occurs at the use (`GraphSource.goalAt`), so the using context has it renamed as the use
renames it, which is how the case renames a constraint of the goal. -/
theorem termCondition_mem_caseAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {gs : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoalAt : gs.goalAt registry ctx u = true) {d : GTermCondition Sig.toGTermSignature}
    (hd : Constraint.termCondition d ∈ (leaf ++ gs.goal).map (gs.renameAt next u)) :
    Constraint.termCondition d ∈ ((gs.kept leaf).map (gs.renameAt next u)) ++ ctx := by
  -- a sort condition of the goal, renamed, is the using context's
  have hgoal : ∀ g ∈ gs.goal, gs.renameAt next u g = Constraint.termCondition d →
      Constraint.termCondition d ∈ ctx := by
    intro g hg hge
    cases g with
    | termCondition d₀ =>
        -- the goal's metavariables are below its ceiling, where the case renames as the use
        have hm : ∀ m ∈ (Constraint.termCondition d₀ : Constraint Sig).termMetas,
            useSubst u.termOf (goalMetas gs.goal) next.term m = u.termOf m := fun m hm => by
          rw [useSubst_of_mem (mem_goalMetas_of_free hg (fun _ h => by cases h) hm)]
        have hfound := GraphSource.found_of_goalAt hgoalAt hg fun _ h => nomatch h
        have hr : (Constraint.termCondition d₀).rename u.termOf u.slotOf =
            Constraint.termCondition d := by
          rw [← hge]
          cases d₀ with
          | isFresh t | isConst t =>
              simp only [Constraint.termMetas] at hm
              simp only [GraphSource.renameAt, Constraint.rename, GTermCondition.subst,
                Constraint.termCondition.injEq, GTermCondition.isFresh.injEq,
                GTermCondition.isConst.injEq]
              exact (GTermPattern.subst_congr t fun m h =>
                hm m (by simpa [GTermCondition.metas] using h)).symm
        rw [hr] at hfound
        have hx : Constraint.termCondition d ∈ ctx.expand := by
          simpa [Constraint.foundInCtx, Constraint.isNode, Constraint.foundIn] using hfound.2
        rcases Ctx.mem_expand hx with h | ⟨s, k, t, l, -, h⟩
        · exact h
        · simp [Constraint.ltIdx] at h
    | _ => simp [GraphSource.renameAt, Constraint.rename] at hge
  rw [List.map_append] at hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hd
    by_cases hin : c ∈ gs.goal
    · exact List.mem_append_right _ (hgoal c hin hce)
    · have hs : c.isSolved = false := by
        cases c <;> first | rfl | simp [GraphSource.renameAt, Constraint.rename] at hce
      rw [← hce]
      exact List.mem_append_left _ (GraphSource.mem_kept_map _ hc hin hs)
  · obtain ⟨g, hg, hge⟩ := List.mem_map.mp hd
    exact List.mem_append_right _ (hgoal g hg hge)

/-- **A case of a graph source keeps the side conditions of its nodes recorded**, where its leaf
does with the goal behind it: the case renames a node's instance and the sort conditions alike,
keeps every sort condition or leaves it to the using context (`termCondition_mem_caseAt`), and a
solution of the case gives, through the renaming, a solution of the leaf with its goal
(`caseAt_unifies`). -/
theorem SelfSided.caseAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoalAt : g.goalAt registry ctx u = true) (h : SelfSided registry.theory (leaf ++ g.goal))
    {s : TimeMetaId} {n' : Node Sig}
    (hn' : Constraint.node s n' ∈ (leaf ++ g.goal).map (g.renameAt next u)) :
    NodeSidesIn registry.theory (((g.kept leaf).map (g.renameAt next u)) ++ ctx) n' := by
  set σ := useSubst u.termOf (goalMetas g.goal) next.term
  intro c hc
  obtain ⟨c₀, hc₀, he⟩ := List.mem_map.mp hn'
  cases c₀ with
  | node s₀ n₀ =>
      simp only [GraphSource.renameAt, Constraint.rename, Constraint.node.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have := h s₀ n₀ hc₀ c hc
      rcases c with (q | q) <;> cases q <;> simp only [SideRecorded] at this ⊢
      all_goals
        rename_i m
        obtain ⟨-, q, hq, hu⟩ := this
        have hp : m ∈ n₀.rule.rule.params :=
          Node.mem_params_of_side (n := n₀) hc m (by simp [GTermCondition.metas])
        refine ⟨by simpa [Node.ofSubst] using Node.lt_paramCeil hp, q.subst σ,
          termCondition_mem_caseAt registry hgoalAt
            (List.mem_map_of_mem (f := g.renameAt next u) hq), fun θ hθ => ?_⟩
        rw [Node.ofSubst_σ hp, GTermPattern.evalT_subst, GTermPattern.evalT_subst]
        exact hu _ (caseAt_unifies registry hgoalAt hθ)
  | _ => simp [GraphSource.renameAt, Constraint.rename] at he

/-! ## The invariant on the framework -/

/-- **The invariant**: a node is good where its side conditions are recorded in the context,
modulo the theory `T`.  It constrains nodes. -/
def sidesRecordedInv (T : GTheory Sig) : LocalInv Sig :=
  .ofNodes (fun C _ n => NodeSidesIn T C n) fun h hC => NodeSidesIn.mono h fun _ hc => hC hc

theorem holds_sidesRecordedInv {T : GTheory Sig} {ctx : Ctx Sig} :
    (sidesRecordedInv T).Holds ctx ↔ SelfSided T ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- **Every piece keeps the invariant**: a step of a rule of the registry writes its side
conditions next to its node, on variables; the other nodes a piece adds are of rules without side
conditions, or of `fr` with its sort condition; a case of a graph source renames a leaf whose
nodes have theirs recorded, with its goal behind it (`SelfSided.caseAt`); every other piece adds
no node. -/
theorem sidesRecorded_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hsv : registry.sidesOnVariablesB = true)
    (ht : (sidesRecordedInv registry.theory).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (sidesRecordedInv registry.theory) := by
  intro p
  cases p
  case step lr u off p base =>
    rintro _ _ _ hf _ _ hp c hc s n rfl
    rcases Piece.node_mem_step registry hc with ⟨rfl, rfl⟩ | h
    · refine NodeSidesWritten.recorded <|
        nodeSidesWritten_ofSubst (onVariable_of_mem hsv hf.1) fun d hd => hp ?_
      exact subset_withExploit registry (unifiedRuleBody lr u off s) base
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun c => Constraint.termCondition
            (c.subst (u.1.toSubstOffset off))) hd))))
    · exact (h.sides hp).recorded
  case recorded lr u off d base =>
    rintro _ _ _ hf _ _ hp c hc s n rfl
    rcases Piece.node_mem_recorded registry hc with ⟨-, rfl⟩ | h
    · rcases hf.2.2.2.1 with ⟨rfl, -⟩ | ⟨-, hdec, -⟩
      · exact (nodeSidesWritten_of_nil rfl).recorded
      · exact (nodeSidesWritten_of_nil (sideConditions_of_isDeconstruction hdec)).recorded
    · exact (h.sides hp).recorded
  case coerce t j =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.node.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact (nodeSidesWritten_of_nil rfl).recorded
  case imported g n u leaf =>
    rintro _ _ _ hf _ hctx hp c hc s n' rfl
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    refine (SelfSided.caseAt registry happ.1.1
      (holds_sidesRecordedInv.mp ((ht g hg).2 _ _ cs hcs leaf hleaf))
      (by
        rw [List.map_append]
        obtain ⟨c, hc', hce⟩ := GraphSource.exists_of_mem_kept_map hc
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc', hce⟩))).mono
      fun d hd => ?_
    exact (List.mem_append.mp hd).elim (fun h => hp h) fun h => hctx h
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The invariant reads the graph up to its slots**: the renaming of a slot keeps a node's
instance, every sort condition and every equation of terms. -/
theorem sidesRecordedInv_keptBySlots {T : GTheory Sig} : (sidesRecordedInv T).KeptBySlots := by
  intro s t C c hc u n hn c' hc'
  obtain ⟨u', rfl, -⟩ := slotMap_eq_node hn
  exact (hc u' n rfl c' hc').map_slotMap s t

/-- **The substitution keeps the invariant**, for every carrier: it rewrites a node's instance and
the sort conditions alike, and keeps every normal form under every solution of the case, which
solves the context's equations (`unifies_of_substitute`). -/
theorem sidesRecorded_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (sidesRecordedInv registry.theory).Rewrites registry where
  substitute {ctx x t X} hf h := by
    refine holds_sidesRecordedInv.mpr fun s n hn => ?_
    rcases List.mem_append.mp hn with hn | hn
    · have := hf.equations _ hn
      simp [Constraint.cat] at this
    · exact SelfSided.map (Y := X) (g := (·.subst (substAt x t)))
        (fun _ _ _ hc => Constraint.substitute_eq_node hc) (fun _ => rfl) (fun _ => rfl)
        (fun θ hθ => ⟨unifies_of_substitute registry.theory hθ (hf.solves θ hθ),
          GTermPattern.evalT_subst_of (evalT_substAt (hf.solves θ hθ))⟩)
        (holds_sidesRecordedInv.mp h) s n hn
  renameSlot {_ s t} _ h := LocalInv.holds_map_slots sidesRecordedInv_keptBySlots s t h
  drop {C x t} hf h := fun c hc s n hn d hd => by
    subst hn
    obtain ⟨hcC, hxc⟩ := mem_filter_drop hf hc
    have := h _ hcC s n rfl d hd
    rcases d with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
    all_goals
      obtain ⟨hm, q, hq, hu⟩ := this
      refine ⟨hm, q, mem_filter_drop_of_cat hq (by simp [Constraint.cat]),
        evalT_eq_of_dropDefinition hf (fun _ => GTermPattern.evalT_update_of_not_mem
          fun hx => hxc (Node.mem_metas_of_param (Node.mem_params_of_side hd _ (by
            simp [GTermCondition.metas])) hx))
          (fun _ => GTermPattern.evalT_update_of_not_mem fun hx => hf.2 _ hq rfl (by
            simpa [Constraint.termMetas, GTermCondition.metas] using hx)) hu⟩
  dropSlot {C s t} _ h := fun c hc u n hn d hd => by
    subst hn
    have := h _ (List.mem_filter.mp hc).1 u n rfl d hd
    rcases d with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
    all_goals
      obtain ⟨hm, q, hq, hu⟩ := this
      exact ⟨hm, q, mem_filter_dropSlot hq (fun _ _ h => by cases h),
        fun θ hθ => hu θ (unifies_of_filter_dropSlot hθ)⟩

/-- **Every replacement keeps the invariant**, for every carrier: it adds no node, every solution
of its equations solves those of its context (`ReplaceFits.solves`), and a sort condition it drops
is, under those solutions, one it keeps or adds (`ReplaceFits.sortsKept`). -/
theorem sidesRecorded_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (sidesRecordedInv registry.theory).Replaces registry :=
  ⟨fun {_ _ keep} hf h c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · refine (sidesRecordedInv registry.theory).off ?_
      rcases hf.added c hc with h' | h' | h' <;> rw [h'] <;> rfl
    · intro s n hcn d hd
      have := h c (List.mem_filter.mp hc).1 s n hcn d hd
      rcases d with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
      all_goals
        obtain ⟨hm, q, hq, hu⟩ := this
        refine ⟨hm, ?_⟩
        cases hk : keep (Constraint.termCondition _)
        · obtain ⟨q', hq', hu'⟩ := hf.sortsKept _ hq hk
          exact ⟨q', hq', fun θ hθ => (hu θ (hf.solves θ hθ)).trans (hu' θ hθ)⟩
        · exact ⟨q, List.mem_append_right _ (List.mem_filter.mpr ⟨hq, hk⟩),
            fun θ hθ => hu θ (hf.solves θ hθ)⟩⟩

end Tamalean.Metatheory.Refutation.Search
