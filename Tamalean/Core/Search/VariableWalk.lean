import Tamalean.Core.Search.ProvenanceMoves
import Tamalean.Core.Search.ProgressMoves
import Tamalean.Core.Search.LooseOfStep
import Tamalean.Core.Search.RealizationSound
import Tamalean.Core.Search.LayoutSound
import Tamalean.Core.Search.Invariants

/-!
# A `KD` of a message variable at a leaf where the moves that record its way are done

The solved check fails a leaf with a `KD` of a message variable that nothing constrains
(`kdOfVariable`): in a state, as a recorded conclusion, or at the start of a chain.  Where the moves
that record where such variables come from are done (`provenanceMoves`), this file shows that the
leaf has a cycle of orderings, so that the leaf test closes it (`cyclicOrder_of_kdOfVariable`).  It
is Meier's argument that a solved system has no deconstruction chain that starts at a message
variable (Tamarin's `hasForbiddenChain`).

**The walk.**  From a step that carries such a variable `x` (after the leaf's definitions), the
walk goes back along the leaf's orderings, which have no cycle at an open leaf, so the walk ends
(`pos`, the layout's position of a class).  The model's rules bind every variable of a conclusion
or an action in a premise, or sort it (`GRuleRegistry.Grounded`), and the check reads a variable it
sorts as constrained, so a premise of each step on the way carries `x`:
* a premise the check reads by its edge (a protocol fact, an output, a received message, a fresh
  name): its edge, from an earlier step whose conclusion is the premise;
* a `KD` premise: the moves that record the variable's way are done, so an edge leads into it, or
  a chain, which ends in an edge or starts at a `KD` of another such variable;
* a `KU` premise: a `KU` logged before the step (`Invariant.kuPremisesLogged`).
A logged `KU` of a term that carries `x` is the `KU` of `x` itself; or a step of its class logs it
(the check's condition on actions), and the walk goes on there; or, at a class without a step, the
check reads it as settled: concluded by a step, which the merges put in its class, or an
application the criteria split, whose arguments' `KU` the eager splits log before it (or which the
merges merged into an older logging of it).  So the walk ends at the `KU` of `x`, before the step.

**The cycle.**  Where a step records a conclusion `KD x` (as a step of a chain does, and the start
of every chain, `Invariant.startsRecorded`), no ordering move is pending, so the conclusion comes
before every logging of the `KU` of `x` (`ltIdx_of_kdBeforeKuMoves_nil`): with the walk, a cycle.
Where `KD x` is in a state, a premise of a step, the walk from it gives the `KU` of `x` before the
step, and the step leads on: a `coerce` logs the `KU` of `x`, which the merges put in the class of
the earlier logging, a cycle; any other step that reads the `KD` of a variable logs no action
(the requirements of deconstruction before construction), so an edge or a chain leaves it
(`Invariant.followed`), into a later step with the `KD` of `x` in its state, or as a chain that
starts at a recorded `KD x`.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-- **A step the check keeps for its class is a step of its view.** -/
theorem View.mem_steps_of_mem_distinctSteps {v : View Sig}
    {e : TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig} (he : e ∈ v.distinctSteps) :
    ∃ r, (r, e.2.1, e.1, e.2.2) ∈ v.steps := by
  have key : ∀ (l : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig))
      (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig)),
      (∀ x ∈ l, x ∈ v.steps) → (∀ y ∈ acc, (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps) →
      ∀ y ∈ l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
          SolvedForm.Node Sig)) x =>
        match x with
        | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) acc,
        (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
        intro acc hl hacc
        rw [List.foldl_cons]
        refine ih _ (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) ?_
        obtain ⟨r, R, s, n⟩ := x
        dsimp only
        split
        · exact hacc
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hacc y hy
          · rw [List.mem_singleton] at hy
            subst hy
            exact hl _ List.mem_cons_self
  unfold View.distinctSteps at he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact ⟨y.1, key _ [] (fun _ h => h) nofun y hy⟩

end Tamalean.Core.Refutation.Search

namespace Tamalean.Core.Refutation.Search.VariableWalk

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-! ## The leaf -/

/-- The view through which the check reads a leaf, with its nodes' instances. -/
abbrev view (registry : GRuleRegistry Sig) (X : Ctx Sig) : View Sig :=
  View.of registry (readCtx X) (({} : Certificate Sig).withNodes X)

/-- The class of a slot of the leaf. -/
abbrev rep (X : Ctx Sig) (s : TimeMetaId) : Nat := classRep (slotClasses (readCtx X)) s.val

/-- The leaf orders the class `a` before the class `b`. -/
abbrev Ord (X : Ctx Sig) (a b : Nat) : Prop := (a, b) ∈ classOrderings (readCtx X)

/-- The position of a class in the layout of the leaf's classes. -/
def pos (X : Ctx Sig) (a : Nat) : Nat :=
  (layoutOrder (classReps (readCtx X) (slotClasses (readCtx X))) (classEdges (readCtx X))).idxOf a

/-! ## Orderings -/

section Orderings

variable {X : Ctx Sig}

/-- **The layout follows the leaf's orderings**, where they have no cycle. -/
theorem pos_lt (hc : cyclicOrder (readCtx X) = false) {a b : Nat} (h : Ord X a b) :
    pos X a < pos X b :=
  layoutOrder_follows hc (List.mem_eraseDups.mpr h)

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
theorem ltIdx_of_edge (hu : EdgesUnified X) {s t : TimeMetaId} {k l : Nat}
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
  rcases Ctx.mem_expand h with h | ⟨_, n, -, h⟩ | ⟨_, _, _, _, -, h⟩
  · exact h
  · simp only [Checker.Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
      List.mem_map, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Checker.Node.recordPremise] at hF
    · cases hF
  · cases h

/-- A chain of the expansion is one of the context. -/
theorem chain_mem_of_mem_readCtx {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.chain s k t l ∈ readCtx X) : Constraint.chain s k t l ∈ X := by
  rcases Ctx.mem_expand h with h | ⟨_, n, -, h⟩ | ⟨_, _, _, _, -, h⟩
  · exact h
  · simp only [Checker.Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
      List.mem_map, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Checker.Node.recordPremise] at hF
    · cases hF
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
scope it rests on (a structural carrier, argument-wise at its constructors; rules that bind the
variables of their conclusions and actions, whose readers of `KD` are `coerce`, the equality check
or destructions, and that log every `KU` they conclude), the criteria's merges and order of
deconstruction before construction without unions, the invariant of reached contexts, the
conditions of the check that come before deconstruction before construction, no pending ordering
move, the moves that record where a variable comes from done, and no cycle of orderings. -/
structure Leaf (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (X : Ctx Sig) : Prop where
  structural : registry.theory.constructorStructural = true
  argwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true
  grounded : registry.Grounded
  readers : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true
  kuLogged : registry.kuLogged
  kuUnique : D.kuUnique = true
  kdBeforeKu : D.kdBeforeKu = true
  unions : D.unions = []
  inv : Invariant registry X
  equations : equationFailure registry (view registry X) (readCtx X) = none
  classes : classFailure registry (view registry X) = none
  unsupplied : unsuppliedOccurrences X = []
  actions : actionGoals registry (view registry X) (readCtx X) = []
  attacker : attackerGoals registry D (view registry X) (readCtx X)
    (({} : Certificate Sig).withNodes X) = []
  splits : eagerSplitMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []
  merges : mergeMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []
  orderings : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []
  provenance : provenanceMoves registry D X = []
  acyclic : cyclicOrder (readCtx X) = false

namespace Leaf

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

theorem shape : Passes ShapeTest.scope X := L.inv.shape

omit L in
/-- The eager moves read the leaf with the check's definitions. -/
theorem resolved_res : (Resolved.of registry (readCtx X)).res = (view registry X).res := by
  rw [Resolved.of_res]
  rfl

/-- **Two patterns that every solution of the equations makes one are one after the
definitions** (`unifies_resolve`, `GTermPattern.eq_of_eval_eq`). -/
theorem res_eq {a b : Sig.GTermPattern} (h : ∀ θ, Unifies θ X → a.eval θ = b.eval θ) :
    (view registry X).res a = (view registry X).res b := by
  apply GTermPattern.eq_of_eval_eq
  intro θ
  have hres : ∀ p : Sig.GTermPattern,
      p.eval (fun m => ((view registry X).res (.metaVar m)).eval θ) =
        ((view registry X).res p).eval θ := fun p => by
    simp only [View.res]
    rw [resolveN_eq_subst _ _ p, GTermPattern.eval_subst]
  rw [← hres, ← hres]
  exact h _ (unifies_resolve L.structural L.shape L.equations θ)

/-- Two facts that every solution of the equations makes one are one after the definitions. -/
theorem resFact_eq {F G : GFactPattern Sig} (h : FactsUnified X F G) :
    (view registry X).resFact F = (view registry X).resFact G :=
  resFact_eq_of_factsUnified L.structural L.shape L.equations h

/-- **An action that every solution of the equations makes one with a `KU`** is a `KU`, of a
pattern that resolves alike: the equations have a solution (`unifies_resolve`). -/
theorem ku_of_actsUnified {t : Sig.GTermPattern} {B : GActionPattern Sig}
    (h : ActsUnified X (.KU t) B) :
    ∃ b, B = .KU b ∧ (view registry X).res b = (view registry X).res t := by
  have h₀ := h _ (unifies_resolve L.structural L.shape L.equations (fun _ => .fresh 0))
  cases B with
  | KU b =>
      refine ⟨b, rfl, L.res_eq fun θ hθ => ?_⟩
      have := h θ hθ
      simp only [GActionPattern.eval, GAction.KU.injEq] at this
      exact this.symm
  | _ => simp [GActionPattern.eval] at h₀

/-- **Two patterns without destructors that the check equates are one after the
definitions.** -/
theorem res_eq_of_equated {a b : Sig.GTermPattern} (ha : a.passes ShapeTest.scope = true)
    (hb : b.passes ShapeTest.scope = true)
    (h : equated registry (view registry X).defs ((view registry X).defs.length + 1) a b = true) :
    (view registry X).res a = (view registry X).res b := by
  apply GTermPattern.eq_of_eval_eq
  intro θ
  simp only [equated, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · simp only [View.res]
    rw [h]
  · exact eval_eq_of_openEq L.structural
      (GTermPattern.constructorOnly_of_scope (L.shape.expand.resolveN registry.theory _ ha))
      (GTermPattern.constructorOnly_of_scope (L.shape.expand.resolveN registry.theory _ hb)) h θ

/-- **Two nodes in one class are one rule instance after the definitions**: the condition on
classes and instances (`sameInstance_of_classFailure`). -/
theorem same_class {s s' : TimeMetaId} {n n' : Checker.Node Sig}
    (hn : Constraint.node s n ∈ X) (hn' : Constraint.node s' n' ∈ X) (hr : rep X s = rep X s') :
    n'.rule = n.rule ∧ ∀ y ∈ n.rule.rule.params,
      (view registry X).res (n.σ y) = (view registry X).res (n'.σ y) := by
  have h₁ := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := {}) hn)
  have h₂ := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := {}) hn')
  obtain ⟨hR, hs⟩ := sameInstance_of_classFailure L.classes h₁ h₂ hr
  simp only at hR
  refine ⟨hR.symm, fun y hy => ?_⟩
  have hy' : y ∈ n'.rule.rule.params := hR ▸ hy
  have hp₁ := inst_passes_of_node (t := s) (L.shape _ hn) y
  have hp₂ := inst_passes_of_node (t := s') (L.shape _ hn') y
  rw [inst_of_paramPatterns hy] at hp₁
  rw [inst_of_paramPatterns hy'] at hp₂
  rcases hs with hs | hs
  · simp only [sameInstance, List.all_eq_true] at hs
    have := hs y hy
    rw [inst_of_paramPatterns hy, inst_of_paramPatterns hy'] at this
    exact L.res_eq_of_equated hp₁ hp₂ this
  · simp only [sameInstance, List.all_eq_true] at hs
    have := hs y hy'
    rw [inst_of_paramPatterns hy', inst_of_paramPatterns hy] at this
    exact (L.res_eq_of_equated hp₂ hp₁ this).symm

/-- A fact of a rule, under the instances of two nodes of one class, is one after the
definitions. -/
theorem resFact_eq_of_class {s s' : TimeMetaId} {n n' : Checker.Node Sig}
    (hn : Constraint.node s n ∈ X) (hn' : Constraint.node s' n' ∈ X) (hr : rep X s = rep X s')
    {F : GFactPattern Sig} (hF : ∀ y ∈ F.metas, y ∈ n.rule.rule.params) :
    (view registry X).resFact (F.subst n.σ) = (view registry X).resFact (F.subst n'.σ) :=
  resFact_subst_congr fun y hy => (L.same_class hn hn' hr).2 y (hF y hy)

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

end Leaf

/-! ## The goals of a `KD` of a message variable -/

/-- **The variables of the check's goals of a `KD` of a message variable**, as the moves that
record where they come from read them (`provenanceMoves`). -/
def goalVars (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (X : Ctx Sig) :
    List TermMetaId :=
  (SolvedForm.orderGoals registry D (view registry X) (readCtx X)
    (Resolved.of registry (readCtx X))).filterMap fun g => match g with
    | .kdOfVariable t _ =>
        match (view registry X).res t with
        | .metaVar m => some m
        | _ => none
    | _ => none

section Goals

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {X : Ctx Sig}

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
    · obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hg
      cases c <;> (try simp only at hc) <;> (repeat' split at hc) <;> (try cases hc)
      all_goals
        simp only [‹(view registry X).res _ = _›, Option.some.injEq] at hgm
        subst hgm
        have hne := ‹¬_›
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
        exact hne
  · obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hg
    cases c <;> (try simp only at hc) <;> (try cases hc)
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

/-- **The variable of a `KD` in a state or recorded as a conclusion is one of the goals'**, where
the leaf sorts it neither fresh nor public. -/
theorem mem_goalVars_of_kd (hen : D.kdBeforeKu = true) {t : Sig.GTermPattern} {s : TimeMetaId}
    {m : TermMetaId}
    (hc : Constraint.factInState (.KD t) s ∈ readCtx X ∨
      Constraint.conclusionAt (.KD t) s ∈ readCtx X)
    (ht : (view registry X).res t = .metaVar m)
    (hu : (view registry X).fresh.contains m = false ∧
      (view registry X).pub.contains m.val = false) :
    m ∈ goalVars registry D X := by
  refine List.mem_filterMap.mpr ⟨.kdOfVariable t s, ?_, by simp [ht]⟩
  unfold SolvedForm.orderGoals
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  have h₁ : m ∉ (view registry X).fresh := fun h =>
    absurd (List.contains_iff_mem.mpr h) (by rw [hu.1]; decide)
  have h₂ : m.val ∉ (view registry X).pub := fun h =>
    absurd (List.contains_iff_mem.mpr h) (by rw [hu.2]; decide)
  rcases hc with hc | hc
  · exact List.mem_filterMap.mpr ⟨_, hc, by simp [ht, h₁, h₂]⟩
  · exact List.mem_filterMap.mpr ⟨_, hc, by simp [ht, h₁, h₂]⟩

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

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {X : Ctx Sig}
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
  simp only [rep, slotClasses_readCtx]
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
  have hb' : Constraint.formula (.atom true (.action (.KU b) j)) ∈ readCtx X := hb
  have hn := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 _ hb'
  simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hn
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
/-- **A premise of a step the check reads at a class is a premise of a node there**, after the
definitions. -/
theorem premise_of_view {u : TimeMetaId} {N : Checker.Node Sig} {G : GFactPattern Sig}
    (h : ((view registry X).premises N.rule ⟨u, N.rule, paramPatterns N.rule N.σ⟩).contains G
      = true) :
    ∃ l P, N.premise? l = some P ∧ (view registry X).resFact P = G := by
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  obtain ⟨l, hl, hlP⟩ := List.getElem_of_mem hP₀
  refine ⟨l, P₀.subst N.σ, by
    simp only [Checker.Node.premise?, List.getElem?_eq_getElem hl, hlP, Option.map_some], ?_⟩
  congr 1
  exact (GFactPattern.subst_congr P₀ fun m hm =>
    inst_of_paramPatterns (Checker.Node.mem_params_of_premise (n := N) hP₀ m hm)).symm

omit L in
/-- **A conclusion of a step the check reads at a class is a conclusion of a node there**, after
the definitions. -/
theorem conclusion_of_view {u : TimeMetaId} {N : Checker.Node Sig} {G : GFactPattern Sig}
    (h : ((view registry X).conclusions N.rule ⟨u, N.rule, paramPatterns N.rule N.σ⟩).contains G
      = true) :
    ∃ k C, N.conclusion? k = some C ∧ (view registry X).resFact C = G := by
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  obtain ⟨k, hk, hkC⟩ := List.getElem_of_mem hC₀
  refine ⟨k, C₀.subst N.σ, by
    simp only [Checker.Node.conclusion?, List.getElem?_eq_getElem hk, hkC, Option.map_some], ?_⟩
  congr 1
  exact (GFactPattern.subst_congr C₀ fun m hm =>
    inst_of_paramPatterns (Checker.Node.mem_params_of_conclusion (n := N) hC₀ m hm)).symm

end Leaf

/-! ## The `KU` of a variable before a step -/

/-- **The leaf logs the `KU` of `m` at a class it orders before the class `a`**, after the
definitions. -/
def KUBefore (registry : GRuleRegistry Sig) (X : Ctx Sig) (m : TermMetaId) (a : Nat) : Prop :=
  ∃ b j, Constraint.observed (.KU b) j ∈ readCtx X ∧ (view registry X).res b = .metaVar m ∧
    Relation.TransGen (Ord X) (rep X j) a

/-- **The leaf logs the `KU` of `m` at the class `a`, or at a class it orders before it.** -/
def KUAtOrBefore (registry : GRuleRegistry Sig) (X : Ctx Sig) (m : TermMetaId) (a : Nat) : Prop :=
  ∃ b j, Constraint.observed (.KU b) j ∈ readCtx X ∧ (view registry X).res b = .metaVar m ∧
    Relation.ReflTransGen (Ord X) (rep X j) a

section Before

variable {registry : GRuleRegistry Sig} {X : Ctx Sig} {m : TermMetaId}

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
that carries `m` after the definitions has the `KU` of `m` logged before the class of `#p`. -/
def PremisesWalk (registry : GRuleRegistry Sig) (X : Ctx Sig) (m : TermMetaId) (p : TimeMetaId) :
    Prop :=
  ∀ N l F, Constraint.node p N ∈ X → N.premise? l = some F →
    m ∈ ((view registry X).resFact F).metas → KUBefore registry X m (rep X p)

/-- **What the walk shows of the conclusions and actions of the nodes at `#p`**: one that carries
`m` has the `KU` of `m` logged before the class of `#p`. -/
def OutputsWalk (registry : GRuleRegistry Sig) (X : Ctx Sig) (m : TermMetaId) (p : TimeMetaId) :
    Prop :=
  (∀ N k F, Constraint.node p N ∈ X → N.conclusion? k = some F →
    m ∈ ((view registry X).resFact F).metas → KUBefore registry X m (rep X p)) ∧
  (∀ N A, Constraint.node p N ∈ X → A ∈ N.actions →
    m ∈ ((view registry X).resAct A).metas → KUBefore registry X m (rep X p))

/-- **What the walk shows of the `KU` logged at `#p`**: one whose term carries `m` has the `KU` of
`m` logged at the class of `#p` or before it. -/
def LoggedWalk (registry : GRuleRegistry Sig) (X : Ctx Sig) (m : TermMetaId) (p : TimeMetaId) :
    Prop :=
  ∀ b, Constraint.observed (.KU b) p ∈ readCtx X → m ∈ ((view registry X).res b).metas →
    KUAtOrBefore registry X m (rep X p)

/-- A metavariable of the resolved fact `KU t` or `KD t` is one of the resolved `t`. -/
theorem metas_resFact_KU (v : View Sig) (t : Sig.GTermPattern) :
    (v.resFact (.KU t)).metas = (v.res t).metas := by
  simp only [View.resFact, resolveFact, GFactPattern.subst, GFactPattern.metas_KU, View.res]
  rw [← resolveN_eq_subst]

theorem metas_resFact_KD (v : View Sig) (t : Sig.GTermPattern) :
    (v.resFact (.KD t)).metas = (v.res t).metas := by
  simp only [View.resFact, resolveFact, GFactPattern.subst, GFactPattern.metas_KD, View.res]
  rw [← resolveN_eq_subst]

theorem resFact_KD (v : View Sig) (t : Sig.GTermPattern) :
    v.resFact (.KD t) = .KD (v.res t) := by
  simp only [View.resFact, resolveFact, GFactPattern.subst, View.res]
  rw [← resolveN_eq_subst]

theorem resFact_KU (v : View Sig) (t : Sig.GTermPattern) :
    v.resFact (.KU t) = .KU (v.res t) := by
  simp only [View.resFact, resolveFact, GFactPattern.subst, View.res]
  rw [← resolveN_eq_subst]

theorem resAct_KU (v : View Sig) (t : Sig.GTermPattern) :
    v.resAct (.KU t) = .KU (v.res t) := by
  simp only [View.resAct, resolveAct_eq_subst, GActionPattern.subst, View.res]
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
  | In t | Out t | Fr t | KD t | KU t =>
      simp only [GFactPattern.subst, GFactPattern.metas_In, GFactPattern.metas_Out,
        GFactPattern.metas_Fr, GFactPattern.metas_KD, GFactPattern.metas_KU] at hy ⊢
      exact key t hy
  | ProtoFact f args =>
      simp only [GFactPattern.subst, GFactPattern.metas_ProtoFact, List.mem_flatMap,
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
      simp only [GActionPattern.subst, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at hy ⊢
      exact key t hy
  | ProtoAction f args =>
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.map_map, List.mem_map] at hy ⊢
      obtain ⟨a, ha, hya⟩ := hy
      exact ⟨_, ⟨a, ha, rfl⟩, key a hya⟩

namespace Leaf

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

/-- **No class is ordered before itself**, where the orderings have no cycle. -/
theorem not_trans_self {a : Nat} (h : Relation.TransGen (Ord X) a a) : False :=
  Nat.lt_irrefl _ (pos_lt_of_trans L.acyclic h)

/-- **Two loggings of one `KU` after the definitions are in one class**: the merges are done. -/
theorem rep_eq_of_logged {r a a' : Sig.GTermPattern} {s s' : TimeMetaId}
    (h : (r, a, s) ∈ (Resolved.of registry (readCtx X)).logged)
    (h' : (r, a', s') ∈ (Resolved.of registry (readCtx X)).logged) : rep X s = rep X s' := by
  have hm := L.merges
  unfold mergeMoves at hm
  simp only [L.kuUnique, ↓reduceIte, List.append_eq_nil_iff, List.map_eq_nil_iff,
    readCtx_idem] at hm
  have hpairs := hm.1
  -- one of the two is the older
  have key : ∀ {a a' : Sig.GTermPattern} {s s' : TimeMetaId},
      (r, a, s) ∈ (Resolved.of registry (readCtx X)).logged →
      (r, a', s') ∈ (Resolved.of registry (readCtx X)).logged → s.val < s'.val →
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

/-- **A recorded conclusion `KD` of a variable after a logging of its `KU` closes a cycle**: no
ordering move is pending, so the conclusion comes before the logging
(`ltIdx_of_kdBeforeKuMoves_nil`). -/
theorem false_of_recorded {u b : Sig.GTermPattern} {i j : TimeMetaId} {z : TermMetaId}
    (hc : Constraint.conclusionAt (.KD u) i ∈ readCtx X)
    (hu : (view registry X).res u = .metaVar z)
    (hb : Constraint.observed (.KU b) j ∈ readCtx X) (hbz : (view registry X).res b = .metaVar z)
    (hji : Relation.TransGen (Ord X) (rep X j) (rep X i)) : False := by
  have hij : i ≠ j := by
    rintro rfl
    exact L.not_trans_self hji
  have hres := resolved_res (registry := registry) (X := X)
  have hlt := ltIdx_of_kdBeforeKuMoves_nil L.kdBeforeKu L.orderings hc hb
    (by rw [hres, hu, hbz]) (by rw [hres, hu]; rfl) hij
  exact L.not_trans_self (Relation.TransGen.head (ord_of_ltIdx hlt) hji)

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

/-- **A chain that waits at a variable, at a leaf where the walk holds at its start, closes a
cycle**: its start records the conclusion `KD` of the variable (`Invariant.startsRecorded`), and
the walk gives the variable's `KU` before it. -/
theorem false_of_waits {s t : TimeMetaId} {k l : Nat} {u : Sig.GTermPattern}
    (hout : ∀ m ∈ goalVars registry D X, OutputsWalk registry X m s)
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
      -- the start's recorded conclusion
      obtain ⟨n₀, hn₀, hrec⟩ := L.inv.startsRecorded s k t l hc
      obtain ⟨hR, -⟩ := L.same_class hN₁ hn₀ hu₁
      have hC₀' : n₀.rule.rule.conclusions[k]? = some C₀ := by rw [hR]; exact hC₀
      have hres : (view registry X).resFact (C₀.subst n₀.σ) = .KD (.metaVar z) := by
        rw [← L.resFact_eq_of_class hN₁ hn₀ hu₁
          (Checker.Node.mem_params_of_conclusion (List.mem_of_getElem? hC₀))]
        have : C₀.subst N₁.σ = GFactPattern.KD t' := by
          rw [← hC₀e]
          exact GFactPattern.subst_congr C₀ fun m hm => (inst_of_paramPatterns
            (Checker.Node.mem_params_of_conclusion (n := N₁) (List.mem_of_getElem? hC₀) m hm)).symm
        rw [this, resFact_KD, hz]
      have hconc : n₀.conclusion? k = some (C₀.subst n₀.σ) := by
        simp only [Checker.Node.conclusion?, hC₀', Option.map_some]
      obtain ⟨G, hG, hGu⟩ := hrec _ hconc
      have hGz := (L.resFact_eq hGu).symm.trans hres
      cases G with
      | KD u' =>
          rw [resFact_KD] at hGz
          simp only [GFactPattern.KD.injEq] at hGz
          obtain ⟨b, j, hb, hbz, hj⟩ := (hout z hzg).1 n₀ k _ hn₀ hconc
            (by rw [hres]; simp [GFactPattern.metas_KD])
          exact L.false_of_recorded (Ctx.mem_expand_of_mem hG rfl) hGz hb hbz hj
      | _ => simp [View.resFact, resolveFact, GFactPattern.subst] at hGz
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
        have hn' := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 _
          (Ctx.mem_expand_of_mem hc rfl)
        simp only [ite_eq_left_iff, reduceCtorEq, imp_false] at hn'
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

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {X : Ctx Sig}
  (L : Leaf registry D X)
include L

/-- **A conclusion or an action that carries a variable of the goals has a premise that carries
it**: the rules bind every variable of a conclusion or an action in a premise, or sort it
(`GRuleRegistry.Grounded`), and the leaf sorts no variable of the goals (`not_mem_sorted`). -/
theorem outputs_of_premises {m : TermMetaId} {p : TimeMetaId} (hm : m ∈ goalVars registry D X)
    (hp : PremisesWalk registry X m p) : OutputsWalk registry X m p := by
  have key : ∀ N y, Constraint.node p N ∈ X → y ∈ N.rule.rule.outputMetas →
      m ∈ ((view registry X).res (N.σ y)).metas → KUBefore registry X m (rep X p) := by
    intro N y hN hy hmy
    rcases GProtocolRule.grounded_apply (L.grounded.rule (L.inv.nodesOfRegistry p N hN)) hy with
      hpr | hpin
    · obtain ⟨P₀, hP₀, hyP⟩ := List.mem_flatMap.mp hpr
      obtain ⟨l, hl, hlP⟩ := List.getElem_of_mem hP₀
      exact hp N l (P₀.subst N.σ) hN
        (by simp only [Checker.Node.premise?, List.getElem?_eq_getElem hl, hlP, Option.map_some])
        (mem_metas_resFact_subst_of hyP hmy)
    · rcases GProtocolRule.mem_pinnedMetas hpin with hc | hc
      · have hrec := L.inv.sidesRecorded p N hN _ hc
        exact (L.not_mem_sorted hm (.inl (Ctx.mem_expand_of_mem hrec.2 rfl)) hmy).elim
      · have hrec := L.inv.sidesRecorded p N hN _ hc
        exact (L.not_mem_sorted hm (.inr (Ctx.mem_expand_of_mem hrec.2 rfl)) hmy).elim
  refine ⟨fun N k F hN hk hF => ?_, fun N A hN hA hF => ?_⟩
  · obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_eq hk
    obtain ⟨y, hy, hmy⟩ := mem_metas_resFact_subst hF
    exact key N y hN (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨C₀, List.mem_of_getElem? hC₀, hy⟩)) hmy
  · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
    obtain ⟨y, hy, hmy⟩ := mem_metas_resAct_subst hF
    exact key N y hN (List.mem_append_right _ (List.mem_flatMap.mpr ⟨A₀, hA₀, hy⟩)) hmy

/-- **A premise that carries a variable of the goals has its `KU` logged before its step**, where
the walk holds at the earlier classes: an edge into the premise, from a step whose conclusion is
the premise after the definitions; for a `KD` premise, an edge or a chain, which ends in such an
edge or waits at a variable, a cycle; for a `KU` premise, its logging before the step. -/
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
    have h₂ := L.resFact_eq_of_class hN hn₂ ht.symm
      (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP₀))
    have hcarry : m ∈ ((view registry X).resFact G₁).metas := by
      rw [L.resFact_eq hu, ← h₂]
      exact hF
    have hst : Ord X (rep X s) (rep X t) := ord_of_ltIdx (ltIdx_of_edge L.inv.edgesUnified he)
    rw [ht] at hst
    exact ((ih m hm s (pos_lt L.acyclic hst)).1.1 n₁ k G₁ hn₁ hG₁ hcarry).trans (.single hst)
  cases F with
  | KU t =>
      obtain ⟨B, j, hB, hu, ho⟩ := L.inv.kuPremisesLogged p N hN l t hl
      obtain ⟨b, rfl, hbt⟩ := L.ku_of_actsUnified hu
      have hjp := ord_of_orderedIn hN ho
      have hb : Constraint.observed (.KU b) j ∈ readCtx X := Ctx.mem_expand_of_mem hB rfl
      rw [metas_resFact_KU] at hF
      exact ((ih m hm j (pos_lt L.acyclic hjp)).2 b hb (by rw [hbt]; exact hF)).before hjp
  | KD w =>
      obtain ⟨s, k, t, hlink, ht⟩ := L.linked_of_provenance hN hl hm hF
      rcases hlink with he | hc
      · exact viaEdge s k t (edge_mem_of_mem_readCtx he) ht
      · rcases L.chain_ends _ (Nat.le_refl _) (chain_mem_of_mem_readCtx hc) with
          ⟨s₁, k₁, he⟩ | ⟨s₂, k₂, t₂, l₂, u, hc₂, hw, htr⟩
        · exact viaEdge s₁ k₁ t he ht
        · rw [ht] at htr
          exact (L.false_of_waits (fun m' hm' => (ih m' hm' s₂ (pos_lt_of_trans L.acyclic htr)).1)
            hc₂ hw).elim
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
            simp only [GActionPattern.subst, actionArgEquations, Option.some.injEq] at heqs
            subst heqs
            simp only [List.all_cons, List.all_nil, Bool.and_true] at hPe
            have hpar : p₀.subst (⟨u, N.rule, paramPatterns N.rule N.σ⟩ : SolvedForm.Node Sig).inst =
                p₀.subst N.σ :=
              GTermPattern.subst_congr p₀ fun y hy => inst_of_paramPatterns
                (Checker.Node.mem_params_of_action (n := N) hP y (by simpa using hy))
            rw [hpar] at hPe
            have hnp := Node.passes_iff.mp (L.shape _ hN)
            have hp₀ : p₀.passes ShapeTest.scope = true := by
              have := (GProtocolRule.passes_iff.mp hnp.1).2.1 _ hP
              simpa using this
            have hpsub := GTermPattern.passes_subst (Node.σ_passes (L.shape _ hN)) p₀ hp₀
            have heq := L.res_eq_of_equated hpsub hbp hPe
            have hA : (GActionPattern.KU p₀).subst N.σ ∈ N.actions := List.mem_map_of_mem hP
            have hun : pos X (rep X u) = n := by rw [hu]; exact hjn
            have := (hout u hun).2 N _ hN hA (by
              simp only [GActionPattern.subst]
              rw [resAct_KU, heq]
              exact hbm)
            rw [← hu]
            exact this.atOrBefore
        | _ => simp [GActionPattern.subst, actionArgEquations] at heqs
      · cases hPe
  | none =>
      have hset := L.settled_of_logged hb hst
      by_cases hcon : (view registry X).concluded (.KU ((view registry X).res b)) = true
      · -- a step concludes it: the merges put its logging in a class with a step
        exfalso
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
        cases C₀ with
        | KU c₀ =>
            simp only [GFactPattern.subst] at hC
            rw [resFact_KU] at hC
            simp only [GFactPattern.KU.injEq] at hC
            have hlog := L.kuLogged _ (L.inv.nodesOfRegistry _ _ hN₁) c₀ (List.mem_of_getElem? hC₀)
            obtain ⟨B₁, hB₁, hu₁⟩ := L.inv.actionsUnified _ _ hN₁ _ (List.mem_map_of_mem hlog)
            obtain ⟨b₁, rfl, hb₁⟩ := L.ku_of_actsUnified hu₁
            have hl₁ := mem_logged_of (registry := registry) (ctx := X)
              (Ctx.mem_expand_of_mem hB₁ rfl)
            have hl := mem_logged_of (registry := registry) (ctx := X) hb
            rw [resolved_res] at hl₁ hl
            rw [hb₁, hC] at hl₁
            have hrep := L.rep_eq_of_logged hl hl₁
            have hsome := stepAt_isSome_of_node (registry := registry) (cert := {}) hN₁
            rw [← stepAt_congr hrep, hst] at hsome
            cases hsome
        | _ => simp [GFactPattern.subst, View.resFact, resolveFact] at hC
      · have hrs : recordedStanding (view registry X) (readCtx X) (({} : Certificate Sig).withNodes X)
            (.KU ((view registry X).res b)) = .unexplained := by
          simp [recordedStanding, hcon]
        rw [show ensureFuel = 63 + 1 from rfl, kuStanding, hrs] at hset
        simp only at hset
        split at hset
        · rename_i c hc
          rw [hc] at hbm
          simp at hbm
        · rename_i m' hm'
          rw [hm'] at hbm
          simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hbm
          subst hbm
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
                m ∈ ((view registry X).res a).metas → KUAtOrBefore registry X m (rep X j) := by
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
            have hf : Sig.isDestructor f = false := by
              have hco : ((view registry X).res b).constructorOnly = true :=
                GTermPattern.constructorOnly_of_scope (L.shape.expand.resolveN registry.theory _ hbp)
              rw [hfa, GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
              simpa using hco.1
            have hta : transparentApp registry D (.func f args) = true := by
              simp only [transparentApp, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
              exact ⟨⟨(f, args.length), List.contains_iff_mem.mp htr, rfl, rfl⟩, L.argwise f hf⟩
            obtain hsd | hmer := L.split_or_merged (mem_logged_of (registry := registry) (ctx := X) hb)
              (by rw [resolved_res, hfa]; exact hta)
            · -- split: its arguments' `KU` are logged before it
              cases b with
              | func g bs =>
                  simp only [splitPat, splitDone, List.all_eq_true] at hsd
                  rw [res_func] at hfa hbm
                  simp only [GTermPattern.func.injEq] at hfa
                  obtain ⟨rfl, rfl⟩ := hfa
                  simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at hbm
                  obtain ⟨_, ⟨a₀, ha₀, rfl⟩, hma⟩ := hbm
                  exact viaBefore a₀ (hsd a₀ ha₀) hma
              | metaVar x =>
                  simp only [splitPat] at hsd
                  rw [resolved_res, hfa] at hsd
                  simp only [splitDone, List.all_eq_true] at hsd
                  have hidem : (view registry X).res ((view registry X).res (.metaVar x)) =
                      (view registry X).res (.metaVar x) :=
                    resolveN_ctxDefs_resolveN registry.theory (readCtx X) _
                  rw [hfa, res_func, GTermPattern.func.injEq] at hidem
                  have hfix := map_fixed_of_mem hidem.2
                  rw [hfa] at hbm
                  simp only [GTermPattern.metas_func, List.mem_flatMap] at hbm
                  obtain ⟨a, ha, hma⟩ := hbm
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
                  (view registry X).res t' = (view registry X).res b →
                  KUAtOrBefore registry X m (rep X j) := by
                intro A i t' hAi hA hij hcont hres'
                subst hA
                have hobs : Constraint.observed (.KU t') i ∈ readCtx X :=
                  observed_of_mem_observedList hAi
                have hrep : rep X i = rep X j := classRep_eq_of_eqIdx hcont
                have := ihv i.val (by omega) i (Nat.le_refl _) (by rw [hrep]; exact hjn) t'
                  hobs (by rw [hres']; exact hbm)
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
                  (view registry X).res t' = (view registry X).res b →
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
              · exact from_older b (List.contains_iff_mem.mp h) rfl
              · exact from_older t' h he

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

/-- **The walk closed from a variable carrier is the identity**: a destruction whose `KD` premise
is a variable concludes the `KD` of that variable. -/
theorem walkClosed_metaVar {rules : List (GLawfulProtocolRule Sig)} {ρ : Sig.GTermPattern}
    {y : TermMetaId} {keys : List Sig.GTermPattern}
    (h : DeconstructionFirst.walkClosed rules ρ DeconstructionFirst.walkFuel (.metaVar y) keys = true) :
    ρ = .metaVar y := by
  rw [show DeconstructionFirst.walkFuel = 31 + 1 from rfl] at h
  simp only [DeconstructionFirst.walkClosed, Bool.or_false, decide_eq_true_eq] at h
  exact h.symm

namespace Leaf

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {X : Ctx Sig}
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
  have hn := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 _
    (Ctx.mem_expand_of_mem hc rfl)
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false] at hn
  have hset := not_not.mp hn
  unfold chainSettled at hset
  rcases Bool.or_eq_true_iff.mp hset with h | h
  · exact .inl h
  · simp only [Bool.and_eq_true] at h
    exact .inr h.2

omit L in
/-- The layout's position of a class is at most the number of classes it lays out. -/
theorem pos_le (a : Nat) :
    pos X a ≤ (layoutOrder (classReps (readCtx X) (slotClasses (readCtx X)))
      (classEdges (readCtx X))).length :=
  List.idxOf_le_length

/-- **A `KD` of a variable of the goals in the state of a step, after the variable's `KU`, closes a
cycle**: the step reads the `KD` of a variable, so it is a `coerce`, whose `KU` of the variable the
merges put in the class of the earlier logging; or a step without actions, the equality check or a
destruction of a variable carrier (the requirements of deconstruction before construction), with
an edge or a chain from it (`Invariant.followed`): into the `KD` of the variable in the state of a
later step, or a chain that waits at it. -/
theorem forward : ∀ (n : Nat) {u : TimeMetaId} {N : Checker.Node Sig} {l : Nat}
    {w : Sig.GTermPattern} {m : TermMetaId},
    (layoutOrder (classReps (readCtx X) (slotClasses (readCtx X)))
      (classEdges (readCtx X))).length - pos X (rep X u) ≤ n →
    Constraint.node u N ∈ X → N.premise? l = some (.KD w) →
    (view registry X).res w = .metaVar m → m ∈ goalVars registry D X →
    KUBefore registry X m (rep X u) → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u N l w m hn hN hl hw hm hku
  obtain ⟨P₀, hP₀, hP₀e⟩ := premise?_eq hl
  cases P₀ with
  | KD w₀ =>
      simp only [GFactPattern.subst, GFactPattern.KD.injEq] at hP₀e
      subst hP₀e
      obtain ⟨y, rfl⟩ : ∃ y, w₀ = .metaVar y := by
        cases w₀ with
        | metaVar y => exact ⟨y, rfl⟩
        | func f as => rw [GTermPattern.subst_func, res_func] at hw; cases hw
        | fresh _ | const _ =>
            simp only [GTermPattern.subst, View.res] at hw
            rw [resolveN_eq_subst] at hw
            cases hw
      have hw' : (view registry X).res (N.σ y) = .metaVar m := hw
      -- the step reads the `KD` of a variable
      have hreads : DeconstructionFirst.readsKD N.rule.rule = true :=
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hP₀, rfl⟩
      have hrule := L.readers N.rule (L.inv.nodesOfRegistry u N hN)
      simp only [DeconstructionFirst.ruleOkB, Bool.and_eq_true] at hrule
      have hrd := hrule.2
      rw [hreads] at hrd
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hrd
      -- an edge from the step, at a conclusion `KD` of the variable
      have viaEdge : ∀ (k : Nat) t₂ l₂, Constraint.edge u k t₂ l₂ ∈ X →
          (∀ C : GFactPattern Sig, N.rule.rule.conclusions[k]? = some C → C = .KD (.metaVar y)) →
          False := by
        intro k t₂ l₂ he hconc
        obtain ⟨n₁, n₂, G₁, G₂, hn₁, hn₂, hG₁, hG₂, hu⟩ := L.inv.edgesUnified u k t₂ l₂ he
        obtain ⟨hR, hpar⟩ := L.same_class hN hn₁ rfl
        obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_eq hG₁
        rw [hR] at hC₀
        obtain rfl := hconc C₀ hC₀
        have hy : y ∈ N.rule.rule.params :=
          Checker.Node.mem_params_of_conclusion (n := N) (List.mem_of_getElem? hC₀) y (by simp)
        have hG₁r : (view registry X).resFact ((GFactPattern.KD (.metaVar y)).subst n₁.σ) =
            .KD (.metaVar m) := by
          simp only [GFactPattern.subst, GTermPattern.subst]
          rw [resFact_KD, ← hpar y hy, hw']
        have hG₂r := (L.resFact_eq hu).symm.trans hG₁r
        cases G₂ with
        | KD w₂ =>
            rw [resFact_KD] at hG₂r
            simp only [GFactPattern.KD.injEq] at hG₂r
            have hut := ord_of_ltIdx (ltIdx_of_edge L.inv.edgesUnified he)
            have hlt := pos_lt L.acyclic hut
            have hle := pos_le (X := X) (rep X t₂)
            exact ih _ (by omega) (Nat.le_refl _) hn₂ hG₂ hG₂r hm (hku.trans (.single hut))
        | _ => simp [View.resFact, resolveFact, GFactPattern.subst] at hG₂r
      -- an edge or a chain from the step
      have viaFollow : N.rule.rule.actions = [] →
          (∀ C : GFactPattern Sig, N.rule.rule.conclusions[0]? = some C →
            C = .KD (.metaVar y)) →
          (∀ k : Nat, k ≠ 0 → N.rule.rule.conclusions[k]? = none) → False := by
        intro hact hc0 hck
        have hconc : ∀ (k : Nat) (C : GFactPattern Sig), N.rule.rule.conclusions[k]? = some C →
            C = .KD (.metaVar y) := by
          intro k C hk
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exact hc0 C hk
          · rw [hck k (by omega)] at hk; cases hk
        obtain ⟨k, t₂, l₂, he | hc⟩ := L.inv.followed u N hN hact
        · exact viaEdge k t₂ l₂ he (hconc k)
        · rcases L.chain_settled hc with hun | hw
          · unfold Search.chainUnfolded at hun
            rcases Bool.or_eq_true_iff.mp hun with he | he
            · exact viaEdge k t₂ l₂ (edge_mem_of_mem_readCtx (List.contains_iff_mem.mp he))
                (hconc k)
            · obtain ⟨c, hc', hcd⟩ := List.any_eq_true.mp he
              cases c <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hcd
              rename_i s' k' d l'
              obtain ⟨⟨rfl, rfl⟩, -⟩ := hcd
              exact viaEdge _ d l' (edge_mem_of_mem_readCtx hc') (hconc _)
          · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hw
            exact L.false_of_waits (fun m' hm' => (L.walk_at hm' u).2.1) hc hu'
      rcases hrd with (hrd | hrd) | hrd
      · -- a `coerce`: its `KU` of the variable is merged with the earlier logging
        have hA : GActionPattern.KU (.metaVar y) ∈ N.rule.rule.actions := by
          rw [hrd] at hP₀ ⊢
          match l, hP₀ with
          | 0, h =>
              simp only [AttackerRules.coerce, List.getElem?_cons_zero, Option.some.injEq,
                GFactPattern.KD.injEq] at h
              simp [AttackerRules.coerce, ← h]
          | _ + 1, h => simp [AttackerRules.coerce] at h
        obtain ⟨B, hB, hu⟩ := L.inv.actionsUnified u N hN _ (List.mem_map_of_mem hA)
        obtain ⟨b', rfl, hb'⟩ := L.ku_of_actsUnified hu
        obtain ⟨b, j, hb, hbm, htr⟩ := hku
        have hl₁ := mem_logged_of (registry := registry) (ctx := X) (Ctx.mem_expand_of_mem hB rfl)
        have hl₂ := mem_logged_of (registry := registry) (ctx := X) hb
        rw [resolved_res] at hl₁ hl₂
        rw [hb'] at hl₁
        simp only [GTermPattern.subst] at hl₁
        rw [hw', ← hbm] at hl₁
        have hrep := L.rep_eq_of_logged hl₁ hl₂
        rw [hrep] at htr
        exact L.not_trans_self htr
      · -- the equality check: no conclusion, so nothing follows it
        refine viaFollow (by rw [hrd]; rfl) (fun C h => ?_) (fun k _ => ?_)
        · rw [hrd] at h; simp [AttackerRules.iequality] at h
        · rw [hrd]; simp [AttackerRules.iequality]
      · -- a destruction: of a variable carrier, it concludes the `KD` of the variable
        split at hrd
        · rename_i c keys ρ hdes
          obtain ⟨hact, hconc, hkd⟩ := destruction?_spec hdes
          have hc : c = .metaVar y := by
            have : GTermPattern.metaVar y ∈ N.rule.rule.premises.filterMap
                DeconstructionFirst.kdArg? :=
              List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hP₀, rfl⟩
            rw [hkd] at this
            exact (List.mem_singleton.mp this).symm
          subst hc
          have hρ := walkClosed_metaVar hrd
          subst hρ
          refine viaFollow hact (fun C h => ?_) (fun k hk => ?_)
          · rw [hconc] at h; simpa using h.symm
          · rw [hconc]
            match k, hk with
            | k + 1, _ => simp
        · cases hrd
  | _ => simp [GFactPattern.subst] at hP₀e

/-- **A `KD` of a message variable is no failure of a leaf where the moves that record its way are
done**: from each of the check's goals of it, the walk closes a cycle. -/
theorem false_of_orderFailure {t : Sig.GTermPattern} {s : TimeMetaId}
    (hf : orderFailure registry D (view registry X) (readCtx X)
      (Resolved.of registry (readCtx X)) = some (.normalForm (.kdOfVariable t s))) : False := by
  have hloose := looseOfStep_of_looseTied (cert := {}) L.structural L.shape L.equations
    L.inv.looseTied
  rw [orderFailure_eq] at hf
  simp only [L.kdBeforeKu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, L.orderings,
    List.head?_nil, Option.map_none] at hf
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp hf
  cases heq
  rcases orElse_eq_some_cases hg with hg | ⟨-, hg⟩
  · cases hg
  rcases orElse_eq_some_cases hg with hg | ⟨-, hg⟩
  · -- a `KD` in a state, or a recorded conclusion
    obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some hg
    have key : ∃ m, (Constraint.factInState (.KD t) s ∈ readCtx X ∨
        Constraint.conclusionAt (.KD t) s ∈ readCtx X) ∧
        (view registry X).res t = .metaVar m ∧ (view registry X).fresh.contains m = false ∧
        (view registry X).pub.contains m.val = false := by
      cases c with
      | factInState F s' =>
          cases F <;> simp only [reduceCtorEq] at hcv
          · rename_i t'
            split at hcv
            · rename_i m' hm'
              split at hcv
              · cases hcv
              · rename_i hne
                simp only [Option.some.injEq, NormalFormFailure.kdOfVariable.injEq] at hcv
                obtain ⟨rfl, rfl⟩ := hcv
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
                exact ⟨m', .inl hc, hm', hne⟩
            · cases hcv
      | conclusionAt F s' =>
          cases F <;> simp only [reduceCtorEq] at hcv
          · rename_i t'
            split at hcv
            · rename_i m' hm'
              split at hcv
              · cases hcv
              · rename_i hne
                simp only [Option.some.injEq, NormalFormFailure.kdOfVariable.injEq] at hcv
                obtain ⟨rfl, rfl⟩ := hcv
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
                exact ⟨m', .inr hc, hm', hne⟩
            · cases hcv
      | _ => simp at hcv
    obtain ⟨m, hc, hres, hne⟩ := key
    have hm : m ∈ goalVars registry D X := mem_goalVars_of_kd L.kdBeforeKu hc hres hne
    rcases hc with hc | hc
    · obtain ⟨x, hx, hcont⟩ := hloose.factInState _ _ hc
      obtain ⟨u, N, hN, hu, rfl⟩ := node_of_stepsAt hx
      obtain ⟨l, P, hl, hP⟩ := premise_of_view hcont
      rw [resFact_KD, hres] at hP
      cases P with
      | KD w =>
          rw [resFact_KD] at hP
          simp only [GFactPattern.KD.injEq] at hP
          have hku := (L.walk_at hm u).1 N l _ hN hl (by rw [metas_resFact_KD, hP]; simp)
          exact L.forward _ (Nat.le_refl _) hN hl hP hm hku
      | _ => simp [View.resFact, resolveFact, GFactPattern.subst] at hP
    · obtain ⟨x, hx, hcont⟩ := hloose.conclusionAt _ _ hc
      obtain ⟨u, N, hN, hu, rfl⟩ := node_of_stepsAt hx
      obtain ⟨k, C, hk, hC⟩ := conclusion_of_view hcont
      have hku := (L.walk_at hm u).2.1.1 N k C hN hk
        (by rw [hC, resFact_KD, hres]; simp [GFactPattern.metas_KD])
      rw [hu] at hku
      obtain ⟨b, j, hb, hbm, htr⟩ := hku
      exact L.false_of_recorded hc hres hb hbm htr
  · -- a chain that waits at a variable
    obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some hg
    cases c <;> (try simp only at hcv) <;> (try cases hcv)
    obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hcv
    cases hut
    exact L.false_of_waits (fun m' hm' => (L.walk_at hm' _).2.1) (chain_mem_of_mem_readCtx hc) hu

end Leaf

/-! ## The leaf the check fails on a `KD` of a message variable -/

/-- **The conditions of the check before a `KD` of a message variable pass**, where the check
fails a leaf on one, with a certificate without instances of its own. -/
theorem passes_of_kdOfVariable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {X : Ctx Sig} {next : Supply} {t : Sig.GTermPattern}
    {s : TimeMetaId}
    (h : firstFailure registry D lemmas X {} next = some (.normalForm (.kdOfVariable t s))) :
    equationFailure registry (view registry X) (readCtx X) = none ∧
    classFailure registry (view registry X) = none ∧
    supplyFailure (view registry X) X = none ∧
    actionFailure registry (view registry X) (readCtx X) = none ∧
    explainedFailure registry D (view registry X) (readCtx X)
      (({} : Certificate Sig).withNodes X) = none ∧
    pairingFailure registry D (readCtx X) (Resolved.of registry (readCtx X)) = none ∧
    mergeFailure registry D (view registry X) (readCtx X) (Resolved.of registry (readCtx X)) =
      none ∧
    orderFailure registry D (view registry X) (readCtx X) (Resolved.of registry (readCtx X)) =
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
the walk (`Leaf.false_of_orderFailure`), on a model whose carrier is structural and argument-wise
at its constructors, whose rules are grounded, read `KD` as deconstruction before construction
asks, and log every `KU` they conclude, with criteria that merge two loggings of one `KU` and have
no unions, at a leaf that keeps the invariant of reached contexts, with a certificate without
instances of its own. -/
theorem cyclicOrder_of_kdOfVariable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {X : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (hT : registry.theory.constructorStructural = true)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hgr : registry.Grounded)
    (hreaders : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    (hku : registry.kuLogged) (hkuU : D.kuUnique = true) (hunions : D.unions = [])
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
  have horder : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [] := by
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
  have hattacker : attackerGoals registry D (view registry X) (readCtx X)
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
  have hmerges : mergeMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [] := by
    rw [mergeFailure_eq] at hmerge
    have := Option.map_eq_none_iff.mp hmerge
    cases h : (mergeMoves registry D (readCtx X) (Resolved.of registry (readCtx X))).head? with
    | none => exact List.head?_eq_none_iff.mp h
    | some r => rw [h] at this; cases this
  cases hc : cyclicOrder (readCtx X)
  · exact (Leaf.false_of_orderFailure
      { structural := hT, argwise := hargwise, grounded := hgr, readers := hreaders,
        kuLogged := hku, kuUnique := hkuU, kdBeforeKu := hen, unions := hunions, inv := hinv,
        equations := heq, classes := hcl, unsupplied := hunsup, actions := hactions,
        attacker := hattacker, splits := hsplits, merges := hmerges, orderings := horder,
        provenance := hprov, acyclic := hc } hord).elim
  · rfl

end Tamalean.Core.Refutation.Search.VariableWalk
