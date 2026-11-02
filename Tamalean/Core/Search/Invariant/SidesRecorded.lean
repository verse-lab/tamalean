module

import Tamalean.Core.Search.Invariant.NodesOfRegistry
public import Tamalean.Core.Search.Invariant.Pieces
public import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Search.Invariant.Decompositions
import Tamalean.Core.Search.Invariant.Shape

/-!
# Every side condition of a node of a context the checker reaches is recorded

A reduction that adds a node of a rule with side conditions adds them next to it, as sort
conditions of the instance (`matchedRuleBody`, `nodeBody`); the other nodes it adds are of rules
without side conditions: `fr`, `isend`, `irecv`, `coerce`, and the deconstruction rules a chain's
step adds (`GProtocolRule.isDeconstruction`).  A substitution, a rewriting and a renaming rewrite a
node's instance and the sort conditions alike, since every side condition of a rule of the
registry is a sort condition on a variable (`GRuleRegistry.sidesOnVariablesB`): the condition of
the node is the sort of one parameter's pattern.  So every node of a context the checker reaches
has its side conditions recorded (`Invariant.sidesRecorded`), from a seed without nodes and graph
sources whose cases have theirs recorded, with their goal behind them, and whose goals have no
node.

The invariant is stronger than the form the progress lemmas read (`SelfSided`, `SidesRecorded`): each side condition of a
node's rule is on a parameter the node's instance covers, and the sort condition of that
parameter's pattern is recorded.  It is one of the framework's (`sidesRecordedInv`, in the
category of nodes): a node is good where its side conditions are recorded in the context, and
every piece that adds a node adds its side conditions next to it.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Side conditions recorded -/

/-- **Every node's side conditions are recorded** as sort conditions of the context. -/
def SidesRecorded (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → ∀ c ∈ n.sides, Constraint.termCondition c ∈ ctx

/-- **The side condition `c` of the node's rule is recorded in `X`**: it is a sort condition on
a parameter the instance covers, and `X` has the sort condition of that parameter's pattern. -/
def SideRecorded (X : Ctx Sig) (n : Node Sig) : GTermCondition Sig.toGTermSignature → Prop
  | .isFresh (.metaVar m) =>
      m.val < n.inst.length ∧ Constraint.termCondition (.isFresh (n.σ m)) ∈ X
  | .isConst (.metaVar m) =>
      m.val < n.inst.length ∧ Constraint.termCondition (.isConst (n.σ m)) ∈ X
  | _ => False

/-- **Every side condition of the node's rule is recorded in `X`.** -/
def NodeSidesIn (X : Ctx Sig) (n : Node Sig) : Prop :=
  ∀ c ∈ n.rule.rule.sideConditions, SideRecorded X n c

/-- **Every node of `X` has its side conditions recorded in `X`.** -/
def SelfSided (X : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ X → NodeSidesIn X n

theorem SideRecorded.mono {X Y : Ctx Sig} {n : Node Sig} {c : GTermCondition Sig.toGTermSignature}
    (h : SideRecorded X n c) (hXY : ∀ d ∈ X, d ∈ Y) : SideRecorded Y n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at h ⊢ <;>
    exact ⟨h.1, hXY _ h.2⟩

theorem NodeSidesIn.mono {X Y : Ctx Sig} {n : Node Sig} (h : NodeSidesIn X n)
    (hXY : ∀ d ∈ X, d ∈ Y) : NodeSidesIn Y n :=
  fun c hc => (h c hc).mono hXY

/-- **A node's side conditions are recorded wherever the sort conditions are.** -/
theorem NodeSidesIn.mono_sorts {X Y : Ctx Sig} {n : Node Sig} (h : NodeSidesIn X n)
    (hXY : ∀ d ∈ X, d.cat = .sort → d ∈ Y) : NodeSidesIn Y n := fun c hc => by
  have h' := h c hc
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at h' ⊢ <;>
    exact ⟨h'.1, hXY _ h'.2 rfl⟩

/-- A node of a rule without side conditions has them recorded everywhere. -/
theorem nodeSidesIn_of_nil {X : Ctx Sig} {n : Node Sig} (h : n.rule.rule.sideConditions = []) :
    NodeSidesIn X n := by
  intro c hc
  rw [h] at hc
  cases hc

/-- **The conjunct follows**: a side condition of a node is the sort condition of one
parameter's pattern, recorded. -/
theorem SelfSided.sidesRecorded {X : Ctx Sig} (h : SelfSided X) : SidesRecorded X := by
  intro s n hn c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  have := h s n hn c₀ hc₀
  rcases c₀ with (p | p) <;> cases p <;> simp only [SideRecorded] at this <;>
    simpa [GTermCondition.subst] using this.2

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
has no node. -/
theorem selfSided_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    SelfSided ctx := fun _ _ hn => by
  simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hn

/-! ## A rewriting of the instances -/

/-- The pattern of a parameter of a node whose instance is rewritten pattern by pattern is the
rewritten pattern, where the instance covers it. -/
theorem σ_map_inst {n : Node Sig} {g : Sig.GTermPattern → Sig.GTermPattern} {m : TermMetaId}
    (hm : m.val < n.inst.length) : ({ n with inst := n.inst.map g } : Node Sig).σ m = g (n.σ m) :=
        by
  simp [Node.σ, List.getD_eq_getElem?_getD, hm]

/-- **A map of the constraints that rewrites every instance and every sort condition by one
rewriting of patterns** keeps the nodes' side conditions recorded: a substitution, a
rewriting of a term. -/
theorem SelfSided.map {X : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    {g : Sig.GTermPattern → Sig.GTermPattern}
    (hnode : ∀ c s n', f c = .node s n' →
      ∃ n, c = .node s n ∧ n' = { n with inst := n.inst.map g })
    (hfresh : ∀ p, f (.termCondition (.isFresh p)) = .termCondition (.isFresh (g p)))
    (hconst : ∀ p, f (.termCondition (.isConst p)) = .termCondition (.isConst (g p)))
    (h : SelfSided X) : SelfSided (X.map f) := by
  intro s n' hn' c hc
  obtain ⟨c₀, hc₀, he⟩ := List.mem_map.mp hn'
  obtain ⟨n₀, rfl, rfl⟩ := hnode c₀ s n' he
  have := h _ n₀ hc₀ c hc
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
  all_goals
    refine ⟨by simpa using this.1, ?_⟩
    first
      | (rw [σ_map_inst this.1, ← hfresh]; exact List.mem_map_of_mem this.2)
      | (rw [σ_map_inst this.1, ← hconst]; exact List.mem_map_of_mem this.2)

/-! ## The nodes the pieces add -/

/-- **The node of an instance of a rule whose side conditions are on variables has them
recorded** where the sort conditions of the instance are. -/
theorem nodeSidesIn_ofSubst {lr : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern}
    {X : Ctx Sig} (hv : ∀ c ∈ lr.rule.sideConditions, c.onVariable = true)
    (hX : ∀ c ∈ lr.rule.sideConditions, Constraint.termCondition (c.subst θ) ∈ X) :
    NodeSidesIn X (Node.ofSubst lr θ) := by
  intro c hc
  have hvc := hv c hc
  have hm := hX c hc
  rcases c with (q | q) <;> cases q <;> simp only [GTermCondition.onVariable] at hvc <;>
    (try cases hvc) <;> simp only [SideRecorded]
  all_goals
    rename_i m
    have hp : m ∈ lr.rule.params :=
      Node.mem_params_of_side (n := Node.ofSubst lr θ) hc m (by simp [GTermCondition.metas])
    refine ⟨by simpa [Node.ofSubst] using Node.lt_paramCeil hp, ?_⟩
    rw [Node.ofSubst_σ hp]
    simpa [GTermCondition.subst] using hm

/-- **A node with its sort conditions and actions has its side conditions recorded**, where they
are on parameters its instance covers. -/
theorem nodeSidesIn_nodeBody {n : Node Sig}
    (hv : ∀ c ∈ n.rule.rule.sideConditions, c.onVariable = true)
    (hlen : ∀ c ∈ n.rule.rule.sideConditions, ∀ m ∈ c.metas, m.val < n.inst.length)
    (p : TimeMetaId) : NodeSidesIn (nodeBody n p) n := by
  intro c hc
  have hvc := hv c hc
  have hl := hlen c hc
  have hm : Constraint.termCondition (c.subst n.σ) ∈ nodeBody n p :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hc)))
  rcases c with (q | q) <;> cases q <;> simp only [GTermCondition.onVariable] at hvc <;>
    (try cases hvc) <;> simp only [SideRecorded]
  all_goals
    rename_i m
    exact ⟨hl m (by simp [GTermCondition.metas]), by simpa [GTermCondition.subst] using hm⟩

/-- The node of a premise's exploitation has its side conditions recorded where its side
conditions and actions are: `isend` has none, and the one of `fr` is on its parameter. -/
theorem ExploitNode.sides {X C : Ctx Sig} {s : TimeMetaId} {n : Node Sig} (h : ExploitNode X s n)
    (hX : X ⊆ C) : NodeSidesIn C n := by
  obtain ⟨t, rfl | rfl, hsub⟩ := h
  · exact nodeSidesIn_of_nil rfl
  · exact (nodeSidesIn_nodeBody (by simp [AttackerRules.fr, GTermCondition.onVariable])
      (by simp [AttackerRules.fr, GTermCondition.metas, AttackerRules.x_id]) s).mono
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
theorem onVariable_of_mem {registry : GRuleRegistry Sig} (h : registry.sidesOnVariablesB = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules) :
    ∀ c ∈ lr.rule.sideConditions, c.onVariable = true := by
  simp only [GRuleRegistry.sidesOnVariablesB, List.all_eq_true] at h
  exact h lr hlr

/-! ## The cases of a graph source -/

/-- **A substitution reads only the pattern's metavariables.** -/
theorem _root_.Tamalean.Core.GTermPattern.subst_congr {TSig : GTermSignature}
    {σ τ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (∀ m ∈ p.metas, σ m = τ m) → p.subst σ = p.subst τ := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; exact h m (by simp)
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func]
      congr 1
      exact List.map_congr_left fun q hq =>
        ih q hq fun m hm => h m (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hm⟩)

/-- **A sort condition of a case at a use is one the case adds or one of the using context**:
where the case leaves it out as the goal's, or where it is the goal's own, the goal has it, and
the goal occurs at the use (`GraphSource.goalAt`), so the using context has it renamed as the use
renames it, which is how the case renames a constraint of the goal. -/
theorem termCondition_mem_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {gs : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoalAt : gs.goalAt registry ctx u = true) {d : GTermCondition Sig.toGTermSignature}
    (hd : Constraint.termCondition d ∈ (leaf ++ gs.goal).map (gs.renameAt next u)) :
    Constraint.termCondition d ∈ ((leaf.map (gs.renameAt next u)).filter
      fun c => !(gs.goal.map (gs.renameAt next u)).contains c) ++ ctx := by
  cases hin : (gs.goal.map (gs.renameAt next u)).contains (Constraint.termCondition d)
  · refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by rw [hin]; rfl⟩)
    rw [List.map_append] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hd
    · rw [List.contains_iff_mem.mpr hd] at hin
      cases hin
  · refine List.mem_append_right _ ?_
    obtain ⟨g, hg, hge⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
    cases g with
    | termCondition d₀ =>
        -- the goal's metavariables are below its ceiling, where the case renames as the use
        have hm : ∀ m ∈ (Constraint.termCondition d₀ : Constraint Sig).termMetas,
            useSubst u.termOf (ctxTermCeil gs.goal) next.term m = u.termOf m := fun m hm => by
          simp [useSubst, le_ctxTermCeil_of_mem hg hm]
        have hfound := List.all_eq_true.mp hgoalAt _ hg
        simp only [Bool.and_eq_true] at hfound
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

/-- A renaming keeps a node's side conditions recorded: it gives the node the instance of its
rule at the renamed patterns, and renames the sort conditions alike. -/
theorem SelfSided.rename {X : Ctx Sig} (h : SelfSided X) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) : SelfSided (X.map (Constraint.rename σ ρ)) := by
  intro s n' hn' c hc
  obtain ⟨c₀, hc₀, he⟩ := List.mem_map.mp hn'
  cases c₀ with
  | node s₀ n₀ =>
      simp only [Constraint.rename, Constraint.node.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have := h s₀ n₀ hc₀ c hc
      rcases c with (q | q) <;> cases q <;> simp only [SideRecorded] at this ⊢
      all_goals
        rename_i m
        have hp : m ∈ n₀.rule.rule.params :=
          Node.mem_params_of_side (n := n₀) hc m (by simp [GTermCondition.metas])
        refine ⟨by simpa [Node.ofSubst] using Node.lt_paramCeil hp, ?_⟩
        rw [Node.ofSubst_σ hp]
        exact List.mem_map_of_mem (f := Constraint.rename σ ρ) this.2
  | _ => simp [Constraint.rename] at he

/-! ## The invariant on the framework -/

/-- **The invariant**: a node is good where its side conditions are recorded in the context.  It
constrains nodes. -/
def sidesRecordedInv : LocalInv Sig :=
  .ofNodes (fun C _ n => NodeSidesIn C n) fun h hC => NodeSidesIn.mono h fun _ hc => hC hc

theorem holds_sidesRecordedInv {ctx : Ctx Sig} :
    (sidesRecordedInv (Sig := Sig)).Holds ctx ↔ SelfSided ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- **Every piece keeps the invariant**: a step of a rule of the registry adds its side conditions
next to its node, on variables; the other nodes a piece adds are of rules without side
conditions, or of `fr` with its sort condition; a case of a graph source renames a leaf whose
nodes have theirs recorded, with its goal behind it, and what it leaves out as the goal's the
context has; every other piece adds no node. -/
theorem sidesRecorded_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hsv : registry.sidesOnVariablesB = true)
    (ht : sidesRecordedInv.OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources sidesRecordedInv := by
  intro p
  cases p
  case step lr u off p base =>
    rintro _ _ _ hf _ _ hp c hc s n rfl
    rcases Piece.node_mem_step registry hc with ⟨rfl, rfl⟩ | h
    · refine nodeSidesIn_ofSubst (onVariable_of_mem hsv hf.1) fun d hd => hp ?_
      exact subset_withExploit registry (unifiedRuleBody lr u off s) base
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun c => Constraint.termCondition
            (c.subst (u.1.toSubstOffset off))) hd))))
    · exact h.sides hp
  case recorded lr u off d base =>
    rintro _ _ _ hf _ _ hp c hc s n rfl
    rcases Piece.node_mem_recorded registry hc with ⟨-, rfl⟩ | h
    · rcases hf.2.2.2.1 with ⟨rfl, -⟩ | ⟨-, hdec, -⟩
      · exact nodeSidesIn_of_nil rfl
      · exact nodeSidesIn_of_nil (sideConditions_of_isDeconstruction hdec)
    · exact h.sides hp
  case coerce t j =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.node.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact nodeSidesIn_of_nil rfl
  case imported g n u leaf =>
    rintro _ _ _ hf _ hctx hp c hc s n' rfl d hd
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    have hside := (holds_sidesRecordedInv.mp ((ht g hg).2 _ _ cs hcs leaf hleaf)).rename
      (useSubst u.termOf (ctxTermCeil g.goal) _) (useSlots u.slotOf (ctxSlotCeil g.goal) _) s n'
      (by rw [List.map_append]; exact List.mem_append_left _ (List.mem_filter.mp hc).1) d hd
    rcases d with (q | q) <;> cases q <;> simp only [SideRecorded] at hside ⊢ <;>
      exact ⟨hside.1, (List.mem_append.mp (termCondition_mem_caseAt registry happ.1.1
        hside.2)).elim (fun h => hp h) fun h => hctx h⟩
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **Both rewrites keep the invariant**: they rewrite a node's instance and the sort conditions
alike. -/
theorem sidesRecorded_rewrites (registry : GRuleRegistry Sig) :
    (sidesRecordedInv (Sig := Sig)).Rewrites registry where
  substitute {ctx x t X} hf h := by
    refine sidesRecordedInv.holds_append (holds_sidesRecordedInv.mpr
      (SelfSided.map (g := (·.subst (substAt x t)))
        (fun _ _ _ hc => Constraint.substitute_eq_node hc) (fun _ => rfl) (fun _ => rfl)
        (holds_sidesRecordedInv.mp h)))
      fun d hd s n hn => ?_
    rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · cases hd
    · rw [List.mem_singleton.mp hd] at hn
      cases hn
  normalize {ctx p q} _ h := holds_sidesRecordedInv.mpr
    (SelfSided.map (g := (·.replaceP p q))
      (fun _ _ _ hc => Constraint.replaceP_eq_node hc) (fun _ => rfl) (fun _ => rfl)
      (holds_sidesRecordedInv.mp h))

/-- **Every replacement keeps the invariant over a carrier without a table of variants**: there
it drops no sort condition (`ReplaceFits.sorts`), and it adds no node. -/
theorem sidesRecorded_replaces (registry : GRuleRegistry Sig) :
    ((sidesRecordedInv (Sig := Sig)).onlyIf (registry.theory.variants = [])).Replaces registry :=
  ⟨fun {_ _ keep} hf h c hc hv => by
    rcases List.mem_append.mp hc with hc | hc
    · refine sidesRecordedInv.off ?_
      rcases hf.added c hc with h' | h' | h' <;> rw [h'] <;> rfl
    · intro s n hcn
      refine (h c (List.mem_filter.mp hc).1 hv s n hcn).mono_sorts fun d hd hs => ?_
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨hd, ?_⟩)
      cases hk : keep d
      · exact absurd hs (hf.sorts hv d hd hk)
      · rfl⟩

end Tamalean.Core.Refutation.Search
