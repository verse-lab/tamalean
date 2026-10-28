import Tamalean.Core.Search.Invariant.NodesOfRegistry

/-!
# Every side condition of a node of a context the checker reaches is recorded

A reduction that adds a node of a rule with side conditions adds them next to it, as sort
conditions of the instance (`matchedRuleBody`, `nodeBody`); the other nodes it adds are of rules
without side conditions: `fr`, `isend`, `irecv`, `coerce`, the construction rules `ku_f` a source
case records its step with (`StepRecordingSources`), and the deconstruction rules a chain's step
adds (`GProtocolRule.isDeconstruction`).  A substitution, a rewriting and a renaming rewrite a
node's instance and the sort conditions alike, since every side condition of a rule of the
registry is a sort condition on a variable (`GRuleRegistry.sidesOnVariablesB`): the condition of
the node is the sort of one parameter's pattern.  So every node of a context the checker reaches
has its side conditions recorded (`Reached.sidesRecorded`), from a seed without nodes and a source
table whose leaves have theirs recorded and whose goals have no sort condition
(`TableSidesRecorded`), which a case would leave out.

The invariant carried is stronger than the conjunct (`SelfSided`): each side condition of a
node's rule is on a parameter the node's instance covers, and the sort condition of that
parameter's pattern is recorded.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

@[simp] theorem Constraint.isNode_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isNode = false := rfl

@[simp] theorem Constraint.isNode_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isNode = false := rfl

@[simp] theorem Constraint.isNode_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isNode = false := rfl

@[simp] theorem Constraint.isNode_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isNode = false := rfl

@[simp] theorem Constraint.isNode_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isNode = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isNode_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isNode = false := rfl

@[simp] theorem Constraint.isNode_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isNode = false := rfl

@[simp] theorem Constraint.isNode_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isNode = false := rfl

@[simp] theorem Constraint.isNode_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).isNode = false := rfl

@[simp] theorem Constraint.isNode_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isNode = false := rfl

@[simp] theorem Constraint.isNode_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isNode = false := rfl

@[simp] theorem Constraint.isNode_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).isNode = false := rfl

@[simp] theorem Constraint.isNode_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).isNode = false := rfl

@[simp] theorem Constraint.isNode_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isNode = false := rfl

@[simp] theorem Constraint.isNode_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isNode = false := rfl

@[simp] theorem Constraint.isNode_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isNode = false := rfl

@[simp] theorem Constraint.isNode_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isNode = true := rfl

end Tamalean.Core.Refutation.Checker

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

theorem selfSided_of_noNode {X : Ctx Sig} (h : ∀ c ∈ X, c.isNode = false) : SelfSided X :=
  fun s n hn => by have := h _ hn; simp at this

theorem SelfSided.append {X Y : Ctx Sig} (hX : SelfSided X) (hY : SelfSided Y) :
    SelfSided (X ++ Y) := by
  intro s n hn
  rcases List.mem_append.mp hn with hn | hn
  · exact (hX s n hn).mono fun d hd => List.mem_append_left _ hd
  · exact (hY s n hn).mono fun d hd => List.mem_append_right _ hd

theorem SelfSided.cons_noNode {c : Constraint Sig} {X : Ctx Sig} (hc : c.isNode = false)
    (hX : SelfSided X) : SelfSided (c :: X) :=
  (SelfSided.append (X := [c]) (selfSided_of_noNode (by simpa using hc)) hX)

/-- A node whose side conditions the rest records, in front of a context whose nodes have
theirs recorded. -/
theorem SelfSided.node_cons {p : TimeMetaId} {n : Node Sig} {X : Ctx Sig}
    (hn : NodeSidesIn (.node p n :: X) n) (hX : SelfSided X) : SelfSided (.node p n :: X) := by
  intro s n' hn'
  rcases List.mem_cons.mp hn' with h | h
  · cases h; exact hn
  · exact (hX s n' h).mono fun d hd => List.mem_cons_of_mem _ hd

theorem SelfSided.filter_of_nodes {X : Ctx Sig} (h : SelfSided X) (keep : Constraint Sig → Bool)
    (hk : ∀ c ∈ X, c.isNode = false → keep c = false → ∀ d, c ≠ Constraint.termCondition d) :
    SelfSided (X.filter keep) := by
  intro s n hn c hc
  have hnX := (List.mem_filter.mp hn).1
  have := h s n hnX c hc
  have kept : ∀ d, Constraint.termCondition d ∈ X → keep (.termCondition d) = true := by
    intro d hd
    cases hk' : keep (.termCondition d)
    · exact absurd rfl (hk _ hd rfl hk' d)
    · rfl
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢ <;>
    exact ⟨this.1, List.mem_filter.mpr ⟨this.2, kept _ this.2⟩⟩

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
    (hnode : ∀ s n, f (.node s n) = .node s { n with inst := n.inst.map g })
    (hfresh : ∀ p, f (.termCondition (.isFresh p)) = .termCondition (.isFresh (g p)))
    (hconst : ∀ p, f (.termCondition (.isConst p)) = .termCondition (.isConst (g p)))
    (hnn : ∀ c, c.isNode = false → (f c).isNode = false) (h : SelfSided X) :
    SelfSided (X.map f) := by
  intro s n' hn' c hc
  obtain ⟨c₀, hc₀, he⟩ := List.mem_map.mp hn'
  cases hc₀n : c₀.isNode with
  | false =>
      have := hnn c₀ hc₀n
      rw [he] at this
      simp at this
  | true =>
  cases c₀ with
  | node s₀ n₀ =>
      rw [hnode] at he
      cases he
      have := h _ n₀ hc₀ c hc
      rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
      all_goals
        refine ⟨by simpa using this.1, ?_⟩
        first
          | (rw [σ_map_inst this.1, ← hfresh]; exact List.mem_map_of_mem this.2)
          | (rw [σ_map_inst this.1, ← hconst]; exact List.mem_map_of_mem this.2)
  | _ => cases hc₀n

/-! ## Constraints without nodes -/

/-- **No constraint of `X` is a node.** -/
def NoNode (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isNode = false

theorem NoNode.selfSided {X : Ctx Sig} (h : NoNode X) : SelfSided X := selfSided_of_noNode h

@[simp] theorem noNode_nil : NoNode ([] : Ctx Sig) := nofun

@[simp] theorem noNode_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoNode (c :: X) ↔ c.isNode = false ∧ NoNode X :=
  List.forall_mem_cons

@[simp] theorem noNode_append {X Y : Ctx Sig} : NoNode (X ++ Y) ↔ NoNode X ∧ NoNode Y :=
  List.forall_mem_append

@[simp] theorem noNode_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NoNode (L.map f) ↔ ∀ a ∈ L, (f a).isNode = false :=
  List.forall_mem_map

theorem noNode_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isNode = false) : NoNode (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noNode_flatMap {α : Type} {f : α → Ctx Sig} {L : List α} (h : ∀ a ∈ L, NoNode (f a)) :
    NoNode (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem noNode_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : NoNode A) (hB : NoNode B) :
    NoNode (if c then A else B) := by
  split <;> assumption

theorem noNode_unifiedEquations (u : Unified Sig) (off : Nat) : NoNode (u.equations off) :=
  noNode_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem noNode_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NoNode (kuImplicitAdded c j k as)
  | _, [] => noNode_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, noNode_cons, Constraint.isNode_observed,
        Constraint.isNode_ltIdx, true_and]
      exact noNode_kuImplicitAdded c j (k + 1) as

/-! ## The nodes the reductions add -/

theorem selfSided_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, SelfSided (f a)) : SelfSided (L.flatMap f) := by
  induction L with
  | nil => exact selfSided_of_noNode nofun
  | cons a L ih =>
      rw [List.flatMap_cons]
      exact (h a List.mem_cons_self).append fun s n hn =>
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) s n hn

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

theorem selfSided_matchedRuleBody {lr : GLawfulProtocolRule Sig}
    (hv : ∀ c ∈ lr.rule.sideConditions, c.onVariable = true) (σ : Bindings Sig) (off : Nat)
    (p : TimeMetaId) : SelfSided (matchedRuleBody lr σ off p) := by
  unfold matchedRuleBody
  refine SelfSided.node_cons (nodeSidesIn_ofSubst hv fun c hc => ?_)
    (NoNode.selfSided (by simp))
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hc))

theorem selfSided_unifiedRuleBody {lr : GLawfulProtocolRule Sig}
    (hv : ∀ c ∈ lr.rule.sideConditions, c.onVariable = true) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : SelfSided (unifiedRuleBody lr u off p) :=
  (selfSided_matchedRuleBody hv _ _ _).append (noNode_unifiedEquations _ _).selfSided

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

/-- The node of `fr` for a pattern, with its sort condition and action, has its side condition
recorded. -/
theorem selfSided_frBody (t : Sig.GTermPattern) (p : TimeMetaId) :
    SelfSided (nodeBody ⟨AttackerRules.fr Sig, [t]⟩ p) :=
  SelfSided.node_cons (nodeSidesIn_nodeBody
    (by simp [AttackerRules.fr, GTermCondition.onVariable])
    (by simp [AttackerRules.fr, GTermCondition.metas, AttackerRules.x_id]) p)
    (NoNode.selfSided (by simp))

/-- The node of a rule without side conditions, with its sort conditions and actions. -/
theorem selfSided_nodeBody {n : Node Sig} (h : n.rule.rule.sideConditions = []) (p : TimeMetaId) :
    SelfSided (nodeBody n p) :=
  SelfSided.node_cons (nodeSidesIn_of_nil h) (NoNode.selfSided (by simp))

theorem selfSided_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    SelfSided (exploitPremises registry n s base) := by
  refine selfSided_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt]
  all_goals first
    | (split
       · first
          | exact (selfSided_nodeBody (n := ⟨AttackerRules.isend Sig, _⟩) rfl _).append
              (NoNode.selfSided (by simp))
          | exact (selfSided_frBody _ _).append (NoNode.selfSided (by simp))
          | exact NoNode.selfSided (by simp)
       · exact NoNode.selfSided (by simp))
    | exact NoNode.selfSided (by simp)

theorem selfSided_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : SelfSided body) (base : Nat) :
    SelfSided (withExploit registry body base) := by
  unfold withExploit
  split
  · exact h.append (selfSided_exploitPremises _ _ _ _)
  · exact h

theorem selfSided_stepRecord {lr : GLawfulProtocolRule Sig} (h : lr.rule.sideConditions = [])
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) : SelfSided (stepRecord lr σ d) :=
  SelfSided.node_cons (nodeSidesIn_of_nil h) (NoNode.selfSided (by simp))

/-- A deconstruction rule has no side condition. -/
theorem sideConditions_of_isDeconstruction {r : GProtocolRule Sig} (h : r.isDeconstruction = true) :
    r.sideConditions = [] := by
  unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact hc.1.2
  · cases h

theorem selfSided_coerceAtSlot (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : SelfSided (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact SelfSided.node_cons (nodeSidesIn_of_nil rfl) (selfSided_of_noNode nofun)
  · exact selfSided_of_noNode nofun

theorem noNode_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), NoNode (FactSourceCase.materializeFrom q k Fs)
  | _, [] => noNode_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, noNode_cons, Constraint.isNode_factInState,
        Constraint.isNode_ltIdx, true_and]
      exact noNode_materializeFrom q (k + 1) Fs

theorem noNode_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), NoNode (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => noNode_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, noNode_cons,
        Constraint.isNode_conclusionAt, Constraint.isNode_ltIdx, true_and]
      exact noNode_materializeConcluded q (k + 1) Fs

/-- **The constraints a source case adds have the side conditions of their node recorded**,
where the node of the step that builds its fact is of a rule without them. -/
theorem selfSided_added {sc : FactSourceCase Sig}
    (hb : ∀ n ∈ sc.built, n.rule.rule.sideConditions = []) (q : TimeMetaId) (k : Nat) :
    SelfSided (sc.added q k) := by
  simp only [FactSourceCase.added]
  refine SelfSided.append (selfSided_of_noNode ?_) ?_
  · show NoNode _
    simp only [noNode_append]
    exact ⟨⟨by simp, noNode_materializeFrom _ _ _⟩, noNode_materializeConcluded _ _ _⟩
  · revert hb
    cases sc.built with
    | none => exact fun _ => selfSided_of_noNode nofun
    | some n =>
        intro hb
        exact (selfSided_nodeBody (hb n rfl) _).append (NoNode.selfSided (by simp))

/-- **The constraints a source case adds, as the checker adds them** (`FactSourceCase.checked`),
have the side conditions of their nodes recorded, where the node of the step that builds its fact
is of a rule without them: the exploitation of its premises adds its nodes with theirs. -/
theorem selfSided_checked (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {sc : FactSourceCase Sig} (hb : ∀ n ∈ sc.built, n.rule.rule.sideConditions = [])
    (q : TimeMetaId) (k : Nat) :
    SelfSided (sc.checked registry q k) := by
  simp only [FactSourceCase.checked]
  refine SelfSided.append (selfSided_of_noNode fun c hc => ?_) (selfSided_withExploit registry ?_ _)
  · simp only [List.mem_append, List.mem_map] at hc
    rcases hc with (⟨e, -, rfl⟩ | hc) | hc
    · simp [Constraint.eqTerm, Constraint.isNode]
    · exact noNode_materializeFrom _ _ _ c
        (FactSourceCase.mem_materializeFrom_of_mem_materializeKept hc)
    · exact noNode_materializeConcluded _ _ _ c hc
  · revert hb
    cases sc.built with
    | none => exact fun _ => selfSided_of_noNode nofun
    | some n =>
        intro hb
        exact (selfSided_nodeBody (hb n rfl) _).append (NoNode.selfSided (by simp))

/-- **A case that records the attacker steps of its derivation builds its fact by a node of a
rule without side conditions**: none, or `ku_f`. -/
theorem built_sides_of_recordsSteps {F : GFactPattern Sig} {sc : FactSourceCase Sig}
    (hr : sc.RecordsSteps F) : ∀ n ∈ sc.built, n.rule.rule.sideConditions = [] := by
  intro n hn
  unfold FactSourceCase.RecordsSteps at hr
  split at hr
  · rw [hr.2] at hn; cases hn
  · rw [hr.2] at hn; cases hn
  · rw [hr] at hn; cases hn; rfl
  · rw [hr] at hn; cases hn
  · rw [hr] at hn; cases hn
  · exact hr.elim

/-- The side conditions of the rules of a registry that passes its check are on variables. -/
theorem onVariable_of_mem {registry : GRuleRegistry Sig} (h : registry.sidesOnVariablesB = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules) :
    ∀ c ∈ lr.rule.sideConditions, c.onVariable = true := by
  simp only [GRuleRegistry.sidesOnVariablesB, List.all_eq_true] at h
  exact h lr hlr

/-! ## Each reduction keeps the side conditions recorded -/

/-- **Every case puts constraints in front of the context whose nodes have their side conditions
recorded among them.** -/
def AddsSided (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ SelfSided X

/-- **Every case puts constraints in front of the context, none of them a node.** -/
def AddsNoNode (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoNode X

theorem AddsNoNode.case {ctx X : Ctx Sig} {next : Supply} (h : NoNode X) :
    AddsNoNode ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoNode.nil {ctx : Ctx Sig} : AddsNoNode ctx [] := nofun

theorem AddsNoNode.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoNode ctx A) (hB : AddsNoNode ctx B) : AddsNoNode ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

theorem AddsNoNode.sided {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoNode ctx cases) : AddsSided ctx cases := fun c hc => by
  obtain ⟨X, hX, hn⟩ := h c hc
  exact ⟨X, hX, hn.selfSided⟩

theorem AddsSided.case {ctx X : Ctx Sig} {next : Supply} (h : SelfSided X) :
    AddsSided ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsSided.nil {ctx : Ctx Sig} : AddsSided ctx [] := nofun

theorem AddsSided.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsSided ctx A) (hB : AddsSided ctx B) : AddsSided ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **No case of a reduction has a node without its side conditions recorded.** -/
def CasesSided (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, SelfSided c.2

theorem AddsSided.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsSided ctx cases) (hctx : SelfSided ctx) : CasesSided cases := fun c hc => by
  obtain ⟨X, hX, hs⟩ := h c hc
  rw [hX]
  exact hs.append hctx

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem nodeActionBranches_noNode (n : Node Sig) (A : GActionPattern Sig) :
    AddsNoNode ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem freshUnique_noNode [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsNoNode ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem splitEq_noNode {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNoNode ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, noNode_cons.mpr ⟨rfl, noNode_filterMap fun _ _ _ hd => copyWith_isNode hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_noNode [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoNode ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem splitAtoms_noNode {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : AddsNoNode ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [noNode_append]
    refine ⟨⟨by simp, noNode_filterMap fun _ _ _ hd => copyAssigned_isNode hd⟩,
      noNode_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_noNode {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoNode ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNoNode.nil | exact AddsNoNode.case (by simp)

theorem openExistsMsg_noNode {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoNode ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNoNode.case (by
    simp only [noNode_cons, Constraint.isNode_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_noNode [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNoNode ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem kuFact_noNode [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsNoNode ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem openExistsAction_noNode {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoNode ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem decomposeFormula_noNode {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoNode ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoNode.case (by simp)
  · exact AddsNoNode.append (AddsNoNode.case (by simp)) (AddsNoNode.case (by simp))

theorem rewriteObserved_noNode {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoNode ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem rewriteFact_noNode {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsNoNode ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem decomposeTermEq_noNode {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoNode ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem openExistsFormula_noNode {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoNode ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem chainUnique_noNode [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoNode ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem nodeEq_noNode {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoNode ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoNode.case (by simp)
  · exact AddsNoNode.nil

theorem edgeUnique_noNode {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsNoNode ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoNode.nil | exact AddsNoNode.case (by simp)

theorem splitNotBefore_noNode {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNoNode ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoNode.append (AddsNoNode.case (by simp)) (AddsNoNode.case (by simp))
  · cases h

theorem irreducibleEq_noNode {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoNode ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (by simp)

theorem kuImplicit_noNode {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoNode ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (noNode_kuImplicitAdded _ _ _ _)

theorem kuUnion_noNode {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoNode ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoNode.case (noNode_kuImplicitAdded _ _ _ _)

theorem kuUnique_noNode {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoNode ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoNode.case (by simp)
  · cases h

theorem kdUnique_noNode {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoNode ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoNode.case (by simp)
  · cases h

theorem actionOriginBranches_sided [RegistryEvidence registry]
    (hv : registry.sidesOnVariablesB = true) (A : GActionPattern Sig) (slot : TimeMetaId) :
    AddsSided ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, selfSided_withExploit registry
      (selfSided_unifiedRuleBody (onVariable_of_mem hv hlr) _ _ _) _⟩

theorem producerBranches_sided [RegistryEvidence registry]
    (hv : registry.sidesOnVariablesB = true) (refs : List (SourceRefinement registry))
    (hsrc : DestructorFreeSources refs) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsSided ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, -, hfp⟩ := hc
  have hlr' := (registry.resolveSources_keepsNoDestructor hsrc.keeps F).1 lr hlr
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, SelfSided.cons_noNode rfl (selfSided_withExploit registry
      (selfSided_unifiedRuleBody (onVariable_of_mem hv hlr') _ _ _) _)⟩

theorem solvePremiseBranches_sided [RegistryEvidence registry]
    (hv : registry.sidesOnVariablesB = true) (P : GFactPattern Sig) (t : TimeMetaId) (l : Nat) :
    AddsSided ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, SelfSided.cons_noNode rfl (selfSided_withExploit registry
      (selfSided_unifiedRuleBody (onVariable_of_mem hv hlr) _ _ _) _)⟩

theorem producerCases_sided [RegistryEvidence registry] (hv : registry.sidesOnVariablesB = true)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsSided ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hr := registry.resolveSources_recordsSteps hrec.recorded F refined hrefined _ _ cs hcs
        sc hsc
      exact ⟨_, rfl, selfSided_checked registry (built_sides_of_recordsSteps hr) _ _⟩
    · exact producerBranches_sided registry hv refs hsrc F slot
  · exact producerBranches_sided registry hv refs hsrc F slot

theorem producer_sided [RegistryEvidence registry] (hv : registry.sidesOnVariablesB = true)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : AddsSided ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_sided registry hv refs hsrc hrec F _
  · cases h

theorem producerAt_sided [RegistryEvidence registry] (hv : registry.sidesOnVariablesB = true)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsSided ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_sided registry hv refs hsrc hrec F _
  · cases h

theorem solvePremise_sided [RegistryEvidence registry] (hv : registry.sidesOnVariablesB = true)
    {t : TimeMetaId} {l : Nat} (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsSided ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsSided.case ((selfSided_stepRecord rfl _ _).append (NoNode.selfSided (by simp)))
  · exact solvePremiseBranches_sided registry hv _ _ _

theorem solveAction_sided [RegistryEvidence registry] (hv : registry.sidesOnVariablesB = true)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : AddsSided ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact (nodeActionBranches_noNode registry _ _).sided
  · exact actionOriginBranches_sided registry hv _ _

theorem chainStep_sided [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat} (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsSided ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsSided.append ?_ ?_
  · split
    · exact AddsSided.case (NoNode.selfSided (by simp))
    · exact AddsSided.nil
  · intro c hc
    obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · rename_i hdec
      obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hc
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, SelfSided.cons_noNode rfl (SelfSided.append (SelfSided.append
            (selfSided_withExploit registry
              (selfSided_stepRecord (sideConditions_of_isDeconstruction hdec) _ _) _)
            (noNode_unifiedEquations _ _).selfSided) (NoNode.selfSided (by simp)))⟩
      · cases hP
    · cases hc

theorem kdBeforeKu_sided {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsSided ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsSided.case (by
    first
    | exact selfSided_coerceAtSlot _ _ _ _
    | exact SelfSided.cons_noNode (by simp) (selfSided_coerceAtSlot _ _ _ _))

theorem substitute_sided {x : TermMetaId} {t : Sig.GTermPattern} (hctx : SelfSided ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesSided cases := by
  have hY : SelfSided (ctx.map (Constraint.substitute registry.theory x t)) :=
    hctx.map (g := (·.subst (substAt x t))) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun c hc => by
        cases c <;> first | rfl | (simp only [Constraint.substitute]; split <;> rfl) | cases hc)
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hY
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact SelfSided.cons_noNode rfl hY

theorem normalize_sided {p q : Sig.GTermPattern} (hctx : SelfSided ctx)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesSided cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact hctx.map (g := (·.replaceP p q)) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun c hc => by cases c with
        | termCondition c => cases c <;> rfl
        | node => cases hc
        | _ => rfl)
  · cases h

end Checkers

/-! ## The source table -/

/-- The constraint is a sort condition. -/
def isTermCondition : Constraint Sig → Bool
  | .termCondition _ => true
  | _ => false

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

/-- **The leaves of a source table have their nodes' side conditions recorded.**  A sort
condition of an entry's goal, which a case leaves out of what it adds as the goal's, is one of
the using context (`termCondition_mem_caseAt`).  The empty table is so. -/
def TableSidesRecorded (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, SelfSided leaf

/-- **A sort condition of a case at a use is one the case adds or one of the using context**:
where the case leaves it out as the goal's, the goal has it, and the goal occurs at the use
(`SourceEntry.goalAt`), so the using context has it renamed as the use renames it, which is how
the case renames a constraint of the goal. -/
theorem termCondition_mem_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoalAt : e.goalAt registry ctx u = true) {d : GTermCondition Sig.toGTermSignature}
    (hd : Constraint.termCondition d ∈ leaf.map (e.renameAt next u)) :
    Constraint.termCondition d ∈ ((leaf.map (e.renameAt next u)).filter
      fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx := by
  cases hin : (e.goal.map (e.renameAt next u)).contains (Constraint.termCondition d)
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hd, by rw [hin]; rfl⟩)
  · refine List.mem_append_right _ ?_
    obtain ⟨g, hg, hge⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
    cases g with
    | termCondition d₀ =>
        -- the goal's metavariables are below its ceiling, where the case renames as the use
        have hm : ∀ m ∈ (Constraint.termCondition d₀ : Constraint Sig).termMetas,
            useSubst u.termOf (ctxTermCeil e.goal) next.term m = u.termOf m := fun m hm => by
          simp [useSubst, le_ctxTermCeil_of_mem hg hm]
        have hfound := List.all_eq_true.mp hgoalAt _ hg
        simp only [Bool.and_eq_true] at hfound
        have hr : (Constraint.termCondition d₀).rename u.termOf u.slotOf =
            Constraint.termCondition d := by
          rw [← hge]
          cases d₀ with
          | isFresh t | isConst t =>
              simp only [Constraint.termMetas] at hm
              simp only [SourceEntry.renameAt, Constraint.rename, GTermCondition.subst,
                Constraint.termCondition.injEq, GTermCondition.isFresh.injEq,
                GTermCondition.isConst.injEq]
              exact (GTermPattern.subst_congr t fun m h =>
                hm m (by simpa [GTermCondition.metas] using h)).symm
        rw [hr] at hfound
        have hx : Constraint.termCondition d ∈ ctx.expand := by
          simpa [Constraint.foundIn] using hfound.2
        rcases Ctx.mem_expand hx with h | ⟨s, n, -, h⟩ | ⟨s, k, t, l, -, h⟩
        · exact h
        · simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
            List.mem_map, false_or] at h
          rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
          · cases F <;> simp [Node.recordPremise] at hF
          · cases hF
        · simp [Constraint.ltIdx] at h
    | _ => simp [SourceEntry.renameAt, Constraint.rename] at hge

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

theorem tableSolveActionCases?_sided (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    {table : List (SourceEntry Sig)} (ht : TableSidesRecorded table) {s : TimeMetaId}
    {A : GActionPattern Sig} (hctx : SelfSided ctx)
    (h : tableSolveActionCases? registry table next ctx s A = some cases) : CasesSided cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · rename_i happ
      cases hu
      simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
      have hgoalAt := happ.1.1.1
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      have hX := (ht e he leaf hleaf).rename (useSubst u.termOf (ctxTermCeil e.goal) next.term)
        (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot)
      intro s' n hn d hdn
      simp only [SourceEntry.caseAt, Supply.case] at hn ⊢
      rcases List.mem_append.mp hn with hn | hn
      · have hside := hX s' n (List.mem_filter.mp hn).1 d hdn
        rcases d with (p | p) <;> cases p <;> simp only [SideRecorded] at hside ⊢ <;>
          exact ⟨hside.1, termCondition_mem_caseAt registry hgoalAt hside.2⟩
      · exact (hctx s' n hn d hdn).mono fun x hx => List.mem_append_right _ hx
    · cases hu
  · cases h

/-! ## Every reduction keeps the side conditions recorded -/

/-- **Every case of a reduction has its nodes' side conditions recorded**, from a context that
has, on a registry whose side conditions are on variables, over a carrier without a table of
variants and without a group, with sources whose rules are the registry's and that record their
steps. -/
theorem checkReductionFrom_sided (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hsv : registry.sidesOnVariablesB = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (refs : List (SourceRefinement registry))
    (hsrc : DestructorFreeSources refs) (hrec : StepRecordingSources refs) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hctx : SelfSided ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesSided cases := by
  cases r with
  | producer F => exact (producer_sided registry hsv refs hsrc hrec h).cases hctx
  | producerAt F slot => exact (producerAt_sided registry hsv refs hsrc hrec h).cases hctx
  | substitute x t => exact substitute_sided registry hctx h
  | solveFor l r x t =>
      have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
      rw [solveFor_eq_none registry hg] at h'
      cases h'
  | defVariants x t =>
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      rw [defVariants_eq_none registry hv] at h'
      cases h'
  | sortVariants c =>
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      rw [sortVariants_eq_none registry hv] at h'
      cases h'
  | variants l r =>
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      rw [variants_eq_none registry hv] at h'
      cases h'
  | normalize p q => exact normalize_sided registry hctx h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_noNode registry h).sided.cases hctx
  | openExistsAction φ => exact (openExistsAction_noNode h).sided.cases hctx
  | decomposeFormula φ => exact (decomposeFormula_noNode h).sided.cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_noNode h).sided.cases hctx
  | rewriteFact F src dst => exact (rewriteFact_noNode h).sided.cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_noNode registry h).sided.cases hctx
  | openExistsFormula φ => exact (openExistsFormula_noNode h).sided.cases hctx
  | chainUnique A n chain off => exact (chainUnique_noNode registry h).sided.cases hctx
  | splitEq a b => exact (splitEq_noNode h).sided.cases hctx
  | consumerCollide n chain off => exact (consumerCollide_noNode registry h).sided.cases hctx
  | splitAtoms l r => exact (splitAtoms_noNode registry h).sided.cases hctx
  | instantiate φ σ ρ => exact (instantiate_noNode registry h).sided.cases hctx
  | openExistsMsg φ => exact (openExistsMsg_noNode h).sided.cases hctx
  | kuLog t s => exact (kuLog_noNode registry h).sided.cases hctx
  | kuFact t j => exact (kuFact_noNode registry h).sided.cases hctx
  | splitNotBefore i j => exact (splitNotBefore_noNode h).sided.cases hctx
  | nodeEq s t => exact (nodeEq_noNode h).sided.cases hctx
  | solvePremise t l => exact (solvePremise_sided registry hsv h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_noNode h).sided.cases hctx
  | solveAction s A => exact (solveAction_sided registry hsv h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_noNode registry h).sided.cases hctx
  | chainStep s k t l => exact (chainStep_sided registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep has its nodes' side conditions
recorded**, with the conditions of `checkReductionFrom_sided`, where the source table's leaves
have theirs. -/
theorem checkReductionFromR_sided (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hsv : registry.sidesOnVariablesB = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (refs : List (SourceRefinement registry))
    (hsrc : DestructorFreeSources refs) (hrec : StepRecordingSources refs) (D : CriteriaData Sig)
    (ht : TableSidesRecorded D.table) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : SelfSided ctx)
    (h : checkReductionFromR registry refs D next ctx r = some cases) : CasesSided cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_noNode registry h).sided.cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_noNode registry hi).sided.cases hctx
  | kuUnique t i j => exact (kuUnique_noNode registry h).sided.cases hctx
  | kdUnique t i j => exact (kdUnique_noNode registry h).sided.cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_sided registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_sided registry hsv h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact tableSolveActionCases?_sided registry ht hctx hi
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_sided registry hsv hv hg refs hsrc hrec hctx h

/-! ## The contexts the checker reaches -/

/-- **Every node of a context the checker reaches has its side conditions recorded in it**
(`SelfSided`, the form the induction carries), with the conditions of `Reached.sidesRecorded`. -/
theorem Reached.selfSided {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hsv : registry.sidesOnVariablesB = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) (hseed : SelfSided ctx₀) (hD : GraphTable D table)
    (ht : TableSidesRecorded table)
    (h : Reached registry refs D ctx₀ ctx) : SelfSided ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ _ _ _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_sided registry hsv hv hg refs hsrc hrec
        (D.withTable table) ht ih hcs _ hc

/-- **Every node of a context the checker reaches has its side conditions recorded**, on a
registry whose side conditions are on variables, over a carrier without a table of variants and
without a group, with sources whose rules are the registry's and that record their steps, from
a seed whose nodes have theirs recorded and a source table whose leaves have theirs recorded and
whose goals have no sort condition.  Every case of a checked reduction keeps them recorded
(`checkReductionFromR_sided`). -/
theorem Reached.sidesRecorded {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hsv : registry.sidesOnVariablesB = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) (hseed : SelfSided ctx₀) (hD : GraphTable D table)
    (ht : TableSidesRecorded table)
    (h : Reached registry refs D ctx₀ ctx) : SidesRecorded ctx :=
  (h.selfSided hsv hv hg hsrc hrec hseed hD ht).sidesRecorded

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
is `SelfSided`. -/
theorem selfSided_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    SelfSided ctx :=
  selfSided_of_noNode fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaOrSort]

end Tamalean.Core.Refutation.Search
