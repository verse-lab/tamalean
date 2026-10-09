import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Proof.Constraints.ConstraintSound

/-!
# The slots and metavariables of a context's expansion

The checker's reductions read a context through its expansion (`Ctx.expand`, every node replaced
by its loose record), and add to the context itself, with fresh slots and metavariables taken
above the context's ceilings (`ctxSlotCeil`, `ctxTermCeil`).  What they read is below those
ceilings too: a constraint of the expansion is one of the context, or one of the record of a
node of it (`Ctx.mem_expand`), which mentions the node's slot and metavariables of the node's
parameters only (`Node.record_timeMetas`, `Node.record_termMetas`, from the rule's scoping); so
a slot of the expansion is one of the context (`Ctx.slot_of_mem_expand`).  So
`slot_lt_ctxSlotCeil` and `le_ctxTermCeil_of_mem` hold of the expansion's constraints
(`slot_lt_ctxSlotCeil_expand`, `le_ctxTermCeil_of_mem_expand`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The metavariables of a substituted pattern -/

/-- A metavariable of a substituted pattern comes from the substitute of one of its own. -/
theorem GTermPattern.mem_metas_subst_of (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ (p.subst σ).metas → ∃ m ∈ p.metas, x ∈ (σ m).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro h; exact ⟨id, by simp, h⟩
  | concrete t => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap,
        List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := h
      obtain ⟨m, hm, hxm⟩ := ih a ha hx
      exact ⟨m, by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩, hxm⟩

theorem GFactPattern.mem_metas_subst_of (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId}
    (F : GFactPattern Sig) (h : x ∈ (F.subst σ).metas) : ∃ m ∈ F.metas, x ∈ (σ m).metas := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.subst, GFactPattern.metas_In, GFactPattern.metas_Out,
        GFactPattern.metas_Fr, GFactPattern.metas_KD, GFactPattern.metas_KU] at h ⊢
      exact GTermPattern.mem_metas_subst_of σ p h
  | ProtoFact s args =>
      simp only [GFactPattern.subst, GFactPattern.metas_ProtoFact, List.mem_flatMap,
        List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := h
      obtain ⟨m, hm, hxm⟩ := GTermPattern.mem_metas_subst_of σ a hx
      exact ⟨m, by simp only [GFactPattern.metas_ProtoFact, List.mem_flatMap]; exact ⟨a, ha, hm⟩,
        hxm⟩

theorem GActionPattern.mem_metas_subst_of (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId}
    (A : GActionPattern Sig) (h : x ∈ (A.subst σ).metas) : ∃ m ∈ A.metas, x ∈ (σ m).metas := by
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.subst, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at h ⊢
      exact GTermPattern.mem_metas_subst_of σ p h
  | ProtoAction s args =>
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := h
      obtain ⟨m, hm, hxm⟩ := GTermPattern.mem_metas_subst_of σ a hx
      exact ⟨m, by simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
                   exact ⟨a, ha, hm⟩, hxm⟩

theorem GTermCondition.mem_metas_subst_of (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId}
    (c : GTermCondition Sig.toGTermSignature) (h : x ∈ (c.subst σ).metas) :
    ∃ m ∈ c.metas, x ∈ (σ m).metas := by
  cases c with
  | isFresh p | isConst p =>
      simp only [GTermCondition.subst, GTermCondition.metas] at h ⊢
      exact GTermPattern.mem_metas_subst_of σ p h

/-! ## The constraints of a node's record -/

/-- A metavariable of a parameter's pattern is one the node mentions. -/
theorem Node.mem_metas_of_param {n : Node Sig} {x m : TermMetaId}
    (hx : x ∈ n.rule.rule.params) (hm : m ∈ (n.σ x).metas) : m ∈ n.metas := by
  simp only [Node.metas, List.mem_flatMap]
  exact ⟨x, hx, hm⟩

/-- What the loose record of a premise mentions: its slot, and the premise's metavariables. -/
theorem Node.recordPremise_metas {s : TimeMetaId} {F : GFactPattern Sig} {c : Constraint Sig}
    (hc : c ∈ Node.recordPremise s F) :
    (∀ u ∈ c.timeMetas, u = s) ∧ ∀ m ∈ c.termMetas, m ∈ F.metas := by
  unfold Node.recordPremise at hc
  split at hc <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl <;>
    simp [Constraint.timeMetas, Constraint.termMetas]

/-- **The slots of a node's record** are the node's slot. -/
theorem Node.record_timeMetas {n : Node Sig} {s : TimeMetaId} {c : Constraint Sig}
    (hc : c ∈ n.record s) {u : TimeMetaId} (hu : u ∈ c.timeMetas) : u = s := by
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hc
  rcases hc with rfl | (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨F, _, hc⟩) | ⟨_, _, rfl⟩)
  · simpa [Constraint.timeMetas] using hu
  · simp [Constraint.timeMetas] at hu
  · simpa [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas] using hu
  · exact (Node.recordPremise_metas hc).1 u hu
  · simpa [Constraint.timeMetas] using hu

/-- **The metavariables of a node's record** are the node's: those of its parameters'
patterns. -/
theorem Node.record_termMetas {n : Node Sig} {s : TimeMetaId} {c : Constraint Sig}
    (hc : c ∈ n.record s) {m : TermMetaId} (hm : m ∈ c.termMetas) : m ∈ n.metas := by
  simp only [Node.record, Node.sides, Node.actions, Node.premises, Node.conclusions,
    List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with rfl | (((⟨_, ⟨cond, hcond, rfl⟩, rfl⟩ | ⟨_, ⟨A, hA, rfl⟩, rfl⟩) |
      ⟨_, ⟨P, hP, rfl⟩, hc⟩) | ⟨_, ⟨C, hC, rfl⟩, rfl⟩)
  · simp [Constraint.termMetas] at hm
  · obtain ⟨x, hx, hmx⟩ := GTermCondition.mem_metas_subst_of n.σ cond hm
    exact Node.mem_metas_of_param (Node.mem_params_of_side hcond x hx) hmx
  · have hm' : m ∈ (A.subst n.σ).metas := by
      simpa [Constraint.observed, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.termMetas] using hm
    obtain ⟨x, hx, hmx⟩ := GActionPattern.mem_metas_subst_of n.σ A hm'
    exact Node.mem_metas_of_param (Node.mem_params_of_action hA x hx) hmx
  · obtain ⟨x, hx, hmx⟩ :=
      GFactPattern.mem_metas_subst_of n.σ P ((Node.recordPremise_metas hc).2 m hm)
    exact Node.mem_metas_of_param (Node.mem_params_of_premise hP x hx) hmx
  · obtain ⟨x, hx, hmx⟩ := GFactPattern.mem_metas_subst_of n.σ C (by
      simpa [Constraint.termMetas] using hm)
    exact Node.mem_metas_of_param (Node.mem_params_of_conclusion hC x hx) hmx

/-! ## The expansion -/

/-- A constraint of the expansion is one of the context, or one of the record of a node of
it. -/
theorem Ctx.mem_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand) :
    c ∈ ctx ∨ ∃ s n, Constraint.node s n ∈ ctx ∧ c ∈ n.record s := by
  simp only [Ctx.expand_eq_flatMap, List.mem_flatMap] at hc
  obtain ⟨d, hd, hc⟩ := hc
  cases d with
  | node s n => exact .inr ⟨s, n, hd, hc⟩
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ =>
      rw [List.mem_singleton.mp hc]
      exact .inl hd

/-- **A slot of the expansion is a slot of the context**: the record of a node is at its slot. -/
theorem Ctx.slot_of_mem_expand {ctx : Ctx Sig} {x : Constraint Sig} {j : TimeMetaId}
    (hx : x ∈ ctx.expand) (hj : j ∈ x.timeMetas) : ∃ y ∈ ctx, j ∈ y.timeMetas := by
  rcases Ctx.mem_expand hx with hx | ⟨s, n, hn, hx⟩
  · exact ⟨x, hx, hj⟩
  · exact ⟨_, hn, by rw [Node.record_timeMetas hx hj]; simp [Constraint.timeMetas]⟩

/-- **A slot of the expansion is below the context's slot ceiling.** -/
theorem slot_lt_ctxSlotCeil_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand)
    {s : TimeMetaId} (hs : s ∈ c.timeMetas) : s.val < ctxSlotCeil ctx := by
  rcases Ctx.mem_expand hc with hc | ⟨u, n, hn, hc⟩
  · exact slot_lt_ctxSlotCeil hc hs
  · rw [Node.record_timeMetas hc hs]
    exact slot_lt_ctxSlotCeil hn (by simp [Constraint.timeMetas])

/-- **A metavariable of the expansion is below the context's term ceiling.** -/
theorem le_ctxTermCeil_of_mem_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand)
    {id : TermMetaId} (hid : id ∈ c.termMetas) : id.val < ctxTermCeil ctx := by
  rcases Ctx.mem_expand hc with hc | ⟨u, n, hn, hc⟩
  · exact le_ctxTermCeil_of_mem hc hid
  · have hm := Node.record_termMetas hc hid
    exact le_ctxTermCeil_of_mem hn (by simpa [Constraint.termMetas] using hm)

end Tamalean.Core.Refutation.Checker
