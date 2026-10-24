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

A source that looks for a step reads the context's source view (`Ctx.sourceView`), its expansion followed
by its nodes: it has every constraint of the context (`Ctx.mem_sourceView_of_mem`), holds where
the context does (`Ctx.sourceView_holds`), and has the context's slot ceiling
(`ctxSlotCeil_sourceView`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The metavariables of a substituted pattern -/

/-- A metavariable of a substituted pattern comes from the substitute of one of its own. -/
theorem GTermPattern.mem_metas_subst_of (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ (p.subst σ).metas → ∃ m ∈ p.metas, x ∈ (σ m).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro h; exact ⟨id, by simp, h⟩
  | fresh _ | const _ => intro h; simp at h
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
  rcases hc with rfl | ⟨F, _, hc⟩ | ⟨_, _, rfl⟩
  · simpa [Constraint.timeMetas] using hu
  · exact (Node.recordPremise_metas hc).1 u hu
  · simpa [Constraint.timeMetas] using hu

/-- **The metavariables of a node's record** are the node's: those of its parameters'
patterns. -/
theorem Node.record_termMetas {n : Node Sig} {s : TimeMetaId} {c : Constraint Sig}
    (hc : c ∈ n.record s) {m : TermMetaId} (hm : m ∈ c.termMetas) : m ∈ n.metas := by
  have hconcl : ∀ C ∈ n.recordedConclusions, C ∈ n.conclusions := by
    intro C hC
    unfold Node.recordedConclusions at hC
    split at hC
    · simp at hC
    · exact hC
  simp only [Node.record, Node.premises, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hc
  rcases hc with rfl | ⟨_, ⟨P, hP, rfl⟩, hc⟩ | ⟨C', hC', rfl⟩
  · simp [Constraint.termMetas] at hm
  · obtain ⟨x, hx, hmx⟩ :=
      GFactPattern.mem_metas_subst_of n.σ P ((Node.recordPremise_metas hc).2 m hm)
    exact Node.mem_metas_of_param (Node.mem_params_of_premise hP x hx) hmx
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp (hconcl C' hC')
    obtain ⟨x, hx, hmx⟩ := GFactPattern.mem_metas_subst_of n.σ C (by
      simpa [Constraint.termMetas] using hm)
    exact Node.mem_metas_of_param (Node.mem_params_of_conclusion hC x hx) hmx

/-! ## The expansion -/

/-- A constraint of the expansion is one of the context, one of the record of a node of it, or
the ordering of an edge or of a chain of it. -/
theorem Ctx.mem_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand) :
    c ∈ ctx ∨ (∃ s n, Constraint.node s n ∈ ctx ∧ c ∈ n.record s) ∨
      ∃ s k t l, (Constraint.edge s k t l ∈ ctx ∨ Constraint.chain s k t l ∈ ctx) ∧
        c = Constraint.ltIdx s t := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he] at hc; exact .inl hc
  rw [he, List.mem_flatMap] at hc
  obtain ⟨d, hd, hc⟩ := hc
  cases d with
  | node s n => exact .inr (.inl ⟨s, n, hd, hc⟩)
  | edge s k t l =>
      simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inl hd
      · exact .inr (.inr ⟨s, k, t, l, .inl hd, rfl⟩)
  | chain s k t l =>
      simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inl hd
      · exact .inr (.inr ⟨s, k, t, l, .inr hd, rfl⟩)
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | irreducible _ | irreducibleAC _ =>
      rw [List.mem_singleton.mp hc]
      exact .inl hd

/-- **A slot of the expansion is a slot of the context**: the record of a node is at its slot,
and the ordering of an edge or a chain is between its slots. -/
theorem Ctx.slot_of_mem_expand {ctx : Ctx Sig} {x : Constraint Sig} {j : TimeMetaId}
    (hx : x ∈ ctx.expand) (hj : j ∈ x.timeMetas) : ∃ y ∈ ctx, j ∈ y.timeMetas := by
  rcases Ctx.mem_expand hx with hx | ⟨s, n, hn, hx⟩ | ⟨s, k, t, l, he, rfl⟩
  · exact ⟨x, hx, hj⟩
  · exact ⟨_, hn, by rw [Node.record_timeMetas hx hj]; simp [Constraint.timeMetas]⟩
  · simp only [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil,
      or_false] at hj
    rcases he with he | he
    · exact ⟨_, he, by simpa [Constraint.timeMetas] using hj⟩
    · exact ⟨_, he, by simpa [Constraint.timeMetas] using hj⟩

/-- **A slot of the expansion is below the context's slot ceiling.** -/
theorem slot_lt_ctxSlotCeil_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand)
    {s : TimeMetaId} (hs : s ∈ c.timeMetas) : s.val < ctxSlotCeil ctx := by
  obtain ⟨y, hy, hs⟩ := Ctx.slot_of_mem_expand hc hs
  exact slot_lt_ctxSlotCeil hy hs

/-- A constraint of the context that is no node is one of its expansion. -/
theorem Ctx.mem_expand_of_mem {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    (hn : c.isNode = false) : c ∈ ctx.expand := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he]; exact hc
  rw [he, List.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  cases c with
  | node s n => simp [Constraint.isNode] at hn
  | edge s k t l => exact List.mem_cons_self ..
  | chain s k t l => exact List.mem_cons_self ..
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | irreducible _ | irreducibleAC _ => exact List.mem_singleton_self _

/-! ## The source view -/

/-- A constraint of the context is one of its source view. -/
theorem Ctx.mem_sourceView_of_mem {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx) :
    c ∈ ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · cases hn : c.isNode with
    | true => exact List.mem_append_right _ (List.mem_filter.mpr ⟨hc, hn⟩)
    | false => exact List.mem_append_left _ (Ctx.mem_expand_of_mem hc hn)
  · exact hc

/-- A constraint of the expansion is one of the source view. -/
theorem Ctx.mem_sourceView_of_mem_expand {ctx : Ctx Sig} {c : Constraint Sig}
    (hc : c ∈ ctx.expand) : c ∈ ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · exact List.mem_append_left _ hc
  · next hn =>
      unfold Ctx.expand at hc
      simpa [hn] using hc

/-- A constraint of the source view is one of the expansion, or of the context. -/
theorem Ctx.mem_sourceView {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.sourceView) :
    c ∈ ctx.expand ∨ c ∈ ctx := by
  unfold Ctx.sourceView at hc
  split at hc
  · rcases List.mem_append.mp hc with h | h
    · exact .inl h
    · exact .inr (List.mem_filter.mp h).1
  · exact .inr hc

/-- **A realized context realizes its source view**, on a valid trace, under the same
valuations (`Ctx.expand_holds`). -/
theorem Ctx.sourceView_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {ctx : Ctx Sig} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ c ∈ ctx.sourceView, c.holds registry dt tv iv π := by
  intro c hc
  rcases Ctx.mem_sourceView hc with h | h
  · exact Ctx.expand_holds htr henv c h
  · exact henv c h

theorem foldr_max_le {l : List Nat} {b : Nat} (h : ∀ v ∈ l, v < b) :
    l.foldr (fun v acc => max (v + 1) acc) 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr_cons]
      exact Nat.max_le.mpr ⟨h a (List.mem_cons_self ..),
        ih fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

/-- A slot ceiling is at most a bound above every slot of the context. -/
theorem ctxSlotCeil_le_of {ctx : Ctx Sig} {b : Nat}
    (h : ∀ c ∈ ctx, ∀ s ∈ c.timeMetas, s.val < b) : ctxSlotCeil ctx ≤ b := by
  unfold ctxSlotCeil
  apply foldr_max_le
  intro v hv
  obtain ⟨c, hc, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  exact h c hc s hs

/-- **The source view has the context's slot ceiling.** -/
theorem ctxSlotCeil_sourceView (ctx : Ctx Sig) :
    ctxSlotCeil ctx.sourceView = ctxSlotCeil ctx := by
  apply Nat.le_antisymm
  · apply ctxSlotCeil_le_of
    intro c hc s hs
    rcases Ctx.mem_sourceView hc with h | h
    · exact slot_lt_ctxSlotCeil_expand h hs
    · exact slot_lt_ctxSlotCeil h hs
  · apply ctxSlotCeil_le_of
    intro c hc s hs
    exact slot_lt_ctxSlotCeil (Ctx.mem_sourceView_of_mem hc) hs

/-- **A metavariable of the expansion is below the context's term ceiling.** -/
theorem le_ctxTermCeil_of_mem_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx.expand)
    {id : TermMetaId} (hid : id ∈ c.termMetas) : id.val < ctxTermCeil ctx := by
  rcases Ctx.mem_expand hc with hc | ⟨u, n, hn, hc⟩ | ⟨s, k, t, l, _, rfl⟩
  · exact le_ctxTermCeil_of_mem hc hid
  · have hm := Node.record_termMetas hc hid
    exact le_ctxTermCeil_of_mem hn (by simpa [Constraint.termMetas] using hm)
  · simp [Constraint.ltIdx, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.termMetas] at hid

end Tamalean.Core.Refutation.Checker
