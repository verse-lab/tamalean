import Tamalean.Core.Search.Invariant.Unified
import Tamalean.Core.Search.Invariant.StartsRecorded

/-!
# Every `KD` a node of a context the checker reaches concludes is recorded next to it

A field of the invariant of reached contexts (`Invariant.kdRecorded`): every conclusion `KD` of a
node is recorded at the node's slot (`Constraint.conclusionAt`), as a fact that every solution of
the context's equations makes one with it (`KDRecorded`).  The merges of two conclusions of one
`KD` and the ordering of a conclusion `KD` before a logging of its `KU` read these records
(`mergeMoves`, `kdBeforeKuMoves`), so the trace read off a leaf derives each `KD` once and
concludes no `KD` after the `KU` of its term (`SolvedForm.SolvedLaid.kdMerged`).

It holds where the registry's evidence says that only `irecv` and the deconstruction rules
conclude `KD` (`RegistryEvidence.kdFromOutputs`, which the search's evidence decides by
`GRuleRegistry.kdFromOutputsB`): the checker then solves a `KD` premise by a chain from a step of
`irecv` (`kdPremiseBranch`), and every step of such a rule it adds is the start or a step of a
chain, recorded with its conclusions (`stepRecord`).  Where it does not, `solvePremise` adds the
step that concludes a `KD` premise with an edge and no record, as with the rule
`[KU x] --> [KD x]` of `Test/Checker/Chains.lean`.

The invariant is one of the framework's (`kdRecordedInv`, in the category of nodes):

* a step of a rule that concludes a `KD` is no step a goal adds (`Piece.Fits`: `solveAction` adds
  steps of rules with actions, `solvePremise` a step of such a rule only for a `KD` premise, where
  the evidence's chain goes instead); the exploitations add `isend` and `fr`, which conclude no
  `KD`;
* a recorded step records its conclusions (`stepRecord`);
* a `coerce` concludes a `KU`;
* a case of the source table renames a leaf that keeps it;
* a substitution keeps the defining equation, so a solution of the case does not see it, and a
  rewriting keeps every value where the shape tests hold (`LocalInv.RewritesWhere`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The conclusions `KD` of the node `n` at `#s` are recorded in `C`**: each, at `#s`, as a fact
that every solution of `C`'s equations makes one with it. -/
def KDRecordedAt (C : Ctx Sig) (s : TimeMetaId) (n : Node Sig) : Prop :=
  ∀ k t, n.conclusion? k = some (.KD t) →
    ∃ G, Constraint.conclusionAt G s ∈ C ∧ FactsUnified C (.KD t) G

theorem KDRecordedAt.mono {C D : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : KDRecordedAt C s n) (hCD : C ⊆ D) : KDRecordedAt D s n := fun k t hk => by
  obtain ⟨G, hG, hu⟩ := h k t hk
  exact ⟨G, hCD hG, hu.mono hCD⟩

/-- **Every conclusion `KD` of a node is recorded next to it** (`KDRecordedAt`).  A field of the
invariant of reached contexts (`Invariant.kdRecorded`). -/
def KDRecorded (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → KDRecordedAt ctx s n

/-- **The invariant**: a node is good where its conclusions `KD` are recorded.  It constrains
nodes. -/
def kdRecordedInv : LocalInv Sig := .ofNodes KDRecordedAt fun h hC => h.mono hC

theorem holds_kdRecordedInv {ctx : Ctx Sig} :
    (kdRecordedInv (Sig := Sig)).Holds ctx ↔ KDRecorded ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- A context without constraints but formulas and sort conditions has no node. -/
theorem kdRecorded_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    KDRecorded ctx := fun _ _ hn => by
  simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hn

/-- **A node of a rule that concludes no `KD` has its conclusions `KD` recorded**: it has none. -/
theorem kdRecordedAt_of_concludesKD {C : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : DeconstructionFirst.concludesKD n.rule.rule = false) : KDRecordedAt C s n := by
  intro k t hk
  obtain ⟨C₀, hC₀, hCe⟩ := Option.map_eq_some_iff.mp hk
  cases C₀ with
  | KD t₀ =>
      have : DeconstructionFirst.concludesKD n.rule.rule = true :=
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hC₀, rfl⟩
      rw [h] at this
      cases this
  | _ => simp [GFactPattern.subst] at hCe

/-- The node of a premise's exploitation, `isend` or `fr`, concludes no `KD`. -/
theorem ExploitNode.kdRecordedAt {X C : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : ExploitNode X s n) : KDRecordedAt C s n := by
  obtain ⟨t, rfl | rfl, -⟩ := h <;>
    exact kdRecordedAt_of_concludesKD (by
      simp [DeconstructionFirst.concludesKD, AttackerRules.isend, AttackerRules.fr,
        DeconstructionFirst.kdArg?])

/-- **A case of an entry records the conclusions `KD` of its nodes**, where the entry's leaf does
and its goal has no constraint but formulas and sort conditions: the case renames the leaf's nodes
and recorded conclusions alike, and a solution of the case gives, through the renaming, a solution
of the leaf. -/
theorem kdRecorded_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : e.goal.formulasAndSortsB = true) (hgoalAt : e.goalAt registry ctx u = true)
    (hleaf : KDRecorded leaf) :
    ∀ d ∈ (leaf.map (e.renameAt next u)).filter
        (fun c => !(e.goal.map (e.renameAt next u)).contains c),
      kdRecordedInv.Good (((leaf.map (e.renameAt next u)).filter
        fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx) d := by
  set σ := useSubst u.termOf (ctxTermCeil e.goal) next.term
  have hren : ∀ c, e.renameAt next u c = c.rename σ
      (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot) := fun _ => rfl
  intro d hd s n₁ rfl k t₁ hk
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  obtain ⟨s₀, n, rfl, rfl, rfl⟩ := Constraint.rename_eq_node (hren c ▸ hce)
  rw [Node.conclusion?_rename] at hk
  obtain ⟨F, hF, hFt⟩ := Option.map_eq_some_iff.mp hk
  cases F with
  | KD t =>
      simp only [GFactPattern.subst, GFactPattern.KD.injEq] at hFt
      subst hFt
      obtain ⟨G, hG, hu⟩ := hleaf s₀ n hc k t hF
      refine ⟨G.subst σ, List.mem_append_left _ (caseAt_keep hgoal hG rfl), fun θ hθ => ?_⟩
      have := hu _ (caseAt_unifies registry hgoalAt hθ)
      rw [← GFactPattern.eval_subst, ← GFactPattern.eval_subst] at this
      exact this
  | _ => simp [GFactPattern.subst] at hFt

/-- **Every piece keeps the invariant**: a step a goal adds is of a rule that concludes no `KD`,
where the evidence says that only `irecv` and the deconstructions conclude one (`Piece.Fits`); a
recorded step records its conclusions; the exploitations and a `coerce` conclude no `KD`; a case
of the table renames a leaf that keeps it; every other piece adds no node. -/
theorem kdRecorded_keeps (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (hkd : E.kdFromOutputs = true)
    (ht : kdRecordedInv.OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table kdRecordedInv := by
  intro p
  cases p
  case step lr u off p base =>
    rintro _ _ _ hf _ _ _ c hc s n rfl
    rcases Piece.node_mem_step registry hc with ⟨rfl, rfl⟩ | h
    · exact kdRecordedAt_of_concludesKD (hf.2.2.2 hkd)
    · exact h.kdRecordedAt
  case recorded lr u off d base =>
    rintro _ _ _ _ _ _ hp c hc s n rfl
    rcases Piece.node_mem_recorded registry hc with ⟨rfl, rfl⟩ | h
    · intro k t hk
      refine ⟨.KD t, hp ?_, fun _ _ => rfl⟩
      have hrec : Constraint.conclusionAt (.KD t) s ∈ stepRecord lr (u.1.toSubstOffset off) s :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (Node.mem_conclusions_of_conclusion? hk))
      have hsub := subset_withExploit registry (stepRecord lr (u.1.toSubstOffset off) s) base
      exact List.mem_append_left _ (hsub hrec)
    · exact h.kdRecordedAt
  case coerce t j =>
    rintro _ _ _ _ _ _ _ c hc s n rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.node.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    exact kdRecordedAt_of_concludesKD (by
      simp [DeconstructionFirst.concludesKD, Node.ofSubst, AttackerRules.coerce,
        DeconstructionFirst.kdArg?])
  case imported e n u leaf =>
    intro _ _ _ hf _ hctx hp
    obtain ⟨rfl, he, hleaf, happ, -⟩ := hf
    simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
    intro c hc
    exact kdRecordedInv.mono
      (kdRecorded_caseAt registry (ht e he).1 happ.1.1.1
        (holds_kdRecordedInv.mp ((ht e he).2 leaf hleaf)) c hc)
      fun _ hd => (List.mem_append.mp hd).elim (fun h => hp h) fun h => hctx h
  all_goals exact Piece.keeps_of_framed registry table rfl

/-! ## The rewrites -/

/-- A conclusion `KD` of a node with the rule of `n` is the rule's conclusion `KD` under the
node's instance, and so under `n`'s. -/
theorem conclusion?_KD_of_rule {n n' : Node Sig} {k : Nat} {t' : Sig.GTermPattern}
    (h : n'.conclusion? k = some (.KD t')) (hr : n'.rule = n.rule) :
    ∃ t₀ : Sig.GTermPattern, n.conclusion? k = some (.KD (t₀.subst n.σ)) ∧
      t' = t₀.subst n'.σ := by
  obtain ⟨C₀, hC₀, hC⟩ := Option.map_eq_some_iff.mp h
  rw [hr] at hC₀
  cases C₀ with
  | KD t₀ =>
      simp only [GFactPattern.subst, GFactPattern.KD.injEq] at hC
      exact ⟨t₀, by simp [Node.conclusion?, hC₀, GFactPattern.subst], hC.symm⟩
  | _ => simp [GFactPattern.subst] at hC

/-- **A substituted context, with the defining equation, keeps the invariant**: a solution of its
equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; the nodes and recorded conclusions are substituted alike. -/
theorem kdRecorded_substitute (registry : GRuleRegistry Sig) {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {X : Ctx Sig}
    (hf : SubstituteFits registry ctx x t X) (hk : KDRecorded ctx) :
    KDRecorded (X ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  intro s n' hn'
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ ctx, Constraint.substitute registry.theory x t d = .node s n' := by
    rcases List.mem_append.mp hn' with h | h
    · have := hf.equations _ h
      simp [Constraint.cat] at this
    · exact List.mem_map.mp h
  obtain ⟨n, rfl, rfl⟩ := Constraint.substitute_eq_node hde
  intro k t' hk'
  obtain ⟨t₀, hC, rfl⟩ := conclusion?_KD_of_rule (n := n) hk' rfl
  obtain ⟨G, hG, hu⟩ := hk s n hd k _ hC
  refine ⟨G.subst (substAt x t), List.mem_append_right _ (List.mem_map_of_mem hG), fun θ hθ => ?_⟩
  have hρ := eval_substAt (hf.solves θ hθ)
  exact (Node.eval_fact_subst hρ n (.KD t₀)).trans
    ((hu θ (unifies_of_substitute _ hθ (hf.solves θ hθ))).trans
      (GFactPattern.eval_subst_of hρ G).symm)

/-- **A rewriting of a context that passes the shape tests of the scope, over a structural
carrier, keeps the invariant**: every pattern of the context keeps its value under every
valuation. -/
theorem kdRecorded_replaceP {registry : GRuleRegistry Sig}
    (hT : registry.theory.constructorStructural = true) {ctx : Ctx Sig} {p q : Sig.GTermPattern}
    (hf : NormalizeFits registry p q) (hsh : Passes ShapeTest.scope ctx)
    (hk : KDRecorded ctx) : KDRecorded (ctx.map (Constraint.replaceP p q)) := by
  intro s n' hn'
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp hn'
  obtain ⟨n, rfl, rfl⟩ := Constraint.replaceP_eq_node hde
  intro k t' hk'
  obtain ⟨t₀, hC, rfl⟩ := conclusion?_KD_of_rule (n := n) hk' rfl
  obtain ⟨G, hG, hu⟩ := hk s n hd k _ hC
  refine ⟨G.replaceP p q, List.mem_map_of_mem (f := Constraint.replaceP p q) hG,
    fun θ hθ => ?_⟩
  rw [GFactPattern.eval_replaceP_of_scope hT hf.2.2 hf.2.1 θ G (hsh _ hG)]
  exact (Node.eval_fact_replaceP n (inst_eval_replaceP hT hf hsh hd θ) (.KD t₀)).trans
    (hu θ (unifies_of_replaceP hT hf hsh hθ))

/-- **Both rewrites keep the invariant, with the shape tests.** -/
theorem kdRecorded_rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (kdRecordedInv (Sig := Sig)).RewritesWhere registry (shapeInv ShapeTest.scope) where
  substitute hf _ hk := holds_kdRecordedInv.mpr
    (kdRecorded_substitute registry hf (holds_kdRecordedInv.mp hk))
  normalize hf hsh hk := holds_kdRecordedInv.mpr
    (kdRecorded_replaceP hT hf hsh (holds_kdRecordedInv.mp hk))

end Tamalean.Core.Refutation.Search
