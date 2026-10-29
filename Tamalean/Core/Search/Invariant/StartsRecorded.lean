import Tamalean.Core.Search.Invariant.Unified
import Tamalean.Core.Search.Invariant.ChainStarts

/-!
# Every chain of a context the checker reaches starts at a step whose conclusion is recorded

A field of the invariant of reached contexts (`Invariant.startsRecorded`): the step a chain
starts at has its conclusion there recorded next to its node (`Constraint.conclusionAt`), as a
fact that every solution of the context's equations makes one with the conclusion
(`StartsRecorded`).  The two reductions that add a chain add the step it starts at with its
conclusions recorded (`stepRecord`, in `kdPremiseBranch` and `chainStep`), and the readers of a
chain's steps read those records: the merges of two conclusions of one `KD`, and the ordering of a
conclusion `KD` before a logging of its `KU` (`kdBeforeKuMoves`).

At a leaf where the check fails on a chain that starts at a message variable, this is what lets
the ordering moves close the leaf once the variable's `KU` comes before the chain's start
(`Search.VariableWalk`).

The invariant is one of the framework's (`startsRecordedInv`, in the category of chains), stated
over every solution of the equations for the reasons the edges are (`Invariant/Unified.lean`): a
chain records its start's conclusions in its case (`Piece.Fits`); a case of the source table
renames a leaf that keeps it; a substitution keeps the defining equation, so a solution of the
case does not see it; and a rewriting keeps every value where the shape tests hold
(`LocalInv.RewritesWhere`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The conclusion `k` of a step at `#s` is recorded in `C`**: `C` has a node at `#s` whose
conclusion `k`, where it has one, `C` records at `#s` as a fact that every solution of `C`'s
equations makes one with it. -/
def ConclusionRecorded (C : Ctx Sig) (s : TimeMetaId) (k : Nat) : Prop :=
  ∃ n, Constraint.node s n ∈ C ∧ ∀ F, n.conclusion? k = some F →
    ∃ G, Constraint.conclusionAt G s ∈ C ∧ FactsUnified C F G

theorem ConclusionRecorded.mono {C D : Ctx Sig} {s : TimeMetaId} {k : Nat}
    (h : ConclusionRecorded C s k) (hCD : C ⊆ D) : ConclusionRecorded D s k := by
  obtain ⟨n, hn, hF⟩ := h
  refine ⟨n, hCD hn, fun F hk => ?_⟩
  obtain ⟨G, hG, hu⟩ := hF F hk
  exact ⟨G, hCD hG, hu.mono hCD⟩

/-- **Every chain starts at a step whose conclusion there is recorded** (`ConclusionRecorded`). -/
def StartsRecorded (ctx : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.chain s k t l ∈ ctx → ConclusionRecorded ctx s k

/-- A context without constraints but formulas and sort conditions has no chain. -/
theorem startsRecorded_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    StartsRecorded ctx := fun s k t l hc => by
  have := List.all_eq_true.mp h _ hc
  simp [Constraint.isFormulaOrSort] at this

/-- **The invariant**: a chain is good where its start's conclusion is recorded.  It constrains
chains. -/
def startsRecordedInv : LocalInv Sig where
  Good C c := ∀ s k t l, c = .chain s k t l → ConclusionRecorded C s k
  mono h hC s k t l hc := (h s k t l hc).mono hC
  cats k := k == .chain
  off {_ c} h s k t l hc := by subst hc; simp [Constraint.cat] at h

theorem holds_startsRecordedInv {ctx : Ctx Sig} :
    (startsRecordedInv (Sig := Sig)).Holds ctx ↔ StartsRecorded ctx :=
  ⟨fun h s k t l hc => h _ hc s k t l rfl, fun h _ hc s k t l he => h s k t l (he ▸ hc)⟩

/-- A conclusion of a node is one of its conclusions. -/
theorem Node.mem_conclusions_of_conclusion? {n : Node Sig} {k : Nat} {F : GFactPattern Sig}
    (h : n.conclusion? k = some F) : F ∈ n.conclusions := by
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_map_of_mem (List.mem_of_getElem? hC₀)

/-- A substitution a valuation does not see keeps every fact's value under it. -/
theorem _root_.Tamalean.Core.GFactPattern.eval_subst_of {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).eval θ = θ m) (F : GFactPattern Sig) :
    (F.subst ρ).eval θ = F.eval θ := by
  rw [GFactPattern.eval_subst, funext hρ]

/-- A conclusion of a node with the rule of `n` is the rule's conclusion under the node's
instance, and so under `n`'s. -/
theorem conclusion?_of_rule {n n' : Node Sig} {k : Nat} {F' : GFactPattern Sig}
    (h : n'.conclusion? k = some F') (hr : n'.rule = n.rule) :
    ∃ C₀ : GFactPattern Sig, n.conclusion? k = some (C₀.subst n.σ) ∧ F' = C₀.subst n'.σ := by
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hr] at hC₀
  exact ⟨C₀, by simp [Node.conclusion?, hC₀], rfl⟩

/-- **A case of an entry records the conclusions its chains start at**, where the entry's leaf
does and its goal has no constraint but formulas and sort conditions: the case renames the leaf's
nodes, chains and recorded conclusions alike, and a solution of the case gives, through the
renaming, a solution of the leaf. -/
theorem startsRecorded_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : e.goal.formulasAndSortsB = true) (hgoalAt : e.goalAt registry ctx u = true)
    (hleaf : StartsRecorded leaf) :
    ∀ d ∈ (leaf.map (e.renameAt next u)).filter
        (fun c => !(e.goal.map (e.renameAt next u)).contains c),
      startsRecordedInv.Good (((leaf.map (e.renameAt next u)).filter
        fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx) d := by
  set σ := useSubst u.termOf (ctxTermCeil e.goal) next.term
  have hren : ∀ c, e.renameAt next u c = c.rename σ
      (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot) := fun _ => rfl
  intro d hd s k t l rfl
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain (hren c ▸ hce)
  obtain ⟨n, hn, hF⟩ := hleaf s₀ k t₀ l hc
  refine ⟨_, List.mem_append_left _ (caseAt_keep hgoal hn rfl), fun F₁ hF₁ => ?_⟩
  rw [Node.conclusion?_rename] at hF₁
  obtain ⟨F, hk, rfl⟩ := Option.map_eq_some_iff.mp hF₁
  obtain ⟨G, hG, hu⟩ := hF F hk
  refine ⟨G.subst σ, List.mem_append_left _ (caseAt_keep hgoal hG rfl), fun θ hθ => ?_⟩
  rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
  exact hu _ (caseAt_unifies registry hgoalAt hθ)

/-- **Every piece keeps the invariant**: a chain records its start's conclusions in its case; a
case of the table renames a leaf that keeps it; every other piece adds no chain. -/
theorem startsRecorded_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : startsRecordedInv.OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table startsRecordedInv := by
  intro p
  cases p
  case chain d t l =>
    intro _ _ _ hf _ _ _ c hc s k t' l' he
    simp only [Piece.denote, List.mem_singleton] at hc
    subst hc
    simp only [Constraint.chain.injEq] at he
    obtain ⟨rfl, rfl, -, -⟩ := he
    obtain ⟨⟨lr, θ, hn, -, hrec⟩, -⟩ := hf
    exact ⟨_, hn, fun F hF =>
      ⟨F, hrec F (Node.mem_conclusions_of_conclusion? hF), fun _ _ => rfl⟩⟩
  case imported e n u leaf =>
    intro _ _ _ hf _ hctx hp c hc
    obtain ⟨rfl, he, hleaf, happ, -⟩ := hf
    simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
    exact startsRecordedInv.mono
      (startsRecorded_caseAt registry (ht e he).1 happ.1.1.1
        (holds_startsRecordedInv.mp ((ht e he).2 leaf hleaf)) c hc)
      fun _ hd => (List.mem_append.mp hd).elim (fun h => hp h) fun h => hctx h
  all_goals exact Piece.keeps_of_framed registry table rfl

/-! ## The rewrites -/

/-- **A substituted context, with the defining equation, keeps the invariant**: a solution of its
equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; the chains are the context's, and the nodes and recorded conclusions are
substituted alike. -/
theorem startsRecorded_substitute (registry : GRuleRegistry Sig) {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {X : Ctx Sig}
    (hf : SubstituteFits registry ctx x t X) (hk : StartsRecorded ctx) :
    StartsRecorded (X ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  have hmem : ∀ c ∈ ctx, Constraint.substitute registry.theory x t c ∈
      X ++ ctx.map (Constraint.substitute registry.theory x t) :=
    fun c hc => List.mem_append_right _ (List.mem_map_of_mem hc)
  intro s k u l hch
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ ctx, Constraint.substitute registry.theory x t d = .chain s k u l := by
    rcases List.mem_append.mp hch with h | h
    · have := hf.equations _ h
      simp [Constraint.cat] at this
    · exact List.mem_map.mp h
  rw [Constraint.substitute_eq_chain hde] at hd
  obtain ⟨n, hn, hF⟩ := hk s k u l hd
  refine ⟨_, hmem _ hn, fun F' hF' => ?_⟩
  obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_of_rule (n := n) hF' rfl
  obtain ⟨G, hG, hu⟩ := hF _ hC₀
  refine ⟨G.subst (substAt x t), hmem _ hG, fun θ hθ => ?_⟩
  have hρ := eval_substAt (hf.solves θ hθ)
  rw [Node.eval_fact_subst hρ, GFactPattern.eval_subst_of hρ]
  exact hu θ (unifies_of_substitute _ hθ (hf.solves θ hθ))

/-- **A rewriting of a context that passes the shape tests of the scope, over a structural
carrier, keeps the invariant**: every pattern of the context keeps its value under every
valuation (`GFactPattern.eval_replaceP_of_scope`), and the chains are the context's. -/
theorem startsRecorded_replaceP {registry : GRuleRegistry Sig}
    (hT : registry.theory.constructorStructural = true) {ctx : Ctx Sig} {p q : Sig.GTermPattern}
    (hf : NormalizeFits registry p q) (hsh : Passes ShapeTest.scope ctx)
    (hk : StartsRecorded ctx) : StartsRecorded (ctx.map (Constraint.replaceP p q)) := by
  intro s k u l hch
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp hch
  rw [Constraint.replaceP_eq_chain hde] at hd
  obtain ⟨n, hn, hF⟩ := hk s k u l hd
  refine ⟨_, List.mem_map_of_mem (f := Constraint.replaceP p q) hn, fun F' hF' => ?_⟩
  obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_of_rule (n := n) hF' rfl
  obtain ⟨G, hG, hu⟩ := hF _ hC₀
  refine ⟨G.replaceP p q, List.mem_map_of_mem (f := Constraint.replaceP p q) hG,
    fun θ hθ => ?_⟩
  rw [Node.eval_fact_replaceP n (inst_eval_replaceP hT hf hsh hn θ),
    GFactPattern.eval_replaceP_of_scope hT hf.2.2 hf.2.1 θ G (hsh _ hG)]
  exact hu θ (unifies_of_replaceP hT hf hsh hθ)

/-- **Both rewrites keep the invariant, with the shape tests**: a substitution keeps the defining
equation, which every solution of the case solves (`startsRecorded_substitute`); a rewriting of a
context that passes the shape tests keeps every value (`startsRecorded_replaceP`). -/
theorem startsRecorded_rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (startsRecordedInv (Sig := Sig)).RewritesWhere registry (shapeInv ShapeTest.scope) where
  substitute hf _ hk := holds_startsRecordedInv.mpr
    (startsRecorded_substitute registry hf (holds_startsRecordedInv.mp hk))
  normalize hf hsh hk := holds_startsRecordedInv.mpr
    (startsRecorded_replaceP hT hf hsh (holds_startsRecordedInv.mp hk))

end Tamalean.Core.Refutation.Search
