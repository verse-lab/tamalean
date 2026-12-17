module

public import Tamalean.Engine.Proof.Uniqueness.LineageCheck
public import Tamalean.Metatheory.Proof.Matching.CertCheckSound
import Tamalean.Metatheory.Normalized.ConstructorLaws
import Tamalean.Metatheory.Proof.Uniqueness.Lineage
import Tamalean.Metatheory.Proof.Sources.ConsumeBridgeSound
public import Tamalean.Metatheory.Normalized.DestructorFreeSound
public import Tamalean.Metatheory.Normalized.LinearitySound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Proof.Matching.ValuationsBridge
import Tamalean.Metatheory.Theory.ClashSound

/-!
# Decidable lineage cover: per-step `linProduces ≤ linConsumes` from a registry check

`uniquelyProduced_link` needs, per link, the per-step cover
`∀ ra ∈ dt, linProduces Lₘ ≤ linConsumes Lₚᵣₑᵥ`.  This module derives that from a
**decidable** registry check `lineageCoverCheck Lm Lprev`, so a uniqueness chain
becomes a list of checks (no hand-supplied covers).  Two ingredients:

* **prod≤1** — at most one rule conclusion can produce `Lm` (`≤ 1` non-`clash`ing
  conclusion), so a step produces `Lm` at most once;
* **cons≥1** — any conclusion that can produce `Lm` matches it and the rule
  consumes `Lprev` (the lineage premise), so a producing step consumes `Lprev`.

Together: `linProduces Lₘ ≤ 1 ≤ linConsumes Lₚᵣₑᵥ` when producing, `0 ≤ …`
otherwise.

Both ingredients are statements about *syntactic* matching of patterns, so they need
the step's stored (normalized) instances and the patterns' plain instances to agree.
A carrier that folds a model's `equations:` into itself gives that on **destructor-free**
terms, which is all a trace ever carries; a carrier that genuinely normalizes gives it
pattern-locally, on the symbols it is argument-wise at.  The gate is therefore
`certFactGate` — that conditional law *or* the pattern-local condition — and the
identity-law infrastructure it is cashed in with lives in the first section below (it
used to sit in `RefutationChecker`, which is downstream of this file).

The definitions it is about are in `LineageCheck.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem GRuleRegistry.grounded_of_groundedB {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (h : registry.groundedB = true) : registry.Grounded := by
  rw [GRuleRegistry.groundedB, Bool.and_eq_true] at h
  exact ⟨fun lr hlr => (List.all_eq_true.mp h.1) lr hlr,
    GRuleRegistry.constructorOnly_of_flag h.2⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ### Evaluation transfers along a change of valuation the normalizer cannot see -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem GFactPattern.evalT_congr_normTerm (T : GTheory Sig) (F : GFactPattern Sig)
    {ρ₁ ρ₂ : Sig.TermValuation}
    (h : ∀ p : Sig.GTermPattern, T.normTerm (p.eval ρ₁) = T.normTerm (p.eval ρ₂)) :
    F.evalT T ρ₁ = F.evalT T ρ₂ := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p | K p =>
      simp only [GFact.eval, GFact.mapTerms, h p]
  | ProtoFact s args =>
      simp only [GFact.eval, GFact.mapTerms, List.map_map]
      exact congrArg _ (List.map_congr_left fun p _ => h p)

theorem GActionPattern.evalT_congr_normTerm (T : GTheory Sig) (A : GActionPattern Sig)
    {ρ₁ ρ₂ : Sig.TermValuation}
    (h : ∀ p : Sig.GTermPattern, T.normTerm (p.eval ρ₁) = T.normTerm (p.eval ρ₂)) :
    A.evalT T ρ₁ = A.evalT T ρ₂ := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GAction.eval, GAction.mapTerms, h p]
  | ProtoAction a args =>
      simp only [GAction.eval, GAction.mapTerms, List.map_map]
      exact congrArg _ (List.map_congr_left fun p _ => h p)

/-! ### The identity law, at a valuation that is destructor-free where it matters -/

theorem GFactPattern.eval_constructorOnly_of_metas (F : GFactPattern Sig)
    (hF : F.constructorOnly = true) (ρ : Sig.TermValuation)
    (hρ : ∀ m ∈ F.metas, (ρ m).DestructorFree) :
    (F.eval ρ).constructorOnly = true := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p | K p =>
      exact GTermPattern.destructorFree_eval p hF hρ
  | ProtoFact s args =>
      simp only [GFact.eval, GFact.constructorOnly, List.all_eq_true, List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      refine GTermPattern.destructorFree_eval p ?_ fun m hm => hρ m ?_
      · simp only [GFactPattern.constructorOnly_ProtoFact, List.all_eq_true] at hF
        exact hF p hp
      · simp only [GFactPattern.metas_ProtoFact, List.mem_flatMap]
        exact ⟨p, hp, hm⟩

theorem GActionPattern.eval_constructorOnly_of_metas (A : GActionPattern Sig)
    (hA : A.constructorOnly = true) (ρ : Sig.TermValuation)
    (hρ : ∀ m ∈ A.metas, (ρ m).DestructorFree) :
    (A.eval ρ).constructorOnly = true := by
  cases A with
  | Fresh p | K p | KU p =>
      exact GTermPattern.destructorFree_eval p hA hρ
  | ProtoAction a args =>
      simp only [GAction.eval, GAction.constructorOnly, List.all_eq_true, List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      refine GTermPattern.destructorFree_eval p ?_ fun m hm => hρ m ?_
      · simp only [GActionPattern.constructorOnly_ProtoAction, List.all_eq_true] at hA
        exact hA p hp
      · simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
        exact ⟨p, hp, hm⟩

theorem GFactPattern.evalT_eq_eval_of_metas (T : GTheory Sig)
    (hid : ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t)
    (F : GFactPattern Sig) (hF : F.constructorOnly = true) (ρ : Sig.TermValuation)
    (hρ : ∀ m ∈ F.metas, (ρ m).DestructorFree) :
    F.evalT T ρ = F.eval ρ :=
  T.normFact_eq_self_of_constructorId hid (F.eval_constructorOnly_of_metas hF ρ hρ)

theorem GActionPattern.evalT_eq_eval_of_metas (T : GTheory Sig)
    (hid : ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t)
    (A : GActionPattern Sig) (hA : A.constructorOnly = true) (ρ : Sig.TermValuation)
    (hρ : ∀ m ∈ A.metas, (ρ m).DestructorFree) :
    A.evalT T ρ = A.eval ρ :=
  T.normAction_eq_self_of_constructorId hid (A.eval_constructorOnly_of_metas hA ρ hρ)

/-! ### The two consequences a sharp gate has to supply -/

/-- **Query side.**  A constructor-only query whose instance actually occurs in a trace
evaluates, at the normalized valuation, without any normalization: the occurrence is
destructor-free, so the carrier reflects destructor-freeness down to the query's metas. -/
theorem GFactPattern.evalT_eq_eval_normTv (T : GTheory Sig)
    (hstr : T.ConstructorStructural) (F : GFactPattern Sig)
    (hF : F.constructorOnly = true) (tv : Sig.TermValuation)
    (hdf : ∀ t ∈ (F.evalT T tv).terms, t.DestructorFree) :
    F.evalT T (fun m => T.normTerm (tv m)) = F.eval (fun m => T.normTerm (tv m)) := by
  refine GFactPattern.evalT_eq_eval_of_metas T
    (GTheory.ConstructorStructural.normTerm_id T hstr) F hF _ ?_
  intro m hm
  rw [GFactPattern.metas_eq_termArgs, List.mem_flatMap] at hm
  obtain ⟨q, hq, hmq⟩ := hm
  have hqco : q.constructorOnly = true := by
    rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hF
    exact hF q hq
  refine hstr.reflectsAtMetas q hqco tv (hdf _ ?_) m hmq
  rw [GFactPattern.terms_evalT]
  exact List.mem_map.mpr ⟨q, hq, rfl⟩

theorem GActionPattern.evalT_eq_eval_normTv (T : GTheory Sig)
    (hstr : T.ConstructorStructural) (A : GActionPattern Sig)
    (hA : A.constructorOnly = true) (tv : Sig.TermValuation)
    (hdf : ∀ t ∈ (A.evalT T tv).terms, t.DestructorFree) :
    A.evalT T (fun m => T.normTerm (tv m)) = A.eval (fun m => T.normTerm (tv m)) := by
  refine GActionPattern.evalT_eq_eval_of_metas T
    (GTheory.ConstructorStructural.normTerm_id T hstr) A hA _ ?_
  intro m hm
  rw [GActionPattern.metas_eq_termArgs, List.mem_flatMap] at hm
  obtain ⟨q, hq, hmq⟩ := hm
  have hqco : q.constructorOnly = true := by
    rw [GActionPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hA
    exact hA q hq
  refine hstr.reflectsAtMetas q hqco tv (hdf _ ?_) m hmq
  rw [GActionPattern.terms_evalT]
  exact List.mem_map.mpr ⟨q, hq, rfl⟩

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Source side.**  Variable origination pins every meta of a rule's conclusion or
action to a premise or to a `~`/`$` side condition, and both are destructor-free at a
step of a valid trace — after normalization, which is the only form that survives a
carrier with collapse rules (`GStep.normValuation_destructorFree`). -/
theorem GStep.outputMeta_normValuation_destructorFree {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hstr : registry.theory.ConstructorStructural) {ra : GStep Sig}
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.DestructorFree)
    {m : TermMetaId} (hm : m ∈ ra.lawfulRule.rule.outputMetas) :
    (registry.theory.normTerm (ra.valuation m)).DestructorFree := by
  have hrefl : ra.theory.ReflectsDestructorFreeAtMetas := by
    rw [htheory]; exact hstr.reflectsAtMetas
  have h := GStep.normValuation_destructorFree hrefl hco hside hprem
    (GProtocolRule.grounded_apply hgr hm)
  rwa [htheory] at h

theorem GStep.action_evalT_eq_eval_norm {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hstr : registry.theory.ConstructorStructural) {ra : GStep Sig}
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.DestructorFree)
    {ap : GActionPattern Sig} (hap : ap ∈ ra.lawfulRule.rule.actions) :
    ap.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = ap.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  have hco' := hco
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco'
  refine GActionPattern.evalT_eq_eval_of_metas registry.theory
    (GTheory.ConstructorStructural.normTerm_id _ hstr) ap (hco'.1.2 ap hap) _ ?_
  intro m hm
  refine GStep.outputMeta_normValuation_destructorFree hstr hgr hco htheory hside hprem ?_
  simp only [GProtocolRule.outputMetas, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨ap, hap, hm⟩

theorem GStep.conclusion_evalT_eq_eval_norm {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hstr : registry.theory.ConstructorStructural) {ra : GStep Sig}
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.DestructorFree)
    {fp : GFactPattern Sig} (hfp : fp ∈ ra.lawfulRule.rule.conclusions) :
    fp.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = fp.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  have hco' := hco
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco'
  refine GFactPattern.evalT_eq_eval_of_metas registry.theory
    (GTheory.ConstructorStructural.normTerm_id _ hstr) fp (hco'.2 fp hfp) _ ?_
  intro m hm
  refine GStep.outputMeta_normValuation_destructorFree hstr hgr hco htheory hside hprem ?_
  simp only [GProtocolRule.outputMetas, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨fp, hfp, hm⟩

/-! The fact gate (`CertCheck.certFactGate`) is the triple (carrier structural at
constructors ∧ registry variable-originating ∧ query constructor-built) **or** the
pattern-local condition along `argwise` (query and same-head registry conclusions in
`argwiseNormal`).  The first branch is cashed in through the identity law above; the
second through `GFactPattern.evalT_eq_eval_norm_of_argwiseNormal`, whose carrier-side
obligation is the theory's own `argwise_sound` (`GTheory.argwiseFuncs_self`), so the plain
forms below grow no hypothesis. -/

theorem factGate_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig} {argwise : Sig.FunSym → Bool}
    (h : certFactGate registry F argwise = true) :
    (registry.theory.ConstructorStructural ∧ registry.Grounded ∧ F.constructorOnly = true) ∨
      (F.argwiseNormal registry.theory.normTerm argwise = true
        ∧ registry.conclusionsArgwiseNormal argwise F = true) := by
  rw [certFactGate, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨⟨hcs, hgr⟩, hF⟩ | h
  · exact Or.inl ⟨registry.theory.constructorStructural_spec hcs,
      GRuleRegistry.grounded_of_groundedB hgr, hF⟩
  · exact Or.inr h

/-- **Query side.**  Under the gate, a fact query available in a reachable state
evaluates without normalization at the normalized valuation. -/
theorem factGate_query_along {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : certFactGate registry F argwise = true)
    {s : GState Sig} {tr : GDetailedTrace Sig}
    (hsteps : GSteps registry initialState tr s)
    (tv : Sig.TermValuation) (hmem : F.evalT registry.theory tv ∈ s) :
    F.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = F.eval (fun m => registry.theory.normTerm (tv m)) := by
  rcases factGate_cases hgate with ⟨hstr, hgr, hF⟩ | ⟨hF, _⟩
  · exact GFactPattern.evalT_eq_eval_normTv _ hstr F hF tv
      (reachable_destructorFree_of_structural hstr hgr hsteps _ hmem)
  · exact GFactPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun F hF tv

/-- `factGate_query_along` at the carrier's own `argwise`, where the law is its
`argwise_sound` field. -/
theorem factGate_query {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    (hgate : certFactGate registry F = true)
    {s : GState Sig} {tr : GDetailedTrace Sig}
    (hsteps : GSteps registry initialState tr s)
    (tv : Sig.TermValuation) (hmem : F.evalT registry.theory tv ∈ s) :
    F.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = F.eval (fun m => registry.theory.normTerm (tv m)) :=
  factGate_query_along registry.theory.argwiseFuncs_self hgate hsteps tv hmem

/-- **Source side.**  Under the gate, a producing step's conclusion pattern — one with the
query's head, as the producer of an observed instance always is
(`GFactPattern.sameHead_of_evalT_eq`) — evaluates without normalization at the step's
normalized valuation. -/
theorem factGate_source_along {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : certFactGate registry F argwise = true) {ra : GStep Sig}
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀)
    (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {fp : GFactPattern Sig} (hfp : fp ∈ ra.lawfulRule.rule.conclusions)
    (hhead : fp.sameHead F = true) :
    fp.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = fp.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  rcases factGate_cases hgate with ⟨hstr, hgr, _⟩ | ⟨_, hreg⟩
  · exact GStep.conclusion_evalT_eq_eval_norm hstr (hgr.rule hmem) (hgr.ruleConstructorOnly hmem)
      htheory hside
      (fun f hf t ht =>
        reachable_destructorFree_of_structural hstr hgr hpre f (hprem f hf) t ht) hfp
  · exact GFactPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun fp
      (GRuleRegistry.conclusionsArgwiseNormal_of_mem hreg hmem hfp hhead) _

/-- `factGate_source_along` at the carrier's own `argwise`. -/
theorem factGate_source {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    (hgate : certFactGate registry F = true) {ra : GStep Sig}
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀)
    (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {fp : GFactPattern Sig} (hfp : fp ∈ ra.lawfulRule.rule.conclusions)
    (hhead : fp.sameHead F = true) :
    fp.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = fp.eval (fun m => registry.theory.normTerm (ra.valuation m)) :=
  factGate_source_along registry.theory.argwiseFuncs_self hgate hmem htheory hside hpre
    hprem hfp hhead

/-- **The gate, cashed in on one conclusion.**  A step of a valid run whose conclusion
`q` carries the query instance `L.evalT _ v` reads that coincidence *plainly* — both
sides without normalization, at the two normalized valuations.  This is the single
place the carrier gate is used: source side for `q` (a rule conclusion at a reachable
step), query side for `L` (its instance is in the post-state), plus the WLOG lemma
`evalT_normalize_valuation` on both. -/
theorem factGate_conclusion_eval {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {L : GFactPattern Sig}
    (hgate : certFactGate registry L = true) {ra : GStep Sig}
    {s₀ s₁ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀)
    (htrans : GTransition registry s₀ ra s₁)
    {q : GFactPattern Sig} (hq : q ∈ ra.lawfulRule.rule.conclusions)
    (v : Sig.TermValuation)
    (hev : q.evalT ra.theory ra.valuation = L.evalT registry.theory v) :
    q.eval (fun m => registry.theory.normTerm (ra.valuation m))
      = L.eval (fun m => registry.theory.normTerm (v m)) := by
  have htheory : ra.theory = registry.theory := htrans.theory_eq
  have hmemc : L.evalT registry.theory v ∈ ra.conclusion :=
    GStep.mem_conclusion.mpr ⟨q, hq, hev⟩
  have hhead : q.sameHead L = true := by
    have h := hev
    rw [htheory] at h
    exact GFactPattern.sameHead_of_evalT_eq _ h
  have hqry := factGate_query hgate (hpre.ext htrans) v (htrans.conclusion_mem hmemc)
  have hsrc := factGate_source hgate htrans.rule_mem htheory htrans.side hpre
    (fun f hf => htrans.premise_mem hf) hq hhead
  rw [htheory] at hev
  rw [← hsrc, ← hqry,
    ← GFactPattern.evalT_normalize_valuation registry.theory q ra.valuation,
    ← GFactPattern.evalT_normalize_valuation registry.theory L v]
  exact hev

-- ============================================================================
-- The lineage cover
-- ============================================================================

/-- If `f x = b` forces `p x`, the image-count of `b` is bounded by the count of
`p`-elements.  (Used for `prod≤1`: a conclusion evaluating to `Lm` is
non-`clash`ing, and there is at most one such.) -/
private theorem count_map_le_countP {α β : Type _} [DecidableEq β] (f : α → β) (b : β)
    (p : α → Bool) (l : List α) (h : ∀ x ∈ l, f x = b → p x = true) :
    (l.map f).count b ≤ l.countP p := by
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_mono_left
  intro x hx hfb
  exact h x hx (by simpa [Function.comp] using hfb)

/-- **Per-step lineage cover.**  From the decidable `lineageCoverCheck`, a step of a
valid run produces `Lm` no more often than it consumes the linear lineage fact
`Lprev` — the hypothesis `produced_le_consumed_of_cover`/`uniquelyProduced_link`
need at each link.  Everything is read **modulo the theory** (`evalT`): the gate's
second branch only pins the normalized instances, and the step's own premise and
conclusion multisets are normalized anyway. -/
theorem linProduces_le_linConsumes_of_lineageCover (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    {Lm Lprev : GFactPattern Sig} (hlinPrev : Lprev.isLinear = true)
    (hchk : lineageCoverCheck registry Lm Lprev = true) (qv : Sig.TermValuation)
    {ra : GStep Sig} {s₀ s₁ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀) (htrans : GTransition registry s₀ ra s₁) :
    ra.linProduces (Lm.evalT registry.theory qv)
      ≤ ra.linConsumes (Lprev.evalT registry.theory qv) := by
  rw [lineageCoverCheck, Bool.and_eq_true] at hchk
  obtain ⟨hgate, hchk⟩ := hchk
  have hmem : ra.lawfulRule ∈ registry.rules := htrans.rule_mem
  have htheory : ra.theory = registry.theory := htrans.theory_eq
  -- the two evaluations the gate reconciles, both at normalized valuations
  set nqv : Sig.TermValuation := fun m => registry.theory.normTerm (qv m) with hnqv
  set nval : Sig.TermValuation :=
    fun m => registry.theory.normTerm (ra.valuation m) with hnval
  rcases Nat.eq_zero_or_pos (ra.linProduces (Lm.evalT registry.theory qv)) with h0 | hpos
  · omega
  -- the step really produces `Lm`
  have hmemc : Lm.evalT registry.theory qv ∈ filterLinear ra.conclusion := by
    rw [GStep.linProduces] at hpos; exact Multiset.count_pos.mp hpos
  have hmemc' : Lm.evalT registry.theory qv ∈ ra.conclusion := Multiset.mem_of_mem_filter hmemc
  -- transporting one conclusion's instance to the plain, normalized-valuation reading
  have hplain : ∀ fp ∈ ra.lawfulRule.rule.conclusions,
      fp.evalT ra.theory ra.valuation = Lm.evalT registry.theory qv →
        fp.eval nval = Lm.eval nqv := fun fp hfp hev =>
    factGate_conclusion_eval hgate hpre htrans hfp qv hev
  have hnoclash : ∀ fp ∈ ra.lawfulRule.rule.conclusions,
      fp.evalT ra.theory ra.valuation = Lm.evalT registry.theory qv →
        (!fp.clash Lm) = true := by
    intro fp hfp hev
    cases hcl : fp.clash Lm with
    | false => rfl
    | true => exact absurd (hplain fp hfp hev) (GFactPattern.clash_sound hcl nval nqv)
  -- the registry scan at this step's rule
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hmem
  have hcj := (List.all_eq_true.mp hchk) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  rw [Bool.and_eq_true] at hcj
  obtain ⟨hprod1, hcover⟩ := hcj
  have hprod1' : (ra.lawfulRule.rule.conclusions.filter fun fp => !fp.clash Lm).length ≤ 1 :=
    of_decide_eq_true hprod1
  -- prod ≤ 1
  have hp1 : ra.linProduces (Lm.evalT registry.theory qv) ≤ 1 := by
    have hb1 : ra.linProduces (Lm.evalT registry.theory qv)
        ≤ (ra.lawfulRule.rule.conclusions.map
            (fun fp => fp.evalT ra.theory ra.valuation)).count
              (Lm.evalT registry.theory qv) := by
      rw [GStep.linProduces]
      refine Nat.le_trans (Multiset.count_le_of_le _ (Multiset.filter_le _ _)) ?_
      rw [GStep.conclusion, Multiset.coe_count]
    have hb2 : (ra.lawfulRule.rule.conclusions.map
          (fun fp => fp.evalT ra.theory ra.valuation)).count (Lm.evalT registry.theory qv)
        ≤ (ra.lawfulRule.rule.conclusions.filter fun fp => !fp.clash Lm).length := by
      rw [← List.countP_eq_length_filter]
      exact count_map_le_countP _ _ _ _ hnoclash
    omega
  -- a producing step consumes `Lprev`
  have hmemc'' := hmemc'
  rw [GStep.mem_conclusion] at hmemc''
  obtain ⟨fp, hfpmem, hev⟩ := hmemc''
  have hevn : fp.eval nval = Lm.eval nqv := hplain fp hfpmem hev
  have hcap := (List.all_eq_true.mp hcover) fp hfpmem
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hcl | hmatch
  · exact absurd hevn (GFactPattern.clash_sound hcl nval nqv)
  · cases hm : matchFactPat fp Lm [] with
    | none => rw [hm] at hmatch; simp at hmatch
    | some σ =>
      rw [hm, List.any_eq_true] at hmatch
      obtain ⟨gp, hgpmem, hgpcond⟩ := hmatch
      rw [Bool.and_eq_true, decide_eq_true_eq] at hgpcond
      obtain ⟨hgpmetas, hgpsubst⟩ := hgpcond
      have hagree := val_agree_of_matchFact hm hevn
      have hcovm : ∀ id ∈ gp.metas, nval id = (σ.toSubst id).eval nqv := by
        intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp hgpmetas id hid))
      have hgeval : gp.eval nval = Lprev.eval nqv := by
        rw [factTarget_eval hcovm, hgpsubst]
      have hkey : gp.evalT ra.theory ra.valuation = Lprev.evalT registry.theory qv := by
        rw [htheory, GFactPattern.evalT_normalize_valuation registry.theory gp ra.valuation,
          GFactPattern.evalT_normalize_valuation registry.theory Lprev qv]
        exact congrArg registry.theory.normFact hgeval
      have hmemp : Lprev.evalT registry.theory qv ∈ filterLinear ra.premise :=
        Multiset.mem_filter.mpr ⟨GStep.mem_premise.mpr ⟨gp, hgpmem, hkey⟩,
          GFactPattern.isPersistent_evalT_eq_false registry.theory hlinPrev qv⟩
      have : 1 ≤ ra.linConsumes (Lprev.evalT registry.theory qv) := by
        rw [GStep.linConsumes]; exact Multiset.count_pos.mpr hmemp
      omega

/-- The per-step cover at an arbitrary step **of a valid trace** — the membership form
`uniquelyProduced_link` consumes. -/
theorem linProduces_le_linConsumes_of_lineageCover_mem (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    {Lm Lprev : GFactPattern Sig} (hlinPrev : Lprev.isLinear = true)
    (hchk : lineageCoverCheck registry Lm Lprev = true) (qv : Sig.TermValuation)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {ra : GStep Sig} (hra : ra ∈ dt) :
    ra.linProduces (Lm.evalT registry.theory qv)
      ≤ ra.linConsumes (Lprev.evalT registry.theory qv) := by
  obtain ⟨_sf, hsteps⟩ := htr
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hra
  obtain ⟨s₀, s₁, hpre, htrans⟩ := hsteps.decompose hk
  subst hkeq
  exact linProduces_le_linConsumes_of_lineageCover registry hlinPrev hchk qv hpre htrans

/-- **One lineage link, decidably.**  If `Lprev` is uniquely produced and the
`lineageCoverCheck` for `(Lm, Lprev)` holds, then `Lm` is uniquely produced.
Chained from `produced_Fr_le_one`, a list of these checks establishes
`uniquelyProduced L_k` for the fact an action consumes — the uniqueness
`chainUniquelyProduced` folds along a chain, no hand-supplied covers. -/
theorem uniquelyProduced_link_check (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {Lm Lprev : GFactPattern Sig} (qv : Sig.TermValuation) (hlinPrev : Lprev.isLinear = true)
    (hchk : lineageCoverCheck registry Lm Lprev = true)
    (hprev : dt.produced (Lprev.evalT registry.theory qv) ≤ 1) :
    dt.produced (Lm.evalT registry.theory qv) ≤ 1 :=
  uniquelyProduced_link htr hprev fun _ra hra =>
    linProduces_le_linConsumes_of_lineageCover_mem registry hlinPrev hchk qv htr hra

end Tamalean.Metatheory
