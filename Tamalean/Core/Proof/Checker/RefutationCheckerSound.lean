import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Core.Proof.Checker.NodeEqSound
import Tamalean.Core.Proof.Checker.EdgesSound
import Tamalean.Core.Proof.Checker.ExploitSound
import Tamalean.Core.Proof.Checker.NodeBindingSound
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Checker.SolveForSound
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Proof.Checker.NormalizeSound
import Tamalean.Core.Proof.Constraints.ClashCloserSound
import Tamalean.Core.Proof.Constraints.TimeGuardSound
import Tamalean.Core.Proof.Constraints.SlotClassesSound
import Tamalean.Core.Proof.Constraints.AtomPartitionSound
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Normalized.FormulaInstSound
import Tamalean.Core.Proof.Checker.InstantiateSound
import Tamalean.Core.Proof.Invariants.KuLogSound
import Tamalean.Core.Proof.Checker.KdChainsSound
import Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Uniqueness.LinearCollisionSound
import Tamalean.Core.Normalized.TraceFormula
import Tamalean.Core.Normalized.ConstructorLaws

/-!
# The plan checker: the proofs

The soundness of every reduction of the checker, over the valid traces a predicate keeps and over
every trace.  The plan checker is `checkLeafPlan` (`LeafPlanCheckerSound.lean`); the leaf closers
of `RefutationChecker.lean` are the search's judgement, which no proof reads.
The code they are about is in `RefutationChecker.lean`.

Every reduction is proved in the form that **extends the valuation** (`…_extends`,
`Extending.lean`), from the supply of its context, which bounds it: one of its cases has a supply
that is at least the context's and bounds the case, and holds under valuations that agree, below
the context's supply, with the valuations under which the context holds
(`checkReductionFrom_caseExtends`).  That a realized context has a realized case, which is what a
refutation reads (`…_sound`, `checkReduction_soundOn`), is a corollary.  Two reductions are in
the extending form under a hypothesis of their own (`checkReductionFrom_caseExtendsOn`), and
their soundness does not go through it: a case of `producer` or `producerAt` read from a source
refinement holds as the refinement's certificate says, in the extending form when the refinement
is certified so (`SourceRefinement.ExtendsOn`).

A reduction is checked from a supply, which a plan carries (`checkReductionFrom`), or on a
context by itself, from the context's ceilings (`checkReduction`).  A theorem about the second is
the theorem about the first at that supply (`checkReduction_eq_some`).

Two reductions read the sources' certificate: `producer` and `producerAt`.  Their soundness, and
that of a reduction in general, is stated over the valid traces a predicate `NR` keeps, for
sources certified over them (`producer_soundOn`, `producerAt_soundOn`, `checkReduction_soundOn`):
the checker over non-redundant traces instantiates it with a model's criteria
(`RedundancyCheckerSound.lean`), and the theorems over every trace, which take sources certified
over every trace, are its case for the predicate that keeps every trace (`producer_sound`,
`producerAt_sound`, `checkReduction_sound`).
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ### The pattern-local class, as a `PatternLaw`

`CertCheck` states the law the gates' third disjunct rests on upstream of `DerivedSources`
(`GTermPattern.normTerm_eval_of_argwiseNormal`); here it is packaged as the abstract
`PatternLaw` the anchoring induction consumes, and the carrier-side obligation
`GTheory.ArgwiseFuncs` is discharged for the certified rewrite carriers at their opacity
gate — the same data `anchoredReceived_sound_ofRTheory` runs on. -/

/-- The `argwise` field of `ArgwiseAt`, on its own: the widened gates decide the atom laws
per pattern instead of assuming them of the carrier. -/
theorem DerivedSources.ArgwiseAt.argwiseFuncs {T : GTheory Sig} {argwise : Sig.FunSym → Bool}
    (h : DerivedSources.ArgwiseAt T argwise) : T.ArgwiseFuncs argwise :=
  h.argwise

/-- **A certified rewrite theory is argument-wise at its opacity gate** — the carrier-side
obligation of the widened gates, discharged once for every `ofRTheory` carrier. -/
theorem GTheory.ofRTheory_argwiseFuncs (R : RTheory Sig.toGTermSignature) :
    (GTheory.ofRTheory R).ArgwiseFuncs R.isOpaque :=
  (GTheory.ofRTheory_argwiseAt R).argwiseFuncs

/-- The pattern-local class satisfies the abstract law. -/
theorem GTermPattern.argwiseNormal_patternLaw (T : GTheory Sig) {argwise : Sig.FunSym → Bool}
    (hfun : T.ArgwiseFuncs argwise) :
    DerivedSources.PatternLaw T (GTermPattern.argwiseNormal T.normTerm argwise) :=
  ⟨fun _ => rfl, fun ρ p hp => GTermPattern.normTerm_eval_of_argwiseNormal T hfun ρ p hp⟩

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

namespace Constraint

theorem holds_normalizeTv (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (c : Constraint Sig) :
    c.holds registry dt tv iv π ↔
      c.holds registry dt (fun id => registry.theory.normTerm (tv id)) iv π := by
  cases c with
  | formula phi => exact NNFFormula.evalT_normalizeTv registry.theory dt phi tv iv
  | frPremise n slot =>
      simp only [Constraint.holds,
        ← GFactPattern.evalT_normalize_valuation registry.theory (.Fr n) tv]
  | factInState F slot =>
      simp only [Constraint.holds,
        ← GFactPattern.evalT_normalize_valuation registry.theory F tv]
  | premiseAt F slot =>
      simp only [Constraint.holds,
        ← GFactPattern.evalT_normalize_valuation registry.theory F tv]
  | termCondition c =>
      exact GTermCondition.evalT_congr_normTerm registry.theory c
        (fun p => GTermPattern.evalT_normalize_valuation registry.theory p tv)
  | ruleAt rule slot => exact Iff.rfl
  | conclusionAt F slot =>
      simp only [Constraint.holds,
        ← GFactPattern.evalT_normalize_valuation registry.theory F tv]
  | kdChain t c u s =>
      simp only [Constraint.holds, GTermPattern.evalT,
        ← GTermPattern.evalT_normalize_valuation registry.theory t tv,
        ← GTermPattern.evalT_normalize_valuation registry.theory u tv]
  | node slot n =>
      simp only [Constraint.holds]
      refine exists_congr fun _ => and_congr_right fun _ => forall₂_congr fun x _ => ?_
      rw [GTermPattern.evalT_normalize_valuation registry.theory (n.σ x) tv]
  | edge s k t l => exact Iff.rfl
  | chain s k t l => exact Iff.rfl
  | irreducible p =>
      exact Irreducible.congr_norm registry.theory p fun id _ =>
        (registry.theory.normTerm_idempotent (tv id)).symm

end Constraint

/-- Replacing `a` by `b` does not change normalized evaluation once they are equal modulo
the theory. -/
theorem evalT_metaSubst1 (T : GTheory Sig) {tv : Sig.TermValuation} {a b : TermMetaId}
    (hab : T.normTerm (tv a) = T.normTerm (tv b)) (F : GFactPattern Sig) :
    (F.subst (metaSubst1 a b)).evalT T tv = F.evalT T tv := by
  unfold GFactPattern.evalT
  rw [GFactPattern.eval_subst]
  rw [← GFactPattern.evalT, ← GFactPattern.evalT,
    GFactPattern.evalT_normalize_valuation T F,
    GFactPattern.evalT_normalize_valuation T F tv]
  apply GFactPattern.evalT_congr
  intro id _
  simp only [metaSubst1]
  split
  · rename_i h; subst h; simpa using hab.symm
  · rfl

theorem copyWith_holds (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {a b : TermMetaId}
    (hab : registry.theory.normTerm (tv a) = registry.theory.normTerm (tv b))
    {c c' : Constraint Sig} (hc : c.holds registry dt tv iv π) (h : copyWith a b c = some c') :
    c'.holds registry dt tv iv π := by
  cases c with
  | frPremise n s =>
      simp only [copyWith] at h
      split_ifs at h
      cases h
      simp only [Constraint.holds] at hc ⊢
      have := evalT_metaSubst1 registry.theory hab (.Fr n)
      simp only [GFactPattern.subst] at this
      rw [this]; exact hc
  | premiseAt F s =>
      simp only [copyWith] at h
      split_ifs at h
      cases h
      simp only [Constraint.holds] at hc ⊢
      rw [evalT_metaSubst1 registry.theory hab F]; exact hc
  | factInState _ _ | formula _ | termCondition _ | ruleAt _ _ | conclusionAt _ _
      | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ =>
      simp [copyWith] at h

/-- Replacing metavariables by terms of the same value modulo the theory does not change
normalized evaluation. -/
theorem evalT_subst_congr (T : GTheory Sig) {tv : Sig.TermValuation}
    {σ : TermMetaId → Sig.GTermPattern}
    (hσ : ∀ id, T.normTerm ((σ id).eval tv) = T.normTerm (tv id)) (F : GFactPattern Sig) :
    (F.subst σ).evalT T tv = F.evalT T tv := by
  unfold GFactPattern.evalT
  rw [GFactPattern.eval_subst]
  rw [← GFactPattern.evalT, ← GFactPattern.evalT,
    GFactPattern.evalT_normalize_valuation T F,
    GFactPattern.evalT_normalize_valuation T F tv]
  apply GFactPattern.evalT_congr
  intro id _
  exact hσ id

theorem repOf_normTerm (T : GTheory Sig) {tv : Sig.TermValuation}
    {A : List (TermMetaId × TermMetaId)}
    (hA : ∀ p ∈ A, T.normTerm (tv p.1) = T.normTerm (tv p.2)) (m : TermMetaId) :
    T.normTerm (tv (repOf A m)) = T.normTerm (tv m) := by
  unfold repOf
  split
  · rename_i p hfind
    have hp := List.mem_of_find?_eq_some hfind
    have h1 : p.1 = m := by simpa using List.find?_some hfind
    rw [← h1]
    exact (hA p hp).symm
  · rfl

theorem copyAssigned_holds (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {A : List (TermMetaId × TermMetaId)}
    (hA : ∀ p ∈ A, registry.theory.normTerm (tv p.1) = registry.theory.normTerm (tv p.2))
    {c c' : Constraint Sig} (hc : c.holds registry dt tv iv π) (h : copyAssigned A c = some c') :
    c'.holds registry dt tv iv π := by
  have hσ : ∀ id, registry.theory.normTerm ((assignSubst A id).eval tv)
      = registry.theory.normTerm (tv id) := fun id => repOf_normTerm registry.theory hA id
  cases c with
  | frPremise n s =>
      simp only [copyAssigned] at h
      split_ifs at h
      cases h
      simp only [Constraint.holds] at hc ⊢
      have := evalT_subst_congr registry.theory hσ (.Fr n)
      simp only [GFactPattern.subst] at this
      rw [this]; exact hc
  | premiseAt F s =>
      simp only [copyAssigned] at h
      split_ifs at h
      cases h
      simp only [Constraint.holds] at hc ⊢
      rw [evalT_subst_congr registry.theory hσ F]; exact hc
  | factInState _ _ | formula _ | termCondition _ | ruleAt _ _ | conclusionAt _ _
      | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ =>
      simp [copyAssigned] at h

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The restatements of `CertCheck`

`CertCheck` restates the checks its gates read because the originals are defined downstream of
it; these equalities pin each restatement to its original. -/

/-- The inlined origination check of `CertCheck` is `GRuleRegistry.groundedB`. -/
theorem GRuleRegistry.groundedCert_eq (registry : GRuleRegistry Sig) :
    registry.groundedCert = registry.groundedB := rfl

/-- The restatement of `DerivedSources.argwiseAlong` in `CertCheck` is that function. -/
theorem GTerm.argwiseAlongCert_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool) :
    ∀ t : GTerm TSig, t.argwiseAlongCert argwise = t.argwiseAlong argwise := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const c => rfl
  | func f args ih =>
      rw [GTerm.argwiseAlongCert_func, GTerm.argwiseAlong_func]
      congr 1
      induction args with
      | nil => rfl
      | cons a as ihl =>
          simp only [List.all_cons]
          rw [ih a (List.mem_cons_self ..),
            ihl (fun q hq => ih q (List.mem_cons_of_mem _ hq))]

theorem GTermPattern.argwiseAlongCert_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool) :
    ∀ p : GTermPattern TSig, p.argwiseAlongCert argwise = p.argwiseAlong argwise := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => rfl
  | concrete t => exact GTerm.argwiseAlongCert_eq argwise t
  | func f args ih =>
      rw [GTermPattern.argwiseAlongCert_func, GTermPattern.argwiseAlong_func]
      congr 1
      induction args with
      | nil => rfl
      | cons a as ihl =>
          simp only [List.all_cons]
          rw [ih a (List.mem_cons_self ..),
            ihl (fun q hq => ih q (List.mem_cons_of_mem _ hq))]

/-! ## The action gate

The gate of the action→premise bridge (`certActionGate`, `CertCheck.lean`): syntactic projection
matching of a rule's action onto an observed one recovers the step's values only where
evaluation and *normalized* evaluation agree on the two patterns.  That holds when

* the carrier is the identity on **destructor-free** terms (`constructorStructural`), the
  registry is **variable-originating and constructor-only** (`groundedB`), so a step's normalized
  valuation is destructor-free at every meta an action can mention, and the **query** is
  constructor-built, so its occurrence in the trace pins its own metavariables to
  destructor-free normal forms;

**or**, pattern-locally, when the query and the registry's actions with its head are built from
symbols the carrier is argument-wise at, with normal-form concrete subterms (`argwiseNormal`).

The fact gate has the same two lemmas next to its client (`factGate_query`, `factGate_source`,
`LineageCheckSound.lean`).  The reductions that add a node read neither gate: they unify the
rule's pattern with the goal up to the normalizer (`NodeBindingSound.lean`), which needs no
syntactic match. -/

theorem actionGate_cases {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (h : certActionGate registry A argwise = true) :
      (registry.theory.ConstructorStructural ∧ registry.Grounded ∧ A.constructorOnly = true) ∨
      (A.argwiseNormal registry.theory.normTerm argwise = true
        ∧ registry.actionsArgwiseNormal argwise A = true) := by
  rw [certActionGate, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨⟨hcs, hgr⟩, hA⟩ | h
  · exact Or.inl ⟨registry.theory.constructorStructural_spec hcs,
      GRuleRegistry.grounded_of_groundedB hgr, hA⟩
  · exact Or.inr h

/-- **Query side.**  Under the gate, an action query that actually occurs in the trace
evaluates without normalization at the normalized valuation.  It takes the carrier law at an
arbitrary `argwise`; at the carrier's own, the law is its `argwise_sound` field
(`GTheory.argwiseFuncs_self`). -/
theorem actionGate_query_along {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : certActionGate registry A argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (tv : Sig.TermValuation) {i : Nat}
    (hobs : dt.actionAtIdx (A.evalT registry.theory tv) i) :
    A.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = A.eval (fun m => registry.theory.normTerm (tv m)) := by
  rcases actionGate_cases hgate with ⟨hstr, hgr, hA⟩ | ⟨hA, _⟩
  · refine GActionPattern.evalT_eq_eval_normTv _ hstr A hA tv ?_
    obtain ⟨hi, hmem⟩ := hobs
    obtain ⟨final, hsteps⟩ := htr
    exact trace_destructorFree_of_structural hstr hgr hsteps dt[i] (List.getElem_mem hi) _ hmem
  · exact GActionPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun A hA tv

/-- **Source side.**  Under the gate, an emitting step's action pattern — one with the
query's head, as the emitter of an observed instance always is
(`GActionPattern.sameHead_of_evalT_eq`) — evaluates without normalization at the step's
normalized valuation. -/
theorem actionGate_source_along {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : certActionGate registry A argwise = true) {ra : GStep Sig}
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀)
    (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {ap : GActionPattern Sig} (hap : ap ∈ ra.lawfulRule.rule.actions)
    (hhead : ap.sameHead A = true) :
    ap.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = ap.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  rcases actionGate_cases hgate with ⟨hstr, hgr, _⟩ | ⟨_, hreg⟩
  · exact GStep.action_evalT_eq_eval_norm hstr (hgr.rule hmem) (hgr.ruleConstructorOnly hmem)
      htheory hside (fun f hf t ht =>
        reachable_destructorFree_of_structural hstr hgr hpre f (hprem f hf) t ht) hap
  · exact GActionPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun ap
      (GRuleRegistry.actionsArgwiseNormal_of_mem hreg hmem hap hhead) _

/-! ## The action→premise bridge for a normalizing carrier

`actionConsumesScan` (`ConsumeBridge`) is syntactic: the rule action's *stored*
(normalized) instance is compared with the query's *plain* instance.  The gated check
`actionConsumesFactCheckCS` licenses that by the conditional law — structural carrier,
variable-originating registry, constructor-built query — or by the pattern-local condition
along `argwise`, and the proofs below cash it in through the gate's two lemmas:
everything runs on the **normalized** valuations, which is all a carrier with collapse
rules pins (`GStep.normValuation_destructorFree`; `CollapseCounterexample` shows the raw
valuation genuinely fails).  The carrier law `hfun` is the one hypothesis the `_along`
forms take; the plain forms are their instances at the default `argwise`, the carrier's
own, where the law is its `argwise_sound` field (`GTheory.argwiseFuncs_self`) — those are
what the reduction checker's `consumes`/`freshUnique`/`chainUnique` arms consume.

These belong beside `actionConsumesScan` in `ConsumeBridge.lean` but cannot live
there: `actionGate_source_along`/`_query_along` (just above) are downstream of that file. -/

/-- **Action→premise bridge, modulo the theory.**  Observing `A @ i` — as the checker
reads it, `A.evalT` — means step `i` consumes `L`, evaluated under the extended
*normalized* valuation, landing in the (full) premise multiset.  `eval` is replaced by
`evalT` at normalized valuations; on a carrier whose normalizer is the identity the two
coincide. -/
theorem actionConsumes_premiseCS_along (registry : GRuleRegistry Sig)
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hchk : actionConsumesFactCheckCS registry A L off argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.evalT registry.theory qv) i) :
    L.evalT registry.theory
        (freshVal off (fun m => registry.theory.normTerm (qv m))
          (fun m => registry.theory.normTerm ((dt[i]'hobs.1).valuation m)))
      ∈ (dt[i]'hobs.1).premise := by
  rw [actionConsumesFactCheckCS, Bool.and_eq_true] at hchk
  obtain ⟨hgate, hscan⟩ := hchk
  rw [actionConsumesScan] at hscan
  obtain ⟨hi, hL, hrule, hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  have htheory := registry.step_theory htr hi
  set ntv : Sig.TermValuation := fun m => registry.theory.normTerm (qv m) with hntv
  set nqv : Sig.TermValuation :=
    fun m => registry.theory.normTerm ((dt[i]'hi).valuation m) with hnqv
  have hnq : ∀ p : Sig.GTermPattern, registry.theory.normTerm (p.eval nqv) =
      registry.theory.normTerm (p.eval (dt[i]'hi).valuation) := fun p =>
    (GTermPattern.evalT_normalize_valuation registry.theory p (dt[i]'hi).valuation).symm
  have hnt : ∀ p : Sig.GTermPattern, registry.theory.normTerm (p.eval ntv) =
      registry.theory.normTerm (p.eval qv) := fun p =>
    (GTermPattern.evalT_normalize_valuation registry.theory p qv).symm
  rw [GStep.mem_label] at hL
  obtain ⟨ap, hapmem, haev⟩ := hL
  have haevT : ap.evalT registry.theory (dt[i]'hi).valuation
      = A.evalT registry.theory qv := by simpa [htheory] using haev
  have haevTn : ap.evalT registry.theory nqv = A.evalT registry.theory ntv := by
    rw [GActionPattern.evalT_congr_normTerm registry.theory ap hnq, haevT,
      ← GActionPattern.evalT_congr_normTerm registry.theory A hnt]
  -- the gate: normalized evaluation *is* evaluation, on both the rule and the query side
  have hsrc : ap.evalT registry.theory nqv = ap.eval nqv :=
    actionGate_source_along hfun hgate hrule htheory hside hpre hprem hapmem
      (GActionPattern.sameHead_of_evalT_eq _ haevTn)
  have hqry : A.evalT registry.theory ntv = A.eval ntv :=
    actionGate_query_along hfun hgate htr qv hobs
  have hcoin : ap.eval nqv = A.eval ntv := by rw [← hsrc, haevTn, hqry]
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hcj := (List.all_eq_true.mp hscan) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcap := (List.all_eq_true.mp hcj) ap hapmem
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hclash | hmatch
  · -- the emitter cannot clash the query: under the gate the syntactic clash is sound
    exact absurd hcoin (GActionPattern.clash_sound hclash nqv ntv)
  · cases hm : matchActionPat ap A [] with
    | none => rw [hm] at hmatch; simp at hmatch
    | some σ =>
      rw [hm, List.any_eq_true] at hmatch
      obtain ⟨fp, hfpmem, hfpcond⟩ := hmatch
      have hfpsubst : fp.subst (σ.toSubstOffset off) = L := of_decide_eq_true hfpcond
      have hAqv : ap.eval nqv = A.eval (freshVal off ntv nqv) := by
        rw [hcoin, GActionPattern.eval_freshVal hoff]
      have hagree := val_agree_of_matchAction hm hAqv
      have hbr : (fp.subst (σ.toSubstOffset off)).evalT registry.theory
          (freshVal off ntv nqv)
          = fp.evalT registry.theory (dt[i]'hi).valuation := by
        unfold GFactPattern.evalT
        rw [toSubstOffset_eval σ off ntv nqv fp
          (fun id _ hsome => hagree id (matchActionPat_dom hm id hsome))]
        exact GFactPattern.evalT_congr_normTerm registry.theory fp hnq
      rw [GStep.mem_premise]
      exact ⟨fp, hfpmem, by rw [htheory, ← hbr, hfpsubst]⟩

/-- `actionConsumes_premiseCS_along` at the default `argwise`. -/
theorem actionConsumes_premiseCS (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hchk : actionConsumesFactCheckCS registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.evalT registry.theory qv) i) :
    L.evalT registry.theory
        (freshVal off (fun m => registry.theory.normTerm (qv m))
          (fun m => registry.theory.normTerm ((dt[i]'hobs.1).valuation m)))
      ∈ (dt[i]'hobs.1).premise :=
  actionConsumes_premiseCS_along registry registry.theory.argwiseFuncs_self hoff hchk htr qv hobs

/-- Bridge into the **linear** premise, modulo the theory: `actionConsumes_premiseCS`
plus `L`'s linearity — the theory-aware counterpart of `actionConsumesFactU_sound`. -/
theorem actionConsumesFactCS_sound_along (registry : GRuleRegistry Sig)
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hlin : L.isLinear = true)
    (hchk : actionConsumesFactCheckCS registry A L off argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.evalT registry.theory qv) i) :
    L.evalT registry.theory
        (freshVal off (fun m => registry.theory.normTerm (qv m))
          (fun m => registry.theory.normTerm ((dt[i]'hobs.1).valuation m)))
      ∈ filterLinear (dt[i]'hobs.1).premise :=
  Multiset.mem_filter.mpr
    ⟨actionConsumes_premiseCS_along registry hfun hoff hchk htr qv hobs,
     GFactPattern.isPersistent_evalT_eq_false registry.theory hlin _⟩

/-- `actionConsumesFactCS_sound_along` at the default `argwise`. -/
theorem actionConsumesFactCS_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hlin : L.isLinear = true)
    (hchk : actionConsumesFactCheckCS registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.evalT registry.theory qv) i) :
    L.evalT registry.theory
        (freshVal off (fun m => registry.theory.normTerm (qv m))
          (fun m => registry.theory.normTerm ((dt[i]'hobs.1).valuation m)))
      ∈ filterLinear (dt[i]'hobs.1).premise :=
  actionConsumesFactCS_sound_along registry registry.theory.argwiseFuncs_self hoff hlin hchk
    htr qv hobs

/-- **Action→premise→state bridge, modulo the theory.**  The theory-aware counterpart of
`actionConsumes_state`: observing `A @ i` puts the consumed fact — at the extended
*normalized* valuation — in the state reached by the first `i` steps.  No linearity
needed, so it covers persistent facts (`KU`/`KD`) too. -/
theorem actionConsumes_stateCS_along (registry : GRuleRegistry Sig)
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hchk : actionConsumesFactCheckCS registry A L off argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.evalT registry.theory qv) i) :
    ∃ s₀, GSteps registry initialState (dt.take i) s₀ ∧
      L.evalT registry.theory
          (freshVal off (fun m => registry.theory.normTerm (qv m))
            (fun m => registry.theory.normTerm ((dt[i]'hobs.1).valuation m)))
        ∈ s₀ := by
  obtain ⟨_, _, _, _, s₀, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  exact ⟨s₀, hpre, hprem _ (actionConsumes_premiseCS_along registry hfun hoff hchk htr qv hobs)⟩

/-- `actionConsumes_stateCS_along` at the default `argwise`. -/
theorem actionConsumes_stateCS (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hchk : actionConsumesFactCheckCS registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.evalT registry.theory qv) i) :
    ∃ s₀, GSteps registry initialState (dt.take i) s₀ ∧
      L.evalT registry.theory
          (freshVal off (fun m => registry.theory.normTerm (qv m))
            (fun m => registry.theory.normTerm ((dt[i]'hobs.1).valuation m)))
        ∈ s₀ :=
  actionConsumes_stateCS_along registry registry.theory.argwiseFuncs_self hoff hchk htr qv hobs

/-- **Depth-`k` collision, modulo the theory.**  The theory-aware counterpart of
`chainCollision_sound`: two actions consuming the top of a well-formed chain coincide,
with the observations read as the checker reads them (`evalT`) and the whole chain
argument run on the normalized valuations. -/
theorem chainCollisionCS_sound_along (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    {A B : GActionPattern Sig} {nPat : Sig.GTermPattern} {off : Nat}
    {chain : List (GFactPattern Sig)}
    (hoffA : metaCeil A.metas ≤ off) (hoffB : metaCeil B.metas ≤ off)
    (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    (hlinks : chainLinks registry nPat chain = true)
    (hca : actionConsumesFactCheckCS registry A (chainTop nPat chain) off argwise = true)
    (hcb : actionConsumesFactCheckCS registry B (chainTop nPat chain) off argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) {i j : Nat}
    (hoa : dt.actionAtIdx (A.evalT registry.theory qv) i)
    (hob : dt.actionAtIdx (B.evalT registry.theory qv) j) :
    i = j :=
  chainConsumersCollide registry hwf hnoff htr hfu
    (fun m => registry.theory.normTerm (qv m)) chain hlinks
    (freshVal off (fun m => registry.theory.normTerm (qv m))
      (fun m => registry.theory.normTerm ((dt[i]'hoa.1).valuation m)))
    (freshVal off (fun m => registry.theory.normTerm (qv m))
      (fun m => registry.theory.normTerm ((dt[j]'hob.1).valuation m)))
    (fun _ h => freshVal_lt h) (fun _ h => freshVal_lt h) hoa.1 hob.1
    (actionConsumesFactCS_sound_along registry hfun hoffA (chainTop_isLinear registry hlinks)
      hca htr qv hoa)
    (actionConsumesFactCS_sound_along registry hfun hoffB (chainTop_isLinear registry hlinks)
      hcb htr qv hob)

/-- `chainCollisionCS_sound_along` at the default `argwise`. -/
theorem chainCollisionCS_sound (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {A B : GActionPattern Sig} {nPat : Sig.GTermPattern} {off : Nat}
    {chain : List (GFactPattern Sig)}
    (hoffA : metaCeil A.metas ≤ off) (hoffB : metaCeil B.metas ≤ off)
    (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    (hlinks : chainLinks registry nPat chain = true)
    (hca : actionConsumesFactCheckCS registry A (chainTop nPat chain) off = true)
    (hcb : actionConsumesFactCheckCS registry B (chainTop nPat chain) off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) {i j : Nat}
    (hoa : dt.actionAtIdx (A.evalT registry.theory qv) i)
    (hob : dt.actionAtIdx (B.evalT registry.theory qv) j) :
    i = j :=
  chainCollisionCS_sound_along registry hwf registry.theory.argwiseFuncs_self hoffA hoffB hnoff
    hlinks hca hcb htr hfu qv hoa hob

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

theorem sharpTermGate_argwise_along {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (hgate : sharpTermGate registry (.func f as) argwise = true) (args : List Sig.GTerm) :
    registry.theory.normTerm (.func f args)
      = .func f (args.map registry.theory.normTerm) := by
  rw [sharpTermGate, Bool.or_eq_true, Bool.and_eq_true] at hgate
  rcases hgate with ⟨hcs, hco⟩ | hf
  · have hstr := registry.theory.constructorStructural_spec hcs
    have hf : Sig.isDestructor f = false := by
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
      simpa using hco.1
    exact hstr.argwise f hf args
  · exact hfun f hf args

theorem sharpTermGate_argwise {registry : GRuleRegistry Sig}
    {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (hgate : sharpTermGate registry (.func f as) = true) (args : List Sig.GTerm) :
    registry.theory.normTerm (.func f args)
      = .func f (args.map registry.theory.normTerm) :=
  sharpTermGate_argwise_along registry.theory.argwiseFuncs_self hgate args

/-- **Decomposition.**  Under the gate, an equality of two same-headed instances modulo
the theory is an argument-wise equality modulo the theory. -/
theorem sharpTermGate_decompose_along {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    {f : Sig.FunSym} {as bs : List Sig.GTermPattern}
    (hgate : sharpTermGate registry (.func f as) argwise = true) (tv : Sig.TermValuation)
    (heq : registry.theory.TermEq ((GTermPattern.func f as).eval tv)
      ((GTermPattern.func f bs).eval tv)) :
    as.map (fun q => registry.theory.normTerm (q.eval tv))
      = bs.map (fun q => registry.theory.normTerm (q.eval tv)) := by
  unfold GTheory.TermEq at heq
  rw [GTermPattern.eval_func, GTermPattern.eval_func,
    sharpTermGate_argwise_along hfun hgate, sharpTermGate_argwise_along hfun hgate] at heq
  injection heq with _hf heq'
  simpa [List.map_map, Function.comp_def] using heq'

theorem sharpTermGate_decompose {registry : GRuleRegistry Sig}
    {f : Sig.FunSym} {as bs : List Sig.GTermPattern}
    (hgate : sharpTermGate registry (.func f as) = true) (tv : Sig.TermValuation)
    (heq : registry.theory.TermEq ((GTermPattern.func f as).eval tv)
      ((GTermPattern.func f bs).eval tv)) :
    as.map (fun q => registry.theory.normTerm (q.eval tv))
      = bs.map (fun q => registry.theory.normTerm (q.eval tv)) :=
  sharpTermGate_decompose_along registry.theory.argwiseFuncs_self hgate tv heq

/-- `zip_eval_eq_of_map_eval_eq`, for an arbitrary pair of interpretations. -/
private theorem zip_apply_eq_of_map_eq {α β : Type _} (h₁ h₂ : α → β) :
    ∀ (as bs : List α), as.map h₁ = bs.map h₂ →
      ∀ a b, (a, b) ∈ as.zip bs → h₁ a = h₂ b := by
  intro as
  induction as with
  | nil => intro bs _ a b hmem; simp at hmem
  | cons a as ih =>
      intro bs heq
      cases bs with
      | nil => simp at heq
      | cons b bs =>
          simp only [List.map_cons] at heq
          injection heq with hab htail
          intro x y hmem
          simp only [List.zip_cons_cons, List.mem_cons] at hmem
          rcases hmem with hhead | htailMem
          · injection hhead with hxa hyb
            subst x; subst y
            exact hab
          · exact ih bs htail x y htailMem

theorem slotPairs_mem {l : List TimeMetaId} {p : TimeMetaId × TimeMetaId}
    (h : p ∈ slotPairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [slotPairs] at h
  | cons s rest ih =>
      rw [slotPairs, List.mem_append] at h
      rcases h with h | h
      · rw [List.mem_map] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ ht⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem sameNonce_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {nPat n' : Sig.GTermPattern}
    (h : sameNonce registry ctx nPat n' = true) :
    registry.theory.normTerm (n'.eval tv) = registry.theory.normTerm (nPat.eval tv) := by
  simp only [sameNonce, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨-, h⟩
  · rfl
  · have hdefs := ctxDefs_sound registry henv
    rw [← resolveN_sound registry.theory tv hdefs _ n', h, resolveN_sound registry.theory tv hdefs]

/-- Two elements of a list of length `≤ 1` are equal. -/
private theorem eq_of_mem_length_le_one {α : Type _} {l : List α} (h : l.length ≤ 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at ha
  · rw [List.mem_singleton] at ha hb; rw [ha, hb]
  · simp only [List.length_cons] at h; omega

/-- Argument equations are a sound decomposition of equality between two ground
action instances (both sides under one shared valuation). -/
private theorem actionArgEquations_sound {A₁ A₂ : GActionPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {tv : Sig.TermValuation}
    (hequations : actionArgEquations A₁ A₂ = some equations)
    (heval : A₁.eval tv = A₂.eval tv) :
    ∀ equation ∈ equations, equation.1.eval tv = equation.2.eval tv := by
  cases A₁ <;> cases A₂ <;> simp only [actionArgEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GActionPattern.eval] at heval
    injection heval
  }
  case ProtoAction.ProtoAction s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GActionPattern.eval] at heval
        injection heval with _ hargs
        intro equation hmem
        exact zip_eval_eq_of_map_eval_eq hargs hmem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Theory-aware decomposition of equal normalized actions into equality of
their normalized arguments. -/
private theorem actionArgEquations_soundT (T : GTheory Sig)
    {A₁ A₂ : GActionPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {tv : Sig.TermValuation}
    (hequations : actionArgEquations A₁ A₂ = some equations)
    (heval : A₁.evalT T tv = A₂.evalT T tv) :
    ∀ equation ∈ equations,
      T.TermEq (equation.1.eval tv) (equation.2.eval tv) := by
  unfold GActionPattern.evalT at heval
  rw [T.normAction_eq, T.normAction_eq] at heval
  cases A₁ <;> cases A₂ <;> simp only [actionArgEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GActionPattern.eval, GAction.mapTerms] at heval
    injection heval
  }
  case ProtoAction.ProtoAction s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GActionPattern.eval, GAction.mapTerms, List.map_map,
          Function.comp_def] at heval
        injection heval with _ hargs
        intro equation hmem
        induction as generalizing bs with
        | nil => simp at hmem
        | cons a as ih =>
          cases bs with
          | nil => simp at hargs
          | cons b bs =>
            simp only [List.map_cons] at hargs
            injection hargs with hab htail
            simp only [List.zip_cons_cons, List.mem_cons] at hmem
            rcases hmem with hhead | htailMem
            · subst equation
              exact hab
            · exact ih bs (Nat.succ.inj hlen) htail htailMem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Equality of normalized action instances always determines the structural
list of per-argument equations. -/
private theorem actionArgEquations_complete_of_evalT_eq (T : GTheory Sig)
    {source query : GActionPattern Sig}
    {sourceVal queryVal : Sig.TermValuation}
    (heval : source.evalT T sourceVal = query.evalT T queryVal) :
    ∃ equations, actionArgEquations source query = some equations := by
  unfold GActionPattern.evalT at heval
  rw [T.normAction_eq, T.normAction_eq] at heval
  cases source <;> cases query <;>
    simp only [GActionPattern.eval, GAction.mapTerms] at heval
  all_goals try { exact False.elim (GAction.noConfusion rfl (heq_of_eq heval)) }
  all_goals try { exact ⟨_, rfl⟩ }
  case ProtoAction.ProtoAction s as t bs =>
    injection heval with hst hargs
    subst t
    have hlen : as.length = bs.length := by
      simpa [List.map_map] using congrArg List.length hargs
    exact ⟨as.zip bs, by simp [actionArgEquations, hlen]⟩

theorem ruleAtSlot?_mem {ctx : Ctx Sig} {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (h : ruleAtSlot? ctx slot = some R) : Constraint.ruleAt R slot ∈ ctx := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, hcR⟩ := hmem
  cases c with
  | ruleAt R' s =>
      simp only at hcR
      split at hcR
      · rename_i hs
        cases hcR
        rw [hs] at hc
        exact hc
      · simp at hcR
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ => simp at hcR

/-- **A reduction checked on a context by itself is the reduction checked from the context's
ceilings**, the cases without their supplies.  So a theorem about `checkReduction` is the theorem
about `checkReductionFrom` at the supply `Supply.ofCtx ctx`, which bounds the context
(`Supply.ofCtx_bounds`). -/
theorem checkReduction_eq_some {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {r : Reduction Sig}
    {ctxs : List (Ctx Sig)} (h : checkReduction registry refs ctx r = some ctxs) :
    ∃ cases, checkReductionFrom registry refs (Supply.ofCtx ctx) ctx r = some cases ∧
      caseCtxs cases = ctxs :=
  Option.map_eq_some_iff.mp h

/-- **`instantiate`, extending the valuation**: the residual of the instantiated universal holds
under the context's valuations (`instantiateE_sound`). -/
theorem instantiate_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkInstantiateReduction registry next ctx φ σ ρ = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkInstantiateReduction] at hred
  split_ifs at hred with hm
  have hφ : φ.evalT registry.theory dt tv iv := henv (.formula φ) (by simpa using hm)
  have hdefs := ctxDefs_sound registry henv
  have hview := Ctx.expand_holds htr henv
  split at hred
  · rename_i hres
    exact absurd (instantiateE_sound registry dt hres tv iv hdefs hπ hview hφ)
      (by simp [NNFFormula.evalT])
  · rename_i ψ _ hres
    split at hred
    · cases hred
    simp only [Option.some.injEq] at hred
    subst hred
    exact ⟨_, List.mem_singleton_self _,
      .cons hnext henv (instantiateE_sound registry dt hres tv iv hdefs hπ hview hφ)⟩
  · simp at hred

/-- **Soundness of an instantiation**: a realized context realizes the residual
(`instantiate_extends`). -/
theorem checkInstantiateReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    {next : Supply} (ctx : Ctx Sig) (φ : NNFFormula Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId))
    (cases : List (Supply × Ctx Sig)) (hnext : next.Bounds ctx)
    (hred : checkInstantiateReduction registry next ctx φ σ ρ = some cases)
    (hreal : CtxRealized registry dt ctx) : ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (instantiate_extends registry htr hπ hnext hred henv)

private theorem step_eq_of_idx_eq (dt : GDetailedTrace Sig)
    {i j : Nat} (hi : i < dt.length) (hj : j < dt.length) (hij : i = j) :
    (dt[i]'hi) = (dt[j]'hj) := by
  subst j
  rfl

/-- Decode the slot chosen by the `producer` scan: it comes from a
`factInState F slot ∈ ctx`. -/
private theorem consumedSlot?_mem {F : GFactPattern Sig} {ctx : Ctx Sig}
    {slot : TimeMetaId} (hhd : consumedSlot? F ctx = some slot) :
    Constraint.factInState F slot ∈ ctx := by
  unfold consumedSlot? at hhd
  have hmem := List.mem_of_mem_head? hhd
  rw [List.mem_filterMap] at hmem
  obtain ⟨c0, hc0mem, hc0eq⟩ := hmem
  cases c0 with
  | factInState F' s' =>
    by_cases hF : F' = F
    · subst hF; simp only [ite_true, Option.some.injEq] at hc0eq
      subst hc0eq; exact hc0mem
    · simp only [ite_eq_right hF] at hc0eq; exact absurd hc0eq (by simp)
  | formula _ => simp at hc0eq
  | frPremise _ _ => simp at hc0eq
  | premiseAt _ _ => simp at hc0eq
  | termCondition _ => simp at hc0eq
  | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ => simp at hc0eq

/-- **`consumes`, extending the valuation**: an `Fr` premise as the linear premise of the observed
step, under the context's valuations; any other fact in the state before it.  There the generic
bridge places `L` in the state before the observed action's step under `freshVal`, the valuation
extended by the step's values above the offset; the checked context bound makes that extension
agree with the context's valuation on every old constraint.  The bridge reads the valuations
normalized, and a constraint holds as it does under the normal forms of its valuation
(`Constraint.holds_normalizeTv`). -/
theorem consumes_extends (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {next : Supply} {ctx : Ctx Sig} {A : GActionPattern Sig} {L : GFactPattern Sig} {off : Nat}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkConsumesReduction registry next ctx A L off = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  -- the state-facing branch, for every fact but `Fr`
  have hstate : ∀ L : GFactPattern Sig,
      checkConsumesStateReduction registry next ctx A L off = some cases →
      ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
    intro L hred
    simp only [checkConsumesStateReduction] at hred
    cases hhd : (ctx.expand.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
        | _ => none).head? with
    | none => erw [hhd] at hred; simp at hred
    | some slot =>
      erw [hhd] at hred
      by_cases hcond : (decide (metaCeil A.metas ≤ off)
          && decide (metaCeil L.metas ≤ off)
          && decide (next.term ≤ off)
          && actionConsumesFactCheckCS registry A L off
          && (!A.constructorOnly || L.constructorOnly)) = true
      · simp only [ite_eq_left hcond, Option.some.injEq] at hred
        subst hred
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨hoff, _hLoff⟩, hctxoff⟩, hchk⟩, -⟩ := hcond
        have hobsT : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
          hview _ (observed_slot_mem hhd)
        -- the theory-aware bridge: the consumed fact lands in the state before the step,
        -- at the *normalized* extension of `tv` — all a collapsing carrier pins
        obtain ⟨s₀, hpre, hLmem⟩ := actionConsumes_stateCS registry hoff hchk htr tv hobsT
        -- which is the normal forms of the extension of `tv`
        have hnorm : (fun m => registry.theory.normTerm
              (freshVal off tv (dt[iv slot]'hobsT.1).valuation m)) =
            freshVal off (fun m => registry.theory.normTerm (tv m))
              (fun m => registry.theory.normTerm ((dt[iv slot]'hobsT.1).valuation m)) := by
          funext m
          unfold freshVal
          split <;> rfl
        -- the extension agrees with `tv` below `off`, hence below the context's ceiling
        refine ⟨_, List.mem_singleton.mpr rfl, .cons_agree
          (tv' := freshVal off tv (dt[iv slot]'hobsT.1).valuation) hnext henv
          (fun m hm => freshVal_lt (Nat.lt_of_lt_of_le hm hctxoff)) (fun _ _ => rfl) ?_⟩
        rw [Constraint.holds_normalizeTv registry dt _ iv, hnorm]
        exact ⟨s₀, hpre, hLmem⟩
      · simp only [ite_eq_right hcond] at hred
        exact absurd hred (by simp)
  cases L with
  | In t => exact hstate _ hred
  | Out t => exact hstate _ hred
  | KD t => exact hstate _ hred
  | KU t => exact hstate _ hred
  | ProtoFact f ts => exact hstate _ hred
  | Fr nPat =>
      -- recover the chosen slot and the side conditions
      simp only [checkConsumesReduction] at hred
      -- the matched slot comes from a `filterMap … |>.head?`
      cases hhd : (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
          | _ => none).head? with
      | none => erw [hhd] at hred; simp at hred
      | some slot =>
        erw [hhd] at hred
        by_cases hcond : (decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckCS registry A (.Fr nPat) off
            && (!A.constructorOnly || nPat.constructorOnly)) = true
        · simp only [ite_eq_left hcond, Option.some.injEq] at hred
          subst hred
          -- extract the conditions
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨⟨hoff, hfrm⟩, hlin⟩, hchk⟩, -⟩ := hcond
          -- the realised observation at slot
          have hobsT : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
            hview _ (observed_slot_mem hhd)
          -- apply the verified consume primitive, modulo the theory
          have hc := actionConsumesFactCS_sound registry hoff hlin hchk htr tv hobsT
          rw [GFactPattern.evalT_freshVal registry.theory hfrm,
            ← GFactPattern.evalT_normalize_valuation registry.theory (.Fr nPat) tv] at hc
          -- hc : (Fr nPat).evalT registry.theory tv ∈ filterLinear dt[iv slot].premise
          exact ⟨_, List.mem_singleton.mpr rfl, .cons hnext henv ⟨hobsT.1, hc⟩⟩
        · simp only [ite_eq_right hcond] at hred; exact absurd hred (by simp)

/-- **Realisation of a rule body.**  With the step at `iv slot` firing, under a valuation `tv`
that gives the instance (a pattern of the rule, with each parameter replaced as the bindings say
or renamed above `off`, has under `tv` the value it has at the step, up to the normalizer), every
constraint the body records holds: the step's node (its rule, and its value at each parameter),
its side conditions and its actions (`observed`).  Shared by the producer and action-origin
soundness proofs — only the slot's index witness differs. -/
private theorem matchedRuleBody_holds (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (σ : Bindings Sig) (off : Nat) (slot : TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    {i : Nat} (hi : i < dt.length) (hslot : iv slot = i)
    (htheory : (dt[i]'hi).theory = registry.theory)
    (hside : (dt[i]'hi).sideConditionsHold)
    (hσ : ∀ p : Sig.GTermPattern,
      registry.theory.normTerm ((p.subst (σ.toSubstOffset off)).eval tv) =
        registry.theory.normTerm (p.eval (dt[i]'hi).valuation)) :
    ∀ c ∈ matchedRuleBody (dt[i]'hi).lawfulRule σ off slot,
      c.holds registry dt tv iv π := by
  subst hslot
  -- evaluation under the substituted valuation, as the normalizer sees it
  have hval : ∀ p : Sig.GTermPattern,
      registry.theory.normTerm (p.eval fun x => (σ.toSubstOffset off x).eval tv) =
        registry.theory.normTerm (p.eval (dt[iv slot]'hi).valuation) := fun p => by
    rw [← GTermPattern.eval_subst]
    exact hσ p
  intro c hc
  simp only [matchedRuleBody, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | (⟨condition, hcondition, rfl⟩ | ⟨ap, hapmem, rfl⟩)
  · -- the node: the rule, and the instance at every parameter
    refine ⟨hi, rfl, fun x hx => ?_⟩
    rw [Node.ofSubst_σ (lr := (dt[iv slot]'hi).lawfulRule) hx]
    simpa using (hσ (.metaVar x)).symm
  · have hc := hside condition hcondition
    rw [htheory] at hc
    cases condition with
    | isFresh t | isConst t =>
        simp only [GTermCondition.subst, Constraint.holds, GTermCondition.evalT] at hc ⊢
        rw [hσ t]
        exact hc
  · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT,
      FormulaAtom.evalT]
    apply GDetailedTrace.actionAtIdx_intro hi
    rw [GStep.mem_label]
    refine ⟨ap, hapmem, ?_⟩
    rw [htheory]
    rw [show (ap.subst (σ.toSubstOffset off)).evalT registry.theory tv =
        ap.evalT registry.theory (fun x => (σ.toSubstOffset off x).eval tv) by
      unfold GActionPattern.evalT; rw [GActionPattern.eval_subst]]
    exact (GActionPattern.evalT_congr_normTerm registry.theory ap hval).symm

/-- Every constraint of a matched rule body is at its slot: its only time metavariable is `p`. -/
private theorem matchedRuleBody_timeMetas {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    {off : Nat} {p : TimeMetaId} {c : Constraint Sig} (hc : c ∈ matchedRuleBody lr σ off p)
    {x : TimeMetaId} (hx : x ∈ c.timeMetas) : x = p := by
  simp only [matchedRuleBody, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · simpa [Constraint.timeMetas] using hx
  · simp [Constraint.timeMetas] at hx
  · simpa [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas] using hx

/-- The body of a node a reduction adds, with the equations its unification kept, is at its
slot. -/
private theorem unifiedRuleBody_timeMetas {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    {off : Nat} {p : TimeMetaId} {c : Constraint Sig} (hc : c ∈ unifiedRuleBody lr u off p)
    {x : TimeMetaId} (hx : x ∈ c.timeMetas) : x = p := by
  rcases List.mem_append.mp hc with hc | hc
  · exact matchedRuleBody_timeMetas hc hx
  · rw [Unified.equations_timeMetas hc] at hx
    simp at hx

/-- **The body of a node a reduction adds holds** at the step it is the node of.  The
unification `u` of the rule's pattern with the goal holds under the step's valuation and the
valuation `tv'` that extends the context's by the step's values at the renamed parameters
(`unifyFact_sound`, `unifyAction_sound`); then the node's instance, its side conditions and its
actions hold under `tv'` by the binding lemma (`Unified.subst_term`), and the equations the
unification kept hold (`Unified.equations_holds`).  No condition on the carrier. -/
private theorem unifiedRuleBody_holds (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {u : Unified Sig} {off : Nat} (slot : TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    {i : Nat} (hi : i < dt.length) (hslot : iv slot = i)
    (htheory : (dt[i]'hi).theory = registry.theory)
    (hside : (dt[i]'hi).sideConditionsHold)
    (hu : u.Holds registry.theory (dt[i]'hi).valuation (freshVal off tv (dt[i]'hi).valuation)) :
    ∀ c ∈ unifiedRuleBody (dt[i]'hi).lawfulRule u off slot,
      c.holds registry dt (freshVal off tv (dt[i]'hi).valuation) iv π := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact matchedRuleBody_holds registry u.1 off slot _ iv hi hslot htheory hside
      (Unified.subst_term registry.theory hu) c hc
  · exact Unified.equations_holds registry hu c hc

/-- **`actionOrigin`'s cases, extending the valuation.**  In a context that holds, with an
`observed A slot`, `actionAtIdx_origin` exposes the actual emitting rule `R₀ ∈ registry` and the
action `ap` of it that is `A`.  So `ap` does not clash with `A`, and unifies with it: the
valuation of the case is the context's, extended by the step's values at the rule's renamed
parameters, under which the emitter's node, with the equations the unification kept, holds
(`unifiedRuleBody_holds`).  It agrees with the context's below the ceiling because the offset is
fresh for the whole context; the time valuation is extended at the slots from the ceiling, where
the emitter's premises are exploited (`withExploit_extends`). -/
theorem actionOriginBranches_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {A : GActionPattern Sig}
    {slot : TimeMetaId} (hobsmem : Constraint.observed A slot ∈ ctx.expand)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ actionOriginBranches registry next ctx A slot,
      CaseExtends registry dt π next tv iv c := by
    have hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
      hview _ hobsmem
    -- the actual emitting step at `iv slot`
    obtain ⟨hi, hL, _hrule, hside, _, _, _⟩ := actionAtIdx_origin htr hobs
    have htheory := registry.step_theory htr hi
    set R₀ := dt[iv slot].lawfulRule with hR₀
    rw [GStep.mem_label] at hL
    obtain ⟨ap, hapmem, haev⟩ := hL
    have haevT : ap.evalT registry.theory dt[iv slot].valuation =
        A.evalT registry.theory tv := by
      simpa [htheory] using haev
    let off := max (metaCeil A.metas) next.term
    -- the valuation of the case: the context's, and the step's values at the renamed parameters
    let tv' : Sig.TermValuation := freshVal off tv dt[iv slot].valuation
    have hAfresh : A.evalT registry.theory tv' = A.evalT registry.theory tv := by
      unfold GActionPattern.evalT
      rw [GActionPattern.eval_freshVal (Nat.le_max_left _ _)]
    -- the emitter does not clash `A` (it actually emitted `A.eval tv`), so it is a
    -- candidate and contributes a branch (the `if`-guard is `false`).
    have hnoclash : registry.theory.clashAction ap A = false := by
      by_contra hcl
      simp only [Bool.not_eq_false] at hcl
      exact registry.theory.clashAction_sound hcl dt[iv slot].valuation tv haevT
    -- and its action unifies with `A`
    obtain ⟨u, hu, hholds⟩ :=
      unifyAction_sound registry.theory (sortedParams R₀) (haevT.trans hAfresh.symm)
    have hbranch : next.case (withExploit registry (unifiedRuleBody R₀ u off slot) next.slot) ctx
        ∈ actionOriginBranches registry next ctx A slot := by
      rw [actionOriginBranches]
      simp only [List.mem_flatMap]
      refine ⟨R₀, registry.rule_mem_of_traces htr hi, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨ap, hapmem, ?_⟩
      simp only [hnoclash, Bool.false_eq_true, ite_false, hu, Option.map_some]
      rfl
    -- the offset is fresh for the context
    have htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m := fun m hm =>
      freshVal_lt (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
    -- the emitter's node, side conditions and actions, and the equations kept
    have hbody : ∀ c ∈ unifiedRuleBody R₀ u off slot, c.holds registry dt tv' iv π :=
      fun c hc => unifiedRuleBody_holds registry slot tv iv hi rfl htheory hside hholds c hc
    -- the emitter's premises, exploited at slots above the context's
    have hslot : slot.val < next.slot :=
      hnext.slot_lt_expand hobsmem (by simp [Constraint.observed, Constraint.timeMetas,
        NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
    have hbodySlots : ∀ c ∈ unifiedRuleBody R₀ u off slot,
        ∀ x ∈ c.timeMetas, x.val < next.slot := by
      intro c hc x hx
      rw [unifiedRuleBody_timeMetas hc hx]
      exact hslot
    obtain ⟨iv', hagree, hex⟩ := withExploit_extends registry htr hπ hbody hbodySlots
    exact ⟨_, hbranch, .append_agree hnext henv htv hagree hex⟩

/-- **`actionOrigin`'s cases are sound**: one of them is realized
(`actionOriginBranches_extends`). -/
theorem actionOriginBranches_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) (A : GActionPattern Sig)
    (slot : TimeMetaId) (hobsmem : Constraint.observed A slot ∈ ctx.expand)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ actionOriginBranches registry next ctx A slot, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ
    (actionOriginBranches_extends registry htr hπ hnext hobsmem henv hview)

/-- **`actionOrigin`, extending the valuation**: the newest observation of `A`. -/
theorem actionOrigin_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkActionOriginReduction registry next ctx A = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkActionOriginReduction] at hred
  cases hhd : (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' s)) => if A' = A then some s else none
      | _ => none).head? with
  | none => erw [hhd] at hred; simp at hred
  | some slot =>
    erw [hhd] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    exact actionOriginBranches_extends registry htr hπ hnext (observed_slot_mem hhd) henv hview

/-- **`actionOrigin` soundness**: a realized context has a realized case
(`actionOrigin_extends`). -/
theorem actionOrigin_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.actionOrigin A) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (actionOrigin_extends registry htr hπ (Supply.ofCtx_bounds ctx) hred henv hview))

/-- **`actionOriginAt`, extending the valuation**: the observation of `A` at the named slot. -/
theorem actionOriginAt_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} {A : GActionPattern Sig} {slot : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkActionOriginAtReduction registry next ctx A slot = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkActionOriginAtReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  exact actionOriginBranches_extends registry htr hπ hnext (List.contains_iff_mem.mp hmem) henv
    hview

/-- **`actionOriginAt` soundness**: a realized context has a realized case
(`actionOriginAt_extends`). -/
theorem actionOriginAt_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (slot : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.actionOriginAt A slot) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (actionOriginAt_extends registry htr hπ (Supply.ofCtx_bounds ctx) hred henv hview))

/-- **`solveAction`, extending the valuation**, on every trace.  At a slot without a node, the
cases are `actionOriginAt`'s (`actionOriginBranches_extends`).  At a slot with a node, the step
there fires the node's rule and logs the observed action, so one action `ap` of the rule evaluates
to it under the step's valuation; the node's `ap`, substituted by its instance, evaluates to the
same under the context's (`node_action`), does not clash with the observed action, and their
argument equations hold under the context's valuations (`actionArgEquations_soundT`). -/
theorem solveAction_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} {A : GActionPattern Sig}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkSolveActionReduction registry next ctx s A = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkSolveActionReduction] at hred
  split_ifs at hred with hmem
  have hobsmem := List.contains_iff_mem.mp hmem
  split at hred
  · rename_i n hn
    simp only [Option.some.injEq] at hred
    subst hred
    have hnmem : Constraint.node s n ∈ ctx := mem_nodesAt (List.mem_of_mem_head? hn)
    obtain ⟨h, hrule, hag⟩ := henv _ hnmem
    have hT := registry.step_theory htr h
    obtain ⟨h', hL⟩ : dt.actionAtIdx (A.evalT registry.theory tv) (iv s) := hview _ hobsmem
    obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hL
    have hap' : ap ∈ n.rule.rule.actions := by rw [← hrule]; exact hap
    have hnode : (ap.subst n.σ).evalT registry.theory tv = A.evalT registry.theory tv := by
      rw [node_action registry.theory hag ap (Node.mem_params_of_action hap')]
      rw [hT] at hev
      exact hev
    have hnoclash : registry.theory.clashAction (ap.subst n.σ) A = false := by
      by_contra hcl
      simp only [Bool.not_eq_false] at hcl
      exact registry.theory.clashAction_sound hcl tv tv hnode
    obtain ⟨eqs, heqs⟩ := actionArgEquations_complete_of_evalT_eq registry.theory hnode
    refine ⟨next.case
        ((eqs.filter fun e => e.1 != e.2).map fun e => Constraint.eqTerm e.1 e.2) ctx,
      ?_, .append hnext henv fun c hc => ?_⟩
    · simp only [nodeActionBranches, List.mem_filterMap]
      refine ⟨ap.subst n.σ, List.mem_map.mpr ⟨ap, hap', rfl⟩, ?_⟩
      simp only [hnoclash, Bool.false_eq_true, ite_false, heqs, Option.map_some]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      exact actionArgEquations_soundT registry.theory heqs hnode e (List.mem_filter.mp he).1
  · simp only [Option.some.injEq] at hred
    subst hred
    exact actionOriginBranches_extends registry htr hπ hnext hobsmem henv hview

/-- **`solveAction` soundness**: a realized context has a realized case
(`solveAction_extends`). -/
theorem solveAction_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {next : Supply} (ctx : Ctx Sig) (s : TimeMetaId) (A : GActionPattern Sig)
    (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkSolveActionReduction registry next ctx s A = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (solveAction_extends registry htr hπ hnext hred henv hview)

/-- **`splitEq`, extending the valuation**: excluded middle on `?a = ?b` modulo the theory; in the
equal branch, the restated facts hold because replacing `a` by `b` changes no normalized
evaluation. -/
theorem splitEq_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {a b : TermMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkSplitEqReduction next ctx a b = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkSplitEqReduction] at hred
  split_ifs at hred
  simp only [Option.some.injEq] at hred
  subst hred
  by_cases hab : registry.theory.normTerm (tv a) = registry.theory.normTerm (tv b)
  · refine ⟨_, List.mem_cons_self .., .append hnext henv fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        GTheory.TermEq] using hab
    · obtain ⟨c0, hc0, hcopy⟩ := List.mem_filterMap.mp hc
      exact copyWith_holds registry hab (hview c0 hc0) hcopy
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons hnext henv ?_⟩
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using hab

/-- **`splitEq` soundness**: a realized context has a realized case (`splitEq_extends`). -/
theorem splitEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (a b : TermMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.splitEq a b) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (splitEq_extends registry (Supply.ofCtx_bounds ctx) hred henv hview))

/-- **`splitAtoms`, extending the valuation**: the valuation identifies the nonces of `l = r` in
one of the fitting ways (`fittingAssignments_sound`); that case's equations, restated facts and
distinctness atoms hold under it. -/
theorem splitAtoms_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {l r : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkSplitAtomsReduction registry next ctx l r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkSplitAtomsReduction] at hred
  split_ifs at hred with hmem
  have hdefs := ctxDefs_sound registry henv
  set defs := ctxDefs registry.theory ctx
  set n := defs.length + 1
  cases hfa : fittingAssignments registry.theory defs n (negEqs ctx)
      (freshMetasR defs n ctx.expand)
      (resolveN defs n l) (resolveN defs n r) with
  | none => rw [hfa] at hred; simp at hred
  | some As =>
      rw [hfa] at hred
      simp only [Option.map_some, Option.some.injEq] at hred
      subst hred
      simp only [List.any_eq_true, decide_eq_true_eq] at hmem
      obtain ⟨p, hp, rfl⟩ := hmem
      have hpair := ctxEqPairs_sound registry henv _ hp
      obtain ⟨A, hA, hApairs, hAreps⟩ := fittingAssignments_sound registry.theory tv hdefs n
        (negEqs_sound registry henv) (freshMetasR_sound registry hview hdefs n)
        (by rw [resolveN_sound registry.theory tv hdefs n,
              resolveN_sound registry.theory tv hdefs n]
            exact hpair) hfa
      refine ⟨assignmentBranch next ctx A, List.mem_map_of_mem hA,
        .append hnext henv fun c hc => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
        List.mem_filterMap] at hc
      rcases hc with (⟨q, ⟨hq, -⟩, rfl⟩ | ⟨c0, hc0, hcopy⟩) | ⟨a, ha, b, ⟨hb, hlt⟩, rfl⟩
      · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          GTheory.TermEq] using hApairs q hq
      · exact copyAssigned_holds registry hApairs (hview c0 hc0) hcopy
      · have hne : a ≠ b := by
          intro h; subst h; simp at hlt
        have := hAreps a (mem_repsOf.mp ha) b (mem_repsOf.mp hb) hne
        simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using this

/-- **`splitAtoms` soundness**: a realized context has a realized case
(`splitAtoms_extends`). -/
theorem splitAtoms_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (l r : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.splitAtoms l r) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (splitAtoms_extends registry (Supply.ofCtx_bounds ctx) hred henv hview))

/-- Two facts of `G`'s shape (fact symbol and arity) have each other's shape. -/
theorem sourceFactEquations_isSome_of_shared {F G fp : GFactPattern Sig}
    (hFG : (sourceFactEquations F G).isSome = true)
    (hfpG : (sourceFactEquations fp G).isSome = true) :
    (sourceFactEquations fp F).isSome = true := by
  cases fp <;> cases F <;> cases G <;> simp_all [sourceFactEquations]

/-- **`conclusionEq`, extending the valuation**: the step at `#s = #t` fired one rule instance;
its only conclusion of `F`'s shape is both `F` and `G`, so their arguments agree modulo the
theory, under the context's valuations. -/
theorem conclusionEq_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    {next : Supply} {ctx : Ctx Sig} {F G : GFactPattern Sig} {s t : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkConclusionEqReduction next ctx F G s t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkConclusionEqReduction] at hred
  split_ifs at hred with hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hc
  obtain ⟨⟨hF, hG⟩, hst⟩ := hc
  split at hred
  · rename_i R eqs hR heqs
    split_ifs at hred with hlen
    simp only [Option.some.injEq] at hred
    subst hred
    have hivst : iv s = iv t := by
      rcases hst with rfl | hst
      · rfl
      · have h := henv _ hst
        unfold Constraint.eqIdx at h
        split_ifs at h <;>
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at h
        · exact h
        · exact h.symm
    obtain ⟨hs, hFmem⟩ := hview _ hF
    obtain ⟨ht, hGmem⟩ := hview _ hG
    obtain ⟨hs', hRule⟩ := hview _ (ruleAtSlot?_mem hR)
    have hstep : dt[iv t]'ht = dt[iv s]'hs := by simp only [hivst]
    rw [hstep] at hGmem
    have htheory := registry.step_theory htr hs
    rw [GStep.mem_conclusion] at hFmem hGmem
    obtain ⟨fp, hfp, hfpeq⟩ := hFmem
    obtain ⟨gp, hgp, hgpeq⟩ := hGmem
    rw [htheory] at hfpeq hgpeq
    have hR' : (dt[iv s]'hs).lawfulRule = R := hRule
    rw [hR'] at hfp hgp
    have hfpF : (sourceFactEquations fp F).isSome = true := by
      obtain ⟨e, he⟩ := sourceFactEquations_complete_of_evalT_eq registry.theory hfpeq
      simp [he]
    have hgpG : (sourceFactEquations gp G).isSome = true := by
      obtain ⟨e, he⟩ := sourceFactEquations_complete_of_evalT_eq registry.theory hgpeq
      simp [he]
    have hgpF := sourceFactEquations_isSome_of_shared (F := F) (G := G) (fp := gp)
      (by rw [heqs]; rfl) hgpG
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hfpx : fp ∈ R.rule.conclusions.filter
        (fun fp => (sourceFactEquations fp F).isSome) := List.mem_filter.mpr ⟨hfp, hfpF⟩
    have hgpx : gp ∈ R.rule.conclusions.filter
        (fun fp => (sourceFactEquations fp F).isSome) := List.mem_filter.mpr ⟨hgp, hgpF⟩
    rw [hx, List.mem_singleton] at hfpx hgpx
    have hFG : F.evalT registry.theory tv = G.evalT registry.theory tv := by
      rw [← hfpeq, ← hgpeq, hfpx, hgpx]
    refine ⟨_, List.mem_singleton_self _, .append hnext henv fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have := sourceFactEquations_soundT registry.theory heqs hFG e he
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      GTheory.TermEq] using this
  · simp at hred

/-- **`conclusionEq` soundness**: a realized context has a realized case
(`conclusionEq_extends`). -/
theorem conclusionEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (F G : GFactPattern Sig) (s t : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.conclusionEq F G s t) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (conclusionEq_extends registry htr (Supply.ofCtx_bounds ctx) hred henv hview))

/-! ## Two instances of one rule at one step -/

/-- **One pattern, one instance.**  `x` and `y` are both the value of a pattern of `pats`
under the step's valuation (`ev`), and `onePattern` leaves one pattern for the two: they have
one value. -/
theorem onePattern_sound {α β γ : Type} [DecidableEq α] {clash : α → β → Bool}
    {pats : List α} {x y : β} (ev : α → γ) (ev' : β → γ)
    (hclash : ∀ p b, clash p b = true → ev p ≠ ev' b)
    (h : onePattern clash pats x y = true)
    (hx : ∃ p ∈ pats, ev p = ev' x) (hy : ∃ q ∈ pats, ev q = ev' y) : ev' x = ev' y := by
  simp only [onePattern, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, heq⟩ := h
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  have hp' : p ∈ pats.filter fun p => !clash p x :=
    List.mem_filter.mpr ⟨hp, by
      cases hc : clash p x with
      | false => rfl
      | true => exact absurd hpx (hclash p x hc)⟩
  have hq' : q ∈ pats.filter fun p => !clash p x := by
    rw [heq]
    exact List.mem_filter.mpr ⟨hq, by
      cases hc : clash q y with
      | false => rfl
      | true => exact absurd hqy (hclash q y hc)⟩
  rw [← hpx, ← hqy, eq_of_mem_length_le_one hlen hp' hq']

/-- A premise the context records at `slot` is a premise of the step there. -/
theorem premisesAtSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {slot : TimeMetaId} {F : GFactPattern Sig}
    (hF : F ∈ premisesAtSlot ctx slot) :
    ∃ h : iv slot < dt.length, F.evalT registry.theory tv ∈ (dt[iv slot]'h).premise := by
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp hF
  cases c with
  | premiseAt G s =>
      simp only at hcF
      split at hcF
      · rename_i hs
        cases hcF
        subst hs
        exact henv _ hc
      · simp at hcF
  | frPremise n s =>
      simp only at hcF
      split at hcF
      · rename_i hs
        cases hcF
        subst hs
        obtain ⟨h, hmem⟩ := henv _ hc
        exact ⟨h, Multiset.mem_of_mem_filter hmem⟩
      · simp at hcF
  | formula _ | factInState _ _ | termCondition _ | ruleAt _ _ | conclusionAt _ _
      | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ =>
      simp at hcF

/-- A conclusion the context records at `slot` is a conclusion of the step there. -/
theorem conclusionsAtSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {slot : TimeMetaId} {F : GFactPattern Sig}
    (hF : F ∈ conclusionsAtSlot ctx slot) :
    ∃ h : iv slot < dt.length, F.evalT registry.theory tv ∈ (dt[iv slot]'h).conclusion := by
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp hF
  cases c with
  | conclusionAt G s =>
      simp only at hcF
      split at hcF
      · rename_i hs
        cases hcF
        subst hs
        exact henv _ hc
      · simp at hcF
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
      | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ =>
      simp at hcF

/-- An action the context observes at `slot` is in the label of the step there. -/
theorem actionsAtSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {slot : TimeMetaId} {A : GActionPattern Sig}
    (hA : A ∈ actionsAtSlot ctx slot) :
    ∃ h : iv slot < dt.length, A.evalT registry.theory tv ∈ (dt[iv slot]'h).label := by
  obtain ⟨c, hc, hcA⟩ := List.mem_filterMap.mp hA
  split at hcA
  · rename_i B s
    split at hcA
    · rename_i hs
      cases hcA
      subst hs
      exact henv _ hc
    · simp at hcA
  · simp at hcA

/-- **`instanceEq`, extending the valuation**: the two slots are one time point, whose step fires
one instance of the rule `R` under one valuation.  Two premises recorded at them that `onePattern`
gives one premise pattern of `R` are both that pattern's value, so their arguments agree modulo
the theory, under the context's valuations; likewise two actions, and two conclusions. -/
theorem instanceEq_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    {next : Supply} {ctx : Ctx Sig} {s t : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkInstanceEqReduction registry next ctx s t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkInstanceEqReduction] at hred
  split_ifs at hred with hst
  -- the two slots are one time point
  have hiv : iv s = iv t := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rcases hst with rfl | hst
    · rfl
    · have hcls := slotClasses_sound registry henv
      have hs := classRep_sound hcls s.val
      have ht := classRep_sound hcls t.val
      rw [hst] at hs
      exact hs.symm.trans ht
  cases hR : (ruleAtSlot? ctx.expand s).orElse fun _ => ruleAtSlot? ctx.expand t with
  | none => rw [hR] at hred; simp at hred
  | some R =>
    rw [hR] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    -- the step at that time point fires `R`
    obtain ⟨hs, hRule⟩ : ∃ h : iv s < dt.length, (dt[iv s]'h).lawfulRule = R := by
      cases hRs : ruleAtSlot? ctx.expand s with
      | some R' =>
          rw [hRs] at hR
          cases hR
          exact hview _ (ruleAtSlot?_mem hRs)
      | none =>
          rw [hRs] at hR
          obtain ⟨ht, hRule⟩ := hview _ (ruleAtSlot?_mem (slot := t) hR)
          exact ⟨hiv ▸ ht, by simpa only [hiv] using hRule⟩
    have htheory := registry.step_theory htr hs
    have hstep : ∀ ht : iv t < dt.length, dt[iv t]'ht = dt[iv s]'hs := fun _ => by
      simp only [hiv]
    have hsame : decide (s = t) = true → ∀ {α : Type} (f : TimeMetaId → List α), f t = f s :=
      fun h _ f => by rw [of_decide_eq_true h]
    refine ⟨_, List.mem_singleton_self _, .append hnext henv fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    suffices h : registry.theory.TermEq (e.1.eval tv) (e.2.eval tv) by
      simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        GTheory.TermEq] using h
    unfold instanceEquations at he
    -- a pair of facts of one kind, with one pattern of `R` for both
    have hfacts : ∀ (pats : List (GFactPattern Sig)) (mem : GStep Sig → Multiset (GFact Sig))
        (xs ys : List (GFactPattern Sig)),
        (∀ f, f ∈ mem (dt[iv s]'hs) ↔
          ∃ fp ∈ pats, fp.evalT registry.theory (dt[iv s]'hs).valuation = f) →
        (∀ F ∈ xs, F.evalT registry.theory tv ∈ mem (dt[iv s]'hs)) →
        (∀ F ∈ ys, F.evalT registry.theory tv ∈ mem (dt[iv s]'hs)) →
        (decide (s = t) = true → ys = xs) →
        e ∈ instanceFactEquations registry.theory pats (decide (s = t)) xs ys →
        registry.theory.TermEq (e.1.eval tv) (e.2.eval tv) := by
      intro pats mem xs ys hmem hxs hys hsame' he
      simp only [instanceFactEquations, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      split_ifs at he with hone
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hone
        obtain ⟨hpx, hpy⟩ := instancePairs_mem hsame' hp
        have hFG : p.1.evalT registry.theory tv = p.2.evalT registry.theory tv :=
          onePattern_sound (fun fp => fp.evalT registry.theory (dt[iv s]'hs).valuation)
            (fun F => F.evalT registry.theory tv)
            (fun fp F hcl => registry.theory.clashFact_sound hcl _ tv) hone.2
            ((hmem _).mp (hxs _ hpx)) ((hmem _).mp (hys _ hpy))
        cases heqs : sourceFactEquations p.1 p.2 with
        | none => rw [heqs] at he; simp at he
        | some eqs =>
            rw [heqs] at he
            exact sourceFactEquations_soundT registry.theory heqs hFG e he
      · simp at he
    have he := (List.mem_filter.mp (List.mem_eraseDups.mp he)).1
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · refine hfacts R.rule.premises GStep.premise _ _
        (fun f => by rw [GStep.mem_premise, hRule, htheory]) ?_ ?_
        (fun h => hsame h (premisesAtSlot ctx.expand)) he
      · intro F hF
        exact (premisesAtSlot_sound registry hview hF).2
      · intro F hF
        obtain ⟨ht, hmem⟩ := premisesAtSlot_sound registry hview hF
        rwa [hstep ht] at hmem
    · -- the actions
      simp only [instanceActionEquations, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      split_ifs at he with hone
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hone
        obtain ⟨hpx, hpy⟩ :=
          instancePairs_mem (fun h => hsame h (actionsAtSlot ctx.expand)) hp
        have hlab : ∀ a, a ∈ (dt[iv s]'hs).label ↔
            ∃ ap ∈ R.rule.actions,
              ap.evalT registry.theory (dt[iv s]'hs).valuation = a := fun a => by
          rw [GStep.mem_label, hRule, htheory]
        have hx := (actionsAtSlot_sound registry hview hpx).2
        obtain ⟨ht, hy⟩ := actionsAtSlot_sound registry hview hpy
        rw [hstep ht] at hy
        have hAB : p.1.evalT registry.theory tv = p.2.evalT registry.theory tv :=
          onePattern_sound (fun ap => ap.evalT registry.theory (dt[iv s]'hs).valuation)
            (fun A => A.evalT registry.theory tv)
            (fun ap A hcl => registry.theory.clashAction_sound hcl _ tv) hone.2
            ((hlab _).mp hx) ((hlab _).mp hy)
        cases heqs : actionArgEquations p.1 p.2 with
        | none => rw [heqs] at he; simp at he
        | some eqs =>
            rw [heqs] at he
            exact actionArgEquations_soundT registry.theory heqs hAB e he
      · simp at he
    · refine hfacts R.rule.conclusions GStep.conclusion _ _
        (fun f => by rw [GStep.mem_conclusion, hRule, htheory]) ?_ ?_
        (fun h => hsame h (conclusionsAtSlot ctx.expand)) he
      · intro F hF
        exact (conclusionsAtSlot_sound registry hview hF).2
      · intro F hF
        obtain ⟨ht, hmem⟩ := conclusionsAtSlot_sound registry hview hF
        rwa [hstep ht] at hmem

/-- **`instanceEq` soundness**: a realized context has a realized case
(`instanceEq_extends`). -/
theorem instanceEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (s t : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.instanceEq s t) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (instanceEq_extends registry htr (Supply.ofCtx_bounds ctx) hred henv hview))

/-- **`splitNotBefore`, extending the valuation**: two time points one of which is not before the
other are one, or in the other order. -/
theorem splitNotBefore_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {i j : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkSplitNotBeforeReduction next ctx i j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkSplitNotBeforeReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  have hnot : ¬ iv i < iv j := by
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using
      henv _ (List.contains_iff_mem.mp hmem)
  by_cases heq : iv i = iv j
  · refine ⟨_, List.mem_cons_self .., .cons hnext henv ?_⟩
    by_cases hij : i.val ≤ j.val
    · simpa [Constraint.eqIdx, hij, Constraint.holds, NNFFormula.evalT,
        FormulaAtom.evalT] using heq
    · simpa [Constraint.eqIdx, hij, Constraint.holds, NNFFormula.evalT,
        FormulaAtom.evalT] using heq.symm
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons hnext henv ?_⟩
    have hlt : iv j < iv i := by omega
    simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlt

/-- **`splitNotBefore` soundness**: a realized context has a realized case
(`splitNotBefore_extends`). -/
theorem splitNotBefore_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (i j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.splitNotBefore i j) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (splitNotBefore_extends registry (Supply.ofCtx_bounds ctx) hred henv))

/-- A slot `collideSlots` returns carries a consumed instance of the chain top, read at a
valuation that agrees with `tv` below `off`. -/
private theorem collideSlots_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {top : GFactPattern Sig} {off : Nat}
    (hlin : top.isLinear = true) {s : TimeMetaId} (hs : s ∈ collideSlots top off ctx) :
    ∃ v : Sig.TermValuation, (∀ id : TermMetaId, id.val < off → v id = tv id) ∧
      ∃ h : iv s < dt.length, top.evalT registry.theory v ∈ filterLinear (dt[iv s]'h).premise := by
  simp only [collideSlots, List.mem_filterMap] at hs
  obtain ⟨c, hc, hcs⟩ := hs
  split at hcs
  · rename_i F s'
    split at hcs
    · rename_i σ hm
      split_ifs at hcs with hfix
      cases hcs
      have hF := henv _ hc
      simp only [Constraint.holds] at hF
      obtain ⟨hlt, hmem⟩ := hF
      let v : Sig.TermValuation := fun m => if m.val < off then tv m else (σ.toSubst m).eval tv
      refine ⟨v, fun id hid => by simp [v, hid], hlt, ?_⟩
      have hpat : top.subst σ.toSubst = F := GFactPattern.matchFactPat_sound hm
      have heval : top.eval v = F.eval tv := by
        rw [← hpat, GFactPattern.eval_subst]
        apply GFactPattern.eval_congr
        intro id hid
        simp only [v]
        split
        · rename_i hlt'
          have := (List.all_eq_true.mp hfix) id hid
          simp only [Bool.or_eq_true, decide_eq_true_eq] at this
          rcases this with h | h
          · omega
          · rw [h]; rfl
        · rfl
      have hT : top.evalT registry.theory v = F.evalT registry.theory tv := by
        unfold GFactPattern.evalT; rw [heval]
      rw [hT]
      exact Multiset.mem_filter.mpr ⟨hmem, by
        rw [← hT]; exact GFactPattern.isPersistent_evalT_eq_false registry.theory hlin v⟩
    · simp at hcs
  · simp at hcs

/-- **`consumerCollide`, extending the valuation**: two steps consuming instances of a certified
chain top that agree below `off` coincide (`chainConsumersCollide`). -/
theorem consumerCollide_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {next : Supply} {ctx : Ctx Sig} {nPat : Sig.GTermPattern} {chain : List (GFactPattern Sig)}
    {off : Nat}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkConsumerCollideReduction registry next ctx nPat chain off = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkConsumerCollideReduction] at hred
  split_ifs at hred with hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  obtain ⟨⟨hwfB, hnoff⟩, hlinks⟩ := hgate
  have hlin := chainTop_isLinear registry hlinks
  generalize hsl : collideSlots (chainTop nPat chain) off ctx.expand = sl at hred
  match sl, hsl, hred with
  | [], _, hred => exact absurd hred (by simp)
  | s :: rest, hsl, hred =>
    simp only at hred
    cases hht : (rest.filter (· ≠ s)).head? with
    | none => rw [hht] at hred; exact absurd hred (by simp)
    | some t =>
      rw [hht] at hred
      simp only [Option.some.injEq] at hred
      subst hred
      have htin : t ∈ rest.filter (· ≠ s) := List.mem_of_mem_head? hht
      obtain ⟨vs, hvs, hs, hsmem⟩ := collideSlots_sound registry hview hlin
        (s := s) (by rw [hsl]; exact List.mem_cons_self)
      obtain ⟨vt, hvt, ht, htmem⟩ := collideSlots_sound registry hview hlin
        (s := t) (by rw [hsl]; exact List.mem_cons_of_mem _ (List.mem_of_mem_filter htin))
      have heq : iv s = iv t :=
        chainConsumersCollide registry (RegistryEvidence.frFromFresh_sound hwfB) hnoff htr hfu tv
          chain hlinks vs vt hvs hvt hs ht hsmem htmem
      refine ⟨_, List.mem_singleton.mpr rfl, .cons hnext henv ?_⟩
      by_cases hst : s.val ≤ t.val
      · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT] using heq
      · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT] using heq.symm

/-- **`consumerCollide` soundness**: a realized context has a realized case
(`consumerCollide_extends`). -/
theorem consumerCollide_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) (chain : List (GFactPattern Sig)) (off : Nat)
    (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.consumerCollide nPat chain off) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (consumerCollide_extends registry htr hfu (Supply.ofCtx_bounds ctx) hred henv hview))

/-- **A producer's case, extending the valuation**: on a valid trace, with a context that holds,
a step `j` that concludes the fact `F` (under `tv`) by its conclusion pattern `fp`, and whose side
conditions hold, gives the case that a fresh slot `p` (the supply's next) names the step `j`: `fp`
does not clash with `F` and unifies with it, and the step's node, with the equations the
unification kept (`unifiedRuleBody`), and its premises exploited, holds with the context under an
extension of the valuations that places `p` at `j` and agrees with the context's below its
supply.  The cases of `producer` and of `solvePremise` are these, with an ordering or an edge
in front. -/
private theorem producerCase_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) (F : GFactPattern Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {j : Nat} (hjlen : j < dt.length) {fp : GFactPattern Sig}
    (hcev : fp.evalT (dt[j]'hjlen).theory (dt[j]'hjlen).valuation =
      F.evalT registry.theory tv)
    (hsidej : (dt[j]'hjlen).sideConditionsHold) :
    registry.theory.clashFact fp F = false ∧
    ∃ u, unifyFact registry.theory (sortedParams (dt[j]'hjlen).lawfulRule) fp F = some u ∧
    ∃ tv' iv', iv' ⟨next.slot⟩ = j ∧
      (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
      ∀ c ∈ withExploit registry
          (unifiedRuleBody (dt[j]'hjlen).lawfulRule u
            (max (metaCeil F.metas) next.term) ⟨next.slot⟩)
          (next.slot + 1) ++ ctx,
        c.holds registry dt tv' iv' π := by
  set R₀ := dt[j].lawfulRule with hR₀
  have htheory := registry.step_theory htr hjlen
  let off := max (metaCeil F.metas) next.term
  let p : TimeMetaId := ⟨next.slot⟩
  -- the valuations of the case: the context's, with the step's values at the renamed parameters
  -- and the step at the new slot
  let tv' : Sig.TermValuation := freshVal off tv dt[j].valuation
  let iv' : TimeValuation := fun sourceSlot => if sourceSlot = p then j else iv sourceSlot
  have hFfresh : F.evalT registry.theory tv' = F.evalT registry.theory tv := by
    unfold GFactPattern.evalT
    rw [GFactPattern.eval_freshVal (Nat.le_max_left _ _)]
  have hcevT : fp.evalT registry.theory dt[j].valuation =
      F.evalT registry.theory tv := by
    simpa [htheory] using hcev
  have hnoclash : registry.theory.clashFact fp F = false := by
    by_contra hcl
    simp only [Bool.not_eq_false] at hcl
    exact registry.theory.clashFact_sound hcl dt[j].valuation tv hcevT
  -- the conclusion unifies with `F`
  obtain ⟨u, hu, hholds⟩ :=
    unifyFact_sound registry.theory (sortedParams R₀) (hcevT.trans hFfresh.symm)
  have htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m := fun m hm =>
    freshVal_lt (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
  have hivp : iv' p = j := by simp [iv']
  have hivold : ∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x := fun x hx => by
    simp only [iv']
    rw [ite_eq_right (by
      intro heq
      rw [heq] at hx
      exact Nat.lt_irrefl _ hx)]
  have hall : ∀ c ∈ unifiedRuleBody R₀ u off p ++ ctx, c.holds registry dt tv' iv' π := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact unifiedRuleBody_holds registry p tv iv' hjlen hivp htheory hsidej hholds c hc
    · exact holds_of_agree hnext htv hivold hc (henv c hc)
  -- the producing step's premises, exploited at slots above the new one
  have hslots : ∀ c ∈ unifiedRuleBody R₀ u off p,
      ∀ x ∈ c.timeMetas, x.val < next.slot + 1 := by
    intro c hc x hx
    rw [unifiedRuleBody_timeMetas hc hx]
    exact Nat.lt_succ_self _
  obtain ⟨iv'', hagree, hex⟩ := withExploit_extends registry htr hπ
    (fun c hc => hall c (List.mem_append_left _ hc)) hslots
  refine ⟨hnoclash, u, hu, tv', iv'', by rw [hagree p (Nat.lt_succ_self _)]; exact hivp, htv,
    fun x hx => by rw [hagree x (by omega)]; exact hivold x hx, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hex c hc
  · exact (Constraint.holds_congr_iv registry dt tv' c fun x hx =>
      hagree x (Nat.lt_succ_of_lt (hnext.slot_lt hc hx))).mpr
        (hall c (List.mem_append_right _ hc))

/-- **`producer`'s cases from the rules, extending the valuation**, on a trace `NR` keeps.  In a
context that holds, with a `factInState F slot`, `Sources.producerOn` exposes an earlier producing
step `j`; its case holds (`producerCase_extends`), with the ordering of the producing step before
`slot`. -/
private theorem producerBranches_extendsOn (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hn : NR dt)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) (F : GFactPattern Sig)
    (slot : TimeMetaId) (hfismem : Constraint.factInState F slot ∈ ctx.expand)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ producerBranches registry refs next ctx F slot,
      CaseExtends registry dt π next tv iv c := by
  obtain ⟨s, hsteps, hFmem⟩ := Ctx.expand_holds htr henv _ hfismem
  obtain ⟨j, hjlen, hji, hsource, hCj, hsidej, _, _, _⟩ :=
    (registry.resolveSources refs F).producerOn (registry.resolveSources_soundOn hrefs F) htr hn
      hsteps hFmem
  rw [GStep.mem_conclusion] at hCj
  obtain ⟨fp, hfpmem, hcev⟩ := hCj
  obtain ⟨hnoclash, u, hu, tv', iv', hivp, htv, hivold, hbody⟩ :=
    producerCase_extends registry htr hπ hnext F tv iv henv hjlen hcev hsidej
  have hbranch : next.case (Constraint.ltIdx ⟨next.slot⟩ slot ::
      withExploit registry
        (unifiedRuleBody (dt[j]'hjlen).lawfulRule u
          (max (metaCeil F.metas) next.term) ⟨next.slot⟩)
        (next.slot + 1)) ctx
      ∈ producerBranches registry refs next ctx F slot := by
    rw [producerBranches]
    simp only [List.mem_flatMap]
    refine ⟨_, hsource, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨fp, hfpmem, ?_⟩
    rw [hnoclash, hu]
    rfl
  refine ⟨_, hbranch, .of_agree hnext ⟨tv', iv', htv, hivold, ?_⟩⟩
  intro c hc
  rw [List.cons_append] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · -- the new ordering edge: the producing step is strictly earlier
    simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    have hivslot : iv' slot = iv slot :=
      hivold slot (hnext.slot_lt_expand hfismem (by simp [Constraint.timeMetas]))
    rw [hivp, hivslot]
    exact hji
  · exact hbody c hc

/-- **Immediate `producerBranches` soundness**, on a trace `NR` keeps: one of the rules' cases is
realized (`producerBranches_extendsOn`). -/
private theorem producerBranches_soundOn (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hn : NR dt)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) (F : GFactPattern Sig)
    (slot : TimeMetaId) (hfismem : Constraint.factInState F slot ∈ ctx.expand)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ producerBranches registry refs next ctx F slot, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ
    (producerBranches_extendsOn registry refs hrefs htr hn hnext F slot hfismem tv iv hπ henv)

/-- **`solvePremise`, extending the valuation**, on every trace.  The node the context records at
`t` holds, so premise `l` of the step at `#t` is the node's premise `P` there (`node_premise?`).
The trace's provider assignment names the conclusion that supplies it (`Providers.supplies`):
conclusion `k` of an earlier step `j`, whose rule is among the registry's.  Its case holds
(`producerCase_extends`) with the edge from conclusion `k` of the new slot, placed at `j`, to
premise `l` of `#t`.  A `KD` premise, when the registry's evidence records that only `irecv` and
deconstruction rules conclude `KD`, has the one case of a chain from a received output
(`kdPremiseBranch_extends`), which keeps the context. -/
theorem solvePremise_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig}
    {t : TimeMetaId}
    {l : Nat} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkSolvePremiseReduction registry next ctx t l = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkSolvePremiseReduction] at hred
  split at hred
  · rename_i n hn
    split at hred
    · rename_i P hP
      have hnmem : Constraint.node t n ∈ ctx := mem_nodesAt (List.mem_of_mem_head? hn)
      split at hred
      · -- a `KD` premise: the chain from a received output
        rename_i hkd
        simp only [Bool.and_eq_true] at hkd
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hkd.2
        rw [DeconstructionFirst.kdArg?_eq_some.mp hu] at hP
        simp only [Option.some.injEq] at hred
        subst hred
        exact ⟨_, List.mem_singleton_self _, .of_agree hnext
          (kdPremiseBranch_extends registry (RegistryEvidence.kdFromOutputs_sound hkd.1) htr hπ
            hnext henv hnmem hP)⟩
      simp only [Option.some.injEq] at hred
      subst hred
      have hnode := henv _ hnmem
      obtain ⟨ht, _, hprem⟩ := node_premise? hnode
      have htheory := registry.step_theory htr ht
      -- premise `l` of the step at `#t` is `P` under `tv`
      have hpl : dt.premise? (iv t) l = some (P.evalT registry.theory tv) := by
        refine GDetailedTrace.premise?_eq_some.mpr ⟨ht, ?_⟩
        have := hprem l
        rw [hP] at this
        simpa [GStep.premise?, htheory] using this
      -- its provider
      obtain ⟨j, k, hπjk, hjt, hconc⟩ := hπ.supplies hpl
      obtain ⟨hjlen, hcj⟩ := GDetailedTrace.conclusion?_eq_some.mp hconc
      simp only [GStep.conclusion?, Option.map_eq_some_iff] at hcj
      obtain ⟨fp, hfpk, hcev⟩ := hcj
      -- the step `j`
      obtain ⟨_, hsteps⟩ := htr
      obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hjlen
      obtain ⟨hnoclash, u, hu, tv', iv', hivp, htv, hivold, hbody⟩ :=
        producerCase_extends registry ⟨_, hsteps⟩ hπ hnext P tv iv henv hjlen hcev htrans.side
      have hbranch : next.case (Constraint.edge ⟨next.slot⟩ k t l ::
          withExploit registry
            (unifiedRuleBody (dt[j]'hjlen).lawfulRule u
              (max (metaCeil P.metas) next.term) ⟨next.slot⟩)
            (next.slot + 1)) ctx
          ∈ solvePremiseBranches registry next ctx P t l := by
        rw [solvePremiseBranches]
        simp only [List.mem_flatMap]
        refine ⟨_, htrans.rule_mem, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨(fp, k), List.mk_mem_zipIdx_iff_getElem?.mpr hfpk, ?_⟩
        simp only [hnoclash, hu]
        rfl
      refine ⟨_, hbranch, .of_agree hnext ⟨tv', iv', htv, hivold, ?_⟩⟩
      intro c hc
      rw [List.cons_append] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · -- the edge: conclusion `k` of the step `j` supplies premise `l` of the step at `#t`
        have hivt : iv' t = iv t :=
          hivold t (hnext.slot_lt hnmem (by simp [Constraint.timeMetas]))
        refine ⟨P.evalT registry.theory tv, ?_, ?_, ?_, ?_⟩
        · rw [hivp, hivt]; exact hjt
        · rw [hivp]; exact hconc
        · rw [hivt]; exact hpl
        · rw [hivp, hivt]; exact hπjk
      · exact hbody c hc
    · simp at hred
  · simp at hred

/-- **`solvePremise` soundness**: a realized context has a realized case
(`solvePremise_extends`). -/
theorem solvePremise_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {next : Supply} (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat)
    (cases : List (Supply × Ctx Sig)) (hnext : next.Bounds ctx)
    (hred : checkSolvePremiseReduction registry next ctx t l = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (solvePremise_extends registry htr hπ hnext hred henv)

/-- **A case read on the context's source view, realized there, is realized on the context**,
with its ingredients at the same slots: the source view has every constraint of the context
(`Ctx.mem_sourceView_of_mem`). -/
theorem CtxRealized.of_sourceView {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {c : FactSourceCase Sig} {slot : TimeMetaId} {k : Nat} {ctx : Ctx Sig}
    (h : CtxRealized registry dt (c.materialize slot k ctx.sourceView)) :
    CtxRealized registry dt (c.materialize slot k ctx) := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := h
  refine ⟨tv, iv, π, hπ, fun x hx => henv x ?_⟩
  simp only [FactSourceCase.materialize, List.mem_append] at hx ⊢
  exact hx.imp_right Ctx.mem_sourceView_of_mem

/-- **The cases of `producer F`, extending the valuation**, for a query of the context's expansion,
on a trace `NR` keeps: a refinement's cases by its certificate in the extending form
(`SourceRefinement.ExtendsOn`), read on the context's source view, which has the context's
constraints and which the context's supply bounds (`Supply.Bounds.sourceView`); the immediate
rules' by `producerBranches_extendsOn`. -/
theorem producerCases_extendsOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (hfismem : Constraint.factInState F slot ∈ ctx.expand)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ producerCases registry refs next ctx F slot,
      CaseExtends registry dt π next tv iv c := by
  unfold producerCases
  cases hrefined : (registry.resolveSources refs F).refined with
  | none =>
      exact producerBranches_extendsOn registry refs hrefs htr hn hnext F slot hfismem tv iv hπ
        henv
  | some refined =>
      simp only
      cases halternatives : refined.alternatives next ctx.sourceView with
      | none =>
          exact producerBranches_extendsOn registry refs hrefs htr hn hnext F slot hfismem tv iv
            hπ henv
      | some cases =>
          obtain ⟨alternatives⟩ := refined
          have hcert : RefinedSources.ExtendsOn NR (⟨alternatives⟩ : RefinedSources registry F) :=
            registry.resolveSources_extendsOn hext F _ hrefined
          obtain ⟨sourceCase, hcase, tv', iv', htv, hiv, hholds⟩ :=
            hcert htr hfu hn hnext.sourceView halternatives
              (Ctx.mem_sourceView_of_mem_expand hfismem) hπ (Ctx.sourceView_holds htr henv)
          -- the case on the context is within the case on its source view
          refine ⟨next.case (sourceCase.added slot next.slot) ctx,
            List.mem_map.mpr ⟨sourceCase, hcase, rfl⟩,
            .of_agree hnext ⟨tv', iv', htv, hiv, fun c hc => hholds c ?_⟩⟩
          simp only [FactSourceCase.materialize, List.mem_append] at hc ⊢
          exact hc.imp_right Ctx.mem_sourceView_of_mem

/-- **The cases of `producer F` are sound** for a query of the context's expansion, on a trace
`NR` keeps: a refinement's cases by its certificate, the immediate rules' by
`producerBranches_soundOn`.  Not through `producerCases_extendsOn`: a refinement's certificate
says that its case is realized, by some valuation. -/
theorem producerCases_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) (F : GFactPattern Sig)
    (slot : TimeMetaId) (hfismem : Constraint.factInState F slot ∈ ctx.expand)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ producerCases registry refs next ctx F slot, CtxRealized registry dt c.2 := by
  unfold producerCases
  cases hrefined : (registry.resolveSources refs F).refined with
  | none =>
      exact producerBranches_soundOn registry refs hrefs htr hn hnext F slot hfismem tv iv hπ henv
  | some refined =>
      simp only
      cases halternatives : refined.alternatives next ctx.sourceView with
      | none =>
          exact producerBranches_soundOn registry refs hrefs htr hn hnext F slot hfismem tv iv hπ
            henv
      | some cases =>
          obtain ⟨sourceCase, hcase, hreal⟩ :=
            (registry.resolveSources_soundOn hrefs F).refined refined hrefined htr hfu hn
              hnext.sourceView halternatives (Ctx.mem_sourceView_of_mem_expand hfismem)
              ⟨tv, iv, π, hπ, Ctx.sourceView_holds htr henv⟩
          exact ⟨next.case (sourceCase.added slot next.slot) ctx,
            List.mem_map.mpr ⟨sourceCase, hcase, rfl⟩, hreal.of_sourceView⟩

/-- **The cases of `producer F` are bounded by their supplies**: each adds constraints to the
context (`Supply.Bounds.case`).  A case in the extending form says so of itself (`CaseExtends`);
a case that a refinement's certificate realizes, by some valuation, is bounded by this. -/
theorem producerCases_bounds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig}
    (hnext : next.Bounds ctx) (F : GFactPattern Sig) (slot : TimeMetaId) :
    ∀ c ∈ producerCases registry refs next ctx F slot, c.1.Bounds c.2 := by
  have hrules : ∀ c ∈ producerBranches registry refs next ctx F slot, c.1.Bounds c.2 := by
    intro c hc
    simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨lr, -, fp, -, hc⟩ := hc
    split_ifs at hc
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact hnext.case _
  intro c hc
  unfold producerCases at hc
  split at hc
  · split at hc
    · obtain ⟨sourceCase, -, rfl⟩ := List.mem_map.mp hc
      exact hnext.case _
    · exact hrules c hc
  · exact hrules c hc

/-- **`producer`, extending the valuation**, on a trace `NR` keeps, for sources certified over the
traces `NR` keeps, in the extending form too: the query is the first fact of the context's
expansion that is `F`, and the cases are `producerCases`' (`producerCases_extendsOn`). -/
theorem producer_extendsOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} {F : GFactPattern Sig}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkProducerReduction registry refs next ctx F = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkProducerReduction] at hred
  cases hslot : consumedSlot? F ctx.expand with
  | none => rw [hslot] at hred; simp at hred
  | some slot =>
    rw [hslot] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    exact producerCases_extendsOn registry refs hrefs hext htr hfu hn hπ hnext
      (consumedSlot?_mem hslot) henv

/-- **`producer` is sound from a supply**, on a trace `NR` keeps, for sources certified over the
traces `NR` keeps: the query is the first fact of the context's expansion that is `F`, and one of
`producerCases`' cases is realized (`producerCases_soundOn`), and bounded by its supply
(`producerCases_bounds`). -/
theorem checkProducerReduction_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {F : GFactPattern Sig}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkProducerReduction registry refs next ctx F = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  simp only [checkProducerReduction] at hred
  cases hslot : consumedSlot? F ctx.expand with
  | none => rw [hslot] at hred; simp at hred
  | some slot =>
    rw [hslot] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    obtain ⟨c, hmem, hreal⟩ := producerCases_soundOn registry refs hrefs htr hfu hn hnext F slot
      (consumedSlot?_mem hslot) tv iv hπ henv
    exact ⟨c, hmem, producerCases_bounds registry refs hnext F slot c hmem, hreal⟩

/-- **`producer` dispatch soundness**, on a trace `NR` keeps, for sources certified over the
traces `NR` keeps: the query is a fact of the context, or of its expansion, and the cases are
`producerCases`' (`checkProducerReduction_soundOn`, from the context's ceilings). -/
theorem producer_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producer F) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs
    ((checkProducerReduction_soundOn registry refs hrefs htr hfu hn (Supply.ofCtx_bounds ctx) hred
      tv iv hπ henv).imp fun _ h => ⟨h.1, h.2.2⟩)

/-- **`producer` dispatch soundness over every trace**, for sources certified over every trace:
`producer_soundOn` for the predicate that keeps every trace. -/
theorem producer_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producer F) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  producer_soundOn registry refs (NR := fun _ => True)
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) htr hfu trivial ctx F ctxs hred tv
    iv hπ henv

/-- A positive equation of the context, in either orientation, holds modulo the theory. -/
theorem eqTerm_mem_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {lhs rhs : Sig.GTermPattern}
    (h : (ctx.contains (Constraint.eqTerm lhs rhs)
      || ctx.contains (Constraint.eqTerm rhs lhs)) = true) :
    registry.theory.TermEq (lhs.eval tv) (rhs.eval tv) := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · have hmem := henv _ (List.contains_iff_mem.mp h)
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hmem
  · have hmem := henv _ (List.contains_iff_mem.mp h)
    exact (by simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
      FormulaAtom.evalT] using hmem :
        registry.theory.TermEq (rhs.eval tv) (lhs.eval tv)).symm

/-- **`decomposeResolved`, extending the valuation**: substituting the context's definitions
keeps both sides of its equation as they are modulo the theory (`resolveN_sound`); two
applications of one symbol under the gate have equal arguments (`sharpTermGate_decompose`), and
the equation of the substituted sides holds as the equation does, under the context's
valuations. -/
theorem decomposeResolved_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {lhs rhs : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : decomposeResolved registry next ctx lhs rhs = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [decomposeResolved] at hred
  split_ifs at hred with hcontains
  have hdefs := ctxDefs_sound registry henv
  -- the substituted sides are equal modulo the theory
  have heq : registry.theory.TermEq
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        lhs).eval tv)
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        rhs).eval tv) := by
    have h := eqTerm_mem_sound registry henv hcontains
    unfold GTheory.TermEq at h ⊢
    rw [resolveN_sound registry.theory tv hdefs, resolveN_sound registry.theory tv hdefs]
    exact h
  have hone : ∀ l r : Sig.GTermPattern, registry.theory.TermEq (l.eval tv) (r.eval tv) →
      ∃ c ∈ [next.case [Constraint.eqTerm l r] ctx], CaseExtends registry dt π next tv iv c := by
    intro l r hlr
    refine ⟨_, List.mem_singleton_self _, .cons hnext henv ?_⟩
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlr
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
    lhs = l at hred heq
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
    rhs = r at hred heq
  have hdecompose : ∀ (f g : Sig.FunSym) (as bs : List Sig.GTermPattern),
      registry.theory.TermEq ((GTermPattern.func f as).eval tv)
        ((GTermPattern.func g bs).eval tv) →
      (if (sharpTermGate registry (.func f as) && decide (f = g ∧ as.length = bs.length)) = true
        then some [next.case ((as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
        else none) = some cases →
      ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
    intro f g as bs heq hred
    split_ifs at hred with hgate
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    obtain ⟨hgate, rfl, _hlen⟩ := hgate
    have hargs := sharpTermGate_decompose hgate tv heq
    refine ⟨_, List.mem_singleton_self _, .append hnext henv fun c hc => ?_⟩
    obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
    simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    exact zip_apply_eq_of_map_eq _ _ as bs hargs e.1 e.2 hemem
  cases l with
  | metaVar a =>
      simp only [Option.some.injEq] at hred
      subst hred
      exact hone _ _ heq
  | func f as =>
      cases r with
      | func g bs => exact hdecompose f g as bs heq hred
      | metaVar b =>
          simp only [Option.some.injEq] at hred
          subst hred
          exact hone _ _ heq
      | concrete _ => simp at hred
  | concrete t =>
      cases r with
      | metaVar b =>
          simp only [Option.some.injEq] at hred
          subst hred
          exact hone _ _ heq
      | func _ _ | concrete _ => simp at hred

/-- **`decomposeResolved` soundness**: a realized context has a realized case
(`decomposeResolved_extends`). -/
theorem decomposeResolved_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} (ctx : Ctx Sig) (lhs rhs : Sig.GTermPattern) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : decomposeResolved registry next ctx lhs rhs = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (decomposeResolved_extends registry hnext hred henv)

/-- **`decomposeTermEq`, extending the valuation**: an equation the context records between two
applications of one symbol under the gate has equal arguments modulo the theory
(`sharpTermGate_decompose`); any other is read after the context's definitions are substituted
(`decomposeResolved_extends`). -/
theorem decomposeTermEq_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {lhs rhs : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkDecomposeTermEqReduction registry next ctx lhs rhs = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkDecomposeTermEqReduction] at hred
  split at hred
  · rename_i f as g bs
    split_ifs at hred with hcond hfg
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hgate, hcontains⟩ := hcond
    obtain ⟨rfl, _hlen⟩ := hfg
    have hargs := sharpTermGate_decompose hgate tv (eqTerm_mem_sound registry henv hcontains)
    refine ⟨_, List.mem_singleton_self _, .append hnext henv fun c hc => ?_⟩
    obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
    simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    exact zip_apply_eq_of_map_eq _ _ as bs hargs e.1 e.2 hemem
  · exact decomposeResolved_extends registry hnext hred henv

/-- **`decomposeTermEq` soundness**: a realized context has a realized case
(`decomposeTermEq_extends`). -/
theorem decomposeTermEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (lhs rhs : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.decomposeTermEq lhs rhs) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs (realized_of_caseExtends hπ
    (decomposeTermEq_extends registry (Supply.ofCtx_bounds ctx) hred henv))

/-- **`producerAt`, extending the valuation**, on a trace `NR` keeps, for sources certified over
the traces `NR` keeps, in the extending form too: the occurrence is a fact of the context's
expansion, and the cases are `producerCases`' (`producerCases_extendsOn`). -/
theorem producerAt_extendsOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} {F : GFactPattern Sig}
    {slot : TimeMetaId} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkProducerAtReduction registry refs next ctx F slot = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkProducerAtReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  exact producerCases_extendsOn registry refs hrefs hext htr hfu hn hπ hnext
    (List.contains_iff_mem.mp hmem) henv

/-- **`producerAt` is sound from a supply**, on a trace `NR` keeps: the occurrence is a fact of
the context's expansion, and one of `producerCases`' cases is realized (`producerCases_soundOn`),
and bounded by its supply (`producerCases_bounds`). -/
theorem checkProducerAtReduction_soundOn (registry : GRuleRegistry Sig)
    [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {F : GFactPattern Sig}
    {slot : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hred : checkProducerAtReduction registry refs next ctx F slot = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  simp only [checkProducerAtReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨c, hc, hreal⟩ := producerCases_soundOn registry refs hrefs htr hfu hn hnext F slot
    (List.contains_iff_mem.mp hmem) tv iv hπ henv
  exact ⟨c, hc, producerCases_bounds registry refs hnext F slot c hc, hreal⟩

/-- **`producerAt` soundness**, on a trace `NR` keeps: the occurrence is a fact of the context's
expansion, and the cases are `producerCases`' (`checkProducerAtReduction_soundOn`, from the
context's ceilings). -/
theorem producerAt_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producerAt F slot) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs
    ((checkProducerAtReduction_soundOn registry refs hrefs htr hfu hn (Supply.ofCtx_bounds ctx)
      hred tv iv hπ henv).imp fun _ h => ⟨h.1, h.2.2⟩)

/-- **`producerAt` soundness over every trace**, for sources certified over every trace:
`producerAt_soundOn` for the predicate that keeps every trace. -/
theorem producerAt_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producerAt F slot) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  producerAt_soundOn registry refs (NR := fun _ => True)
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) htr hfu trivial ctx F slot ctxs
    hred tv iv hπ henv

/-- **Reduction soundness (the per-node obligation transfer).**  If `checkReduction`
accepts a reduction in a *realised* context, then **at least one** produced
case-context is again realised — the branch matching the step that actually fired
(for a branching reduction only that branch is realised; for the non-branching
`consumes`/`freshUnique` it is the single produced context).  Stated as `∃` (not
`∀`) so it is sound for branching reductions too; the realised branch's
realisation extends the original with what the verified primitive supplies.  This
is the heart of the structural soundness. -/
private theorem conjSignedAtoms_sound (T : GTheory Sig) {body : NNFFormula Sig}
    {atoms : List (Bool × FormulaAtom Sig)}
    (h : conjSignedAtoms body = some atoms)
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {ivb : TimeValuation}
    (heval : body.evalT T dt tv ivb) :
    ∀ sa ∈ atoms, (NNFFormula.atom sa.1 sa.2).evalT T dt tv ivb := by
  induction body generalizing atoms with
  | atom b a =>
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      intro sa hsa
      simp only [List.mem_singleton] at hsa
      subst hsa
      exact heval
  | and l r ihl ihr =>
      simp only [conjSignedAtoms] at h
      cases hl : conjSignedAtoms l with
      | none => rw [hl] at h; simp at h
      | some ls =>
        cases hr : conjSignedAtoms r with
        | none => rw [hl, hr] at h; simp at h
        | some rs =>
          rw [hl, hr] at h
          simp only [Option.some.injEq] at h
          subst h
          intro sa hsa
          rcases List.mem_append.mp hsa with hsa | hsa
          · exact ihl hl heval.1 sa hsa
          · exact ihr hr heval.2 sa hsa
  | tt => simp [conjSignedAtoms] at h
  | ff => simp [conjSignedAtoms] at h
  | or _ _ _ _ => simp [conjSignedAtoms] at h
  | allM _ _ _ _ => simp [conjSignedAtoms] at h
  | exM _ _ _ _ => simp [conjSignedAtoms] at h
  | allT _ _ _ => simp [conjSignedAtoms] at h
  | exT _ _ _ => simp [conjSignedAtoms] at h

private theorem conjSignedAtoms_timeMetas {body : NNFFormula Sig}
    {atoms : List (Bool × FormulaAtom Sig)}
    (h : conjSignedAtoms body = some atoms) :
    ∀ sa ∈ atoms, ∀ s ∈ (sa.2).toTrace.timeMetas, s ∈ body.timeMetas := by
  induction body generalizing atoms with
  | atom b a =>
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      intro sa hsa
      simp only [List.mem_singleton] at hsa
      subst hsa
      intro s hs
      cases b <;> simpa [NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] using hs
  | and l r ihl ihr =>
      simp only [conjSignedAtoms] at h
      cases hl : conjSignedAtoms l with
      | none => rw [hl] at h; simp at h
      | some ls =>
        cases hr : conjSignedAtoms r with
        | none => rw [hl, hr] at h; simp at h
        | some rs =>
          rw [hl, hr] at h
          simp only [Option.some.injEq] at h
          subst h
          intro sa hsa s hs
          simp only [NNFFormula.timeMetas, NNFFormula.toTrace,
            TraceFormula.timeMetas, List.mem_append]
          rcases List.mem_append.mp hsa with hsa | hsa
          · exact .inl (ihl hl sa hsa s hs)
          · exact .inr (ihr hr sa hsa s hs)
  | tt => simp [conjSignedAtoms] at h
  | ff => simp [conjSignedAtoms] at h
  | or _ _ _ _ => simp [conjSignedAtoms] at h
  | allM _ _ _ _ => simp [conjSignedAtoms] at h
  | exM _ _ _ _ => simp [conjSignedAtoms] at h
  | allT _ _ _ => simp [conjSignedAtoms] at h
  | exT _ _ _ => simp [conjSignedAtoms] at h

/-! ## The reductions on a formula, on an observed action or fact, and on a fresh name -/

/-- **`decomposeFormula`, extending the valuation**: a conjunction holds with both its parts, a
disjunction with one of them. -/
theorem decomposeFormula_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {phi : NNFFormula Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkDecomposeFormula next ctx phi = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkDecomposeFormula] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula phi ∈ ctx := by simpa using hm
  cases phi with
  | and left right =>
      simp only [Option.some.injEq] at hred
      subst hred
      have hab : left.evalT registry.theory dt tv iv ∧ right.evalT registry.theory dt tv iv :=
        henv _ hm'
      refine ⟨_, List.mem_singleton_self _, .append hnext henv fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hab.1
      · exact hab.2
  | or left right =>
      simp only [Option.some.injEq] at hred
      subst hred
      rcases (henv _ hm' : left.evalT registry.theory dt tv iv ∨
          right.evalT registry.theory dt tv iv) with hl | hr
      · exact ⟨_, List.mem_cons_self .., .cons hnext henv hl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons hnext henv hr⟩
  | tt | ff | atom _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ => simp at hred

/-- **`openExistsAction`, extending the valuation**: the witness of `∃ #i. A @ #i` at the new
slot. -/
theorem openExistsAction_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {phi : NNFFormula Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkOpenExistsAction next ctx phi = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkOpenExistsAction] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula phi ∈ ctx := by simpa using hm
  cases phi with
  | exT bound body =>
      cases body with
      | atom polarity atom =>
          cases polarity with
          | false => simp at hred
          | true =>
              cases atom with
              | action A bodySlot =>
                  simp only at hred
                  split_ifs at hred with hslot
                  simp only [Option.some.injEq] at hred
                  subst hred
                  subst bodySlot
                  obtain ⟨k, hk⟩ : ∃ k, dt.actionAtIdx (A.evalT registry.theory tv) k := by
                    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                      TimeValuation.set] using henv _ hm'
                  refine ⟨_, List.mem_singleton_self _,
                    .cons_agree hnext henv (fun _ _ => rfl) (set_next_agree next iv k) ?_⟩
                  simpa [Constraint.observed, Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT, TimeValuation.set] using hk
              | tLt _ _ | tEq _ _ | mEq _ _ => simp at hred
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp at hred
  | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ => simp at hred

/-- **`openExistsFormula`, extending the valuation**: the witness of `∃ #i. ψ` at the new slot;
the atoms of a conjunction one by one, any other body whole. -/
theorem openExistsFormula_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {phi : NNFFormula Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkOpenExistsFormula next ctx phi = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkOpenExistsFormula] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula phi ∈ ctx := by simpa using hm
  cases phi with
  | exT bound body =>
    have hred' : (match conjSignedAtoms body with
        | some atoms =>
            some [next.case (atoms.map (fun sa =>
              Constraint.formula (.atom sa.1
                (sa.2.renameSlot bound ⟨next.slot⟩)))) ctx]
        | none => openExistsGeneral next ctx bound body) = some cases := hred
    cases hatoms : conjSignedAtoms body with
    | none =>
      rw [hatoms] at hred'
      exact openExistsGeneral_extends registry hm' hnext hred' henv
    | some atoms =>
      rw [hatoms] at hred'
      simp only [Option.some.injEq] at hred'
      subst hred'
      obtain ⟨k, hk⟩ : ∃ k, body.evalT registry.theory dt tv (iv.set bound k) := henv _ hm'
      refine ⟨_, List.mem_singleton_self _,
        .append_agree hnext henv (fun _ _ => rfl) (set_next_agree next iv k) fun c hc => ?_⟩
      obtain ⟨⟨b, a⟩, hsamem, rfl⟩ := List.mem_map.mp hc
      have hbase := conjSignedAtoms_sound registry.theory hatoms hk _ hsamem
      have hdst :
          iv.set ⟨next.slot⟩ k ⟨next.slot⟩ = TimeValuation.set iv bound k bound := by
        simp [TimeValuation.set]
      have hagree : ∀ s ∈ a.toTrace.timeMetas, s ≠ bound →
          iv.set ⟨next.slot⟩ k s = TimeValuation.set iv bound k s := by
        intro s hs hsb
        have hlt : s.val < next.slot := by
          apply hnext.slot_lt hm'
          show s ∈ (NNFFormula.exT bound body).timeMetas
          simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using
            conjSignedAtoms_timeMetas hatoms _ hsamem s hs
        rw [set_next_agree next iv k s hlt]
        simp [TimeValuation.set, hsb]
      have hEq := FormulaAtom.renameSlot_evalT registry.theory (dt := dt) (tv := tv) a hdst hagree
      show (NNFFormula.atom b (a.renameSlot bound ⟨next.slot⟩)).evalT
        registry.theory dt tv (iv.set ⟨next.slot⟩ k)
      cases b
      · simp only [NNFFormula.evalT, hEq]
        exact hbase
      · simp only [NNFFormula.evalT, hEq]
        exact hbase
  | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ => simp at hred

/-- **`openExistsMsg`, extending the valuation**: the witness of `∃ x. ψ` at the new
metavariable. -/
theorem openExistsMsg_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {φ : NNFFormula Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkOpenExistsMsg next ctx φ = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkOpenExistsMsg] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula φ ∈ ctx := by simpa using hm
  cases φ with
  | exM s x body =>
      simp only at hred
      split_ifs at hred with hcap
      simp only [Option.some.injEq] at hred
      subst hred
      obtain ⟨t, hs, hbody⟩ : ∃ t, s.ok (registry.theory.normTerm t) ∧
          body.evalT registry.theory dt
            (TermValuation.set tv x (registry.theory.normTerm t)) iv := henv _ hm'
      set k : TermMetaId := ⟨next.term⟩ with hkdef
      set v := registry.theory.normTerm t with hvdef
      have hk : ∀ c ∈ ctx, ∀ y ∈ c.termMetas, y ≠ k := by
        intro c hc y hy hyk
        have := hnext.term_lt hc hy
        rw [hyk] at this
        exact Nat.lt_irrefl _ this
      have hagree : ∀ m : TermMetaId, m.val < next.term →
          TermValuation.set tv k v m = tv m := by
        intro m hm
        have hmk : m ≠ k := fun h => by
          rw [h] at hm
          exact Nat.lt_irrefl _ hm
        simp [TermValuation.set, hmk]
      refine ⟨_, List.mem_singleton_self _,
        .append_agree hnext henv hagree (fun _ _ => rfl) fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · show (body.subst (openMsgSubst x k) id).evalT registry.theory dt
          (TermValuation.set tv k v) iv
        rw [NNFFormula.evalT_subst _ _ body _ _ _ _ hcap]
        rw [NNFFormula.evalT_normalizeTv] at hbody
        refine (NNFFormula.evalT_congr_free _ dt body ?_ (fun _ _ => rfl)).mpr hbody
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simp [openMsgSubst, TermValuation.set]
        · have hfree : y ∈ (NNFFormula.exM s x body).freeTermMetas := by
            simp [NNFFormula.freeTermMetas, hy, hyx]
          have hyk := hk _ hm' y (NNFFormula.mem_termMetas_of_free _ hfree)
          simp [openMsgSubst, TermValuation.set, hyx, hyk]
      · cases s with
        | msg => simp [sortConditions] at hc
        | fresh =>
            simp only [sortConditions, List.mem_singleton] at hc
            subst hc
            simpa [Constraint.holds, GTermCondition.evalT, TermValuation.set, hvdef,
              GTheory.normTerm_idempotent, VarSort.ok] using hs
        | pub =>
            simp only [sortConditions, List.mem_singleton] at hc
            subst hc
            simpa [Constraint.holds, GTermCondition.evalT, TermValuation.set, hvdef,
              GTheory.normTerm_idempotent, VarSort.ok] using hs
  | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | allT _ _ | exT _ _ =>
      simp at hred

/-- **`stepActionEq`, extending the valuation**: two observed actions at one step of a rule with
one action pattern for both are one action, whose argument equations hold. -/
theorem stepActionEq_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {next : Supply} {ctx : Ctx Sig} {A₁ A₂ : GActionPattern Sig}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkStepActionEqReduction registry next ctx A₁ A₂ = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkStepActionEqReduction] at hred
  cases hhd₁ : (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A₁ then some slot else none
      | _ => none).head? with
  | none => erw [hhd₁] at hred; simp at hred
  | some s =>
    erw [hhd₁] at hred
    cases hhd₂ : (ctx.expand.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) => if A' = A₂ then some slot else none
        | _ => none).head? with
    | none => erw [hhd₂] at hred; simp at hred
    | some t =>
      erw [hhd₂] at hred
      by_cases heqc : (decide (s = t)
          || ctx.contains (.formula (.atom true (.tEq s t)))
          || ctx.contains (.formula (.atom true (.tEq t s)))) = true
      · simp only [ite_eq_left heqc] at hred
        cases hhdr : (ctx.expand.filterMap fun c => match c with
            | .ruleAt r u => if u = s ∨ u = t then some (r, u) else none
            | _ => none).head? with
        | none => erw [hhdr] at hred; simp at hred
        | some ru =>
          obtain ⟨r, u⟩ := ru
          erw [hhdr] at hred
          by_cases huniq : uniqueEmitterPair registry r A₁ A₂ = true
          · simp only [ite_eq_left huniq] at hred
            cases heqs : actionArgEquations A₁ A₂ with
            | none => rw [heqs] at hred; simp at hred
            | some equations =>
              rw [heqs] at hred
              simp only [Option.some.injEq] at hred
              subst hred
              have hobs₁ : dt.actionAtIdx (A₁.evalT registry.theory tv) (iv s) :=
                hview _ (observed_slot_mem hhd₁)
              have hobs₂ : dt.actionAtIdx (A₂.evalT registry.theory tv) (iv t) :=
                hview _ (observed_slot_mem hhd₂)
              have hst : iv s = iv t := by
                simp only [Bool.or_eq_true] at heqc
                rcases heqc with (h | h) | h
                · rw [of_decide_eq_true h]
                · have hmem := henv _ (by
                    simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
                  simpa [Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT] using hmem
                · have hmem := henv _ (by
                    simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
                  exact (by simpa [Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT] using hmem : iv t = iv s).symm
              obtain ⟨hrmem, hu⟩ := ruleAt_pair_mem hhdr
              obtain ⟨hulen, hurule⟩ := hview _ hrmem
              obtain ⟨hlen₁, hmemL₁raw⟩ := hobs₁
              have htheory₁ := registry.step_theory htr hlen₁
              have hmemL₁ : A₁.evalT registry.theory tv ∈ (dt[iv s]'hlen₁).label := by
                simpa [GActionPattern.evalT, htheory₁,
                  registry.theory.normAction_idempotent] using hmemL₁raw
              have hidx : iv s = iv u := by
                rcases hu with rfl | rfl
                · rfl
                · exact hst
              have hrules : (dt[iv s]'hlen₁).lawfulRule = r := by
                rw [step_eq_of_idx_eq dt hlen₁ hulen hidx]
                exact hurule
              have hmemL₂ : A₂.evalT registry.theory tv ∈ (dt[iv s]'hlen₁).label := by
                obtain ⟨hlen₂, hm₂raw⟩ := hobs₂
                have htheory₂ := registry.step_theory htr hlen₂
                have hm₂ : A₂.evalT registry.theory tv ∈ (dt[iv t]'hlen₂).label := by
                  simpa [GActionPattern.evalT, htheory₂,
                    registry.theory.normAction_idempotent] using hm₂raw
                rw [step_eq_of_idx_eq dt hlen₁ hlen₂ hst]
                exact hm₂
              rw [GStep.mem_label] at hmemL₁ hmemL₂
              obtain ⟨ap₁, hap₁, he₁⟩ := hmemL₁
              obtain ⟨ap₂, hap₂, he₂⟩ := hmemL₂
              have he₁' : ap₁.evalT registry.theory (dt[iv s]'hlen₁).valuation =
                  A₁.evalT registry.theory tv := by
                simpa [htheory₁] using he₁
              have he₂' : ap₂.evalT registry.theory (dt[iv s]'hlen₁).valuation =
                  A₂.evalT registry.theory tv := by
                simpa [htheory₁] using he₂
              have hcl₁ : registry.theory.clashAction ap₁ A₁ = false := by
                by_contra hcl
                simp only [Bool.not_eq_false] at hcl
                exact registry.theory.clashAction_sound hcl _ tv he₁'
              have hcl₂ : registry.theory.clashAction ap₂ A₂ = false := by
                by_contra hcl
                simp only [Bool.not_eq_false] at hcl
                exact registry.theory.clashAction_sound hcl _ tv he₂'
              simp only [uniqueEmitterPair, Bool.and_eq_true, decide_eq_true_eq] at huniq
              obtain ⟨hle, hfeq⟩ := huniq
              have hm₁ : ap₁ ∈ r.rule.actions.filter
                  (fun ap => !registry.theory.clashAction ap A₁) :=
                List.mem_filter.mpr ⟨hrules ▸ hap₁, by simp [hcl₁]⟩
              have hm₂ : ap₂ ∈ r.rule.actions.filter
                  (fun ap => !registry.theory.clashAction ap A₁) := by
                rw [hfeq]
                exact List.mem_filter.mpr ⟨hrules ▸ hap₂, by simp [hcl₂]⟩
              have hap : ap₁ = ap₂ := eq_of_mem_length_le_one hle hm₁ hm₂
              have hAeq : A₁.evalT registry.theory tv = A₂.evalT registry.theory tv := by
                rw [← he₁', ← he₂', hap]
              refine ⟨_, List.mem_singleton.mpr rfl, .append hnext henv fun c hc => ?_⟩
              obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
              simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
                FormulaAtom.evalT]
              exact actionArgEquations_soundT registry.theory heqs hAeq e hemem
          · simp only [ite_eq_right huniq] at hred
            exact absurd hred (by simp)
      · simp only [ite_eq_right heqc] at hred
        exact absurd hred (by simp)

/-- **`rewriteObserved`, extending the valuation**: an observed action with `src` replaced by
`dst`, for a context equation between them, is the same action. -/
theorem rewriteObserved_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkRewriteObservedReduction next ctx A src dst = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkRewriteObservedReduction] at hred
  cases hhd : (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
      | _ => none).head? with
  | none => erw [hhd] at hred; simp at hred
  | some slot =>
    erw [hhd] at hred
    by_cases hcond : (ctx.contains (Constraint.eqTerm src dst)
        || ctx.contains (Constraint.eqTerm dst src)) = true
    · simp only [ite_eq_left hcond, Option.some.injEq] at hred
      subst hred
      have hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
        hview _ (observed_slot_mem hhd)
      have heq := eqTerm_mem_sound registry henv hcond
      refine ⟨_, List.mem_singleton.mpr rfl, .cons hnext henv ?_⟩
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      rw [GActionPattern.evalT_replaceP registry.theory heq A]
      exact hobs
    · simp only [ite_eq_right hcond] at hred
      exact absurd hred (by simp)

/-- **`rewriteFact`, extending the valuation**: a reachable fact with `src` replaced by `dst`, for
a context equation between them, is the same fact. -/
theorem rewriteFact_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkRewriteFactReduction next ctx F src dst = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkRewriteFactReduction] at hred
  cases hhd : consumedSlot? F ctx.expand with
  | none => rw [hhd] at hred; simp at hred
  | some slot =>
    rw [hhd] at hred
    by_cases hcond : (ctx.contains (Constraint.eqTerm src dst)
        || ctx.contains (Constraint.eqTerm dst src)) = true
    · simp only [ite_eq_left hcond, Option.some.injEq] at hred
      subst hred
      obtain ⟨state, hsteps, hmem⟩ := hview _ (consumedSlot?_mem hhd)
      have heq := eqTerm_mem_sound registry henv hcond
      refine ⟨_, List.mem_singleton.mpr rfl, .cons hnext henv ⟨state, hsteps, ?_⟩⟩
      rw [GFactPattern.evalT_replaceP registry.theory heq F]
      exact hmem
    · simp only [ite_eq_right hcond] at hred
      exact absurd hred (by simp)

/-- **`freshUnique`, extending the valuation**: two steps that consume one fresh name are one
(`fresh_consumed_unique`). -/
theorem freshUnique_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {next : Supply} {ctx : Ctx Sig} {nPat : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkFreshUniqueReduction registry next ctx nPat = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkFreshUniqueReduction] at hred
  by_cases hwfB : RegistryEvidence.frFromFresh (registry := registry) = true
  · rw [ite_eq_left hwfB] at hred
    -- the slots with `frPremise n' ·` for an `n'` naming the same nonce as `nPat`
    have hfslots : ∀ u, u ∈ (ctx.expand.filterMap fun c => match c with
        | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
        | _ => none) → Constraint.holds registry dt tv iv π (.frPremise nPat u) := by
      intro u hu
      rw [List.mem_filterMap] at hu
      obtain ⟨c0, hc0mem, hc0eq⟩ := hu
      cases c0 with
      | frPremise n' s' =>
        by_cases hn : sameNonce registry ctx nPat n' = true
        · simp only [hn, ite_true, Option.some.injEq] at hc0eq
          subst hc0eq
          obtain ⟨hl, hm⟩ := hview _ hc0mem
          refine ⟨hl, ?_⟩
          have hval := sameNonce_sound registry henv hn
          simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
            GFactPattern.eval, hval] using hm
        · simp only [hn] at hc0eq; exact absurd hc0eq (by simp)
      | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
      | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _
      | irreducible _ => simp at hc0eq
    -- the pruned pair list is nonempty, and every pair's slots consume `Fr nPat`
    by_cases hne : ((slotPairs (ctx.expand.filterMap fun c => match c with
        | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
        | _ => none)).filter (fun p => p.1 != p.2)).isEmpty = true
    · erw [ite_eq_left hne] at hred; exact absurd hred (by simp)
    · erw [ite_eq_right hne] at hred
      simp only [Option.some.injEq] at hred
      subst hred
      refine ⟨_, List.mem_singleton.mpr rfl, .append hnext henv fun c hc => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      have hpp := slotPairs_mem (List.mem_of_mem_filter hp)
      obtain ⟨hsl, hsmem'⟩ := hfslots p.1 hpp.1
      obtain ⟨htl, htmem'⟩ := hfslots p.2 hpp.2
      have hsmem : GFact.Fr (registry.theory.normTerm (nPat.eval tv)) ∈
          filterLinear (dt[iv p.1]'hsl).premise := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFact.mapTerms, GFactPattern.eval] using hsmem'
      have htmem : GFact.Fr (registry.theory.normTerm (nPat.eval tv)) ∈
          filterLinear (dt[iv p.2]'htl).premise := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFact.mapTerms, GFactPattern.eval] using htmem'
      have heq : iv p.1 = iv p.2 :=
        fresh_consumed_unique (RegistryEvidence.frFromFresh_sound hwfB) htr hfu hsl htl
          hsmem htmem
      by_cases hst : p.1.val ≤ p.2.val
      · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT] using heq
      · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT] using heq.symm
  · simp only [Bool.not_eq_true] at hwfB
    rw [ite_eq_right (by simp [hwfB])] at hred; simp at hred

/-- The slots the `observed A ·` scan of the expansion lists are observations of `A`. -/
private theorem observed_scan_mem {ctx : Ctx Sig} {A : GActionPattern Sig} {u : TimeMetaId}
    (hu : u ∈ (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
      | _ => none)) :
    Constraint.observed A u ∈ ctx.expand := by
  rw [List.mem_filterMap] at hu
  obtain ⟨c0, hc0mem, hc0eq⟩ := hu
  cases c0 with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _
  | irreducible _ => simp at hc0eq
  | formula phi =>
    cases phi with
    | atom pol a =>
      cases pol with
      | false => simp at hc0eq
      | true =>
        cases a with
        | tLt _ _ | tEq _ _ | mEq _ _ => simp at hc0eq
        | action A' s' =>
          by_cases hA : A' = A
          · subst hA
            simp only [ite_true, Option.some.injEq] at hc0eq
            subst hc0eq
            exact hc0mem
          · simp only [ite_eq_right hA] at hc0eq
            exact absurd hc0eq (by simp)
    | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ => simp at hc0eq

/-- **`chainUnique`, extending the valuation**: two observations of `A` consuming the top of a
certified linear lineage from one fresh name are one step (`chainCollisionCS_sound`). -/
theorem chainUnique_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {next : Supply} {ctx : Ctx Sig} {A : GActionPattern Sig} {nPat : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkChainUniqueReduction registry next ctx A nPat chain off = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkChainUniqueReduction] at hred
  by_cases hgate : (RegistryEvidence.frFromFresh (registry := registry)
      && decide (metaCeil A.metas ≤ off)
      && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
      && chainLinks registry nPat chain
      && actionConsumesFactCheckCS registry A (chainTop nPat chain) off) = true
  · rw [ite_eq_left hgate] at hred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    obtain ⟨⟨⟨⟨hwfB, hoffA⟩, hnoff⟩, hlinks⟩, hca⟩ := hgate
    split at hred
    · next s rest hfl =>
      split at hred
      · simp at hred
      · next t hht =>
        simp only [Option.some.injEq] at hred
        subst hred
        have htin : t ∈ rest.filter (· ≠ s) := List.mem_of_mem_head? hht
        have hs : s ∈ s :: rest := List.mem_cons_self
        have ht : t ∈ s :: rest := List.mem_cons_of_mem _ (List.mem_of_mem_filter htin)
        rw [← hfl] at hs ht
        have hoaT : dt.actionAtIdx (A.evalT registry.theory tv) (iv s) :=
          hview _ (observed_scan_mem hs)
        have hobT : dt.actionAtIdx (A.evalT registry.theory tv) (iv t) :=
          hview _ (observed_scan_mem ht)
        have heq : iv s = iv t :=
          chainCollisionCS_sound registry (RegistryEvidence.frFromFresh_sound hwfB)
            hoffA hoffA hnoff hlinks hca hca htr hfu tv hoaT hobT
        refine ⟨_, List.mem_singleton.mpr rfl, .cons hnext henv ?_⟩
        by_cases hst : s.val ≤ t.val
        · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
            FormulaAtom.evalT] using heq
        · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
            FormulaAtom.evalT] using heq.symm
    · simp at hred
  · rw [ite_eq_right hgate] at hred
    exact absurd hred (by simp)

/-! ## Every reduction -/

/-- **Reduction soundness in the extending form**, on a valid trace: if `checkReductionFrom`
accepts a reduction in a context that its supply bounds, and that holds under `tv`, `iv` with a
provider assignment of the trace, one of its cases is in the extending form (`CaseExtends`): its
supply is at least the context's and bounds it, and it holds under valuations that agree with
`tv`, `iv` below the context's supply.  For every reduction but `producer` and `producerAt`, whose
cases may be read from a source refinement (`checkReductionFrom_caseExtendsOn`). -/
theorem checkReductionFrom_caseExtends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFrom registry refs next ctx r = some cases)
    (hprod : ∀ F, r ≠ .producer F) (hprodAt : ∀ F slot, r ≠ .producerAt F slot)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  -- what the reductions read: the context's expansion, which holds under the valuations too
  have hview : ∀ c ∈ ctx.expand, c.holds registry dt tv iv π := Ctx.expand_holds htr henv
  cases r with
  | producer F => exact absurd rfl (hprod F)
  | producerAt F slot => exact absurd rfl (hprodAt F slot)
  | consumes A L off => exact consumes_extends registry htr hnext hred henv hview
  | actionOrigin A => exact actionOrigin_extends registry htr hπ hnext hred henv hview
  | freshUnique nPat => exact freshUnique_extends registry htr hfu hnext hred henv hview
  | openExistsAction phi => exact openExistsAction_extends registry hnext hred henv
  | decomposeFormula phi => exact decomposeFormula_extends registry hnext hred henv
  | stepActionEq A₁ A₂ => exact stepActionEq_extends registry htr hnext hred henv hview
  | rewriteObserved A src dst => exact rewriteObserved_extends registry hnext hred henv hview
  | rewriteFact F src dst => exact rewriteFact_extends registry hnext hred henv hview
  | decomposeTermEq lhs rhs => exact decomposeTermEq_extends registry hnext hred henv
  | openExistsFormula phi => exact openExistsFormula_extends registry hnext hred henv
  | chainUnique A nPat chain off =>
      exact chainUnique_extends registry htr hfu hnext hred henv hview
  | actionOriginAt A slot => exact actionOriginAt_extends registry htr hπ hnext hred henv hview
  | splitEq a b => exact splitEq_extends registry hnext hred henv hview
  | consumerCollide nPat chain off =>
      exact consumerCollide_extends registry htr hfu hnext hred henv hview
  | splitAtoms l r => exact splitAtoms_extends registry hnext hred henv hview
  | conclusionEq F G s t => exact conclusionEq_extends registry htr hnext hred henv hview
  | instantiate φ σ ρ => exact instantiate_extends registry htr hπ hnext hred henv
  | openExistsMsg φ => exact openExistsMsg_extends registry hnext hred henv
  | kuLog t s => exact kuLog_extends registry htr hnext hred henv
  | kuFact t j => exact kuFact_extends registry htr hnext hred henv
  | inLog t s => exact inLog_extends registry htr hnext hred henv
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ =>
      simp [checkReductionFrom] at hred
  | instanceEq s t => exact instanceEq_extends registry htr hnext hred henv hview
  | splitNotBefore i j => exact splitNotBefore_extends registry hnext hred henv
  | kdSource u s => exact kdSource_caseExtends registry htr hnext hred henv
  | kdChainStep t c u s => exact kdChainStep_caseExtends registry htr hπ hnext hred henv
  | chainStep s k t l => exact chainStep_caseExtends registry htr hπ hnext hred henv
  | nodeEq s t => exact nodeEq_extends registry hnext hred henv
  | solvePremise t l => exact solvePremise_extends registry htr hπ hnext hred henv
  | edgeUnique e₁ e₂ => exact edgeUnique_extends registry hnext hred hπ henv
  | solveAction s A => exact solveAction_extends registry htr hπ hnext hred henv hview
  | variants l r => exact variants_extends registry hnext hred henv
  | irreducibleEq l r p q => exact irreducibleEq_extends registry hnext hred henv
  | substitute x t => exact substitute_extends registry hnext hred henv
  | solveFor l r x t => exact solveFor_extends registry hnext hred henv
  | defVariants x t => exact defVariants_extends registry hnext hred henv
  | sortVariants c => exact sortVariants_extends registry hnext hred henv
  | normalize p q => exact normalize_extends registry hnext hred henv

/-- **Reduction soundness in the extending form, for every reduction**, on a valid trace `NR`
keeps: `checkReductionFrom_caseExtends`, with the two reductions it leaves.  `producer` and
`producerAt` read the sources' certificates, over the traces `NR` keeps, and in the extending
form too (`hext`), and `hn`. -/
theorem checkReductionFrom_caseExtendsOn (registry : GRuleRegistry Sig)
    [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFrom registry refs next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  cases r with
  | producer F => exact producer_extendsOn registry refs hrefs hext htr hfu hn hπ hnext hred henv
  | producerAt F slot =>
      exact producerAt_extendsOn registry refs hrefs hext htr hfu hn hπ hnext hred henv
  | _ => exact checkReductionFrom_caseExtends registry refs htr hfu hπ hnext hred nofun nofun henv

/-- **Reduction soundness from a supply, on a valid trace `NR` keeps**, for sources certified
over the traces `NR` keeps: a realized context that its supply bounds has a realized case that
its supply bounds.  It has a case in the extending form (`checkReductionFrom_caseExtends`), but
for `producer` and `producerAt`, whose cases may be read from a refinement: its certificate, over
the traces `NR` keeps (with `hn`), says that a case is realized, by some valuation, and every
case of theirs adds to the context (`producerCases_bounds`). -/
theorem checkReductionFrom_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFrom registry refs next ctx r = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  cases r with
  | producer F =>
      exact checkProducerReduction_soundOn registry refs hrefs htr hfu hn hnext hred tv iv hπ henv
  | producerAt F slot =>
      exact checkProducerAtReduction_soundOn registry refs hrefs htr hfu hn hnext hred tv iv hπ
        henv
  | _ =>
      obtain ⟨c, hmem, h⟩ :=
        checkReductionFrom_caseExtends registry refs htr hfu hπ hnext hred nofun nofun henv
      exact ⟨c, hmem, h.bounds_realized hπ⟩

/-- **Reduction soundness on a valid trace `NR` keeps**, for sources certified over the traces
`NR` keeps: a realized context has a realized case (`checkReductionFrom_soundOn`, from the
context's ceilings). -/
theorem checkReduction_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReduction_eq_some hred
  realized_caseCtxs hctxs
    ((checkReductionFrom_soundOn registry refs hrefs htr hfu hn (Supply.ofCtx_bounds ctx) hred
      hreal).imp fun _ h => ⟨h.1, h.2.2⟩)

/-- **Reduction soundness over every trace**, for sources certified over every trace:
`checkReduction_soundOn` for the predicate that keeps every trace. -/
theorem checkReduction_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  checkReduction_soundOn registry refs (NR := fun _ => True)
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) htr hfu trivial ctx r ctxs hred hreal

end Tamalean.Core.Refutation.Checker
