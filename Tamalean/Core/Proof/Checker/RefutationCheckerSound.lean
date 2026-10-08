import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Core.Proof.Checker.NodeEqSound
import Tamalean.Core.Proof.Constraints.ClashCloserSound
import Tamalean.Core.Proof.Constraints.TimeGuardSound
import Tamalean.Core.Proof.Constraints.SlotClassesSound
import Tamalean.Core.Proof.Constraints.OccursCheckSound
import Tamalean.Core.Proof.Constraints.AtomPartitionSound
import Tamalean.Core.Normalized.FormulaInstSound
import Tamalean.Core.Proof.Checker.InstantiateSound
import Tamalean.Core.Proof.Invariants.KuLogSound
import Tamalean.Core.Proof.Checker.KdChainsSound
import Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Uniqueness.LinearCollisionSound
import Tamalean.Core.Normalized.TraceFormula
import Tamalean.Core.Normalized.ConstructorLaws

/-!
# The plan checker: the proofs

The soundness of every reduction and closer of the checker over every trace, and of the checker
itself (`checkPlan_sound`).
The code they are about is in `RefutationChecker.lean`.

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

namespace Constraint

theorem holds_normalizeTv (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (c : Constraint Sig) :
    c.holds registry dt tv iv ↔
      c.holds registry dt (fun id => registry.theory.normTerm (tv id)) iv := by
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
    {c c' : Constraint Sig} (hc : c.holds registry dt tv iv) (h : copyWith a b c = some c') :
    c'.holds registry dt tv iv := by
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
      | kdChain _ _ _ _ | node _ _ =>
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
    {c c' : Constraint Sig} (hc : c.holds registry dt tv iv) (h : copyAssigned A c = some c') :
    c'.holds registry dt tv iv := by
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
      | kdChain _ _ _ _ | node _ _ =>
      simp [copyAssigned] at h

/-! ## The sharp-branch gates

A branch that projects the matcher's bindings into the rule body — instead of freshening
every rule parameter and carrying per-argument equations — is sound as soon as evaluation
and *normalized* evaluation agree on the two patterns involved.  That does not need the
normalizer to be the identity everywhere; it needs

* the carrier to be the identity on **destructor-free** terms (`constructorStructural`);
* the registry to be **variable-originating and constructor-only** (`groundedB`), so a step's
  normalized valuation is destructor-free at every meta a conclusion or an action can mention; and
* the **query** to be constructor-built, so its occurrence in the trace pins its own
  metavariables to destructor-free normal forms;

**or**, pattern-locally (`CertCheck`'s third disjunct — the route the anchored `KD` source
takes with `DerivedSources.anchoredGateAlong`): the query and the registry patterns with
its head are built from symbols the carrier is argument-wise at, with normal-form concrete
subterms (`argwiseNormal`).  On a carrier that genuinely normalizes
(`constructorStructural = false`) the first two disjuncts refuse *every* query; the third
admits `Gen(?0, ?1)`, `K(?1)`, `!Exp(?6, ?3)` — every pattern that mentions no symbol the
carrier normalizes at — already at the default `argwise`, the carrier's own, which is where
the reduction checker evaluates the gates and whose law is the theory's `argwise_sound`
field (`GTheory.argwiseFuncs_self`).

Everything the soundness proofs need is *derived* from the gate being `true`; the one
hypothesis a theorem below grows is the carrier law at the chosen `argwise`, trivial at
the default. -/

theorem sharpActionGate_cases {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (h : sharpActionGate registry A argwise = true) :
      (registry.theory.ConstructorStructural ∧ registry.Grounded ∧ A.constructorOnly = true) ∨
      (A.argwiseNormal registry.theory.normTerm argwise = true
        ∧ registry.actionsArgwiseNormal argwise A = true) := by
  rw [sharpActionGate, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨⟨hcs, hgr⟩, hA⟩ | h
  · exact Or.inl ⟨registry.theory.constructorStructural_spec hcs,
      GRuleRegistry.grounded_of_groundedB hgr, hA⟩
  · exact Or.inr h

theorem sharpFactGate_cases {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {argwise : Sig.FunSym → Bool} (h : sharpFactGate registry F argwise = true) :
      (registry.theory.ConstructorStructural ∧ registry.Grounded ∧ F.constructorOnly = true) ∨
      (F.argwiseNormal registry.theory.normTerm argwise = true
        ∧ registry.conclusionsArgwiseNormal argwise F = true) := by
  rw [sharpFactGate, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨⟨hcs, hgr⟩, hF⟩ | h
  · exact Or.inl ⟨registry.theory.constructorStructural_spec hcs,
      GRuleRegistry.grounded_of_groundedB hgr, hF⟩
  · exact Or.inr h

/-- **Query side.**  Under the gate, an action query that actually occurs in the trace
evaluates without normalization at the normalized valuation.  The `_along` forms take
the carrier law at an arbitrary `argwise`; the plain forms are their instances at the
carrier's own `argwise`, where the law is its `argwise_sound` field
(`GTheory.argwiseFuncs_self`). -/
theorem sharpActionGate_query_along {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : sharpActionGate registry A argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (tv : Sig.TermValuation) {i : Nat}
    (hobs : dt.actionAtIdx (A.evalT registry.theory tv) i) :
    A.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = A.eval (fun m => registry.theory.normTerm (tv m)) := by
  rcases sharpActionGate_cases hgate with ⟨hstr, hgr, hA⟩ | ⟨hA, _⟩
  · refine GActionPattern.evalT_eq_eval_normTv _ hstr A hA tv ?_
    obtain ⟨hi, hmem⟩ := hobs
    obtain ⟨final, hsteps⟩ := htr
    exact trace_destructorFree_of_structural hstr hgr hsteps dt[i] (List.getElem_mem hi) _ hmem
  · exact GActionPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun A hA tv

theorem sharpActionGate_query {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    (hgate : sharpActionGate registry A = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (tv : Sig.TermValuation) {i : Nat}
    (hobs : dt.actionAtIdx (A.evalT registry.theory tv) i) :
    A.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = A.eval (fun m => registry.theory.normTerm (tv m)) :=
  sharpActionGate_query_along registry.theory.argwiseFuncs_self hgate htr tv hobs

/-- **Query side, facts.**  Under the gate, a fact query available in a reachable state
evaluates without normalization at the normalized valuation. -/
theorem sharpFactGate_query_along {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : sharpFactGate registry F argwise = true)
    {s : GState Sig} {tr : GDetailedTrace Sig}
    (hsteps : GSteps registry initialState tr s)
    (tv : Sig.TermValuation) (hmem : F.evalT registry.theory tv ∈ s) :
    F.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = F.eval (fun m => registry.theory.normTerm (tv m)) := by
  rcases sharpFactGate_cases hgate with ⟨hstr, hgr, hF⟩ | ⟨hF, _⟩
  · exact GFactPattern.evalT_eq_eval_normTv _ hstr F hF tv
      (reachable_destructorFree_of_structural hstr hgr hsteps _ hmem)
  · exact GFactPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun F hF tv

theorem sharpFactGate_query {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (hgate : sharpFactGate registry F = true)
    {s : GState Sig} {tr : GDetailedTrace Sig}
    (hsteps : GSteps registry initialState tr s)
    (tv : Sig.TermValuation) (hmem : F.evalT registry.theory tv ∈ s) :
    F.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = F.eval (fun m => registry.theory.normTerm (tv m)) :=
  sharpFactGate_query_along registry.theory.argwiseFuncs_self hgate hsteps tv hmem

/-- **Source side.**  Under the gate, an emitting step's action pattern — one with the
query's head, as the emitter of an observed instance always is
(`GActionPattern.sameHead_of_evalT_eq`) — evaluates without normalization at the step's
normalized valuation. -/
theorem sharpActionGate_source_along {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : sharpActionGate registry A argwise = true) {ra : GStep Sig}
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
  rcases sharpActionGate_cases hgate with ⟨hstr, hgr, _⟩ | ⟨_, hreg⟩
  · exact GStep.action_evalT_eq_eval_norm hstr (hgr.rule hmem) (hgr.ruleConstructorOnly hmem)
      htheory hside (fun f hf t ht =>
        reachable_destructorFree_of_structural hstr hgr hpre f (hprem f hf) t ht) hap
  · exact GActionPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun ap
      (GRuleRegistry.actionsArgwiseNormal_of_mem hreg hmem hap hhead) _

theorem sharpActionGate_source {registry : GRuleRegistry Sig} {A : GActionPattern Sig}
    (hgate : sharpActionGate registry A = true) {ra : GStep Sig}
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory)
    (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀)
    (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {ap : GActionPattern Sig} (hap : ap ∈ ra.lawfulRule.rule.actions)
    (hhead : ap.sameHead A = true) :
    ap.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = ap.eval (fun m => registry.theory.normTerm (ra.valuation m)) :=
  sharpActionGate_source_along registry.theory.argwiseFuncs_self hgate hmem htheory hside
    hpre hprem hap hhead

/-- **Source side, facts.**  Under the gate, a producing step's conclusion pattern — one
with the query's head — evaluates without normalization at the step's normalized
valuation. -/
theorem sharpFactGate_source_along {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : sharpFactGate registry F argwise = true) {ra : GStep Sig}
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
  rcases sharpFactGate_cases hgate with ⟨hstr, hgr, _⟩ | ⟨_, hreg⟩
  · exact GStep.conclusion_evalT_eq_eval_norm hstr (hgr.rule hmem) (hgr.ruleConstructorOnly hmem)
      htheory hside (fun f hf t ht =>
        reachable_destructorFree_of_structural hstr hgr hpre f (hprem f hf) t ht) hfp
  · exact GFactPattern.evalT_eq_eval_norm_of_argwiseNormal _ hfun fp
      (GRuleRegistry.conclusionsArgwiseNormal_of_mem hreg hmem hfp hhead) _

theorem sharpFactGate_source {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (hgate : sharpFactGate registry F = true) {ra : GStep Sig}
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
  sharpFactGate_source_along registry.theory.argwiseFuncs_self hgate hmem htheory hside
    hpre hprem hfp hhead

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The gates of `CertCheck` are the reduction checker's

`CertCheck` restates the gates and the checks they read because the originals are defined
downstream of it; these equalities pin each restatement to its original. -/

/-- The inlined origination check of `CertCheck` is the one the reduction gates use. -/
theorem GRuleRegistry.groundedCert_eq (registry : GRuleRegistry Sig) :
    registry.groundedCert = registry.groundedB := rfl

/-- The certificate checker's fact gate **is** the reduction checker's, at every
`argwise`. -/
theorem sharpFactGate_eq (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (argwise : Sig.FunSym → Bool) :
    certFactGate registry F argwise = Refutation.Checker.sharpFactGate registry F argwise := rfl

/-- The certificate checker's action gate **is** the reduction checker's, at every
`argwise`. -/
theorem certActionGate_eq (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    (argwise : Sig.FunSym → Bool) :
    certActionGate registry Q argwise = Refutation.Checker.sharpActionGate registry Q argwise := rfl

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

/-! ## The action→premise bridge for a normalizing carrier

`actionConsumesScan` (`ConsumeBridge`) is syntactic: the rule action's *stored*
(normalized) instance is compared with the query's *plain* instance.  The gated check
`actionConsumesFactCheckCS` licenses that by the conditional law — structural carrier,
variable-originating registry, constructor-built query — or by the pattern-local condition
along `argwise`, and the proofs below cash it in exactly as `actionOrigin_sound` does:
everything runs on the **normalized** valuations, which is all a carrier with collapse
rules pins (`GStep.normValuation_destructorFree`; `CollapseCounterexample` shows the raw
valuation genuinely fails).  The carrier law `hfun` is the one hypothesis the `_along`
forms take; the plain forms are their instances at the default `argwise`, the carrier's
own, where the law is its `argwise_sound` field (`GTheory.argwiseFuncs_self`) — those are
what the reduction checker's `consumes`/`freshUnique`/`chainUnique` arms consume.

These belong beside `actionConsumesScan` in `ConsumeBridge.lean` but cannot live
there: `sharpActionGate_source`/`_query` (just above) are downstream of that file. -/

open Tamalean.Core.Refutation.Checker in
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
  -- the certificate checker's action gate **is** the reduction checker's (`rfl`)
  replace hgate : sharpActionGate registry A argwise = true := hgate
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
    sharpActionGate_source_along hfun hgate hrule htheory hside hpre hprem hapmem
      (GActionPattern.sameHead_of_evalT_eq _ haevTn)
  have hqry : A.evalT registry.theory ntv = A.eval ntv :=
    sharpActionGate_query_along hfun hgate htr qv hobs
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
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {nPat n' : Sig.GTermPattern}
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
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hcR

/-- **Soundness of an instantiation**: a realized context realizes the residual. -/
theorem checkInstantiateReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (φ : NNFFormula Sig) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (ctxs : List (Ctx Sig)) (hred : checkInstantiateReduction registry ctx φ σ ρ = some ctxs)
    (hreal : CtxRealized registry dt ctx) : ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkInstantiateReduction] at hred
  split_ifs at hred with hm
  have hφ : φ.evalT registry.theory dt tv iv := henv (.formula φ) (by simpa using hm)
  have hdefs := ctxDefs_sound registry henv
  split at hred
  · rename_i hres
    exact absurd (instantiateE_sound registry dt hres tv iv hdefs henv hφ)
      (by simp [NNFFormula.evalT])
  · rename_i ψ _ hres
    simp only [Option.some.injEq] at hred
    subst hred
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact instantiateE_sound registry dt hres tv iv hdefs henv hφ
    · exact henv c hc
  · simp at hred

/-- Normalized term-pattern evaluation is congruent under pointwise equality
modulo the selected theory. -/
private theorem termPatternEvalT_congr_termEq (T : GTheory Sig)
    {tv₁ tv₂ : Sig.TermValuation} (p : Sig.GTermPattern)
    (h : ∀ id ∈ p.metas, T.TermEq (tv₁ id) (tv₂ id)) :
    p.evalT T tv₁ = p.evalT T tv₂ :=
  normEval_congr T p h

/-- Action-level lifting of `termPatternEvalT_congr_termEq`. -/
private theorem actionPatternEvalT_congr_termEq (T : GTheory Sig)
    (A : GActionPattern Sig) {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ id ∈ A.metas, T.TermEq (tv₁ id) (tv₂ id)) :
    A.evalT T tv₁ = A.evalT T tv₂ := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.eval, GAction.mapTerms]
      congr 1
      exact termPatternEvalT_congr_termEq T p h
  | ProtoAction a args =>
      simp only [GActionPattern.eval, GAction.mapTerms, List.map_map]
      congr 1
      exact List.map_congr_left (l := args) (fun p hp =>
        termPatternEvalT_congr_termEq T p (fun id hid => h id (by
          simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
          exact ⟨p, hp, hid⟩)))

/-- A successful `allMActionMatches` supplies the ground message with which to
instantiate the universal formula. -/
private theorem allMActionMatches_sound (x : TermMetaId)
    (Aneg A : GActionPattern Sig) (h : allMActionMatches x Aneg A = true)
    (tv : Sig.TermValuation) :
    ∃ t, Aneg.eval (tv.set x t) = A.eval tv := by
  simp only [allMActionMatches, Bool.and_eq_true] at h
  obtain ⟨hmetas, hsome⟩ := h
  cases hm : matchActionPat Aneg A [] with
  | none => simp [hm] at hsome
  | some σ =>
      refine ⟨(σ.toSubst x).eval tv, ?_⟩
      have hpat : Aneg.subst σ.toSubst = A :=
        GActionPattern.matchActionPat_sound hm
      calc
        Aneg.eval (tv.set x ((σ.toSubst x).eval tv)) =
            Aneg.eval (fun id => (σ.toSubst id).eval tv) := by
          apply GActionPattern.eval_congr
          intro id hid
          have hidEq : id = x :=
            of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
          subst id
          simp [TermValuation.set]
        _ = (Aneg.subst σ.toSubst).eval tv :=
          (GActionPattern.eval_subst σ.toSubst Aneg tv).symm
        _ = A.eval tv := by rw [hpat]

/-- Theory-aware form of `allMActionMatches_sound`: formula quantifiers bind a
normal form, which denotes the same normalized action as the raw matcher
witness. -/
private theorem allMActionMatches_soundT (T : GTheory Sig) (x : TermMetaId)
    (Aneg A : GActionPattern Sig) (h : allMActionMatches x Aneg A = true)
    (tv : Sig.TermValuation) :
    ∃ t, Aneg.evalT T (tv.set x (T.normTerm t)) = A.evalT T tv := by
  have hparts := h
  simp only [allMActionMatches, Bool.and_eq_true] at hparts
  have hmetas : Aneg.metas.all (fun id => decide (id = x)) = true := hparts.1
  obtain ⟨t, heval⟩ := allMActionMatches_sound x Aneg A h tv
  refine ⟨t, ?_⟩
  calc
    Aneg.evalT T (tv.set x (T.normTerm t)) =
        Aneg.evalT T (tv.set x t) := by
      apply actionPatternEvalT_congr_termEq T Aneg
      intro id hid
      have hidEq : id = x :=
        of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
      subst id
      simp only [TermValuation.set]
      split
      · exact T.normTerm_idempotent t
      · contradiction
    _ = A.evalT T tv := congrArg T.normAction heval

/-- Soundness of the two universal-negative action shapes recognized above. -/
private theorem checkUniversalNegativeAction_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (A : GActionPattern Sig) (slot : TimeMetaId) (d : Constraint Sig)
    (hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot))
    (hd : d.holds registry dt tv iv)
    (hchk : checkUniversalNegativeAction A d = true) : False := by
  cases d with
  | frPremise _ _ => simp [checkUniversalNegativeAction] at hchk
  | factInState _ _ => simp [checkUniversalNegativeAction] at hchk
  | premiseAt _ _ => simp [checkUniversalNegativeAction] at hchk
  | termCondition _ => simp [checkUniversalNegativeAction] at hchk
  | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ =>
      simp [checkUniversalNegativeAction] at hchk
  | formula psi =>
      cases psi with
      | allT bound body =>
          cases body with
          | atom polarity atom =>
              cases polarity with
              | true => simp [checkUniversalNegativeAction] at hchk
              | false =>
                  cases atom with
                  | action Aneg bodySlot =>
                      simp only [checkUniversalNegativeAction,
                        decide_eq_true_eq] at hchk
                      obtain ⟨hA, hslot⟩ := hchk
                      subst Aneg
                      subst bodySlot
                      have hno : ∀ k, ¬ dt.actionAtIdx
                          (A.evalT registry.theory tv) k := by
                        simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                          TimeValuation.set] using hd
                      exact hno _ hobs
                  | tLt _ _ | tEq _ _ | mEq _ _ =>
                      simp [checkUniversalNegativeAction] at hchk
          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
              simp [checkUniversalNegativeAction] at hchk
      | allM sort x body =>
          cases sort with
          | fresh => simp [checkUniversalNegativeAction] at hchk
          | pub => simp [checkUniversalNegativeAction] at hchk
          | msg =>
              cases body with
              | allT bound inner =>
                  cases inner with
                  | atom polarity atom =>
                      cases polarity with
                      | true => simp [checkUniversalNegativeAction] at hchk
                      | false =>
                          cases atom with
                          | action Aneg bodySlot =>
                              simp only [checkUniversalNegativeAction,
                                Bool.and_eq_true, decide_eq_true_eq] at hchk
                              obtain ⟨hslot, hmatch⟩ := hchk
                              subst bodySlot
                              obtain ⟨t, heval⟩ :=
                                allMActionMatches_soundT registry.theory x Aneg A hmatch tv
                              have hno := hd t (by trivial) (iv slot)
                              have hno' :
                                  ¬ dt.actionAtIdx
                                    (Aneg.evalT registry.theory
                                      (tv.set x (registry.theory.normTerm t))) (iv slot) := by
                                simpa [NNFFormula.evalT, FormulaAtom.evalT,
                                  TimeValuation.set] using hno
                              apply hno'
                              rw [heval]
                              exact hobs
                          | tLt _ _ | tEq _ _ | mEq _ _ =>
                              simp [checkUniversalNegativeAction] at hchk
                  | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
                      simp [checkUniversalNegativeAction] at hchk
              | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | exT _ _ =>
                  simp [checkUniversalNegativeAction] at hchk
      | tt | ff | atom _ _ | and _ _ | or _ _ | exM _ _ _ | exT _ _ =>
          simp [checkUniversalNegativeAction] at hchk

private theorem isFunctionPattern_not_fresh (t : Sig.GTermPattern)
    (tv : Sig.TermValuation) (h : isFunctionPattern t = true) :
    ¬ (t.eval tv).IsFresh := by
  cases t <;> simp [isFunctionPattern, GTermPattern.eval, GTerm.IsFresh] at h ⊢

private theorem isFunctionPattern_norm_not_fresh (T : GTheory Sig) (hfs : T.FreshSafe)
    (t : Sig.GTermPattern) (tv : Sig.TermValuation)
    (h : isFunctionPattern t = true) :
    ¬ (T.normTerm (t.eval tv)).IsFresh := by
  cases t with
  | func f args =>
      simpa [GTermPattern.eval] using
        T.normFunc_not_fresh hfs f (args.map (GTermPattern.eval · tv))
  | metaVar _ | concrete _ => simp [isFunctionPattern] at h

private theorem isConstructorFunctionPattern_norm_not_fresh (T : GTheory Sig)
    (hcs : T.ConstructorStructural) (t : Sig.GTermPattern) (tv : Sig.TermValuation)
    (h : isConstructorFunctionPattern t = true) :
    ¬ (T.normTerm (t.eval tv)).IsFresh := by
  cases t with
  | func f args =>
      have hf : Sig.isDestructor f = false := by
        simpa [isConstructorFunctionPattern] using h
      rw [GTermPattern.eval_func, hcs.argwise f hf]
      simp [GTerm.IsFresh]
  | metaVar _ | concrete _ => simp [isConstructorFunctionPattern] at h

private theorem freshClashPattern_norm_not_fresh (T : GTheory Sig) {fs cs : Bool}
    (hfs : fs = true → T.FreshSafe) (hcs : cs = true → T.ConstructorStructural)
    (t : Sig.GTermPattern) (tv : Sig.TermValuation)
    (h : freshClashPattern fs cs t = true) :
    ¬ (T.normTerm (t.eval tv)).IsFresh := by
  rw [freshClashPattern, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨hgate, hfun⟩ := h
  rcases hgate with hf | ⟨hc, hhead⟩
  · exact isFunctionPattern_norm_not_fresh T (hfs hf) t tv hfun
  · exact isConstructorFunctionPattern_norm_not_fresh T (hcs hc) t tv hhead

private theorem checkFreshFunctionEquality_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (fresh : Sig.GTermPattern) (d : Constraint Sig)
    (hfs : registry.theory.FreshSafe)
    (hfresh : (GTermCondition.isFresh fresh).evalT registry.theory tv)
    (hd : d.holds registry dt tv iv)
    (hchk : checkFreshFunctionEquality fresh d = true) : False := by
  cases d with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ =>
      simp [checkFreshFunctionEquality] at hchk
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp [checkFreshFunctionEquality] at hchk
          | true =>
              cases atom with
              | mEq lhs rhs =>
                  simp only [checkFreshFunctionEquality, Bool.or_eq_true,
                    Bool.and_eq_true, decide_eq_true_eq] at hchk
                  simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hd
                  simp only [GTermCondition.evalT] at hfresh
                  rcases hchk with ⟨hlhs, hrhs⟩ | ⟨hrhs, hlhs⟩
                  · subst lhs
                    exact isFunctionPattern_norm_not_fresh registry.theory hfs rhs tv hrhs
                      (hd ▸ hfresh)
                  · subst rhs
                    exact isFunctionPattern_norm_not_fresh registry.theory hfs lhs tv hlhs
                      (hd.symm ▸ hfresh)
              | action _ _ | tLt _ _ | tEq _ _ =>
                  simp [checkFreshFunctionEquality] at hchk
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp [checkFreshFunctionEquality] at hchk

private theorem checkFreshFunctionEqualityF_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    {fs cs : Bool} (fresh : Sig.GTermPattern) (d : Constraint Sig)
    (hfs : fs = true → registry.theory.FreshSafe)
    (hcs : cs = true → registry.theory.ConstructorStructural)
    (hfresh : (GTermCondition.isFresh fresh).evalT registry.theory tv)
    (hd : d.holds registry dt tv iv)
    (hchk : checkFreshFunctionEqualityF fs cs fresh d = true) : False := by
  cases d with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ =>
      simp [checkFreshFunctionEqualityF] at hchk
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp [checkFreshFunctionEqualityF] at hchk
          | true =>
              cases atom with
              | mEq lhs rhs =>
                  simp only [checkFreshFunctionEqualityF, Bool.or_eq_true,
                    Bool.and_eq_true, decide_eq_true_eq] at hchk
                  simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hd
                  simp only [GTermCondition.evalT] at hfresh
                  rcases hchk with ⟨hlhs, hrhs⟩ | ⟨hrhs, hlhs⟩
                  · subst lhs
                    exact freshClashPattern_norm_not_fresh registry.theory hfs hcs rhs tv
                      hrhs (hd ▸ hfresh)
                  · subst rhs
                    exact freshClashPattern_norm_not_fresh registry.theory hfs hcs lhs tv
                      hlhs (hd.symm ▸ hfresh)
              | action _ _ | tLt _ _ | tEq _ _ =>
                  simp [checkFreshFunctionEqualityF] at hchk
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp [checkFreshFunctionEqualityF] at hchk

/-- A successful `witnessOf` supplies the ground message with which the
universal instantiates to the observed action. -/
private theorem witnessOf_sound (x : TermMetaId) (Aneg A : GActionPattern Sig)
    {w : Sig.GTermPattern} (h : witnessOf x Aneg A = some w)
    (tv : Sig.TermValuation) :
    Aneg.eval (tv.set x (w.eval tv)) = A.eval tv := by
  simp only [witnessOf] at h
  by_cases hmetas : Aneg.metas.all (fun id => decide (id = x)) = true
  · rw [ite_eq_left hmetas] at h
    cases hm : matchActionPat Aneg A [] with
    | none => rw [hm] at h; simp at h
    | some σ =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hpat : Aneg.subst σ.toSubst = A :=
          GActionPattern.matchActionPat_sound hm
        calc
          Aneg.eval (tv.set x ((σ.toSubst x).eval tv)) =
              Aneg.eval (fun id => (σ.toSubst id).eval tv) := by
            apply GActionPattern.eval_congr
            intro id hid
            have hidEq : id = x :=
              of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
            subst id
            simp [TermValuation.set]
          _ = (Aneg.subst σ.toSubst).eval tv :=
            (GActionPattern.eval_subst σ.toSubst Aneg tv).symm
          _ = A.eval tv := by rw [hpat]
  · rw [ite_eq_right hmetas] at h; simp at h

/-- Formula quantifiers normalize a successful syntactic witness before
binding it; this does not change the action's normalized evaluation. -/
private theorem witnessOf_soundT (T : GTheory Sig) (x : TermMetaId)
    (Aneg A : GActionPattern Sig) {w : Sig.GTermPattern}
    (h : witnessOf x Aneg A = some w) (tv : Sig.TermValuation) :
    Aneg.evalT T (tv.set x (T.normTerm (w.eval tv))) = A.evalT T tv := by
  have hmetas : Aneg.metas.all (fun id => decide (id = x)) = true := by
    simp only [witnessOf] at h
    by_cases hall : Aneg.metas.all (fun id => decide (id = x)) = true
    · exact hall
    · rw [ite_eq_right hall] at h
      simp at h
  have heval := witnessOf_sound x Aneg A h tv
  calc
    Aneg.evalT T (tv.set x (T.normTerm (w.eval tv))) =
        Aneg.evalT T (tv.set x (w.eval tv)) := by
      apply actionPatternEvalT_congr_termEq T Aneg
      intro id hid
      have hidEq : id = x :=
        of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
      subst id
      simp only [TermValuation.set]
      split
      · exact T.normTerm_idempotent (w.eval tv)
      · contradiction
    _ = A.evalT T tv := congrArg T.normAction heval

/-- Soundness of the or-shaped universal-negative closer: instantiate the
universal at the shared witness and the observed slot; each disjunct then
contradicts one positive observation. -/
private theorem checkUniversalNegativeOrEscape_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (ctx : Ctx Sig) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    (d : Constraint Sig) (hdmem : d ∈ ctx)
    (hchk : checkUniversalNegativeOrEscape ctx d = true) : False := by
  cases d with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ =>
      simp [checkUniversalNegativeOrEscape] at hchk
  | formula phi =>
    cases phi with
    | tt | ff | atom _ _ | and _ _ | or _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
        simp [checkUniversalNegativeOrEscape] at hchk
    | allM sort x body =>
      cases sort with
      | fresh | pub => simp [checkUniversalNegativeOrEscape] at hchk
      | msg =>
        cases body with
        | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | exT _ _ =>
            simp [checkUniversalNegativeOrEscape] at hchk
        | allT bound inner =>
          cases inner with
          | tt | ff | atom _ _ | and _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
              simp [checkUniversalNegativeOrEscape] at hchk
          | or left right =>
            cases left with
            | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
                simp [checkUniversalNegativeOrEscape] at hchk
            | atom p₁ a₁ =>
              cases p₁ with
              | true => simp [checkUniversalNegativeOrEscape] at hchk
              | false =>
                cases a₁ with
                | tLt _ _ | tEq _ _ | mEq _ _ =>
                    simp [checkUniversalNegativeOrEscape] at hchk
                | action Aneg₁ slot₁ =>
                  cases right with
                  | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _
                  | allT _ _ | exT _ _ =>
                      simp [checkUniversalNegativeOrEscape] at hchk
                  | atom p₂ a₂ =>
                    cases p₂ with
                    | true => simp [checkUniversalNegativeOrEscape] at hchk
                    | false =>
                      cases a₂ with
                      | tLt _ _ | tEq _ _ | mEq _ _ =>
                          simp [checkUniversalNegativeOrEscape] at hchk
                      | action Aneg₂ slot₂ =>
                        simp only [checkUniversalNegativeOrEscape,
                          Bool.and_eq_true, decide_eq_true_eq] at hchk
                        obtain ⟨⟨hslot₁, hslot₂⟩, hany⟩ := hchk
                        subst hslot₁
                        rw [List.any_eq_true] at hany
                        obtain ⟨c₁, hc₁mem, hc₁⟩ := hany
                        cases c₁ with
                        | frPremise _ _ | factInState _ _ | premiseAt _ _
                        | termCondition _ | ruleAt _ _ | conclusionAt _ _
                            | kdChain _ _ _ _ | node _ _ => simp at hc₁
                        | formula psi =>
                          cases psi with
                          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _
                          | allT _ _ | exT _ _ => simp at hc₁
                          | atom q₁ b₁ =>
                            cases q₁ with
                            | false => simp at hc₁
                            | true =>
                              cases b₁ with
                              | tLt _ _ | tEq _ _ | mEq _ _ => simp at hc₁
                              | action A₁ s₁ =>
                                have hc₁w : (match witnessOf x Aneg₁ A₁ with
                                    | none => false
                                    | some w =>
                                        ctx.any fun d => match d with
                                          | .formula (.atom true (.action A₂ s₂)) =>
                                              decide (s₂ = slot₂) &&
                                                decide (witnessOf x Aneg₂ A₂ = some w)
                                          | _ => false) = true := hc₁
                                cases hw₁ : witnessOf x Aneg₁ A₁ with
                                | none => rw [hw₁] at hc₁w; simp at hc₁w
                                | some w =>
                                  rw [hw₁] at hc₁w
                                  have hc₁' : (ctx.any fun d => match d with
                                      | .formula (.atom true (.action A₂ s₂)) =>
                                          decide (s₂ = slot₂) &&
                                            decide (witnessOf x Aneg₂ A₂ = some w)
                                      | _ => false) = true := hc₁w
                                  rw [List.any_eq_true] at hc₁'
                                  obtain ⟨c₂, hc₂mem, hc₂⟩ := hc₁'
                                  cases c₂ with
                                  | frPremise _ _ | factInState _ _ | premiseAt _ _
                                  | termCondition _ | ruleAt _ _ | conclusionAt _ _
                                      | kdChain _ _ _ _ | node _ _ => simp at hc₂
                                  | formula psi₂ =>
                                    cases psi₂ with
                                    | tt | ff | and _ _ | or _ _ | allM _ _ _
                                    | exM _ _ _ | allT _ _ | exT _ _ => simp at hc₂
                                    | atom q₂ b₂ =>
                                      cases q₂ with
                                      | false => simp at hc₂
                                      | true =>
                                        cases b₂ with
                                        | tLt _ _ | tEq _ _ | mEq _ _ => simp at hc₂
                                        | action A₂ s₂ =>
                                          have hc₂' : (decide (s₂ = slot₂) &&
                                              decide (witnessOf x Aneg₂ A₂ = some w))
                                              = true := hc₂
                                          simp only [Bool.and_eq_true,
                                            decide_eq_true_eq] at hc₂'
                                          obtain ⟨hs₂, hw₂⟩ := hc₂'
                                          subst hs₂
                                          have hobs₁ : dt.actionAtIdx
                                              (A₁.evalT registry.theory tv)
                                              (iv s₁) := henv _ hc₁mem
                                          have hobs₂ : dt.actionAtIdx
                                              (A₂.evalT registry.theory tv)
                                              (iv s₂) := henv _ hc₂mem
                                          have hW₁ := witnessOf_soundT registry.theory
                                            x Aneg₁ A₁ hw₁ tv
                                          have hW₂ := witnessOf_soundT registry.theory
                                            x Aneg₂ A₂ hw₂ tv
                                          have hu := henv _ hdmem
                                          have hinst := hu (w.eval tv) (by trivial) (iv s₁)
                                          rcases hinst with hno | hno
                                          · apply hno
                                            simp only [FormulaAtom.evalT]
                                            have hb : TimeValuation.set iv slot₁ (iv s₁)
                                                slot₁ = iv s₁ := by
                                              simp [TimeValuation.set]
                                            rw [hb]
                                            rw [hW₁]
                                            exact hobs₁
                                          · apply hno
                                            simp only [FormulaAtom.evalT]
                                            have hb : TimeValuation.set iv slot₁ (iv s₁)
                                                s₂ = iv s₂ := by
                                              simp [TimeValuation.set, hslot₂]
                                            rw [hb]
                                            rw [hW₂]
                                            exact hobs₂

private theorem lawfulRule_eq_of_idx_eq (dt : GDetailedTrace Sig)
    {i j : Nat} (hi : i < dt.length) (hj : j < dt.length) (hij : i = j) :
    (dt[i]'hi).lawfulRule = (dt[j]'hj).lawfulRule := by
  subst j
  rfl

private theorem step_eq_of_idx_eq (dt : GDetailedTrace Sig)
    {i j : Nat} (hi : i < dt.length) (hj : j < dt.length) (hij : i = j) :
    (dt[i]'hi) = (dt[j]'hj) := by
  subst j
  rfl

private theorem checkRuleMismatchAtEqualSlots_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (ctx : Ctx Sig) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    (hchk : checkRuleMismatchAtEqualSlots ctx = true) : False := by
  rw [checkRuleMismatchAtEqualSlots, List.any_eq_true] at hchk
  obtain ⟨c, hcmem, hc⟩ := hchk
  cases c with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp at hc
          | true =>
              cases atom with
              | tEq left right =>
                  rw [List.any_eq_true] at hc
                  obtain ⟨d, hdmem, hd⟩ := hc
                  cases d with
                  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _
                  | termCondition _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ =>
                      simp at hd
                  | ruleAt rule ruleSlot =>
                      rw [List.any_eq_true] at hd
                      obtain ⟨e, hemel, he⟩ := hd
                      cases e with
                      | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _
                      | termCondition _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ =>
                          simp at he
                      | ruleAt other otherSlot =>
                          simp only [decide_eq_true_eq] at he
                          obtain ⟨halign, hne⟩ := he
                          have htime : iv left = iv right := by
                            simpa [Constraint.holds, NNFFormula.evalT,
                              FormulaAtom.evalT] using henv _ hcmem
                          obtain ⟨hruleLen, hrule⟩ := henv _ hdmem
                          obtain ⟨hotherLen, hother⟩ := henv _ hemel
                          apply hne
                          rcases halign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact hother.symm.trans
                              ((lawfulRule_eq_of_idx_eq dt hruleLen hotherLen htime).symm.trans
                                hrule)
                          · exact hother.symm.trans
                              ((lawfulRule_eq_of_idx_eq dt hotherLen hruleLen htime).trans
                                hrule)
              | action _ _ | tLt _ _ | mEq _ _ => simp at hc
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp at hc

theorem checkCloserF_true (ctx : Ctx Sig) (c : Closer) :
    checkCloserF true ctx c = checkCloser ctx c := by
  cases c; rfl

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
  | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0eq

/-- Soundness of the state-facing `consumes` branch.  The generic bridge places
`L` in the state before the observed action's step under `freshVal`; the checked
context bound makes that valuation extension invisible to all old constraints. -/
private theorem checkConsumesStateReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat)
    (ctxs : List (Ctx Sig))
    (hred : checkConsumesStateReduction registry ctx A L off = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkConsumesStateReduction] at hred
  set slots := (ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A' slot)) =>
        if A' = A then some slot else none
    | _ => none) with hslots
  cases hhd : slots.head? with
  | none => erw [hhd] at hred; simp at hred
  | some slot =>
    erw [hhd] at hred
    by_cases hcond : (decide (metaCeil A.metas ≤ off)
        && decide (metaCeil L.metas ≤ off)
        && decide (ctxTermCeil ctx ≤ off)
        && actionConsumesFactCheckCS registry A L off) = true
    · simp only [ite_eq_left hcond, Option.some.injEq] at hred
      subst hred
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hoff, _hLoff⟩, hctxoff⟩, hchk⟩ := hcond
      have hhd' : (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? = some slot := by
        rw [← hslots]
        exact hhd
      have hobsmem : Constraint.observed A slot ∈ ctx := observed_slot_mem hhd'
      have hobsT : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
        henv _ hobsmem
      -- the theory-aware bridge: the consumed fact lands in the state before the step,
      -- at the *normalized* extension of `tv` — all a collapsing carrier pins
      obtain ⟨s₀, hpre, hLmem⟩ :=
        actionConsumes_stateCS registry hoff hchk htr tv hobsT
      let tv' : Sig.TermValuation :=
        freshVal off (fun m => registry.theory.normTerm (tv m))
          (fun m => registry.theory.normTerm ((dt[iv slot]'hobsT.1).valuation m))
      refine ⟨_, List.mem_singleton.mpr rfl, tv', iv, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨s₀, hpre, hLmem⟩
      · -- normalizing `tv` changes no old constraint, and `tv'` agrees with it below `off`
        have hcongr : ∀ id ∈ c.termMetas,
            tv' id = (fun m => registry.theory.normTerm (tv m)) id := fun id hid =>
          freshVal_lt (Nat.lt_of_lt_of_le (le_ctxTermCeil_of_mem hc hid) hctxoff)
        rw [Constraint.holds_congr registry dt iv c hcongr]
        exact (Constraint.holds_normalizeTv registry dt tv iv c).mp (henv _ hc)
    · simp only [ite_eq_right hcond] at hred
      exact absurd hred (by simp)

/-- The term analogue of `toSubstOffset_eval`: determined rule parameters use
the matcher substitution and undetermined parameters read the producing step's
valuation through `freshVal`. -/
private theorem toSubstOffset_eval_term (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (t : Sig.GTermPattern)
    (hagree : ∀ id ∈ t.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (t.subst (σ.toSubstOffset off)).eval (freshVal off qv val) = t.eval val := by
  rw [GTermPattern.eval_subst]
  refine GTermPattern.eval_congr t ?_
  intro id hid
  show (σ.toSubstOffset off id).eval (freshVal off qv val) = val id
  cases hl : σ.lookup id with
  | some value =>
    have h1 : σ.toSubstOffset off id = value := by
      simp [Bindings.toSubstOffset, hl]
    have h2 : σ.toSubst id = value := by simp [Bindings.toSubst, hl]
    rw [h1]
    exact (h2 ▸ hagree id hid (by simp [hl])).symm
  | none =>
    have h1 : σ.toSubstOffset off id = .metaVar ⟨id.val + off⟩ := by
      simp [Bindings.toSubstOffset, hl]
    rw [h1, GTermPattern.eval_metaVar]
    exact freshVal_offset id

/-- Substituted source-rule side conditions hold under the same extended
valuation as their matched actions/facts. -/
private theorem toSubstOffset_eval_condition (T : GTheory Sig)
    (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (condition : GTermCondition Sig.toGTermSignature)
    (hagree : ∀ id ∈ condition.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (condition.subst (σ.toSubstOffset off)).evalT T (freshVal off qv val) ↔
      condition.evalT T val := by
  cases condition with
  | isFresh t | isConst t =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [toSubstOffset_eval_term σ off qv val t hagree]

/-- The action analogue of `toSubstOffset_eval` (`Unify.lean` proves it for facts):
evaluating an action target — determined metas substituted, the rest renamed fresh —
under the extended valuation recovers the producing step's actual action value. -/
theorem toSubstOffset_eval_action (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (ap : GActionPattern Sig)
    (hagree : ∀ id ∈ ap.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (ap.subst (σ.toSubstOffset off)).eval (freshVal off qv val) = ap.eval val := by
  rw [GActionPattern.eval_subst]
  refine GActionPattern.eval_congr ap ?_
  intro id hid
  show (σ.toSubstOffset off id).eval (freshVal off qv val) = val id
  cases hl : σ.lookup id with
  | some t =>
    have h1 : σ.toSubstOffset off id = t := by simp [Bindings.toSubstOffset, hl]
    have h2 : σ.toSubst id = t := by simp [Bindings.toSubst, hl]
    rw [h1]; exact (h2 ▸ hagree id hid (by simp [hl])).symm
  | none =>
    have h1 : σ.toSubstOffset off id = .metaVar ⟨id.val + off⟩ := by
      simp [Bindings.toSubstOffset, hl]
    rw [h1, GTermPattern.eval_metaVar]; exact freshVal_offset id

/-- **Realisation of a matched rule body.**  With the step at `iv slot` firing
under the matcher-extended valuation, every surfaced constraint holds: rule
identity, side conditions, sibling actions (`observed`), and premises
(`factInState` and `premiseAt`/`frPremise` views).  Shared by the producer and
action-origin soundness proofs — only the slot's index witness differs. -/
private theorem matchedRuleCore_holds (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (σ : Bindings Sig) (off : Nat) (slot : TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    {i : Nat} (hi : i < dt.length) (hslot : iv slot = i)
    (htheory : (dt[i]'hi).theory = registry.theory)
    (hside : (dt[i]'hi).sideConditionsHold)
    {s₀ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₀)
    (hprem : ∀ f ∈ (dt[i]'hi).premise, f ∈ s₀)
    (ρ : Sig.TermValuation)
    (hρ : ∀ p : Sig.GTermPattern, registry.theory.normTerm (p.eval ρ) =
      registry.theory.normTerm (p.eval (dt[i]'hi).valuation))
    (hagree : ∀ id, (σ.lookup id).isSome →
      ρ id = (σ.toSubst id).eval (freshVal off tv ρ)) :
    ∀ c ∈ matchedRuleCore (dt[i]'hi).lawfulRule σ off slot,
      c.holds registry dt (freshVal off tv ρ) iv := by
  subst hslot
  intro c hc
  simp only [matchedRuleCore] at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · rw [List.mem_append] at hc
    rcases hc with hc | hc
    · simp only [ruleEvidenceConstraints, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hi, rfl⟩
      · rw [List.mem_map] at hc
        obtain ⟨condition, hcondition, rfl⟩ := hc
        refine (toSubstOffset_eval_condition registry.theory σ off tv ρ condition
          (fun id _ hsome => hagree id hsome)).mpr ?_
        refine (GTermCondition.evalT_congr_normTerm registry.theory condition hρ).mpr ?_
        simpa [htheory] using hside condition hcondition
    · rw [List.mem_map] at hc
      obtain ⟨ap, hapmem, rfl⟩ := hc
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT,
        FormulaAtom.evalT]
      apply GDetailedTrace.actionAtIdx_intro hi
      rw [GStep.mem_label]
      refine ⟨ap, hapmem, ?_⟩
      unfold GActionPattern.evalT
      rw [htheory]
      rw [toSubstOffset_eval_action σ off tv ρ ap
        (fun id _ hsome => hagree id hsome)]
      exact (GActionPattern.evalT_congr_normTerm registry.theory ap hρ).symm
  · rw [premiseConstraints, List.mem_flatMap] at hc
    obtain ⟨prem, hpremRule, hc⟩ := hc
    have hmem : prem.evalT registry.theory (dt[iv slot]'hi).valuation ∈
        (dt[iv slot]'hi).premise := by
      rw [GStep.mem_premise]
      exact ⟨prem, hpremRule, by simp [htheory]⟩
    have hbr : (prem.subst (σ.toSubstOffset off)).evalT registry.theory
        (freshVal off tv ρ) =
        prem.evalT registry.theory (dt[iv slot]'hi).valuation := by
      unfold GFactPattern.evalT
      rw [toSubstOffset_eval σ off tv ρ prem (fun id _ hsome => hagree id hsome)]
      exact GFactPattern.evalT_congr_normTerm registry.theory prem hρ
    have hpstate : Constraint.holds registry dt (freshVal off tv ρ) iv
        (.factInState (prem.subst (σ.toSubstOffset off)) slot) := by
      simp only [Constraint.holds]
      refine ⟨s₀, hpre, ?_⟩
      rw [hbr]
      exact hprem _ hmem
    have hpat : Constraint.holds registry dt (freshVal off tv ρ) iv
        (.premiseAt (prem.subst (σ.toSubstOffset off)) slot) := by
      simp only [Constraint.holds]
      refine ⟨hi, ?_⟩
      rw [hbr]
      exact hmem
    cases prem with
    | Fr n =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hpstate
        · simp only [Constraint.holds]
          refine ⟨hi, ?_⟩
          have hraw : (GFactPattern.Fr n).evalT registry.theory
              (dt[iv slot]'hi).valuation ∈
              filterLinear (dt[iv slot]'hi).premise := by
            refine Multiset.mem_filter.mpr ⟨hmem, ?_⟩
            simp [GFactPattern.evalT, registry.theory.normFact_eq,
              GFactPattern.eval, GFact.mapTerms]
          have hbr' : (GFactPattern.Fr (n.subst (σ.toSubstOffset off))).evalT
              registry.theory (freshVal off tv ρ) =
              (GFactPattern.Fr n).evalT registry.theory
                (dt[iv slot]'hi).valuation := hbr
          rw [hbr']
          exact hraw
    | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hpstate
        · exact hpat

/-- The core evidence and the recorded conclusions of a matched rule firing hold. -/
private theorem matchedRuleBody_holds (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (σ : Bindings Sig) (off : Nat) (slot : TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    {i : Nat} (hi : i < dt.length) (hslot : iv slot = i)
    (htheory : (dt[i]'hi).theory = registry.theory)
    (hside : (dt[i]'hi).sideConditionsHold)
    {s₀ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₀)
    (hprem : ∀ f ∈ (dt[i]'hi).premise, f ∈ s₀)
    (ρ : Sig.TermValuation)
    (hρ : ∀ p : Sig.GTermPattern, registry.theory.normTerm (p.eval ρ) =
      registry.theory.normTerm (p.eval (dt[i]'hi).valuation))
    (hagree : ∀ id, (σ.lookup id).isSome →
      ρ id = (σ.toSubst id).eval (freshVal off tv ρ)) :
    ∀ c ∈ matchedRuleBody (dt[i]'hi).lawfulRule σ off slot,
      c.holds registry dt (freshVal off tv ρ) iv := by
  intro c hc
  simp only [matchedRuleBody, List.mem_append] at hc
  rcases hc with hc | hc
  · exact matchedRuleCore_holds registry σ off slot tv iv hi hslot htheory hside hpre hprem ρ hρ
      hagree c hc
  · subst hslot
    simp only [conclusionConstraints, List.mem_map] at hc
    obtain ⟨fp, hfp, rfl⟩ := hc
    have hfp : fp ∈ (dt[iv slot]'hi).lawfulRule.rule.conclusions := by
      split at hfp
      · simp at hfp
      · exact hfp
    simp only [Constraint.holds]
    refine ⟨hi, ?_⟩
    have hbr : (fp.subst (σ.toSubstOffset off)).evalT registry.theory (freshVal off tv ρ) =
        fp.evalT registry.theory (dt[iv slot]'hi).valuation := by
      unfold GFactPattern.evalT
      rw [toSubstOffset_eval σ off tv ρ fp (fun id _ hsome => hagree id hsome)]
      exact GFactPattern.evalT_congr_normTerm registry.theory fp hρ
    rw [hbr, GStep.mem_conclusion]
    exact ⟨fp, hfp, by simp [htheory]⟩

/-- **`actionOrigin` soundness.**  In a realised context with an `observed A slot`,
`actionAtIdx_origin` exposes the actual emitting rule `R₀ ∈ registry`.  Its action
cannot clash with `A`.  Under syntactic matching, the projected bindings realise
the surfaced rule evidence.  For a general theory, freshened rule parameters
realise that evidence and normalized argument equations connect the emitter to
the query.  The original constraints survive because the offset is fresh for
the whole context (`holds_congr`). -/
theorem actionOriginBranches_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (slot : TimeMetaId)
    (hobsmem : Constraint.observed A slot ∈ ctx)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ actionOriginBranches registry ctx A slot, CtxRealized registry dt ctx' := by
    have hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
      henv _ hobsmem
    -- the actual emitting step at `iv slot`
    obtain ⟨hi, hL, _hrule, hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
    have htheory := registry.step_theory htr hi
    set R₀ := dt[iv slot].lawfulRule with hR₀
    rw [GStep.mem_label] at hL
    obtain ⟨ap, hapmem, haev⟩ := hL
    have haevT : ap.evalT registry.theory dt[iv slot].valuation =
        A.evalT registry.theory tv := by
      simpa [htheory] using haev
    -- Everything below runs on the **normalized** valuations.  A carrier with collapse
    -- rules keeps destructor-freeness only there (`GStep.normValuation_destructorFree`,
    -- and `CollapseCounterexample` shows the raw valuation genuinely fails), while
    -- normalized evaluation cannot tell the two apart (`evalT_normalize_valuation`).
    let ntv : Sig.TermValuation := fun m => registry.theory.normTerm (tv m)
    let nqv : Sig.TermValuation :=
      fun m => registry.theory.normTerm (dt[iv slot].valuation m)
    have hnq : ∀ p : Sig.GTermPattern, registry.theory.normTerm (p.eval nqv) =
        registry.theory.normTerm (p.eval dt[iv slot].valuation) := fun p =>
      (GTermPattern.evalT_normalize_valuation registry.theory p
        dt[iv slot].valuation).symm
    have hnt : ∀ p : Sig.GTermPattern, registry.theory.normTerm (p.eval ntv) =
        registry.theory.normTerm (p.eval tv) := fun p =>
      (GTermPattern.evalT_normalize_valuation registry.theory p tv).symm
    have haevTn : ap.evalT registry.theory nqv = A.evalT registry.theory ntv := by
      rw [GActionPattern.evalT_congr_normTerm registry.theory ap hnq, haevT,
        ← GActionPattern.evalT_congr_normTerm registry.theory A hnt]
    let off := max (metaCeil A.metas) (ctxTermCeil ctx)
    have hAfreshEq : A.eval (freshVal off ntv nqv) = A.eval ntv :=
      GActionPattern.eval_freshVal (Nat.le_max_left _ _)
    have hAfreshEqT :
        A.evalT registry.theory (freshVal off ntv nqv) =
          A.evalT registry.theory ntv := by
      unfold GActionPattern.evalT
      rw [hAfreshEq]
    -- the emitter does not clash `A` (it actually emitted `A.eval tv`), so it is a
    -- candidate and contributes a branch (the `if`-guard is `false`).
    have hnoclash : registry.theory.clashAction ap A = false := by
      by_contra hcl
      simp only [Bool.not_eq_false] at hcl
      exact registry.theory.clashAction_sound hcl dt[iv slot].valuation tv haevT
    -- Use compact projected evidence where the gate is sharp; otherwise retain the
    -- action relation explicitly as normalized argument equations.
    let body : Ctx Sig :=
      (match if sharpActionGate registry A then matchActionPat ap A [] else none with
        | some σ => matchedRuleBody R₀ σ off slot
        | none => actionConditionalBody R₀ ap A off slot)
    have hbranch : (body ++ ctx) ∈ actionOriginBranches registry ctx A slot := by
      rw [actionOriginBranches]
      simp only [List.mem_flatMap]
      refine ⟨R₀, registry.rule_mem_of_traces htr hi, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨ap, hapmem, ?_⟩
      simp only [hnoclash, Bool.false_eq_true, ite_false]
      rfl
    have conditionalBodyHolds :
        ∀ c ∈ actionConditionalBody R₀ ap A off slot,
          c.holds registry dt (freshVal off ntv nqv) iv := by
      intro c hc
      simp only [actionConditionalBody] at hc
      let empty : Bindings Sig := []
      let shifted := ap.subst (empty.toSubstOffset off)
      have hshift : shifted.eval (freshVal off ntv nqv) = ap.eval nqv :=
        toSubstOffset_eval_action empty off ntv nqv ap
          (fun _ _ hsome => by simp [empty, Bindings.lookup] at hsome)
      have hground : shifted.evalT registry.theory (freshVal off ntv nqv) =
          A.evalT registry.theory (freshVal off ntv nqv) := by
        calc
          shifted.evalT registry.theory (freshVal off ntv nqv) =
              ap.evalT registry.theory nqv :=
            congrArg registry.theory.normAction hshift
          _ = A.evalT registry.theory ntv := haevTn
          _ = A.evalT registry.theory (freshVal off ntv nqv) := hAfreshEqT.symm
      obtain ⟨equations, hequations⟩ :=
        actionArgEquations_complete_of_evalT_eq registry.theory hground
      simp only [empty, shifted] at hequations
      simp [hequations] at hc
      rcases hc with hc | hc
      · exact matchedRuleBody_holds registry empty off slot ntv iv hi rfl htheory hside
          hpre hprem nqv hnq
          (fun _ hsome => by simp [empty, Bindings.lookup] at hsome) c hc
      · obtain ⟨lhs, rhs, heqmem, hcEq⟩ := hc
        subst c
        simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT]
        exact actionArgEquations_soundT registry.theory hequations hground
          (lhs, rhs) heqmem
    refine ⟨_, hbranch, freshVal off ntv nqv, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · -- surfaced rule identity, side conditions, sibling actions, and premises
      show Constraint.holds _ _ _ _ c
      simp only [body] at hc
      cases hgate : sharpActionGate registry A with
      | false =>
        simp only [hgate, Bool.false_eq_true, ite_false] at hc
        exact conditionalBodyHolds c hc
      | true =>
        simp only [hgate, ite_true] at hc
        cases hm : matchActionPat ap A [] with
        | none =>
          rw [hm] at hc
          exact conditionalBodyHolds c hc
        | some σ =>
          rw [hm] at hc
          have hsrc : ap.evalT registry.theory nqv = ap.eval nqv :=
            sharpActionGate_source hgate (registry.rule_mem_of_traces htr hi)
              htheory hside hpre hprem hapmem (GActionPattern.sameHead_of_evalT_eq _ haevTn)
          have hqry : A.evalT registry.theory ntv = A.eval ntv :=
            sharpActionGate_query hgate htr tv hobs
          have hAqv : ap.eval nqv = A.eval (freshVal off ntv nqv) := by
            rw [← hsrc, haevTn, hqry, hAfreshEq]
          have hagree := val_agree_of_matchAction hm hAqv
          exact matchedRuleBody_holds registry σ off slot ntv iv hi rfl htheory hside
            hpre hprem nqv hnq
            (fun id hsome => hagree id (matchActionPat_dom hm id hsome)) c hc
    · -- an original constraint: the offset is fresh for it, and normalizing the
      -- valuation changes no constraint
      rw [Constraint.holds_congr registry dt iv c
        (fun id hid => freshVal_lt (Nat.lt_of_lt_of_le
          (le_ctxTermCeil_of_mem hc hid) (Nat.le_max_right _ _)))]
      exact (Constraint.holds_normalizeTv registry dt tv iv c).mp (henv _ hc)

/-- **`actionOrigin` soundness**: the newest observation of `A`. -/
theorem actionOrigin_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.actionOrigin A) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkActionOriginReduction] at hred
  cases hhd : (ctx.filterMap fun c => match c with
      | .formula (.atom true (.action A' s)) => if A' = A then some s else none
      | _ => none).head? with
  | none => erw [hhd] at hred; simp at hred
  | some slot =>
    erw [hhd] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    exact actionOriginBranches_sound registry htr ctx A slot (observed_slot_mem hhd) tv iv henv

/-- **`actionOriginAt` soundness**: the observation of `A` at the named slot. -/
theorem actionOriginAt_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (slot : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.actionOriginAt A slot) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkActionOriginAtReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  exact actionOriginBranches_sound registry htr ctx A slot (List.contains_iff_mem.mp hmem)
    tv iv henv

/-- **`splitEq` soundness**: excluded middle on `?a = ?b` modulo the theory; in the equal
branch, the restated facts hold because replacing `a` by `b` changes no normalized
evaluation. -/
theorem splitEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (a b : TermMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.splitEq a b) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkSplitEqReduction] at hred
  split_ifs at hred
  simp only [Option.some.injEq] at hred
  subst hred
  by_cases hab : registry.theory.normTerm (tv a) = registry.theory.normTerm (tv b)
  · refine ⟨_, List.mem_cons_self .., tv, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          GTheory.TermEq] using hab
      · obtain ⟨c0, hc0, hcopy⟩ := List.mem_filterMap.mp hc
        exact copyWith_holds registry hab (henv c0 hc0) hcopy
    · exact henv c hc
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), tv, iv, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using hab
    · exact henv c hc

/-- **`splitAtoms` soundness**: the valuation identifies the nonces of `l = r` in one of the
fitting ways (`fittingAssignments_sound`); that case's equations, restated facts and
distinctness atoms hold. -/
theorem splitAtoms_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (l r : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.splitAtoms l r) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkSplitAtomsReduction] at hred
  split_ifs at hred with hmem
  have hdefs := ctxDefs_sound registry henv
  set defs := ctxDefs registry.theory ctx
  set n := defs.length + 1
  cases hfa : fittingAssignments registry.theory defs n (negEqs ctx) (freshMetasR defs n ctx)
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
        (negEqs_sound registry henv) (freshMetasR_sound registry henv hdefs n)
        (by rw [resolveN_sound registry.theory tv hdefs n,
              resolveN_sound registry.theory tv hdefs n]
            exact hpair) hfa
      refine ⟨assignmentBranch ctx A, List.mem_map_of_mem hA, tv, iv, ?_⟩
      intro c hc
      simp only [assignmentBranch, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_flatMap, List.mem_filterMap] at hc
      rcases hc with ((⟨q, ⟨hq, -⟩, rfl⟩ | ⟨c0, hc0, hcopy⟩) | ⟨a, ha, b, ⟨hb, hlt⟩, rfl⟩) | hc
      · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          GTheory.TermEq] using hApairs q hq
      · exact copyAssigned_holds registry hApairs (henv c0 hc0) hcopy
      · have hne : a ≠ b := by
          intro h; subst h; simp at hlt
        have := hAreps a (mem_repsOf.mp ha) b (mem_repsOf.mp hb) hne
        simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using this
      · exact henv c hc

/-- Two facts of `G`'s shape (fact symbol and arity) have each other's shape. -/
theorem sourceFactEquations_isSome_of_shared {F G fp : GFactPattern Sig}
    (hFG : (sourceFactEquations F G).isSome = true)
    (hfpG : (sourceFactEquations fp G).isSome = true) :
    (sourceFactEquations fp F).isSome = true := by
  cases fp <;> cases F <;> cases G <;> simp_all [sourceFactEquations]

/-- **`conclusionEq` soundness**: the step at `#s = #t` fired one rule instance; its only
conclusion of `F`'s shape is both `F` and `G`, so their arguments agree modulo the theory. -/
theorem conclusionEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (F G : GFactPattern Sig) (s t : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.conclusionEq F G s t) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkConclusionEqReduction] at hred
  split_ifs at hred with hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hc
  obtain ⟨⟨hF, hG⟩, hst⟩ := hc
  split at hred
  · rename_i R eqs hR heqs
    split_ifs at hred with hlen
    simp only [Option.some.injEq] at hred
    subst hred
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    have hivst : iv s = iv t := by
      rcases hst with rfl | hst
      · rfl
      · have h := henv _ hst
        unfold Constraint.eqIdx at h
        split_ifs at h <;>
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at h
        · exact h
        · exact h.symm
    obtain ⟨hs, hFmem⟩ := henv _ hF
    obtain ⟨ht, hGmem⟩ := henv _ hG
    obtain ⟨hs', hRule⟩ := henv _ (ruleAtSlot?_mem hR)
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
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      have := sourceFactEquations_soundT registry.theory heqs hFG e he
      simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        GTheory.TermEq] using this
    · exact henv c hc
  · simp at hred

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
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {slot : TimeMetaId} {F : GFactPattern Sig}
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
      | kdChain _ _ _ _ | node _ _ =>
      simp at hcF

/-- A conclusion the context records at `slot` is a conclusion of the step there. -/
theorem conclusionsAtSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {slot : TimeMetaId} {F : GFactPattern Sig}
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
      | kdChain _ _ _ _ | node _ _ =>
      simp at hcF

/-- An action the context observes at `slot` is in the label of the step there. -/
theorem actionsAtSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {slot : TimeMetaId} {A : GActionPattern Sig}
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

/-- **`instanceEq` soundness**: the two slots are one time point, whose step fires one instance
of the rule `R` under one valuation.  Two premises recorded at them that `onePattern` gives one
premise pattern of `R` are both that pattern's value, so their arguments agree modulo the
theory; likewise two actions, and two conclusions. -/
theorem instanceEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (s t : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.instanceEq s t) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkInstanceEqReduction] at hred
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
  cases hR : (ruleAtSlot? ctx s).orElse fun _ => ruleAtSlot? ctx t with
  | none => rw [hR] at hred; simp at hred
  | some R =>
    rw [hR] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    -- the step at that time point fires `R`
    obtain ⟨hs, hRule⟩ : ∃ h : iv s < dt.length, (dt[iv s]'h).lawfulRule = R := by
      cases hRs : ruleAtSlot? ctx s with
      | some R' =>
          rw [hRs] at hR
          cases hR
          exact henv _ (ruleAtSlot?_mem hRs)
      | none =>
          rw [hRs] at hR
          obtain ⟨ht, hRule⟩ := henv _ (ruleAtSlot?_mem (slot := t) hR)
          exact ⟨hiv ▸ ht, by simpa only [hiv] using hRule⟩
    have htheory := registry.step_theory htr hs
    have hstep : ∀ ht : iv t < dt.length, dt[iv t]'ht = dt[iv s]'hs := fun _ => by
      simp only [hiv]
    have hsame : decide (s = t) = true → ∀ {α : Type} (f : TimeMetaId → List α), f t = f s :=
      fun h _ f => by rw [of_decide_eq_true h]
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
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
          (fun h => hsame h (premisesAtSlot ctx)) he
        · intro F hF
          exact (premisesAtSlot_sound registry henv hF).2
        · intro F hF
          obtain ⟨ht, hmem⟩ := premisesAtSlot_sound registry henv hF
          rwa [hstep ht] at hmem
      · -- the actions
        simp only [instanceActionEquations, List.mem_flatMap] at he
        obtain ⟨p, hp, he⟩ := he
        split_ifs at he with hone
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hone
          obtain ⟨hpx, hpy⟩ :=
            instancePairs_mem (fun h => hsame h (actionsAtSlot ctx)) hp
          have hlab : ∀ a, a ∈ (dt[iv s]'hs).label ↔
              ∃ ap ∈ R.rule.actions,
                ap.evalT registry.theory (dt[iv s]'hs).valuation = a := fun a => by
            rw [GStep.mem_label, hRule, htheory]
          have hx := (actionsAtSlot_sound registry henv hpx).2
          obtain ⟨ht, hy⟩ := actionsAtSlot_sound registry henv hpy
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
          (fun h => hsame h (conclusionsAtSlot ctx)) he
        · intro F hF
          exact (conclusionsAtSlot_sound registry henv hF).2
        · intro F hF
          obtain ⟨ht, hmem⟩ := conclusionsAtSlot_sound registry henv hF
          rwa [hstep ht] at hmem
    · exact henv c hc

/-- **`splitNotBefore` soundness**: two time points one of which is not before the other are
one, or in the other order. -/
theorem splitNotBefore_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (i j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.splitNotBefore i j) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkSplitNotBeforeReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  have hnot : ¬ iv i < iv j := by
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using
      henv _ (List.contains_iff_mem.mp hmem)
  by_cases heq : iv i = iv j
  · refine ⟨_, List.mem_cons_self .., tv, iv, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · by_cases hij : i.val ≤ j.val
      · simpa [Constraint.eqIdx, hij, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT] using heq
      · simpa [Constraint.eqIdx, hij, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT] using heq.symm
    · exact henv c hc
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), tv, iv, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have hlt : iv j < iv i := by omega
      simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlt
    · exact henv c hc

/-- A slot `collideSlots` returns carries a consumed instance of the chain top, read at a
valuation that agrees with `tv` below `off`. -/
private theorem collideSlots_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {top : GFactPattern Sig} {off : Nat}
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

/-- **`consumerCollide` soundness**: two steps consuming instances of a certified chain top
that agree below `off` coincide (`chainConsumersCollide`). -/
theorem consumerCollide_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) (chain : List (GFactPattern Sig)) (off : Nat)
    (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.consumerCollide nPat chain off) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkConsumerCollideReduction] at hred
  split_ifs at hred with hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  obtain ⟨⟨hwfB, hnoff⟩, hlinks⟩ := hgate
  have hlin := chainTop_isLinear registry hlinks
  generalize hsl : collideSlots (chainTop nPat chain) off ctx = sl at hred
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
      obtain ⟨vs, hvs, hs, hsmem⟩ := collideSlots_sound registry henv hlin
        (s := s) (by rw [hsl]; exact List.mem_cons_self)
      obtain ⟨vt, hvt, ht, htmem⟩ := collideSlots_sound registry henv hlin
        (s := t) (by rw [hsl]; exact List.mem_cons_of_mem _ (List.mem_of_mem_filter htin))
      have heq : iv s = iv t :=
        chainConsumersCollide registry (RegistryEvidence.frFromFresh_sound hwfB) hnoff htr hfu tv
          chain hlinks vs vt hvs hvt hs ht hsmem htmem
      refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
      intro c hc'
      rcases List.mem_cons.mp hc' with h | h
      · subst h
        by_cases hst : s.val ≤ t.val
        · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
            FormulaAtom.evalT] using heq
        · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
            FormulaAtom.evalT] using heq.symm
      · exact henv c h

/-- **Immediate `producerBranches` soundness**, on a trace `NR` keeps.  In a realised context with
a `factInState F slot`, `Sources.producerOn` exposes an earlier producing step `j`,
its pre-state, and the availability of every premise.  Projection matches retain
the compact substituted branch.  Otherwise all source parameters are freshened
and argument equations relate the source conclusion to the open query. -/
private theorem producerBranches_soundOn (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hn : NR dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId)
    (hfismem : Constraint.factInState F slot ∈ ctx)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ producerBranches registry refs ctx F slot,
      CtxRealized registry dt ctx' := by
  obtain ⟨s, hsteps, hFmem⟩ := henv _ hfismem
  obtain ⟨j, hjlen, hji, hsource, hCj, hsidej, s₀, hpre₀, hprem⟩ :=
    (registry.resolveSources refs F).producerOn (registry.resolveSources_soundOn hrefs F) htr hn
      hsteps hFmem
  set R₀ := dt[j].lawfulRule with hR₀
  have htheory := registry.step_theory htr hjlen
  rw [GStep.mem_conclusion] at hCj
  obtain ⟨fp, hfpmem, hcev⟩ := hCj
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  -- As in `actionOrigin_sound`, realise the branch on the **normalized** valuations:
  -- destructor-freeness survives only there, and normalized evaluation cannot see the
  -- difference (`evalT_normalize_valuation`).
  let ntv : Sig.TermValuation := fun m => registry.theory.normTerm (tv m)
  let nqv : Sig.TermValuation := fun m => registry.theory.normTerm (dt[j].valuation m)
  have hnq : ∀ q : Sig.GTermPattern, registry.theory.normTerm (q.eval nqv) =
      registry.theory.normTerm (q.eval dt[j].valuation) := fun q =>
    (GTermPattern.evalT_normalize_valuation registry.theory q dt[j].valuation).symm
  have hnt : ∀ q : Sig.GTermPattern, registry.theory.normTerm (q.eval ntv) =
      registry.theory.normTerm (q.eval tv) := fun q =>
    (GTermPattern.evalT_normalize_valuation registry.theory q tv).symm
  let tv' := freshVal off ntv nqv
  let iv' : TimeValuation := fun sourceSlot => if sourceSlot = p then j else iv sourceSlot
  have hFfreshEq : F.eval tv' = F.eval ntv :=
    GFactPattern.eval_freshVal (Nat.le_max_left _ _)
  have hFfreshEqT : F.evalT registry.theory tv' = F.evalT registry.theory ntv := by
    unfold GFactPattern.evalT
    rw [hFfreshEq]
  have hcevT : fp.evalT registry.theory dt[j].valuation =
      F.evalT registry.theory tv := by
    simpa [htheory] using hcev
  have hcevTn : fp.evalT registry.theory nqv = F.evalT registry.theory ntv := by
    rw [GFactPattern.evalT_congr_normTerm registry.theory fp hnq, hcevT,
      ← GFactPattern.evalT_congr_normTerm registry.theory F hnt]
  have hnoclash : registry.theory.clashFact fp F = false := by
    by_contra hcl
    simp only [Bool.not_eq_false] at hcl
    exact registry.theory.clashFact_sound hcl dt[j].valuation tv hcevT
  let body : Ctx Sig :=
    match if sharpFactGate registry F then matchFactPat fp F [] else none with
    | some σ => matchedRuleBody R₀ σ off p
    | none => producerConditionalBody R₀ fp F off p
  have hbranch : (Constraint.ltIdx p slot :: body ++ ctx)
      ∈ producerBranches registry refs ctx F slot := by
    rw [producerBranches]
    simp only [List.mem_flatMap]
    refine ⟨R₀, hsource, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨fp, hfpmem, ?_⟩
    rw [hnoclash]
    rfl
  have hivp : iv' p = j := by simp [iv']
  have matchedBodyHolds (σ : Bindings Sig)
      (hagree : ∀ id, (σ.lookup id).isSome →
        nqv id = (σ.toSubst id).eval tv') :
      ∀ c ∈ matchedRuleBody R₀ σ off p,
        c.holds registry dt tv' iv' :=
    matchedRuleBody_holds registry σ off p ntv iv' hjlen hivp htheory hsidej hpre₀
      hprem nqv hnq hagree
  refine ⟨_, hbranch, tv', iv', ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · -- the new ordering edge: the producing step is strictly earlier
    simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    have hslotne : slot ≠ p := by
      intro heq
      have hlt : slot.val < ctxSlotCeil ctx :=
        slot_lt_ctxSlotCeil hfismem (by simp [Constraint.timeMetas])
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    have hivslot : iv' slot = iv slot := by
      simp only [iv']
      rw [ite_eq_right hslotne]
    rw [hivp, hivslot]
    exact hji
  have conditionalBodyHolds :
      ∀ c ∈ producerConditionalBody R₀ fp F off p, c.holds registry dt tv' iv' := by
    intro c hc
    simp only [producerConditionalBody] at hc
    let empty : Bindings Sig := []
    let shifted := fp.subst (empty.toSubstOffset off)
    have hshift : shifted.eval tv' = fp.eval nqv :=
      toSubstOffset_eval empty off ntv nqv fp
        (fun _ _ hsome => by simp [empty, Bindings.lookup] at hsome)
    have hground : shifted.evalT registry.theory tv' = F.evalT registry.theory tv' := by
      calc
        shifted.evalT registry.theory tv' =
            fp.evalT registry.theory nqv :=
          congrArg registry.theory.normFact hshift
        _ = F.evalT registry.theory ntv := hcevTn
        _ = F.evalT registry.theory tv' := hFfreshEqT.symm
    obtain ⟨equations, hequations⟩ :=
      sourceFactEquations_complete_of_evalT_eq registry.theory hground
    simp only [empty, shifted] at hequations
    simp [hequations] at hc
    rcases hc with hc | hc
    · exact matchedBodyHolds empty
        (fun _ hsome => by simp [empty, Bindings.lookup] at hsome) c hc
    · obtain ⟨lhs, rhs, heqmem, hcEq⟩ := hc
      subst c
      simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
        FormulaAtom.evalT]
      exact sourceFactEquations_soundT registry.theory hequations hground
        (lhs, rhs) heqmem
  rcases List.mem_append.mp hc with hc | hc
  · simp only [body] at hc
    cases hgate : sharpFactGate registry F with
    | true =>
      simp only [hgate, ite_true] at hc
      cases hm : matchFactPat fp F [] with
      | some σ =>
          rw [hm] at hc
          have hsrc : fp.evalT registry.theory nqv = fp.eval nqv :=
            sharpFactGate_source hgate (registry.rule_mem_of_traces htr hjlen)
              htheory hsidej hpre₀ hprem hfpmem (GFactPattern.sameHead_of_evalT_eq _ hcevTn)
          have hqry : F.evalT registry.theory ntv = F.eval ntv :=
            sharpFactGate_query hgate hsteps tv hFmem
          have hFqv : fp.eval nqv = F.eval tv' := by
            rw [← hsrc, hcevTn, hqry, hFfreshEq]
          have hagree := val_agree_of_matchFact hm hFqv
          exact matchedBodyHolds σ
            (fun id hsome => hagree id (matchFactPat_dom hm id hsome)) c hc
      | none =>
          rw [hm] at hc
          exact conditionalBodyHolds c hc
    | false =>
      simp only [hgate, Bool.false_eq_true, ite_false] at hc
      exact conditionalBodyHolds c hc
  · rw [Constraint.holds_congr registry dt iv' c
      (fun id hid => freshVal_lt (Nat.lt_of_lt_of_le
        (le_ctxTermCeil_of_mem hc hid) (Nat.le_max_right _ _)))]
    rw [Constraint.holds_congr_iv registry dt ntv c
      (fun sourceSlot hslot => by
        have hlt : sourceSlot.val < ctxSlotCeil ctx := slot_lt_ctxSlotCeil hc hslot
        simp only [iv']
        rw [ite_eq_right (by
          intro heq
          rw [heq] at hlt
          exact Nat.lt_irrefl _ hlt)])]
    exact (Constraint.holds_normalizeTv registry dt tv iv c).mp (henv _ hc)

/-- **`producer` dispatch soundness**, on a valid trace `NR` keeps, for sources certified over
the traces `NR` keeps.  A successful checked AND-OR refinement
supplies one realised materialized source case.  If no refinement is attached,
or its reducer declines this context, soundness falls back to
`producerBranches_soundOn`. -/
theorem producer_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producer F) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkProducerReduction] at hred
  cases hslot : consumedSlot? F ctx with
  | none =>
      rw [hslot] at hred
      simp at hred
  | some slot =>
    rw [hslot] at hred
    have hfismem := consumedSlot?_mem hslot
    cases hrefined : (registry.resolveSources refs F).refined with
    | none =>
        rw [hrefined] at hred
        simp only [Option.some.injEq] at hred
        subst ctxs
        exact producerBranches_soundOn registry refs hrefs htr hn ctx F slot hfismem tv iv henv
    | some refined =>
        rw [hrefined] at hred
        simp only at hred
        cases halternatives : refined.alternatives ctx with
        | none =>
            rw [halternatives] at hred
            simp only [Option.some.injEq] at hred
            subst ctxs
            exact producerBranches_soundOn registry refs hrefs htr hn ctx F slot hfismem tv iv
              henv
        | some cases =>
            rw [halternatives] at hred
            simp only [Option.some.injEq] at hred
            subst ctxs
            obtain ⟨sourceCase, hcase, hreal⟩ :=
              (registry.resolveSources_soundOn hrefs F).refined refined hrefined htr hfu hn
                halternatives hfismem ⟨tv, iv, henv⟩
            refine ⟨sourceCase.materialize slot ctx, ?_, hreal⟩
            exact List.mem_map.mpr ⟨sourceCase, hcase, rfl⟩

/-- **`producer` dispatch soundness over every trace**, for sources certified over every trace:
`producer_soundOn` for the predicate that keeps every trace. -/
theorem producer_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producer F) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  producer_soundOn registry refs (NR := fun _ => True)
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) htr hfu trivial ctx F ctxs hred tv
    iv henv

/-- A positive equation of the context, in either orientation, holds modulo the theory. -/
theorem eqTerm_mem_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {lhs rhs : Sig.GTermPattern}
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

/-- **`decomposeResolved` soundness**: substituting the context's definitions keeps both sides
of its equation as they are modulo the theory (`resolveN_sound`); two applications of one
symbol under the gate have equal arguments (`sharpTermGate_decompose`), and the equation of
the substituted sides holds as the equation does. -/
theorem decomposeResolved_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (lhs rhs : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : decomposeResolved registry ctx lhs rhs = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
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
      ∃ ctx' ∈ [Constraint.eqTerm l r :: ctx], CtxRealized registry dt ctx' := by
    intro l r hlr
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlr
    · exact henv c hc
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
    lhs = l at hred heq
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
    rhs = r at hred heq
  have hdecompose : ∀ (f g : Sig.FunSym) (as bs : List Sig.GTermPattern),
      registry.theory.TermEq ((GTermPattern.func f as).eval tv)
        ((GTermPattern.func g bs).eval tv) →
      (if (sharpTermGate registry (.func f as) && decide (f = g ∧ as.length = bs.length)) = true
        then some [(as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
        else none) = some ctxs →
      ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
    intro f g as bs heq hred
    split_ifs at hred with hgate
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    obtain ⟨hgate, rfl, _hlen⟩ := hgate
    have hargs := sharpTermGate_decompose hgate tv heq
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      exact zip_apply_eq_of_map_eq _ _ as bs hargs e.1 e.2 hemem
    · exact henv c hc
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

/-- **`decomposeTermEq` soundness**: an equation the context records between two applications
of one symbol under the gate has equal arguments modulo the theory
(`sharpTermGate_decompose`); any other is read after the context's definitions are substituted
(`decomposeResolved_sound`). -/
theorem decomposeTermEq_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (lhs rhs : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.decomposeTermEq lhs rhs) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkDecomposeTermEqReduction] at hred
  split at hred
  · rename_i f as g bs
    split_ifs at hred with hcond hfg
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hgate, hcontains⟩ := hcond
    obtain ⟨rfl, _hlen⟩ := hfg
    have hargs := sharpTermGate_decompose hgate tv (eqTerm_mem_sound registry henv hcontains)
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      exact zip_apply_eq_of_map_eq _ _ as bs hargs e.1 e.2 hemem
    · exact henv c hc
  · exact decomposeResolved_sound registry ctx lhs rhs ctxs hred tv iv henv

/-- **`producerAt` soundness**, on a valid trace `NR` keeps, for sources certified over the
traces `NR` keeps: `producer_soundOn`, for the occurrence of the fact at the named slot. -/
theorem producerAt_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producerAt F slot) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkProducerAtReduction] at hred
  split_ifs at hred with hmem
  have hfismem : Constraint.factInState F slot ∈ ctx := List.contains_iff_mem.mp hmem
  cases hrefined : (registry.resolveSources refs F).refined with
  | none =>
      rw [hrefined] at hred
      simp only [Option.some.injEq] at hred
      subst ctxs
      exact producerBranches_soundOn registry refs hrefs htr hn ctx F slot hfismem tv iv henv
  | some refined =>
      rw [hrefined] at hred
      simp only at hred
      cases halternatives : refined.alternatives ctx with
      | none =>
          rw [halternatives] at hred
          simp only [Option.some.injEq] at hred
          subst ctxs
          exact producerBranches_soundOn registry refs hrefs htr hn ctx F slot hfismem tv iv henv
      | some cases =>
          rw [halternatives] at hred
          simp only [Option.some.injEq] at hred
          subst ctxs
          obtain ⟨sourceCase, hcase, hreal⟩ :=
            (registry.resolveSources_soundOn hrefs F).refined refined hrefined htr hfu hn
              halternatives hfismem ⟨tv, iv, henv⟩
          refine ⟨sourceCase.materialize slot ctx, ?_, hreal⟩
          exact List.mem_map.mpr ⟨sourceCase, hcase, rfl⟩

/-- **`producerAt` soundness over every trace**, for sources certified over every trace:
`producerAt_soundOn` for the predicate that keeps every trace. -/
theorem producerAt_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producerAt F slot) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  producerAt_soundOn registry refs (NR := fun _ => True)
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) htr hfu trivial ctx F slot ctxs
    hred tv iv henv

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

/-- **Reduction soundness on a valid trace `NR` keeps**, for sources certified over the traces
`NR` keeps.  Only the `producer` and `producerAt` arms read the sources' certificate, and `hn`. -/
theorem checkReduction_soundOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  cases r with
  | openExistsAction phi =>
    simp only [checkReduction, checkOpenExistsAction] at hred
    by_cases hm : Constraint.formula phi ∈ ctx
    · rw [ite_eq_left (by simpa using hm)] at hred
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
                      by_cases hslot : bodySlot = bound
                      · rw [ite_eq_left hslot] at hred
                        simp only [Option.some.injEq] at hred
                        subst hred
                        subst bodySlot
                        have hex : ∃ k, dt.actionAtIdx
                            (A.evalT registry.theory tv) k := by
                          simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                            TimeValuation.set] using henv _ hm
                        obtain ⟨k, hk⟩ := hex
                        let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
                        let iv' : TimeValuation := fun s => if s = p then k else iv s
                        refine ⟨Constraint.observed A p :: ctx, by simp [p],
                          tv, iv', ?_⟩
                        intro c hc
                        rcases List.mem_cons.mp hc with rfl | hc
                        · simpa [Constraint.observed, Constraint.holds,
                            NNFFormula.evalT, FormulaAtom.evalT, iv', p] using hk
                        · have hagree : ∀ s ∈ c.timeMetas, iv' s = iv s := by
                            intro s hs
                            have hlt : s.val < ctxSlotCeil ctx :=
                              slot_lt_ctxSlotCeil hc hs
                            simp only [iv']
                            rw [ite_eq_right (by
                              intro heq
                              rw [heq] at hlt
                              exact Nat.lt_irrefl _ hlt)]
                          rw [Constraint.holds_congr_iv registry dt tv c hagree]
                          exact henv _ hc
                      · rw [ite_eq_right hslot] at hred
                        simp at hred
                  | tLt _ _ | tEq _ _ | mEq _ _ => simp at hred
          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
              simp at hred
      | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ =>
          simp at hred
    · rw [ite_eq_right (by simpa using hm)] at hred
      simp at hred
  | decomposeFormula phi =>
    simp only [checkReduction, checkDecomposeFormula] at hred
    by_cases hm : Constraint.formula phi ∈ ctx
    · rw [ite_eq_left (by simpa using hm)] at hred
      cases phi with
      | and left right =>
        simp only [Option.some.injEq] at hred
        subst hred
        have hab : left.evalT registry.theory dt tv iv ∧
            right.evalT registry.theory dt tv iv := henv _ hm
        refine ⟨[.formula left, .formula right] ++ ctx, by simp, tv, iv, ?_⟩
        intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (h | h) | hc
        · subst c; exact hab.1
        · subst c; exact hab.2
        · exact henv _ hc
      | or left right =>
        simp only [Option.some.injEq] at hred
        subst hred
        have hab : left.evalT registry.theory dt tv iv ∨
            right.evalT registry.theory dt tv iv := henv _ hm
        rcases hab with hl | hr
        · refine ⟨[.formula left] ++ ctx, by simp, tv, iv, ?_⟩
          intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with rfl | hc
          · exact hl
          · exact henv _ hc
        · refine ⟨[.formula right] ++ ctx, by simp, tv, iv, ?_⟩
          intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with rfl | hc
          · exact hr
          · exact henv _ hc
      | tt | ff | atom _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ => simp at hred
    · rw [ite_eq_right (by simpa using hm)] at hred; simp at hred
  | producer F =>
      exact producer_soundOn registry refs hrefs htr hfu hn ctx F ctxs hred tv iv henv
  | producerAt F slot =>
      exact producerAt_soundOn registry refs hrefs htr hfu hn ctx F slot ctxs hred tv iv henv
  | instanceEq s t => exact instanceEq_sound registry refs htr ctx s t ctxs hred tv iv henv
  | nodeEq s t => exact nodeEq_sound registry ctx s t ctxs hred tv iv henv
  | splitNotBefore i j =>
      exact splitNotBefore_sound registry refs ctx i j ctxs hred tv iv henv
  | actionOrigin A => exact actionOrigin_sound registry refs htr ctx A ctxs hred tv iv henv
  | actionOriginAt A slot =>
      exact actionOriginAt_sound registry refs htr ctx A slot ctxs hred tv iv henv
  | splitEq a b => exact splitEq_sound registry refs ctx a b ctxs hred tv iv henv
  | splitAtoms l r => exact splitAtoms_sound registry refs ctx l r ctxs hred tv iv henv
  | conclusionEq F G s t =>
      exact conclusionEq_sound registry refs htr ctx F G s t ctxs hred tv iv henv
  | instantiate φ σ ρ =>
      exact checkInstantiateReduction_sound registry ctx φ σ ρ ctxs
        (by simpa [checkReduction] using hred) ⟨tv, iv, henv⟩
  | kuLog t s =>
      exact checkKuLogReduction_sound registry ctx t s ctxs
        (by simpa [checkReduction] using hred) ⟨tv, iv, henv⟩
  | kuFact t j =>
      exact checkKuFactReduction_sound registry htr ctx t j ctxs
        (by simpa [checkReduction] using hred) ⟨tv, iv, henv⟩
  | inLog t s =>
      exact checkInLogReduction_sound registry htr ctx t s ctxs
        (by simpa [checkReduction] using hred) ⟨tv, iv, henv⟩
  | kuImplicit t j => simp [checkReduction] at hred
  | kuUnique t i j => simp [checkReduction] at hred
  | kdUnique t i j => simp [checkReduction] at hred
  | kdBeforeKu t i j => simp [checkReduction] at hred
  | kdSource u s =>
      exact checkKdSourceReduction_sound registry htr ctx u s ctxs
        (by simpa [checkReduction] using hred) ⟨tv, iv, henv⟩
  | chainStep t c u s =>
      exact checkChainStepReduction_sound registry htr ctx t c u s ctxs
        (by simpa [checkReduction] using hred) ⟨tv, iv, henv⟩
  | openExistsMsg φ =>
      simp only [checkReduction, checkOpenExistsMsg] at hred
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
          set k : TermMetaId := ⟨ctxTermCeil ctx⟩ with hkdef
          set v := registry.theory.normTerm t with hvdef
          have hk : ∀ c ∈ ctx, ∀ y ∈ c.termMetas, y ≠ k := by
            intro c hc y hy hyk
            have := le_ctxTermCeil_of_mem hc hy
            rw [hyk] at this
            exact Nat.lt_irrefl _ this
          refine ⟨_, List.mem_singleton_self _, TermValuation.set tv k v, iv, ?_⟩
          intro c hc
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
          · rcases List.mem_append.mp hc with hc | hc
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
            · refine (Constraint.holds_congr registry dt iv c ?_).mpr (henv c hc)
              intro y hy
              simp [TermValuation.set, hk c hc y hy]
      | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | allT _ _ | exT _ _ =>
          simp at hred
  | consumerCollide nPat chain off =>
      exact consumerCollide_sound registry refs htr hfu ctx nPat chain off ctxs hred tv iv henv
  | consumes A L off =>
    cases L with
    | In t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.In t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | Out t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.Out t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | KD t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.KD t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | KU t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.KU t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | ProtoFact f ts =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.ProtoFact f ts) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | Fr nPat =>
      -- recover the chosen slot and the side conditions
      simp only [checkReduction, checkConsumesReduction] at hred
      -- the matched slot comes from a `filterMap … |>.head?`
      set slots := (ctx.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) =>
            if A' = A then some slot else none
        | _ => none) with hslots
      cases hhd : slots.head? with
      | none => erw [hhd] at hred; simp at hred
      | some slot =>
        erw [hhd] at hred
        by_cases hcond : (decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckCS registry A (.Fr nPat) off) = true
        · simp only [ite_eq_left hcond, Option.some.injEq] at hred
          -- ctxs = [frPremise nPat slot :: ctx]
          subst hred
          -- extract the conditions
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hoff, hfrm⟩, hlin⟩, hchk⟩ := hcond
          have hhd' : (ctx.filterMap fun c => match c with
              | .formula (.atom true (.action A' slot)) =>
                  if A' = A then some slot else none
              | _ => none).head? = some slot := by
            rw [← hslots]
            exact hhd
          have hc0mem : Constraint.observed A slot ∈ ctx := observed_slot_mem hhd'
          -- the realised observation at slot
          have hobsT : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
            henv _ hc0mem
          -- apply the verified consume primitive, modulo the theory
          have hc := actionConsumesFactCS_sound registry hoff hlin hchk htr tv hobsT
          rw [GFactPattern.evalT_freshVal registry.theory hfrm,
            ← GFactPattern.evalT_normalize_valuation registry.theory (.Fr nPat) tv] at hc
          -- hc : (Fr nPat).evalT registry.theory tv ∈ filterLinear dt[iv slot].premise
          -- the single produced branch is the realised one
          refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
          intro c hc'
          rcases List.mem_cons.mp hc' with h | h
          · subst h
            exact ⟨hobsT.1, hc⟩
          · exact henv c h
        · simp only [ite_eq_right hcond] at hred; exact absurd hred (by simp)
  | freshUnique nPat =>
    simp only [checkReduction, checkFreshUniqueReduction] at hred
    by_cases hwfB : RegistryEvidence.frFromFresh (registry := registry) = true
    · rw [ite_eq_left hwfB] at hred
      -- the slots with `frPremise n' ·` for an `n'` naming the same nonce as `nPat`
      have hfslots : ∀ u, u ∈ (ctx.filterMap fun c => match c with
          | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
          | _ => none) → Constraint.holds registry dt tv iv (.frPremise nPat u) := by
        intro u hu
        rw [List.mem_filterMap] at hu
        obtain ⟨c0, hc0mem, hc0eq⟩ := hu
        cases c0 with
        | formula _ => simp at hc0eq
        | frPremise n' s' =>
          by_cases hn : sameNonce registry ctx nPat n' = true
          · simp only [hn, ite_true, Option.some.injEq] at hc0eq
            subst hc0eq
            obtain ⟨hl, hm⟩ := henv _ hc0mem
            refine ⟨hl, ?_⟩
            have hval := sameNonce_sound registry henv hn
            simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
              GFactPattern.eval, hval] using hm
          · simp only [hn] at hc0eq; exact absurd hc0eq (by simp)
        | factInState _ _ => simp at hc0eq
        | premiseAt _ _ => simp at hc0eq
        | termCondition _ => simp at hc0eq
        | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0eq
      -- the pruned pair list is nonempty, and every pair's slots consume `Fr nPat`
      by_cases hne : ((slotPairs (ctx.filterMap fun c => match c with
          | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
          | _ => none)).filter (fun p => p.1 != p.2)).isEmpty = true
      · erw [ite_eq_left hne] at hred; exact absurd hred (by simp)
      · erw [ite_eq_right hne] at hred
        simp only [Option.some.injEq] at hred
        subst hred
        refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
        intro c hc'
        rcases List.mem_append.mp hc' with h | h
        · rw [List.mem_map] at h
          obtain ⟨p, hp, rfl⟩ := h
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
        · exact henv c h
    · simp only [Bool.not_eq_true] at hwfB
      rw [ite_eq_right (by simp [hwfB])] at hred; simp at hred
  | stepActionEq A₁ A₂ =>
    simp only [checkReduction, checkStepActionEqReduction] at hred
    cases hhd₁ : (ctx.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) => if A' = A₁ then some slot else none
        | _ => none).head? with
    | none => erw [hhd₁] at hred; simp at hred
    | some s =>
      erw [hhd₁] at hred
      cases hhd₂ : (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) => if A' = A₂ then some slot else none
          | _ => none).head? with
      | none => erw [hhd₂] at hred; simp at hred
      | some t =>
        erw [hhd₂] at hred
        by_cases heqc : (decide (s = t)
            || ctx.contains (.formula (.atom true (.tEq s t)))
            || ctx.contains (.formula (.atom true (.tEq t s)))) = true
        · simp only [ite_eq_left heqc] at hred
          cases hhdr : (ctx.filterMap fun c => match c with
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
                  henv _ (observed_slot_mem hhd₁)
                have hobs₂ : dt.actionAtIdx (A₂.evalT registry.theory tv) (iv t) :=
                  henv _ (observed_slot_mem hhd₂)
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
                obtain ⟨hulen, hurule⟩ := henv _ hrmem
                obtain ⟨hlen₁, hmemL₁raw⟩ := hobs₁
                have htheory₁ := registry.step_theory htr hlen₁
                have hmemL₁ : A₁.evalT registry.theory tv ∈
                    (dt[iv s]'hlen₁).label := by
                  simpa [GActionPattern.evalT, htheory₁,
                    registry.theory.normAction_idempotent] using hmemL₁raw
                have hidx : iv s = iv u := by
                  rcases hu with rfl | rfl
                  · rfl
                  · exact hst
                have hrules : (dt[iv s]'hlen₁).lawfulRule = r := by
                  rw [step_eq_of_idx_eq dt hlen₁ hulen hidx]
                  exact hurule
                have hmemL₂ : A₂.evalT registry.theory tv ∈
                    (dt[iv s]'hlen₁).label := by
                  obtain ⟨hlen₂, hm₂raw⟩ := hobs₂
                  have htheory₂ := registry.step_theory htr hlen₂
                  have hm₂ : A₂.evalT registry.theory tv ∈
                      (dt[iv t]'hlen₂).label := by
                    simpa [GActionPattern.evalT, htheory₂,
                      registry.theory.normAction_idempotent] using hm₂raw
                  rw [step_eq_of_idx_eq dt hlen₁ hlen₂ hst]
                  exact hm₂
                rw [GStep.mem_label] at hmemL₁ hmemL₂
                obtain ⟨ap₁, hap₁, he₁⟩ := hmemL₁
                obtain ⟨ap₂, hap₂, he₂⟩ := hmemL₂
                have hcl₁ : registry.theory.clashAction ap₁ A₁ = false := by
                  by_contra hcl
                  simp only [Bool.not_eq_false] at hcl
                  have he₁' : ap₁.evalT registry.theory
                      (dt[iv s]'hlen₁).valuation = A₁.evalT registry.theory tv := by
                    simpa [htheory₁] using he₁
                  exact registry.theory.clashAction_sound hcl _ tv he₁'
                have hcl₂ : registry.theory.clashAction ap₂ A₂ = false := by
                  by_contra hcl
                  simp only [Bool.not_eq_false] at hcl
                  have he₂' : ap₂.evalT registry.theory
                      (dt[iv s]'hlen₁).valuation = A₂.evalT registry.theory tv := by
                    simpa [htheory₁] using he₂
                  exact registry.theory.clashAction_sound hcl _ tv he₂'
                simp only [uniqueEmitterPair, Bool.and_eq_true,
                  decide_eq_true_eq] at huniq
                obtain ⟨hle, hfeq⟩ := huniq
                have hm₁ : ap₁ ∈ r.rule.actions.filter
                    (fun ap => !registry.theory.clashAction ap A₁) :=
                  List.mem_filter.mpr ⟨hrules ▸ hap₁, by simp [hcl₁]⟩
                have hm₂ : ap₂ ∈ r.rule.actions.filter
                    (fun ap => !registry.theory.clashAction ap A₁) := by
                  rw [hfeq]
                  exact List.mem_filter.mpr ⟨hrules ▸ hap₂, by simp [hcl₂]⟩
                have hap : ap₁ = ap₂ := eq_of_mem_length_le_one hle hm₁ hm₂
                have hAeq : A₁.evalT registry.theory tv =
                    A₂.evalT registry.theory tv := by
                  have he₁' : ap₁.evalT registry.theory
                      (dt[iv s]'hlen₁).valuation = A₁.evalT registry.theory tv := by
                    simpa [htheory₁] using he₁
                  have he₂' : ap₂.evalT registry.theory
                      (dt[iv s]'hlen₁).valuation = A₂.evalT registry.theory tv := by
                    simpa [htheory₁] using he₂
                  rw [← he₁', ← he₂', hap]
                refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
                intro c hc
                rcases List.mem_append.mp hc with hc | hc
                · rw [List.mem_map] at hc
                  obtain ⟨e, hemem, rfl⟩ := hc
                  simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT]
                  exact actionArgEquations_soundT registry.theory heqs hAeq e hemem
                · exact henv _ hc
            · simp only [ite_eq_right huniq] at hred
              exact absurd hred (by simp)
        · simp only [ite_eq_right heqc] at hred
          exact absurd hred (by simp)
  | rewriteObserved A src dst =>
    simp only [checkReduction, checkRewriteObservedReduction] at hred
    cases hhd : (ctx.filterMap fun c => match c with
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
          henv _ (observed_slot_mem hhd)
        have heq : registry.theory.TermEq (src.eval tv) (dst.eval tv) := by
          simp only [Bool.or_eq_true] at hcond
          rcases hcond with h | h
          · have hmem := henv _ (by
              simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
            simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
              FormulaAtom.evalT] using hmem
          · have hmem := henv _ (by
              simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
            exact (by simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
              FormulaAtom.evalT] using hmem :
                registry.theory.TermEq (dst.eval tv) (src.eval tv)).symm
        refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT,
            FormulaAtom.evalT]
          rw [GActionPattern.evalT_replaceP registry.theory heq A]
          exact hobs
        · exact henv _ hc
      · simp only [ite_eq_right hcond] at hred
        exact absurd hred (by simp)
  | rewriteFact F src dst =>
    simp only [checkReduction, checkRewriteFactReduction] at hred
    cases hhd : consumedSlot? F ctx with
    | none => rw [hhd] at hred; simp at hred
    | some slot =>
      rw [hhd] at hred
      by_cases hcond : (ctx.contains (Constraint.eqTerm src dst)
          || ctx.contains (Constraint.eqTerm dst src)) = true
      · simp only [ite_eq_left hcond, Option.some.injEq] at hred
        subst hred
        have hfact := henv _ (consumedSlot?_mem hhd)
        have heq : registry.theory.TermEq (src.eval tv) (dst.eval tv) := by
          simp only [Bool.or_eq_true] at hcond
          rcases hcond with h | h
          · have hmem := henv _ (by
              simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
            simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
              FormulaAtom.evalT] using hmem
          · have hmem := henv _ (by
              simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
            exact (by simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
              FormulaAtom.evalT] using hmem :
                registry.theory.TermEq (dst.eval tv) (src.eval tv)).symm
        refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [Constraint.holds]
          obtain ⟨state, hsteps, hmem⟩ := hfact
          refine ⟨state, hsteps, ?_⟩
          rw [GFactPattern.evalT_replaceP registry.theory heq F]
          exact hmem
        · exact henv _ hc
      · simp only [ite_eq_right hcond] at hred
        exact absurd hred (by simp)
  | decomposeTermEq lhs rhs =>
      exact decomposeTermEq_sound registry refs ctx lhs rhs ctxs hred tv iv henv
  | openExistsFormula phi =>
    simp only [checkReduction, checkOpenExistsFormula] at hred
    by_cases hm : Constraint.formula phi ∈ ctx
    · rw [ite_eq_left (by simpa using hm)] at hred
      cases phi with
      | exT bound body =>
        have hred' : (match conjSignedAtoms body with
            | some atoms =>
                some [atoms.map (fun sa =>
                  Constraint.formula (.atom sa.1
                    (sa.2.renameSlot bound ⟨ctxSlotCeil ctx⟩))) ++ ctx]
            | none => openExistsGeneral ctx bound body) = some ctxs := hred
        cases hatoms : conjSignedAtoms body with
        | none =>
          rw [hatoms] at hred'
          exact openExistsGeneral_sound registry hm hred' tv iv henv
        | some atoms =>
          rw [hatoms] at hred'
          simp only [Option.some.injEq] at hred'
          subst hred'
          have hex : ∃ k, body.evalT registry.theory dt tv (iv.set bound k) :=
            henv _ hm
          obtain ⟨k, hk⟩ := hex
          let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
          let iv' : TimeValuation := fun s => if s = p then k else iv s
          refine ⟨_, List.mem_singleton.mpr rfl, tv, iv', ?_⟩
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [List.mem_map] at hc
            obtain ⟨⟨b, a⟩, hsamem, rfl⟩ := hc
            have hbase := conjSignedAtoms_sound registry.theory hatoms hk _ hsamem
            have hdst : iv' p = TimeValuation.set iv bound k bound := by
              simp [iv', TimeValuation.set]
            have hagree : ∀ s ∈ a.toTrace.timeMetas, s ≠ bound →
                iv' s = TimeValuation.set iv bound k s := by
              intro s hs hsb
              have hlt : s.val < ctxSlotCeil ctx := by
                apply slot_lt_ctxSlotCeil hm
                show s ∈ (NNFFormula.exT bound body).timeMetas
                simpa [NNFFormula.timeMetas, NNFFormula.toTrace,
                  TraceFormula.timeMetas] using
                  conjSignedAtoms_timeMetas hatoms _ hsamem s hs
              simp only [iv', TimeValuation.set]
              rw [ite_eq_right (by
                  intro hsp
                  rw [hsp] at hlt
                  exact Nat.lt_irrefl _ hlt),
                ite_eq_right hsb]
            have hEq := FormulaAtom.renameSlot_evalT registry.theory
              (dt := dt) (tv := tv) a hdst hagree
            show (NNFFormula.atom b (a.renameSlot bound p)).evalT
              registry.theory dt tv iv'
            cases b
            · simp only [NNFFormula.evalT, hEq]
              exact hbase
            · simp only [NNFFormula.evalT, hEq]
              exact hbase
          · have hagree : ∀ s ∈ c.timeMetas, iv' s = iv s := by
              intro s hs
              have hlt : s.val < ctxSlotCeil ctx := slot_lt_ctxSlotCeil hc hs
              simp only [iv']
              rw [ite_eq_right (by
                intro heq
                rw [heq] at hlt
                exact Nat.lt_irrefl _ hlt)]
            rw [Constraint.holds_congr_iv registry dt tv c hagree]
            exact henv _ hc
      | tt => simp at hred
      | ff => simp at hred
      | atom _ _ => simp at hred
      | and _ _ => simp at hred
      | or _ _ => simp at hred
      | allM _ _ _ => simp at hred
      | exM _ _ _ => simp at hred
      | allT _ _ => simp at hred
    · rw [ite_eq_right (by simpa using hm)] at hred
      simp at hred
  | chainUnique A nPat chain off =>
    simp only [checkReduction, checkChainUniqueReduction] at hred
    by_cases hgate : (RegistryEvidence.frFromFresh (registry := registry)
        && decide (metaCeil A.metas ≤ off)
        && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
        && chainLinks registry nPat chain
        && actionConsumesFactCheckCS registry A (chainTop nPat chain) off) = true
    · rw [ite_eq_left hgate] at hred
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
      obtain ⟨⟨⟨⟨hwfB, hoffA⟩, hnoff⟩, hlinks⟩, hca⟩ := hgate
      have hoslots : ∀ u, u ∈ (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none) → Constraint.observed A u ∈ ctx := by
        intro u hu
        rw [List.mem_filterMap] at hu
        obtain ⟨c0, hc0mem, hc0eq⟩ := hu
        cases c0 with
        | frPremise _ _ => simp at hc0eq
        | factInState _ _ => simp at hc0eq
        | premiseAt _ _ => simp at hc0eq
        | termCondition _ => simp at hc0eq
        | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0eq
        | formula phi =>
          cases phi with
          | atom pol a =>
            cases pol with
            | false => simp at hc0eq
            | true =>
              cases a with
              | tLt _ _ => simp at hc0eq
              | tEq _ _ => simp at hc0eq
              | mEq _ _ => simp at hc0eq
              | action A' s' =>
                by_cases hA : A' = A
                · subst hA
                  simp only [ite_true, Option.some.injEq] at hc0eq
                  subst hc0eq
                  exact hc0mem
                · simp only [ite_eq_right hA] at hc0eq
                  exact absurd hc0eq (by simp)
          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _
          | exT _ _ => simp at hc0eq
      generalize hfs : (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none) = fl at hred ⊢
      match fl, hfs, hred with
      | [], _, hred => exact absurd hred (by simp)
      | s :: rest, hfs, hred =>
        simp only at hred
        cases hht : (rest.filter (· ≠ s)).head? with
        | none => rw [hht] at hred; exact absurd hred (by simp)
        | some t =>
          rw [hht] at hred
          simp only [Option.some.injEq] at hred
          subst hred
          have hsmem : Constraint.observed A s ∈ ctx :=
            hoslots s (by rw [hfs]; exact List.mem_cons_self)
          have htin : t ∈ rest.filter (· ≠ s) := List.mem_of_mem_head? hht
          have htmem : Constraint.observed A t ∈ ctx :=
            hoslots t (by
              rw [hfs]
              exact List.mem_cons_of_mem _ (List.mem_of_mem_filter htin))
          have hoaT : dt.actionAtIdx (A.evalT registry.theory tv) (iv s) :=
            henv _ hsmem
          have hobT : dt.actionAtIdx (A.evalT registry.theory tv) (iv t) :=
            henv _ htmem
          have heq : iv s = iv t :=
            chainCollisionCS_sound registry (RegistryEvidence.frFromFresh_sound hwfB)
              hoffA hoffA hnoff hlinks hca hca htr hfu tv hoaT hobT
          refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
          intro c hc'
          rcases List.mem_cons.mp hc' with h | h
          · subst h
            by_cases hst : s.val ≤ t.val
            · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
                FormulaAtom.evalT] using heq
            · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT,
                FormulaAtom.evalT] using heq.symm
          · exact henv c h
    · rw [ite_eq_right hgate] at hred
      exact absurd hred (by simp)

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

/-- **Per-step refutation.**  The branch/implication form of `checkReduction_sound`,
packaged for tactic use: to refute a realised context it suffices to refute *every*
successor case the reduction produces.  This is exactly the composition
`checkPlanList_sound` performs at a `reduce` node, exposed so an interactive tactic
can apply one reduction and hand each successor context back as a subgoal. -/
theorem checkReduction_step (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx r = some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False :=
  fun hreal =>
    let ⟨ctx', hmem, hreal'⟩ :=
      checkReduction_sound registry refs hrefs htr hfu ctx r ctxs hred hreal
    hcases ctx' hmem hreal'

/-- **The syntactic contra closer is sound**: a context the syntactic closer discharges is
unrealizable.  Extracted from `checkPlan_sound`'s leaf case so that branch pruning
(a reduce node may omit sub-plans for contra-closable branches) can reuse it. -/
theorem checkCloserF_contra_sound' (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig) (fs cs : Bool)
    (hfs : fs = true → registry.theory.FreshSafe)
    (hcs : cs = true → registry.theory.ConstructorStructural)
    (hchk : checkCloserF fs ctx .contra cs = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkCloserF, Bool.or_eq_true] at hchk
  rcases hchk with (((((hcomp | hforall) | hrules) | hfreshFunction) |
    hequalSlotRules) | horEscape) | hfreshPattern
  · rw [List.any_eq_true] at hcomp
    obtain ⟨c0, hc0mem, hc0⟩ := hcomp
    cases c0 with
    | frPremise _ _ => simp at hc0
    | factInState _ _ => simp at hc0
    | premiseAt _ _ => simp at hc0
    | termCondition _ => simp at hc0
    | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0
    | formula phi =>
      cases phi with
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp at hc0
      | atom polarity atom =>
          cases polarity with
          | true => simp at hc0
          | false =>
            simp only [List.contains_eq_mem, decide_eq_true_eq] at hc0
            have hn := henv _ hc0mem
            have hp := henv _ hc0
            exact hn hp
  · rw [List.any_eq_true] at hforall
    obtain ⟨d, hdmem, hd⟩ := hforall
    rw [Bool.and_eq_true, List.any_eq_true] at hd
    obtain ⟨-, c0, hc0mem, hc0⟩ := hd
    cases c0 with
    | frPremise _ _ => simp at hc0
    | factInState _ _ => simp at hc0
    | premiseAt _ _ => simp at hc0
    | termCondition _ => simp at hc0
    | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0
    | formula phi =>
      cases phi with
      | atom polarity atom =>
        cases polarity with
        | false => simp at hc0
        | true =>
          cases atom with
          | action A slot =>
            exact checkUniversalNegativeAction_sound dt tv iv A slot d
              (henv _ hc0mem) (henv _ hdmem) hc0
          | tLt _ _ => simp at hc0
          | tEq _ _ => simp at hc0
          | mEq _ _ => simp at hc0
      | tt => simp at hc0
      | ff => simp at hc0
      | and _ _ => simp at hc0
      | or _ _ => simp at hc0
      | allM _ _ _ => simp at hc0
      | exM _ _ _ => simp at hc0
      | allT _ _ => simp at hc0
      | exT _ _ => simp at hc0
  · rw [List.any_eq_true] at hrules
    obtain ⟨c0, hc0mem, hc0⟩ := hrules
    cases c0 with
    | formula _ => simp at hc0
    | frPremise _ _ => simp at hc0
    | factInState _ _ => simp at hc0
    | premiseAt _ _ => simp at hc0
    | termCondition _ => simp at hc0
    | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0
    | ruleAt rule slot =>
      rw [List.any_eq_true] at hc0
      obtain ⟨d, hdmem, hd⟩ := hc0
      cases d with
      | formula _ => simp at hd
      | frPremise _ _ => simp at hd
      | factInState _ _ => simp at hd
      | premiseAt _ _ => simp at hd
      | termCondition _ => simp at hd
      | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hd
      | ruleAt other otherSlot =>
        simp only [decide_eq_true_eq] at hd
        obtain ⟨rfl, hne⟩ := hd
        obtain ⟨hrlen, hrule⟩ := henv _ hc0mem
        obtain ⟨holen, hother⟩ := henv _ hdmem
        exact hne (hother.symm.trans hrule)
  · rw [List.any_eq_true] at hfreshFunction
    obtain ⟨c0, hc0mem, hc0⟩ := hfreshFunction
    cases c0 with
    | formula _ => simp at hc0
    | frPremise _ _ => simp at hc0
    | factInState _ _ => simp at hc0
    | premiseAt _ _ => simp at hc0
    | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0
    | termCondition condition =>
      cases condition with
      | isConst _ => simp at hc0
      | isFresh fresh =>
        rw [List.any_eq_true] at hc0
        obtain ⟨d, hdmem, hd⟩ := hc0
        exact checkFreshFunctionEqualityF_sound dt tv iv fresh d hfs hcs
          (henv _ hc0mem) (henv _ hdmem) hd
  · exact checkRuleMismatchAtEqualSlots_sound dt tv iv ctx henv hequalSlotRules
  · rw [List.any_eq_true] at horEscape
    obtain ⟨d0, hd0mem, hd0⟩ := horEscape
    exact checkUniversalNegativeOrEscape_sound dt tv iv ctx henv d0 hd0mem hd0
  · rw [List.any_eq_true] at hfreshPattern
    obtain ⟨c0, hc0mem, hc0⟩ := hfreshPattern
    cases c0 with
    | formula _ => simp at hc0
    | frPremise _ _ => simp at hc0
    | factInState _ _ => simp at hc0
    | premiseAt _ _ => simp at hc0
    | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ => simp at hc0
    | termCondition condition =>
      cases condition with
      | isConst _ => simp at hc0
      | isFresh fresh =>
        have hfresh := henv _ hc0mem
        simp only [Constraint.holds, GTermCondition.evalT] at hfresh
        exact freshClashPattern_norm_not_fresh registry.theory hfs hcs fresh tv hc0 hfresh

/-- **The gated closer is sound at the registry's own `freshSafe` flag** — the instance the
plan checker runs.  Disjuncts 4 and 7 fire only when the flag certifies `FreshSafe`. -/
theorem checkCloserF_contra_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig)
    (hchk : checkCloserF registry.theory.freshSafe ctx .contra
      registry.theory.constructorStructural = true)
    (hreal : CtxRealized registry dt ctx) : False :=
  checkCloserF_contra_sound' registry ctx _ _ registry.theory.freshSafe_of_flag
    registry.theory.constructorStructural_spec hchk hreal

/-- **The ungated contra closer is sound under a `FreshSafe` theory.**  Without
`FreshSafe` it is not: see the weak-theory counterexample to disjunct 4. -/
theorem checkCloser_contra_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig)
    (hfs : registry.theory.FreshSafe)
    (hchk : checkCloser ctx .contra = true)
    (hreal : CtxRealized registry dt ctx) : False :=
  checkCloserF_contra_sound' registry ctx true false (fun _ => hfs) (by simp)
    (by rw [checkCloserF_true]; exact hchk) hreal

/-- **The closer the plan checker runs is sound**: either the theory-blind closer fires
(`checkCloser_contra_sound`), or the branch retains an equation that is contradictory
modulo the registry's theory (`clashEquation_sound`), or substituting the branch's
equations and comparing open terms modulo the theory exposes a contradiction
(`openContra_sound`), or a term cannot have the shape its sort or an equation requires
(`sortedClash_sound`), or distinct fresh names cannot satisfy an equation
(`atomDistinctClash_sound`), or an action happens before a time that rules it out
(`timeGuardClash_sound`), or the context orders the slots of a negated ordering atom
(`orderClash_sound`), or its orderings contain a cycle (`cyclicOrder_sound`), or it negates
the equality of two slots it identifies (`slotEqClash_sound`), or it orders a slot between two
it says no step lies between (`adjacentClash_sound`), or it equates a metavariable with a term
that has it strictly inside (`occursClash_sound`). -/
theorem checkCloserT_contra_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig)
    (hchk : checkCloserT registry ctx .contra = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  simp only [checkCloserT, Bool.or_eq_true] at hchk
  rcases hchk with
    (((((((((hsyn | hclash) | hopen) | hsorted) | hdist) | htime) | horder) | hcycle) | hslot)
      | hadj) | hoccurs
  · exact checkCloserF_contra_sound registry ctx hsyn hreal
  · exact clashEquation_sound registry ctx hclash hreal
  · exact openContra_sound registry ctx hopen hreal
  · exact sortedClash_sound registry ctx hsorted hreal
  · exact atomDistinctClash_sound registry ctx hdist hreal
  · exact timeGuardClash_sound registry ctx htime hreal
  · exact orderClash_sound registry ctx horder hreal
  · exact cyclicOrder_sound registry ctx hcycle hreal
  · exact slotEqClash_sound registry ctx hslot hreal
  · exact adjacentClash_sound registry ctx hadj hreal
  · exact occursClash_sound registry ctx hoccurs hreal

/-- Pruned-branch soundness: a realized context still realizes one of the *surviving*
branches — the dropped ones are contra-closable, hence unrealizable
(`checkCloser_contra_sound`). -/
theorem checkReductionPruned_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionPruned registry refs ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  rw [checkReductionPruned] at hred
  rcases hfull : checkReduction registry refs ctx r with _ | full <;> rw [hfull] at hred
  · exact Option.noConfusion rfl (heq_of_eq hred)
  simp only [Option.map_some, Option.some.injEq] at hred
  subst hred
  obtain ⟨ctx', hmem, hreal'⟩ :=
    checkReduction_sound registry refs hrefs htr hfu ctx r full hfull hreal
  refine ⟨ctx', List.mem_filter.mpr ⟨hmem, ?_⟩, hreal'⟩
  by_contra hcl
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hcl
  exact checkCloserF_contra_sound registry ctx' hcl hreal'

mutual
/-- **The structural checker is sound.**  Proved by induction on the `Plan` (mutually
with `checkPlanList_sound`), mirroring `checkPlan`'s recursion: if `checkPlan` accepts
a plan in a *realised* context, that context is inconsistent (`False`).
* `close contra`: `checkCloserT` exhibits either complementary formula atoms,
  an observed action forbidden by a universal negative, two distinct rules
  assigned to the same or provably equal slots, a fresh term equated with a
  function application, a retained equation refuted modulo the registry's
  equational theory (`clashEquation`), a contradiction once the equations are
  substituted and open terms compared modulo the theory (`openContra`), a sort or
  head clash (`sortedClash`), an equation distinct fresh names cannot satisfy
  (`atomDistinctClash`), an action ordered before a time guard's bound
  (`timeGuardClash`), a negated ordering atom the context orders (`orderClash`), a cycle
  among its orderings (`cyclicOrder`), a negated equality of two slots it identifies
  (`slotEqClash`), a slot ordered between two that no step lies between (`adjacentClash`), or
  an equation of a metavariable with a term that has it strictly inside (`occursClash`); their
  realisations clash.
* `reduce r cases`: `checkReduction` produces *some* realised case-context
  (`checkReduction_sound`, `∃`), and since `checkPlanList` accepted every case, the
  IH (`checkPlanList_sound`) closes that realised one. -/
theorem checkPlan_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig),
      checkPlan registry refs ctx plan = true → CtxRealized registry dt ctx → False
  | .close c, ctx, hchk, hreal => by
    cases c with
    | contra =>
      exact checkCloserT_contra_sound registry ctx (by simpa [checkPlan] using hchk) hreal
  | .reduce r cases, ctx, hchk, hreal => by
    -- `checkPlan (reduce r cases) = true` ⟹ `checkReduction = some ctxs`, lengths match,
    -- and `checkPlanList ctxs cases` (every case accepted).
    simp only [checkPlan] at hchk
    cases hred : checkReductionPruned registry refs ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hlen, hlist⟩ := hchk
      -- the actual firing branch is realised and survives the pruning (∃, not ∀)
      exact checkPlanList_sound registry refs hrefs htr hfu ctxs cases hlist hlen
        (checkReductionPruned_sound registry refs hrefs htr hfu ctx r ctxs hred hreal)
/-- Companion induction for `checkPlan_sound`: `checkPlanList` accepts *every*
`(ctx, plan)` pair, and *some* context is realised (`∃` — for a branching reduction,
the branch of the rule that actually fired); the realised context's paired plan is
accepted, so `checkPlan_sound` on it derives `False`.  Recurses structurally through
the lists to locate the realised branch; the length match keeps `ctxs`/`cases`
aligned so the realised context always has a paired plan. -/
theorem checkPlanList_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      checkPlanList registry refs ctxs cases = true →
      ctxs.length = cases.length →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, hchk, hlen, hex => by
    simp only [checkPlanList, Bool.and_eq_true] at hchk
    obtain ⟨ctx', hmem, hreal'⟩ := hex
    rcases List.mem_cons.mp hmem with h | h
    · exact checkPlan_sound registry refs hrefs htr hfu plan ctx hchk.1 (h ▸ hreal')
    · exact checkPlanList_sound registry refs hrefs htr hfu rest plans hchk.2
        (by simpa using hlen) ⟨ctx', h, hreal'⟩
  | [], [], _, _, hex => by obtain ⟨_, hmem, _⟩ := hex; exact absurd hmem (by simp)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
end

end Tamalean.Core.Refutation.Checker
