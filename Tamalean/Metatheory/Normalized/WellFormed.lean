module

import Tamalean.Metatheory.Normalized.ConstructorLaws
public import Tamalean.Metatheory.Normalized.DestructorFreeSound
import Tamalean.Metatheory.Normalized.Origination

/-!
# Reachable terms are well-formed

The rule validator checks that a rule's patterns apply every function symbol at its declared
arity (`GProtocolRule.wellFormed`), but a step's valuation is an arbitrary total function, so a
metavariable may be instantiated with an application at the wrong arity (`LIMITATIONS.md`,
§7.1).  What a trace records is the normalized instance, and for the registries whose
normalizer is structural this file proves that every term of every reachable state and of
every trace label is well-formed (`GTerm.wellFormed`):

* `hgr` — the registry is variable-originating and constructor-only (`GRuleRegistry.Grounded`,
  decidable): every metavariable of a conclusion or an action occurs in a premise, or is pinned to
  a fresh name or a public constant by a side condition, and no rule applies a destructor symbol;
* `hstr` — the normalizer is structural (`GTheory.ConstructorStructural`): it fixes the atoms
  and is argument-wise at every symbol that is not a destructor, as the carrier of a model
  without an equational builtin or ground equations is.

The proof is the destructor-freeness invariant's (`DestructorFree.lean`, §7–§9) for the other
half of a term's shape: under a structural normalizer, normalizing an instance of a
constructor-only pattern normalizes its valuation (`GTermPattern.normTerm_eval_of_structural`),
so a conclusion's terms are instances of well-formed patterns at normalized values, and those
values are subterms of the premises' (or atoms).

The fresh-names redundancy criterion (`RedundancyFresh.lean`) rests on the same invariant, for
every carrier with the construction laws (`Constructible.lean`, which generalizes this file's
proof): a message the attacker deconstructed without a fresh name in it is rebuilt from public
names by the construction rules, which build applications at their declared arities only.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-! ## Well-formed terms -/

@[simp] theorem GTerm.wellFormedList_eq (ts : List (GTerm TSig)) :
    GTerm.wellFormedList ts = ts.all GTerm.wellFormed := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [GTerm.wellFormedList]

@[simp] theorem GTerm.wellFormed_fresh (n : Nat) :
    (GTerm.fresh (TSig := TSig) (V := Empty) n).wellFormed = true :=
  rfl

@[simp] theorem GTerm.wellFormed_const (c : String) :
    (GTerm.const (TSig := TSig) (V := Empty) c).wellFormed = true :=
  rfl

theorem GTerm.wellFormed_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).wellFormed =
      (args.length == TSig.funArity f && args.all GTerm.wellFormed) := by
  rw [show (GTerm.func f args).wellFormed
        = (args.length == TSig.funArity f && GTerm.wellFormedList args) from rfl,
    GTerm.wellFormedList_eq]

/-- A subterm of a well-formed term is well-formed. -/
theorem GTerm.wellFormed_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (ht : t.wellFormed = true) : u.wellFormed = true := by
  induction hsub with
  | refl => exact ht
  | @func f args a ha _ ih =>
      refine ih ?_
      rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at ht
      exact ht.2 a ha

/-- A fresh name is well-formed. -/
theorem GTerm.wellFormed_of_isFresh {t : GTerm TSig} (h : t.IsFresh) : t.wellFormed = true := by
  cases t with
  | metaVar e => exact e.elim
  | fresh => rfl
  | const => exact absurd h id
  | func => exact absurd h id

/-- A public constant is well-formed. -/
theorem GTerm.wellFormed_of_isConst {t : GTerm TSig} (h : t.IsConst) : t.wellFormed = true := by
  cases t with
  | metaVar e => exact e.elim
  | fresh => exact absurd h id
  | const => rfl
  | func => exact absurd h id

/-- An instance of a well-formed pattern at well-formed values is well-formed. -/
theorem GTermPattern.wellFormed_eval {tv : TermValuation TSig} :
    ∀ p : GTermPattern TSig, p.wellFormed = true →
      (∀ m ∈ p.metas, (tv m).wellFormed = true) → (p.eval tv).wellFormed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact h m (by simp)
  | fresh _ | const _ => intro hc _; exact hc
  | func f args ih =>
      intro hw hm
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hw
      rw [GTermPattern.eval_func, GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true]
      refine ⟨by simpa using hw.1, ?_⟩
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact ih q hq (hw.2 q hq) fun m hmq =>
        hm m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hmq⟩)

/-! ## A structural normalizer at an instance of a constructor-only pattern -/

/-- **Under a structural normalizer, normalizing an instance of a constructor-only pattern
normalizes the valuation.**  A constructor-only pattern has a non-destructor at every
application, where the normalizer is argument-wise, and its names are fixed. -/
theorem GTermPattern.normTerm_eval_of_structural {T : GTheory Sig} (hs : T.ConstructorStructural) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → ∀ tv : Sig.TermValuation,
      T.normTerm (p.eval tv) = p.eval fun m => T.normTerm (tv m) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ _; rfl
  | fresh n => intro _ _; exact T.atomsFixed.1 n
  | const c => intro _ _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro hc tv
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hc
      rw [GTermPattern.eval_func, GTermPattern.eval_func, hs.argwise f (by simpa using hc.1),
        List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq (hc.2 q hq) tv

/-! ## One step -/

theorem GFactPattern.wellFormed_eq_termArgs (F : GFactPattern Sig) :
    F.wellFormed = true → ∀ q ∈ F.termArgs, q.wellFormed = true := by
  cases F <;> simp [GFactPattern.termArgs, GFact.wellFormed]

theorem GActionPattern.wellFormed_eq_termArgs (A : GActionPattern Sig) :
    A.wellFormed = true → ∀ q ∈ A.termArgs, q.wellFormed = true := by
  cases A <;> simp [GActionPattern.termArgs, GAction.wellFormed]

/-- Every term of a fact or an action, all of whose terms are well-formed. -/
def GFact.TermsWellFormed (f : GFact Sig) : Prop := ∀ t ∈ f.terms, t.wellFormed = true
def GAction.TermsWellFormed (a : GAction Sig) : Prop := ∀ t ∈ a.terms, t.wellFormed = true

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- Every term of every fact of a state is well-formed. -/
def GState.TermsWellFormed (s : GState Sig) : Prop := ∀ f ∈ s, f.TermsWellFormed

@[simp] theorem initialState_termsWellFormed : (initialState : GState Sig).TermsWellFormed := by
  intro f hf
  simp at hf

/-- **A step's valuation, normalized, is well-formed at its originating metavariables**: at a
metavariable of a premise it is a subterm of a premise's term, and at a pinned one it is an
atom. -/
theorem GStep.normValuation_wellFormed {ra : GStep Sig}
    (hs : ra.theory.ConstructorStructural)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.TermsWellFormed)
    {m : TermMetaId}
    (hm : m ∈ ra.lawfulRule.rule.premiseMetas ∨ m ∈ ra.lawfulRule.rule.pinnedMetas) :
    (ra.theory.normTerm (ra.valuation m)).wellFormed = true := by
  rcases hm with hm | hm
  · rw [GProtocolRule.premiseMetas, List.mem_flatMap] at hm
    obtain ⟨F, hF, hmF⟩ := hm
    have hfact : (F.evalT ra.theory ra.valuation).TermsWellFormed :=
      hprem _ (GStep.mem_premise.mpr ⟨F, hF, rfl⟩)
    have hFco : F.constructorOnly = true := by
      simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
      exact hco.1.1 F hF
    rw [GFactPattern.metas_eq_termArgs, List.mem_flatMap] at hmF
    obtain ⟨q, hq, hmq⟩ := hmF
    have hqco : q.constructorOnly = true := by
      rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hFco
      exact hFco q hq
    have hterm := hfact _ (by
      rw [GFactPattern.terms_evalT]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [GTermPattern.normTerm_eval_of_structural hs q hqco] at hterm
    exact GTerm.wellFormed_of_subterm
      (GTermPattern.eval_subterm_of_mem_meta (fun m => ra.theory.normTerm (ra.valuation m)) hmq)
      hterm
  · rcases GProtocolRule.mem_pinnedMetas hm with hc | hc
    · exact GTerm.wellFormed_of_isFresh (hside _ hc)
    · exact GTerm.wellFormed_of_isConst (hside _ hc)

/-- The terms of an instance, at the normalized valuation, of a well-formed constructor-only
pattern whose metavariables all originate. -/
private theorem GStep.instance_wellFormed {ra : GStep Sig}
    (hs : ra.theory.ConstructorStructural)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.TermsWellFormed)
    {q : Sig.GTermPattern} (hqco : q.constructorOnly = true) (hqwf : q.wellFormed = true)
    (hmeta : ∀ m ∈ q.metas,
      m ∈ ra.lawfulRule.rule.premiseMetas ∨ m ∈ ra.lawfulRule.rule.pinnedMetas) :
    (ra.theory.normTerm (q.eval ra.valuation)).wellFormed = true := by
  rw [GTermPattern.normTerm_eval_of_structural hs q hqco]
  exact GTermPattern.wellFormed_eval q hqwf fun m hm =>
    GStep.normValuation_wellFormed hs hco hside hprem (hmeta m hm)

theorem GStep.conclusion_wellFormed {ra : GStep Sig}
    (hs : ra.theory.ConstructorStructural)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hwf : ra.lawfulRule.rule.wellFormed = true)
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.TermsWellFormed) :
    ∀ f ∈ ra.conclusion, f.TermsWellFormed := by
  intro f hf
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  intro t ht
  rw [GFactPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have hCco : C.constructorOnly = true := by
    simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
    exact hco.2 C hC
  have hCwf : C.wellFormed = true := by
    simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
    exact hwf.1.2 C hC
  refine GStep.instance_wellFormed hs hco hside hprem ?_ (C.wellFormed_eq_termArgs hCwf q hq) ?_
  · rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hCco
    exact hCco q hq
  · intro m hmq
    refine GProtocolRule.grounded_apply hgr ?_
    rw [GProtocolRule.outputMetas, List.mem_append]
    refine Or.inl (List.mem_flatMap.mpr ⟨C, hC, ?_⟩)
    rw [GFactPattern.metas_eq_termArgs]
    exact List.mem_flatMap.mpr ⟨q, hq, hmq⟩

theorem GStep.label_wellFormed {ra : GStep Sig}
    (hs : ra.theory.ConstructorStructural)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hwf : ra.lawfulRule.rule.wellFormed = true)
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.TermsWellFormed) :
    ∀ a ∈ ra.label, a.TermsWellFormed := by
  intro a ha
  obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
  intro t ht
  rw [GActionPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have hAco : A.constructorOnly = true := by
    simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
    exact hco.1.2 A hA
  have hAwf : A.wellFormed = true := by
    simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
    exact hwf.1.1.2 A hA
  refine GStep.instance_wellFormed hs hco hside hprem ?_ (A.wellFormed_eq_termArgs hAwf q hq) ?_
  · rw [GActionPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hAco
    exact hAco q hq
  · intro m hmq
    refine GProtocolRule.grounded_apply hgr ?_
    rw [GProtocolRule.outputMetas, List.mem_append]
    refine Or.inr (List.mem_flatMap.mpr ⟨A, hA, ?_⟩)
    rw [GActionPattern.metas_eq_termArgs]
    exact List.mem_flatMap.mpr ⟨q, hq, hmq⟩

/-! ## Along a transition and along a run -/

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

theorem GTransition.premise_termsWellFormed {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition registry s ra s') (hs : s.TermsWellFormed) :
    ∀ f ∈ ra.premise, f.TermsWellFormed :=
  fun f hf => hs f (h.premise_mem hf)

theorem GTransition.conclusion_termsWellFormed (hstr : registry.theory.ConstructorStructural)
    (hgr : registry.Grounded) {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition registry s ra s') (hs : s.TermsWellFormed) :
    ∀ f ∈ ra.conclusion, f.TermsWellFormed := by
  have hT : ra.theory = registry.theory := h.theory_eq
  exact GStep.conclusion_wellFormed (hT ▸ hstr)
    (hgr.ruleConstructorOnly h.rule_mem)
    (GProtocolRule.wellFormed_of_valid ra.lawfulRule.valid) (hgr.rule h.rule_mem) h.side
    (h.premise_termsWellFormed hs)

theorem GTransition.label_termsWellFormed (hstr : registry.theory.ConstructorStructural)
    (hgr : registry.Grounded) {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition registry s ra s') (hs : s.TermsWellFormed) :
    ∀ a ∈ ra.label, a.TermsWellFormed := by
  have hT : ra.theory = registry.theory := h.theory_eq
  exact GStep.label_wellFormed (hT ▸ hstr)
    (hgr.ruleConstructorOnly h.rule_mem)
    (GProtocolRule.wellFormed_of_valid ra.lawfulRule.valid) (hgr.rule h.rule_mem) h.side
    (h.premise_termsWellFormed hs)

/-- **The invariant is preserved by every transition.** -/
theorem GTransition.termsWellFormed (hstr : registry.theory.ConstructorStructural)
    (hgr : registry.Grounded) {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition registry s ra s') (hs : s.TermsWellFormed) : s'.TermsWellFormed := by
  have hconcl := h.conclusion_termsWellFormed hstr hgr hs
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    intro f hf
    rcases GState.mem_def.mp hf with hlin | hper
    · rcases Multiset.mem_add.mp hlin with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1))))
      · exact hconcl f (Multiset.mem_filter.mp h2).1
    · rcases Finset.mem_union.mp hper with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inr h1))
      · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
        exact hconcl f h2.1

/-- **The invariant is preserved by every run**, together with the trace labels. -/
theorem GSteps.termsWellFormed (hstr : registry.theory.ConstructorStructural)
    (hgr : registry.Grounded) {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s₀ dt s) (h₀ : s₀.TermsWellFormed) :
    s.TermsWellFormed ∧ ∀ ra ∈ dt, ∀ a ∈ ra.label, a.TermsWellFormed := by
  induction h with
  | refl => exact ⟨h₀, by simp⟩
  | ext hprefix hlast ih =>
      refine ⟨hlast.termsWellFormed hstr hgr ih.1, ?_⟩
      intro ra' hra'
      rcases List.mem_append.mp hra' with h1 | h1
      · exact ih.2 ra' h1
      · rw [List.mem_singleton] at h1
        subst h1
        exact hlast.label_termsWellFormed hstr hgr ih.1

/-- **Every term of every reachable state is well-formed**, for a variable-originating
registry whose normalizer is structural. -/
theorem reachable_wellFormed_of_structural (hstr : registry.theory.ConstructorStructural)
    (hgr : registry.Grounded) {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.wellFormed = true :=
  (hpre.termsWellFormed hstr hgr initialState_termsWellFormed).1

/-- …and of every trace label. -/
theorem trace_wellFormed_of_structural (hstr : registry.theory.ConstructorStructural)
    (hgr : registry.Grounded) {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.wellFormed = true :=
  (hpre.termsWellFormed hstr hgr initialState_termsWellFormed).2

end Runs

end Tamalean.Metatheory
