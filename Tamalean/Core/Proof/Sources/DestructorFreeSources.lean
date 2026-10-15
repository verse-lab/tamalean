import Tamalean.Core.Proof.Matching.MatchDom
import Tamalean.Core.Normalized.DestructorFreeSound
import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Engine.Normalized.FormulaInst
import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Engine.Proof.Checker.Normalize
import Tamalean.Engine.Proof.Checker.Rename

/-!
# Patterns, rules and sources without destructors

A pattern applies no destructor symbol when none occurs in it (`GTermPattern.constructorOnly`);
a constraint, a context or a rule when none of their patterns does (`Constraint.constructorOnly`,
`Ctx.constructorOnlyB`, `ruleConstructorOnly`).  This file has what keeps such patterns so: a
substitution whose values apply none (`SubstNoDestructor`), a rewriting into a pattern without
one, a match against a pattern without one, and the nodes and records of rules without one.

It also states what the search's invariant takes of a model's sources
(`Search.SearchReachable.noDestructor`): every case a refinement gives for a fact and a context
without destructors applies none, and the sources' rules are the registry's
(`DestructorFreeSources`), as a requirement decided per model, as `StepRecordingSources` is.  The
frontend registers it for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_destructorFree`).
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## Patterns -/

/-- **Every pattern the substitution gives applies no destructor.** -/
def SubstNoDestructor (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).constructorOnly = true

theorem SubstNoDestructor.metaVar : SubstNoDestructor (TSig := TSig) GTermPattern.metaVar :=
  fun _ => rfl

theorem GTermPattern.constructorOnly_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstNoDestructor θ) :
    ∀ p : GTermPattern TSig, p.constructorOnly = true → (p.subst θ).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | concrete t => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      simp only [GTermPattern.subst_func, GTermPattern.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true, List.mem_map]
      refine ⟨h.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h.2 q hq)

/-- **A substitution applies a destructor only where the pattern or a value does**: the pattern
of a constructor-only instance is constructor-only, and so is the value of each of its
metavariables. -/
theorem GTermPattern.constructorOnly_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).constructorOnly = true →
      p.constructorOnly = true ∧ ∀ m ∈ p.metas, (θ m).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      exact ⟨rfl, fun m' hm' => by
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm'
        subst hm'; exact h⟩
  | concrete t => intro h; exact ⟨h, fun _ hm => by simp at hm⟩
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true, List.mem_map] at h
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
        exact ⟨h.1, fun q hq => (ih q hq (h.2 _ ⟨q, hq, rfl⟩)).1⟩
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h.2 _ ⟨q, hq, rfl⟩)).2 m hmq

/-- **Rewriting `src` into `dst` applies no destructor** in a pattern without one, where `dst`
applies none if `src` applies none: an occurrence of `src` in such a pattern applies none. -/
theorem GTermPattern.constructorOnly_replaceP {src dst : GTermPattern TSig}
    (h : src.constructorOnly = true → dst.constructorOnly = true) :
    ∀ p : GTermPattern TSig, p.constructorOnly = true →
      (p.replaceP src dst).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro hp
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; exact h (he ▸ hp)
      · exact hp
  | concrete t =>
      intro hp
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; exact h (he ▸ hp)
      · exact hp
  | func f args ih =>
      intro hp
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i he; exact h (he ▸ hp)
      · simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true,
          List.mem_map] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq (hp.2 q hq)

theorem GFactPattern.constructorOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNoDestructor θ) (F : GFactPattern Sig) (hF : F.constructorOnly = true) :
    (F.subst θ).constructorOnly = true := by
  cases F <;> simp only [GFactPattern.subst, GFactPattern.constructorOnly_In,
    GFactPattern.constructorOnly_Out, GFactPattern.constructorOnly_Fr,
    GFactPattern.constructorOnly_KD, GFactPattern.constructorOnly_KU,
    GFactPattern.constructorOnly_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.constructorOnly_subst hθ _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.constructorOnly_subst hθ q (hF q hq))

theorem GActionPattern.constructorOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNoDestructor θ) (A : GActionPattern Sig) (hA : A.constructorOnly = true) :
    (A.subst θ).constructorOnly = true := by
  cases A <;> simp only [GActionPattern.subst, GActionPattern.constructorOnly_Fresh,
    GActionPattern.constructorOnly_K, GActionPattern.constructorOnly_KU,
    GActionPattern.constructorOnly_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.constructorOnly_subst hθ _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.constructorOnly_subst hθ q (hA q hq))

theorem GTermCondition.constructorOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNoDestructor θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.constructorOnly = true) : (c.subst θ).constructorOnly = true := by
  cases c <;> exact GTermPattern.constructorOnly_subst hθ _ hc

theorem GFactPattern.constructorOnly_replaceP {src dst : Sig.GTermPattern}
    (h : src.constructorOnly = true → dst.constructorOnly = true) (F : GFactPattern Sig)
    (hF : F.constructorOnly = true) : (F.replaceP src dst).constructorOnly = true := by
  cases F <;> simp only [GFactPattern.replaceP, GFactPattern.constructorOnly_In,
    GFactPattern.constructorOnly_Out, GFactPattern.constructorOnly_Fr,
    GFactPattern.constructorOnly_KD, GFactPattern.constructorOnly_KU,
    GFactPattern.constructorOnly_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.constructorOnly_replaceP h _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.constructorOnly_replaceP h q (hF q hq))

theorem GActionPattern.constructorOnly_replaceP {src dst : Sig.GTermPattern}
    (h : src.constructorOnly = true → dst.constructorOnly = true) (A : GActionPattern Sig)
    (hA : A.constructorOnly = true) : (A.replaceP src dst).constructorOnly = true := by
  cases A <;> simp only [GActionPattern.replaceP, GActionPattern.constructorOnly_Fresh,
    GActionPattern.constructorOnly_K, GActionPattern.constructorOnly_KU,
    GActionPattern.constructorOnly_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.constructorOnly_replaceP h _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.constructorOnly_replaceP h q (hA q hq))

/-! ## Formulas -/

theorem FormulaAtom.constructorOnly_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNoDestructor σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.constructorOnly = true) : (a.subst σ ρ).toTrace.constructorOnly = true := by
  cases a with
  | action A i => exact GActionPattern.constructorOnly_subst hσ A ha
  | tLt i j | tEq i j => rfl
  | mEq a b =>
      simp only [FormulaAtom.toTrace, TraceFormula.constructorOnly, Bool.and_eq_true,
        FormulaAtom.subst] at ha ⊢
      exact ⟨GTermPattern.constructorOnly_subst hσ a ha.1,
        GTermPattern.constructorOnly_subst hσ b ha.2⟩

theorem SubstNoDestructor.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNoDestructor σ) (x : TermMetaId) : SubstNoDestructor (shadowT σ x) := by
  intro y
  unfold Core.shadowT
  split
  · rfl
  · exact hσ y

theorem NNFFormula.constructorOnly_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern} (ρ : TimeMetaId → TimeMetaId),
      SubstNoDestructor σ → φ.constructorOnly = true → (φ.subst σ ρ).constructorOnly = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .atom _ a, _, ρ, hσ, h => FormulaAtom.constructorOnly_subst hσ ρ a h
  | .and l r, _, ρ, hσ, h => by
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.constructorOnly_subst l ρ hσ h.1,
        NNFFormula.constructorOnly_subst r ρ hσ h.2⟩
  | .or l r, _, ρ, hσ, h => by
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.constructorOnly_subst l ρ hσ h.1,
        NNFFormula.constructorOnly_subst r ρ hσ h.2⟩
  | .allM _ x b, _, ρ, hσ, h => NNFFormula.constructorOnly_subst b ρ (hσ.shadowT x) h
  | .exM _ x b, _, ρ, hσ, h => NNFFormula.constructorOnly_subst b ρ (hσ.shadowT x) h
  | .allT i b, _, _, hσ, h => NNFFormula.constructorOnly_subst b _ hσ h
  | .exT i b, _, _, hσ, h => NNFFormula.constructorOnly_subst b _ hσ h

/-! ## Bindings -/

/-- **Every pattern the bindings bind applies no destructor.** -/
def Bindings.NoDestructor (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.constructorOnly = true

theorem Bindings.NoDestructor.lookup {σ : Bindings Sig} (h : σ.NoDestructor) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.constructorOnly = true := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem Bindings.NoDestructor.toSubst {σ : Bindings Sig} (h : σ.NoDestructor) :
    SubstNoDestructor σ.toSubst := by
  intro m
  unfold Bindings.toSubst
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.NoDestructor.toSubstOffset {σ : Bindings Sig} (h : σ.NoDestructor)
    (off : Nat) : SubstNoDestructor (σ.toSubstOffset off) := by
  intro m
  unfold Bindings.toSubstOffset
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

/-- **A match against a pattern without destructors binds patterns without destructors**: the
match reconstructs the pattern (`matchActionPat_sound`), and binds only the metavariables of
what it matches (`matchActionPat_dom`). -/
theorem matchActionPat_noDestructor {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.constructorOnly = true) :
    SubstNoDestructor σ.toSubst := by
  have hs := GActionPattern.matchActionPat_sound h
  intro m
  cases hv : σ.lookup m with
  | none => simp [Bindings.toSubst, hv]
  | some v =>
      have hm := matchActionPat_dom h m (by simp [hv])
      rw [← hs] at hA
      rw [GActionPattern.constructorOnly_eq_termArgs] at hA
      rw [GActionPattern.metas_eq_termArgs, List.mem_flatMap] at hm
      obtain ⟨q, hq, hmq⟩ := hm
      have hq' : (q.subst σ.toSubst).constructorOnly = true := by
        cases A₀ <;> simp_all [GActionPattern.subst, GActionPattern.termArgs]
      exact (GTermPattern.constructorOnly_of_subst q hq').2 m hmq

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Rules and nodes -/

theorem ruleConstructorOnly_iff {lr : GLawfulProtocolRule Sig} :
    ruleConstructorOnly lr = true ↔
      (∀ F ∈ lr.rule.premises, F.constructorOnly = true) ∧
      (∀ A ∈ lr.rule.actions, A.constructorOnly = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.constructorOnly = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.constructorOnly = true := by
  simp only [ruleConstructorOnly, GProtocolRule.constructorOnly, Bool.and_eq_true,
    List.all_eq_true, and_assoc]

/-- A rule of a registry whose rules apply no destructor applies none. -/
theorem ruleConstructorOnly_of_mem {registry : GRuleRegistry Sig}
    (h : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules) :
    ruleConstructorOnly lr = true := by
  simp only [GRuleRegistry.constructorOnlyB, GRuleRegistry.sidesConstructorOnlyB,
    List.all_eq_true] at h
  simp only [ruleConstructorOnly, Bool.and_eq_true]
  exact ⟨h.1 lr hlr, List.all_eq_true.mpr (h.2 lr hlr)⟩

theorem fr_constructorOnly : ruleConstructorOnly (AttackerRules.fr Sig) = true := rfl
theorem isend_constructorOnly : ruleConstructorOnly (AttackerRules.isend Sig) = true := rfl
theorem irecv_constructorOnly : ruleConstructorOnly (AttackerRules.irecv Sig) = true := rfl
theorem coerce_constructorOnly : ruleConstructorOnly (AttackerRules.coerce Sig) = true := rfl

/-- The construction rule of a symbol that is no destructor applies none. -/
theorem kuApply_constructorOnly {f : Sig.FunSym} (hf : Sig.isDestructor f = false) :
    ruleConstructorOnly (AttackerRules.kuApplyLawful Sig f) = true := by
  simp only [ruleConstructorOnly, Bool.and_eq_true]
  exact ⟨AttackerRules.kuApplyRule_constructorOnly Sig f hf, rfl⟩

theorem Node.σ_noDestructor {n : Node Sig} (h : n.inst.all GTermPattern.constructorOnly = true) :
    SubstNoDestructor n.σ := by
  intro m
  unfold Node.σ
  rw [List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact (List.all_eq_true.mp h) p (List.mem_of_getElem? hm)

theorem Node.constructorOnly_iff {n : Node Sig} :
    n.constructorOnly = true ↔
      ruleConstructorOnly n.rule = true ∧ n.inst.all GTermPattern.constructorOnly = true := by
  simp only [Node.constructorOnly, Bool.and_eq_true]

theorem Node.premise_constructorOnly {n : Node Sig} (h : n.constructorOnly = true)
    {F : GFactPattern Sig} (hF : F ∈ n.premises) : F.constructorOnly = true := by
  obtain ⟨hr, hi⟩ := Node.constructorOnly_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.constructorOnly_subst (Node.σ_noDestructor hi) F₀
    ((ruleConstructorOnly_iff.mp hr).1 F₀ hF₀)

theorem Node.action_constructorOnly {n : Node Sig} (h : n.constructorOnly = true)
    {A : GActionPattern Sig} (hA : A ∈ n.actions) : A.constructorOnly = true := by
  obtain ⟨hr, hi⟩ := Node.constructorOnly_iff.mp h
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact GActionPattern.constructorOnly_subst (Node.σ_noDestructor hi) A₀
    ((ruleConstructorOnly_iff.mp hr).2.1 A₀ hA₀)

theorem Node.conclusion_constructorOnly {n : Node Sig} (h : n.constructorOnly = true)
    {F : GFactPattern Sig} (hF : F ∈ n.conclusions) : F.constructorOnly = true := by
  obtain ⟨hr, hi⟩ := Node.constructorOnly_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.constructorOnly_subst (Node.σ_noDestructor hi) F₀
    ((ruleConstructorOnly_iff.mp hr).2.2.1 F₀ hF₀)

theorem Node.side_constructorOnly {n : Node Sig} (h : n.constructorOnly = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.constructorOnly = true := by
  obtain ⟨hr, hi⟩ := Node.constructorOnly_iff.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact GTermCondition.constructorOnly_subst (Node.σ_noDestructor hi) c₀
    ((ruleConstructorOnly_iff.mp hr).2.2.2 c₀ hc₀)

theorem Node.premise?_constructorOnly {n : Node Sig} (h : n.constructorOnly = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.constructorOnly = true := by
  unfold Node.premise? at hP
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hP
  exact Node.premise_constructorOnly h (List.mem_map_of_mem (List.mem_of_getElem? hP₀))

theorem Node.conclusion?_constructorOnly {n : Node Sig} (h : n.constructorOnly = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.constructorOnly = true := by
  unfold Node.conclusion? at hC
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hC
  exact Node.conclusion_constructorOnly h (List.mem_map_of_mem (List.mem_of_getElem? hC₀))

theorem Node.σ_constructorOnly {n : Node Sig} (h : n.constructorOnly = true) (m : TermMetaId) :
    (n.σ m).constructorOnly = true :=
  Node.σ_noDestructor (Node.constructorOnly_iff.mp h).2 m

theorem Node.constructorOnly_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} (hlr : ruleConstructorOnly lr = true)
    (hθ : SubstNoDestructor θ) : (Node.ofSubst lr θ).constructorOnly = true := by
  refine Node.constructorOnly_iff.mpr ⟨hlr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact hθ _

theorem Node.constructorOnly_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.constructorOnly = true) (hθ : SubstNoDestructor θ) :
    (n.subst θ).constructorOnly = true := by
  obtain ⟨hr, hi⟩ := Node.constructorOnly_iff.mp hn
  refine Node.constructorOnly_iff.mpr ⟨hr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact GTermPattern.constructorOnly_subst hθ q (List.all_eq_true.mp hi q hq)

theorem Node.constructorOnly_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.constructorOnly = true) (h : p.constructorOnly = true → q.constructorOnly = true) :
    (n.replaceP p q).constructorOnly = true := by
  obtain ⟨hr, hi⟩ := Node.constructorOnly_iff.mp hn
  refine Node.constructorOnly_iff.mpr ⟨hr, List.all_eq_true.mpr fun r hr' => ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  exact GTermPattern.constructorOnly_replaceP h r₀ (List.all_eq_true.mp hi r₀ hr₀)

/-! ## Constraints -/

theorem Constraint.constructorOnly_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).constructorOnly = (a.constructorOnly && b.constructorOnly) := rfl

@[simp] theorem Constraint.constructorOnly_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).constructorOnly = true := rfl

@[simp] theorem Constraint.constructorOnly_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).constructorOnly = true := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.constructorOnly_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).constructorOnly = A.constructorOnly := rfl

/-- **The loose record of a node applies no destructor** where the node applies none. -/
theorem Node.record_constructorOnly {n : Node Sig} (hn : n.constructorOnly = true)
    (s : TimeMetaId) : ∀ c ∈ n.record s, c.constructorOnly = true := by
  intro c hc
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨F, hF, hc⟩ | ⟨F, hF, rfl⟩
  · exact (Node.constructorOnly_iff.mp hn).1
  · have hFc := Node.premise_constructorOnly hn hF
    cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> exact hFc
  · unfold Node.recordedConclusions at hF
    split at hF
    · cases hF
    · exact Node.conclusion_constructorOnly hn hF

theorem Constraint.constructorOnly_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.constructorOnly = true) :
    ∀ c : Constraint Sig, c.constructorOnly = true →
      (c.substitute T x t).constructorOnly = true := by
  have hθ : SubstNoDestructor (substAt x t) := fun m => by
    unfold substAt; split
    · exact ht
    · rfl
  intro c hc
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.constructorOnly, substFormula]
      split
      · exact hc
      · split
        · exact NNFFormula.constructorOnly_subst φ id hθ hc
        · exact hc
  | frPremise n s => exact GTermPattern.constructorOnly_subst hθ n hc
  | factInState F s => exact GFactPattern.constructorOnly_subst hθ F hc
  | premiseAt F s => exact GFactPattern.constructorOnly_subst hθ F hc
  | termCondition c => exact GTermCondition.constructorOnly_subst hθ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.constructorOnly_subst hθ F hc
  | kdChain a c b s =>
      simp only [Constraint.substitute, Constraint.constructorOnly, Bool.and_eq_true] at hc ⊢
      exact ⟨GTermPattern.constructorOnly_subst hθ a hc.1,
        GTermPattern.constructorOnly_subst hθ b hc.2⟩
  | node s n => exact Node.constructorOnly_subst hc hθ
  | edge => exact hc
  | chain => exact hc
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · exact GTermPattern.constructorOnly_subst hθ p hc
      · exact hc

theorem replaceFormula_constructorOnly {p q : Sig.GTermPattern}
    (h : p.constructorOnly = true → q.constructorOnly = true) :
    ∀ φ : NNFFormula Sig, φ.constructorOnly = true →
      (replaceFormula p q φ).constructorOnly = true
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b (.action A i), hφ => GActionPattern.constructorOnly_replaceP h A hφ
  | .atom b (.mEq l r), hφ => by
      simp only [replaceFormula, NNFFormula.constructorOnly, FormulaAtom.toTrace,
        TraceFormula.constructorOnly, Bool.and_eq_true] at hφ ⊢
      exact ⟨GTermPattern.constructorOnly_replaceP h l hφ.1,
        GTermPattern.constructorOnly_replaceP h r hφ.2⟩
  | .atom b (.tLt i j), _ => rfl
  | .atom b (.tEq i j), _ => rfl
  | .and l r, hφ => by
      simp only [replaceFormula, NNFFormula.constructorOnly, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_constructorOnly h l hφ.1, replaceFormula_constructorOnly h r hφ.2⟩
  | .or l r, hφ => by
      simp only [replaceFormula, NNFFormula.constructorOnly, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_constructorOnly h l hφ.1, replaceFormula_constructorOnly h r hφ.2⟩
  | .allM s x b, hφ => replaceFormula_constructorOnly h b hφ
  | .exM s x b, hφ => replaceFormula_constructorOnly h b hφ
  | .allT i b, hφ => replaceFormula_constructorOnly h b hφ
  | .exT i b, hφ => replaceFormula_constructorOnly h b hφ

theorem Constraint.constructorOnly_replaceP {p q : Sig.GTermPattern}
    (h : p.constructorOnly = true → q.constructorOnly = true) :
    ∀ c : Constraint Sig, c.constructorOnly = true →
      (c.replaceP p q).constructorOnly = true := by
  intro c hc
  cases c with
  | formula φ => exact replaceFormula_constructorOnly h φ hc
  | frPremise n s => exact GTermPattern.constructorOnly_replaceP h n hc
  | factInState F s => exact GFactPattern.constructorOnly_replaceP h F hc
  | premiseAt F s => exact GFactPattern.constructorOnly_replaceP h F hc
  | termCondition c =>
      cases c <;> exact GTermPattern.constructorOnly_replaceP h _ hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.constructorOnly_replaceP h F hc
  | kdChain a c b s =>
      simp only [Constraint.replaceP, Constraint.constructorOnly, Bool.and_eq_true] at hc ⊢
      exact ⟨GTermPattern.constructorOnly_replaceP h a hc.1,
        GTermPattern.constructorOnly_replaceP h b hc.2⟩
  | node s n => exact Node.constructorOnly_replaceP hc h
  | edge => exact hc
  | chain => exact hc
  | irreducible p₀ => exact hc

theorem Constraint.constructorOnly_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNoDestructor σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.constructorOnly = true →
      (c.rename σ ρ).constructorOnly = true := by
  intro c hc
  cases c with
  | formula φ => exact NNFFormula.constructorOnly_subst φ ρ hσ hc
  | frPremise n s => exact GTermPattern.constructorOnly_subst hσ n hc
  | factInState F s => exact GFactPattern.constructorOnly_subst hσ F hc
  | premiseAt F s => exact GFactPattern.constructorOnly_subst hσ F hc
  | termCondition c => exact GTermCondition.constructorOnly_subst hσ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.constructorOnly_subst hσ F hc
  | kdChain a c b s =>
      simp only [Constraint.rename, Constraint.constructorOnly, Bool.and_eq_true] at hc ⊢
      exact ⟨GTermPattern.constructorOnly_subst hσ a hc.1,
        GTermPattern.constructorOnly_subst hσ b hc.2⟩
  | node s n =>
      exact Node.constructorOnly_ofSubst (Node.constructorOnly_iff.mp hc).1 fun m =>
        GTermPattern.constructorOnly_subst hσ _ (Node.σ_constructorOnly hc m)
  | edge => exact hc
  | chain => exact hc
  | irreducible p => exact GTermPattern.constructorOnly_subst hσ p hc

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

/-! ## Sources that keep a context without destructors -/

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A case of a source applies no destructor**: its equations, its ingredient facts, the facts
it records as concluded, and its building step, rule and term. -/
def FactSourceCase.NoDestructor (c : FactSourceCase Sig) : Prop :=
  (∀ e ∈ c.equations, e.1.constructorOnly = true ∧ e.2.constructorOnly = true) ∧
    (∀ F ∈ c.ingredientFacts, F.constructorOnly = true) ∧
    (∀ F ∈ c.concluded, F.constructorOnly = true) ∧
    ∀ b ∈ c.built, ruleConstructorOnly b.1 = true ∧ b.2.constructorOnly = true

/-- **A refined source query keeps a context without destructors**: on a registry whose rules
apply none, every case it gives for a fact and a context without destructors, from any supply,
applies none. -/
def RefinedSources.KeepsNoDestructor {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  registry.constructorOnlyB = true → registry.sidesConstructorOnlyB = true →
    F.constructorOnly = true → ∀ (next : Supply) (ctx : Ctx Sig) (cases : List (FactSourceCase Sig)),
      ctx.constructorOnlyB = true → R.alternatives next ctx = some cases →
        ∀ c ∈ cases, c.NoDestructor

/-- **A source set keeps a context without destructors**: its rules are the registry's, and its
refinement, if any, keeps one. -/
def Sources.KeepsNoDestructor {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  (∀ lr ∈ S.rules, lr ∈ registry.rules) ∧ ∀ R ∈ S.refined, R.KeepsNoDestructor

/-- **A source-refinement schema keeps a context without destructors** when the source set it
gives for every matcher substitution does. -/
def SourceRefinement.KeepsNoDestructor {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).KeepsNoDestructor

/-- **Sources that keep a context without destructors**, found by instance search: every
refinement of `refs` does (`SourceRefinement.KeepsNoDestructor`).  A requirement on a model's
sources that the statement that every leaf of a search without destructors has none takes
(`Search.SearchReachable.noDestructor`), as `StepRecordingSources` is: the instances below cover
the empty list and appends, and the frontend registers one for the sources it derives. -/
class DestructorFreeSources {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Prop where
  keeps : ∀ r ∈ refs, r.KeepsNoDestructor

instance DestructorFreeSources.nil {registry : GRuleRegistry Sig} :
    DestructorFreeSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance DestructorFreeSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : DestructorFreeSources refs]
    [h' : DestructorFreeSources refs'] : DestructorFreeSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.keeps r) (h'.keeps r)⟩

/-- The raw sources keep a context without destructors: their rules are the registry's, and they
have no refinement. -/
theorem GRuleRegistry.rawSources_keepsNoDestructor (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsNoDestructor :=
  ⟨fun _ h => List.mem_of_mem_filter h, fun _ h => nomatch h⟩

/-- **The raw sources, refined under a condition, keep a context without destructors** when the
refinement does. -/
theorem GRuleRegistry.rawSources_dite_keepsNoDestructor (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsNoDestructor) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsNoDestructor := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact ⟨fun _ hm => List.mem_of_mem_filter hm, fun _ hm => Option.some.inj hm ▸ hR h⟩
  · rw [dite_eq_right h]
    exact registry.rawSources_keepsNoDestructor F

/-- **The source set a list that keeps a context without destructors resolves a query to keeps
one**: the first schema that matches gives it, and the raw sources keep one. -/
theorem GRuleRegistry.resolveSources_keepsNoDestructor (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsNoDestructor) →
      ∀ F, (registry.resolveSources refs F).KeepsNoDestructor
  | [], _, F => registry.rawSources_keepsNoDestructor F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.KeepsNoDestructor → (heq ▸ S' : Sources registry F).KeepsNoDestructor := by
        intro G heq S' hS'
        subst heq
        exact hS'
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        unfold SourceRefinement.resolve? at h
        split at h
        · exact nomatch h
        · exact Option.some.inj h ▸ cast _ _ (hrefs r (List.mem_cons_self ..) _)
      · exact registry.resolveSources_keepsNoDestructor
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end Tamalean.Core
