import Tamalean.Core.Proof.Sources.DestructorFreeSources
import Tamalean.Core.Normalized.WellFormed

/-!
# Patterns, rules and sources at their symbols' arities

A pattern is well formed when every application in it is at its symbol's declared arity
(`GTermPattern.wellFormed`); a fact or an action when it is at its symbol's arity with well-formed
arguments; a constraint and a context when every pattern, fact and action of them is
(`Constraint.wellFormed`, `Ctx.wellFormedB`).  A rule is well formed by its validity
(`GProtocolRule.wellFormed`, part of `GLawfulProtocolRule.valid`), so a node is when the patterns
of its instance are (`Node.wellFormed`).  This module has what keeps such patterns so: a
substitution whose values are well formed (`SubstWellFormed`), a rewriting into a well-formed
pattern where the source is well formed, a match against a well-formed pattern, and the nodes and
records of rules.  It is the arity half of `DestructorFreeSources.lean`, lemma for lemma.

It also states the requirement on a model's sources that keeps a context well formed, which the
completeness statements take (`Search.ModelScope`, `Search.Reached.wellFormed`): every case a
refinement gives, for a well-formed fact and a well-formed context, is well formed
(`WellFormedSources`).  It is decided per model by instances: those below cover the empty list and
appends, and the frontend registers one for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_wellFormed`).
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## Patterns -/

/-- **Every pattern the substitution gives is well formed.** -/
def SubstWellFormed (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).wellFormed = true

theorem SubstWellFormed.metaVar : SubstWellFormed (TSig := TSig) GTermPattern.metaVar :=
  fun _ => rfl

/-- The arguments of a well-formed application are well formed. -/
theorem GTermPattern.args_wellFormed {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).wellFormed = true) : ∀ x ∈ xs, x.wellFormed = true := by
  simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-- A well-formed application has as many arguments as its symbol's arity. -/
theorem GTermPattern.length_of_wellFormed {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).wellFormed = true) : xs.length = TSig.funArity f := by
  simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem GTermPattern.wellFormed_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstWellFormed θ) :
    ∀ p : GTermPattern TSig, p.wellFormed = true → (p.subst θ).wellFormed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at h
      simp only [GTermPattern.subst_func, GTermPattern.wellFormed_func, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map]
      refine ⟨h.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h.2 q hq)

/-- **A substitution is well formed only where the pattern and the values it puts in are**: the
pattern of a well-formed instance is well formed, and so is the value of each of its
metavariables. -/
theorem GTermPattern.wellFormed_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).wellFormed = true →
      p.wellFormed = true ∧ ∀ m ∈ p.metas, (θ m).wellFormed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      exact ⟨rfl, fun m' hm' => by
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm'
        subst hm'; exact h⟩
  | fresh _ | const _ => intro h; exact ⟨h, fun _ hm => by simp at hm⟩
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.wellFormed_func, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map] at h
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true]
        exact ⟨h.1, fun q hq => (ih q hq (h.2 _ ⟨q, hq, rfl⟩)).1⟩
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h.2 _ ⟨q, hq, rfl⟩)).2 m hmq

/-- **Rewriting `src` into `dst` keeps a well-formed pattern well formed**, where `dst` is well
formed if `src` is: an occurrence of `src` in such a pattern is well formed. -/
theorem GTermPattern.wellFormed_replaceP {src dst : GTermPattern TSig}
    (h : src.wellFormed = true → dst.wellFormed = true) :
    ∀ p : GTermPattern TSig, p.wellFormed = true →
      (p.replaceP src dst).wellFormed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro hp
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; exact h (he ▸ hp)
      · exact hp
  | fresh _ | const _ =>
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
      · simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true,
          List.mem_map, List.length_map] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq (hp.2 q hq)

@[simp] theorem GActionPattern.wellFormed_Fresh (t : Sig.GTermPattern) :
    (GActionPattern.Fresh t).wellFormed = t.wellFormed := rfl
@[simp] theorem GActionPattern.wellFormed_K (t : Sig.GTermPattern) :
    (GActionPattern.K t).wellFormed = t.wellFormed := rfl
@[simp] theorem GActionPattern.wellFormed_KU (t : Sig.GTermPattern) :
    (GActionPattern.KU t).wellFormed = t.wellFormed := rfl
@[simp] theorem GActionPattern.wellFormed_ProtoAction (a : Sig.ActionSym)
    (args : List Sig.GTermPattern) :
    (GActionPattern.ProtoAction a args).wellFormed =
      (args.length == Sig.actionArity a && args.all GTermPattern.wellFormed) := rfl

theorem GFactPattern.wellFormed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstWellFormed θ) (F : GFactPattern Sig) (hF : F.wellFormed = true) :
    (F.subst θ).wellFormed = true := by
  cases F <;> simp only [GFactPattern.subst, GFactPattern.wellFormed_In,
    GFactPattern.wellFormed_Out, GFactPattern.wellFormed_Fr, GFactPattern.wellFormed_KD,
    GFactPattern.wellFormed_KU, GFactPattern.wellFormed_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.wellFormed_subst hθ _ hF
      | (simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.length_map] at hF ⊢
         refine ⟨hF.1, ?_⟩
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.wellFormed_subst hθ q (hF.2 q hq))

theorem GActionPattern.wellFormed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstWellFormed θ) (A : GActionPattern Sig) (hA : A.wellFormed = true) :
    (A.subst θ).wellFormed = true := by
  cases A <;> simp only [GActionPattern.subst, GActionPattern.wellFormed_Fresh,
    GActionPattern.wellFormed_K, GActionPattern.wellFormed_KU,
    GActionPattern.wellFormed_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.wellFormed_subst hθ _ hA
      | (simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.length_map] at hA ⊢
         refine ⟨hA.1, ?_⟩
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.wellFormed_subst hθ q (hA.2 q hq))

theorem GTermCondition.wellFormed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstWellFormed θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.wellFormed = true) : (c.subst θ).wellFormed = true := by
  cases c <;> exact GTermPattern.wellFormed_subst hθ _ hc

theorem GFactPattern.wellFormed_replaceP {src dst : Sig.GTermPattern}
    (h : src.wellFormed = true → dst.wellFormed = true) (F : GFactPattern Sig)
    (hF : F.wellFormed = true) : (F.replaceP src dst).wellFormed = true := by
  cases F <;> simp only [GFactPattern.replaceP, GFactPattern.wellFormed_In,
    GFactPattern.wellFormed_Out, GFactPattern.wellFormed_Fr, GFactPattern.wellFormed_KD,
    GFactPattern.wellFormed_KU, GFactPattern.wellFormed_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.wellFormed_replaceP h _ hF
      | (simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.length_map] at hF ⊢
         refine ⟨hF.1, ?_⟩
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.wellFormed_replaceP h q (hF.2 q hq))

theorem GActionPattern.wellFormed_replaceP {src dst : Sig.GTermPattern}
    (h : src.wellFormed = true → dst.wellFormed = true) (A : GActionPattern Sig)
    (hA : A.wellFormed = true) : (A.replaceP src dst).wellFormed = true := by
  cases A <;> simp only [GActionPattern.replaceP, GActionPattern.wellFormed_Fresh,
    GActionPattern.wellFormed_K, GActionPattern.wellFormed_KU,
    GActionPattern.wellFormed_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.wellFormed_replaceP h _ hA
      | (simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, List.length_map] at hA ⊢
         refine ⟨hA.1, ?_⟩
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.wellFormed_replaceP h q (hA.2 q hq))

/-! ## Formulas -/

theorem FormulaAtom.wellFormed_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstWellFormed σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.wellFormed = true) : (a.subst σ ρ).toTrace.wellFormed = true := by
  cases a with
  | action A i => exact GActionPattern.wellFormed_subst hσ A ha
  | tLt i j | tEq i j => rfl
  | mEq a b =>
      simp only [FormulaAtom.toTrace, TraceFormula.wellFormed, Bool.and_eq_true,
        FormulaAtom.subst] at ha ⊢
      exact ⟨GTermPattern.wellFormed_subst hσ a ha.1, GTermPattern.wellFormed_subst hσ b ha.2⟩

theorem SubstWellFormed.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstWellFormed σ) (x : TermMetaId) : SubstWellFormed (shadowT σ x) := by
  intro y
  unfold Core.shadowT
  split
  · rfl
  · exact hσ y

theorem NNFFormula.wellFormed_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern} (ρ : TimeMetaId → TimeMetaId),
      SubstWellFormed σ → φ.wellFormed = true → (φ.subst σ ρ).wellFormed = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .atom _ a, _, ρ, hσ, h => FormulaAtom.wellFormed_subst hσ ρ a h
  | .and l r, _, ρ, hσ, h => by
      simp only [NNFFormula.wellFormed, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.wellFormed_subst l ρ hσ h.1, NNFFormula.wellFormed_subst r ρ hσ h.2⟩
  | .or l r, _, ρ, hσ, h => by
      simp only [NNFFormula.wellFormed, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.wellFormed_subst l ρ hσ h.1, NNFFormula.wellFormed_subst r ρ hσ h.2⟩
  | .allM _ x b, _, ρ, hσ, h => NNFFormula.wellFormed_subst b ρ (hσ.shadowT x) h
  | .exM _ x b, _, ρ, hσ, h => NNFFormula.wellFormed_subst b ρ (hσ.shadowT x) h
  | .allT i b, _, _, hσ, h => NNFFormula.wellFormed_subst b _ hσ h
  | .exT i b, _, _, hσ, h => NNFFormula.wellFormed_subst b _ hσ h

/-! ## Bindings -/

/-- **Every pattern the bindings bind is well formed.** -/
def Bindings.WellFormed (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.wellFormed = true

theorem Bindings.WellFormed.lookup {σ : Bindings Sig} (h : σ.WellFormed) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.wellFormed = true := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem Bindings.WellFormed.toSubst {σ : Bindings Sig} (h : σ.WellFormed) :
    SubstWellFormed σ.toSubst := by
  intro m
  unfold Bindings.toSubst
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.WellFormed.toSubstOffset {σ : Bindings Sig} (h : σ.WellFormed)
    (off : Nat) : SubstWellFormed (σ.toSubstOffset off) := by
  intro m
  unfold Bindings.toSubstOffset
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

/-- **A match against a well-formed pattern binds well-formed patterns**: the match reconstructs
the pattern (`matchActionPat_sound`), and binds only the metavariables of what it matches
(`matchActionPat_dom`). -/
theorem matchActionPat_wellFormed {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.wellFormed = true) :
    SubstWellFormed σ.toSubst := by
  have hs := GActionPattern.matchActionPat_sound h
  intro m
  cases hv : σ.lookup m with
  | none => simp [Bindings.toSubst, hv]
  | some v =>
      have hm := matchActionPat_dom h m (by simp [hv])
      rw [← hs] at hA
      rw [GActionPattern.metas_eq_termArgs, List.mem_flatMap] at hm
      obtain ⟨q, hq, hmq⟩ := hm
      have hq' : (q.subst σ.toSubst).wellFormed = true := by
        cases A₀ with
        | Fresh t | K t | KU t =>
            simp only [GActionPattern.termArgs, List.mem_singleton] at hq
            subst hq
            simpa [GActionPattern.subst] using hA
        | ProtoAction a args =>
            simp only [GActionPattern.termArgs] at hq
            simp only [GActionPattern.subst, GActionPattern.wellFormed_ProtoAction,
              Bool.and_eq_true, List.all_eq_true, List.mem_map] at hA
            exact hA.2 _ ⟨q, hq, rfl⟩
      exact (GTermPattern.wellFormed_of_subst q hq').2 m hmq

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Rules and nodes -/

/-- **A rule is well formed**, by its validity: its premises, actions, conclusions and side
conditions are at their symbols' arities. -/
theorem ruleWellFormed_iff (lr : GLawfulProtocolRule Sig) :
    (∀ F ∈ lr.rule.premises, F.wellFormed = true) ∧
      (∀ A ∈ lr.rule.actions, A.wellFormed = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.wellFormed = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.wellFormed = true := by
  have h := GProtocolRule.wellFormed_of_valid lr.valid
  simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Node.σ_wellFormed {n : Node Sig} (h : n.wellFormed = true) : SubstWellFormed n.σ := by
  intro m
  unfold Node.σ
  rw [List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact (List.all_eq_true.mp h) p (List.mem_of_getElem? hm)

theorem Node.premise_wellFormed {n : Node Sig} (h : n.wellFormed = true)
    {F : GFactPattern Sig} (hF : F ∈ n.premises) : F.wellFormed = true := by
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.wellFormed_subst (Node.σ_wellFormed h) F₀
    ((ruleWellFormed_iff n.rule).1 F₀ hF₀)

theorem Node.action_wellFormed {n : Node Sig} (h : n.wellFormed = true)
    {A : GActionPattern Sig} (hA : A ∈ n.actions) : A.wellFormed = true := by
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact GActionPattern.wellFormed_subst (Node.σ_wellFormed h) A₀
    ((ruleWellFormed_iff n.rule).2.1 A₀ hA₀)

theorem Node.conclusion_wellFormed {n : Node Sig} (h : n.wellFormed = true)
    {F : GFactPattern Sig} (hF : F ∈ n.conclusions) : F.wellFormed = true := by
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.wellFormed_subst (Node.σ_wellFormed h) F₀
    ((ruleWellFormed_iff n.rule).2.2.1 F₀ hF₀)

theorem Node.side_wellFormed {n : Node Sig} (h : n.wellFormed = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.wellFormed = true := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact GTermCondition.wellFormed_subst (Node.σ_wellFormed h) c₀
    ((ruleWellFormed_iff n.rule).2.2.2 c₀ hc₀)

theorem Node.premise?_wellFormed {n : Node Sig} (h : n.wellFormed = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.wellFormed = true := by
  unfold Node.premise? at hP
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hP
  exact Node.premise_wellFormed h (List.mem_map_of_mem (List.mem_of_getElem? hP₀))

theorem Node.conclusion?_wellFormed {n : Node Sig} (h : n.wellFormed = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.wellFormed = true := by
  unfold Node.conclusion? at hC
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hC
  exact Node.conclusion_wellFormed h (List.mem_map_of_mem (List.mem_of_getElem? hC₀))

theorem Node.σ_wellFormed' {n : Node Sig} (h : n.wellFormed = true) (m : TermMetaId) :
    (n.σ m).wellFormed = true :=
  Node.σ_wellFormed h m

theorem Node.wellFormed_ofSubst (lr : GLawfulProtocolRule Sig)
    {θ : TermMetaId → Sig.GTermPattern} (hθ : SubstWellFormed θ) :
    (Node.ofSubst lr θ).wellFormed = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact hθ _

theorem Node.wellFormed_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.wellFormed = true) (hθ : SubstWellFormed θ) : (n.subst θ).wellFormed = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact GTermPattern.wellFormed_subst hθ q (List.all_eq_true.mp hn q hq)

theorem Node.wellFormed_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.wellFormed = true) (h : p.wellFormed = true → q.wellFormed = true) :
    (n.replaceP p q).wellFormed = true := by
  refine List.all_eq_true.mpr fun r hr' => ?_
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  exact GTermPattern.wellFormed_replaceP h r₀ (List.all_eq_true.mp hn r₀ hr₀)

/-! ## Constraints -/

theorem Constraint.wellFormed_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).wellFormed = (a.wellFormed && b.wellFormed) := rfl

@[simp] theorem Constraint.wellFormed_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).wellFormed = true := rfl

@[simp] theorem Constraint.wellFormed_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).wellFormed = true := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.wellFormed_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).wellFormed = A.wellFormed := rfl

/-- **The loose record of a node is well formed** where the node is. -/
theorem Node.record_wellFormed {n : Node Sig} (hn : n.wellFormed = true)
    (s : TimeMetaId) : ∀ c ∈ n.record s, c.wellFormed = true := by
  intro c hc
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨F, hF, hc⟩ | ⟨F, hF, rfl⟩
  · rfl
  · have hFc := Node.premise_wellFormed hn hF
    cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> exact hFc
  · unfold Node.recordedConclusions at hF
    split at hF
    · cases hF
    · exact Node.conclusion_wellFormed hn hF

theorem Constraint.wellFormed_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.wellFormed = true) :
    ∀ c : Constraint Sig, c.wellFormed = true →
      (c.substitute T x t).wellFormed = true := by
  have hθ : SubstWellFormed (substAt x t) := fun m => by
    unfold substAt; split
    · exact ht
    · rfl
  intro c hc
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.wellFormed, substFormula]
      split
      · exact hc
      · split
        · exact NNFFormula.wellFormed_subst φ id hθ hc
        · exact hc
  | frPremise n s => exact GTermPattern.wellFormed_subst hθ n hc
  | factInState F s => exact GFactPattern.wellFormed_subst hθ F hc
  | premiseAt F s => exact GFactPattern.wellFormed_subst hθ F hc
  | termCondition c => exact GTermCondition.wellFormed_subst hθ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.wellFormed_subst hθ F hc
  | node s n => exact Node.wellFormed_subst hc hθ
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact GTermPattern.wellFormed_subst hθ p hc
      · exact hc

theorem replaceFormula_wellFormed {p q : Sig.GTermPattern}
    (h : p.wellFormed = true → q.wellFormed = true) :
    ∀ φ : NNFFormula Sig, φ.wellFormed = true →
      (replaceFormula p q φ).wellFormed = true
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b (.action A i), hφ => GActionPattern.wellFormed_replaceP h A hφ
  | .atom b (.mEq l r), hφ => by
      simp only [replaceFormula, NNFFormula.wellFormed, FormulaAtom.toTrace,
        TraceFormula.wellFormed, Bool.and_eq_true] at hφ ⊢
      exact ⟨GTermPattern.wellFormed_replaceP h l hφ.1, GTermPattern.wellFormed_replaceP h r hφ.2⟩
  | .atom b (.tLt i j), _ => rfl
  | .atom b (.tEq i j), _ => rfl
  | .and l r, hφ => by
      simp only [replaceFormula, NNFFormula.wellFormed, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_wellFormed h l hφ.1, replaceFormula_wellFormed h r hφ.2⟩
  | .or l r, hφ => by
      simp only [replaceFormula, NNFFormula.wellFormed, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_wellFormed h l hφ.1, replaceFormula_wellFormed h r hφ.2⟩
  | .allM s x b, hφ => replaceFormula_wellFormed h b hφ
  | .exM s x b, hφ => replaceFormula_wellFormed h b hφ
  | .allT i b, hφ => replaceFormula_wellFormed h b hφ
  | .exT i b, hφ => replaceFormula_wellFormed h b hφ

theorem Constraint.wellFormed_replaceP {p q : Sig.GTermPattern}
    (h : p.wellFormed = true → q.wellFormed = true) :
    ∀ c : Constraint Sig, c.wellFormed = true →
      (c.replaceP p q).wellFormed = true := by
  intro c hc
  cases c with
  | formula φ => exact replaceFormula_wellFormed h φ hc
  | frPremise n s => exact GTermPattern.wellFormed_replaceP h n hc
  | factInState F s => exact GFactPattern.wellFormed_replaceP h F hc
  | premiseAt F s => exact GFactPattern.wellFormed_replaceP h F hc
  | termCondition c =>
      cases c <;> exact GTermPattern.wellFormed_replaceP h _ hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.wellFormed_replaceP h F hc
  | node s n => exact Node.wellFormed_replaceP hc h
  | edge => exact hc
  | chain => exact hc
  | irreducible p₀ | irreducibleAC p₀ => exact hc

theorem Constraint.wellFormed_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstWellFormed σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.wellFormed = true →
      (c.rename σ ρ).wellFormed = true := by
  intro c hc
  cases c with
  | formula φ => exact NNFFormula.wellFormed_subst φ ρ hσ hc
  | frPremise n s => exact GTermPattern.wellFormed_subst hσ n hc
  | factInState F s => exact GFactPattern.wellFormed_subst hσ F hc
  | premiseAt F s => exact GFactPattern.wellFormed_subst hσ F hc
  | termCondition c => exact GTermCondition.wellFormed_subst hσ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.wellFormed_subst hσ F hc
  | node s n =>
      exact Node.wellFormed_ofSubst _ fun m =>
        GTermPattern.wellFormed_subst hσ _ (Node.σ_wellFormed hc m)
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p => exact GTermPattern.wellFormed_subst hσ p hc

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A case of a source is well formed**: its equations, its ingredient facts, the conclusions it
records and the node of the step it builds its fact with, what it adds to a context
(`FactSourceCase.added`). -/
def FactSourceCase.WellFormed (c : FactSourceCase Sig) : Prop :=
  (∀ e ∈ c.equations, e.1.wellFormed = true ∧ e.2.wellFormed = true) ∧
    (∀ F ∈ c.ingredientFacts, F.wellFormed = true) ∧
    (∀ F ∈ c.concluded, F.wellFormed = true) ∧ ∀ n ∈ c.built, n.wellFormed = true

/-- **A refined source query keeps a context well formed**: every case it gives for a well-formed
fact and a well-formed context, from any supply, is well formed. -/
def RefinedSources.KeepsWellFormed {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  F.wellFormed = true → ∀ (next : Supply) (ctx : Ctx Sig) (cases : List (FactSourceCase Sig)),
    ctx.wellFormedB = true → R.alternatives next ctx = some cases → ∀ c ∈ cases, c.WellFormed

/-- **A source set keeps a context well formed**: its refinement, if any, keeps one.  Its rules
are well formed, as every rule is. -/
def Sources.KeepsWellFormed {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  ∀ R ∈ S.refined, R.KeepsWellFormed

/-- **A source-refinement schema keeps a context well formed** when the source set it gives for
every matcher substitution does. -/
def SourceRefinement.KeepsWellFormed {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).KeepsWellFormed

/-- **Sources that keep a context well formed**, found by instance search: every refinement of
`refs` does (`SourceRefinement.KeepsWellFormed`).  A requirement of the scope of the completeness
statements (`Search.ModelScope`), as `DestructorFreeSources` is. -/
class WellFormedSources {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Prop where
  keeps : ∀ r ∈ refs, r.KeepsWellFormed

instance WellFormedSources.nil {registry : GRuleRegistry Sig} :
    WellFormedSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance WellFormedSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : WellFormedSources refs]
    [h' : WellFormedSources refs'] : WellFormedSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.keeps r) (h'.keeps r)⟩

/-- The raw sources keep a context well formed: they have no refinement. -/
theorem GRuleRegistry.rawSources_keepsWellFormed (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsWellFormed :=
  fun _ h => nomatch h

/-- **The raw sources, refined under a condition, keep a context well formed** when the
refinement does. -/
theorem GRuleRegistry.rawSources_dite_keepsWellFormed (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsWellFormed) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsWellFormed := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact fun _ hm => Option.some.inj hm ▸ hR h
  · rw [dite_eq_right h]
    exact registry.rawSources_keepsWellFormed F

/-- **The source set a list that keeps a context well formed resolves a query to keeps one**: the
first schema that matches gives it, and the raw sources keep one. -/
theorem GRuleRegistry.resolveSources_keepsWellFormed (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsWellFormed) →
      ∀ F, (registry.resolveSources refs F).KeepsWellFormed
  | [], _, F => registry.rawSources_keepsWellFormed F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.KeepsWellFormed → (heq ▸ S' : Sources registry F).KeepsWellFormed := by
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
      · exact registry.resolveSources_keepsWellFormed
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end Tamalean.Core
