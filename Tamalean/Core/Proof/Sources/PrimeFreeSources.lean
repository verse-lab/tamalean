import Tamalean.Core.Proof.Matching.MatchDom
import Tamalean.Engine.Syntax.Names
import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Engine.Normalized.FormulaInst
import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Engine.Proof.Checker.Normalize
import Tamalean.Engine.Proof.Checker.Rename
import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# Patterns, rules and sources whose names have no prime

A pattern's names have no prime when no public name of it has one (`GTermPattern.unprimed`); a
rule's, a node's and a constraint's when none of their patterns has one (`ruleUnprimed`,
`Node.unprimed`, `Constraint.unprimed`), and a context's when none of its constraints has one
(`NamesUnprimed`).  The test on a node reads its rule too, so that its loose record, the rule's
patterns under its instance, has none either.  This module has what keeps such names so: a
substitution whose values have none (`SubstUnprimed`), a rewriting into a pattern without one, a
match against a pattern without one, and the nodes and records of rules without one.  It is
`DestructorFreeSources.lean` for names in place of destructors.

It also states the requirement on a model's sources that keeps a context's names without a
prime, which the completeness statements take (`Search.Scope`, `Search.Reached.namesUnprimed`):
every case a refinement gives, for a fact and a context whose names have none, on a registry
whose rules have none, has none, and the sources' rules are the registry's (`PrimeFreeSources`).
It is decided per model, as `DestructorFreeSources` is, by instances: those below cover the empty
list and appends, and the frontend registers one for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_primeFree`).
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## Patterns -/

/-- **No pattern the substitution gives has a name with a prime.** -/
def SubstUnprimed (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).unprimed = true

theorem SubstUnprimed.metaVar : SubstUnprimed (TSig := TSig) GTermPattern.metaVar :=
  fun _ => rfl

theorem GTermPattern.unprimed_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstUnprimed θ) :
    ∀ p : GTermPattern TSig, p.unprimed = true → (p.subst θ).unprimed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | concrete t => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.unprimed_func, List.all_eq_true] at h
      simp only [GTermPattern.subst_func, GTermPattern.unprimed_func, List.all_eq_true,
        List.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h q hq)

/-- **A substitution brings in a name with a prime only where the pattern or a value has one**:
the pattern of an instance whose names have none has none, and nor does the value of any of its
metavariables. -/
theorem GTermPattern.unprimed_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).unprimed = true →
      p.unprimed = true ∧ ∀ m ∈ p.metas, (θ m).unprimed = true := by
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
      simp only [GTermPattern.subst_func, GTermPattern.unprimed_func, List.all_eq_true,
        List.mem_map] at h
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [GTermPattern.unprimed_func, List.all_eq_true]
        exact fun q hq => (ih q hq (h _ ⟨q, hq, rfl⟩)).1
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h _ ⟨q, hq, rfl⟩)).2 m hmq

/-- The arguments of an application whose names have no prime have none. -/
theorem GTermPattern.args_unprimed {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).unprimed = true) : ∀ x ∈ xs, x.unprimed = true := by
  simpa only [GTermPattern.unprimed_func, List.all_eq_true] using h

/-- **Rewriting `src` into `dst` brings in no name with a prime** in a pattern without one, where
`dst` has none if `src` has none: an occurrence of `src` in such a pattern has none. -/
theorem GTermPattern.unprimed_replaceP {src dst : GTermPattern TSig}
    (h : src.unprimed = true → dst.unprimed = true) :
    ∀ p : GTermPattern TSig, p.unprimed = true → (p.replaceP src dst).unprimed = true := by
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
      · simp only [GTermPattern.unprimed_func, List.all_eq_true, List.mem_map] at hp ⊢
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq (hp q hq)

theorem GFactPattern.unprimed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstUnprimed θ) (F : GFactPattern Sig) (hF : F.unprimed = true) :
    (F.subst θ).unprimed = true := by
  cases F <;> simp only [GFactPattern.subst, GFactPattern.unprimed_In,
    GFactPattern.unprimed_Out, GFactPattern.unprimed_Fr, GFactPattern.unprimed_KD,
    GFactPattern.unprimed_KU, GFactPattern.unprimed_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.unprimed_subst hθ _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.unprimed_subst hθ q (hF q hq))

theorem GActionPattern.unprimed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstUnprimed θ) (A : GActionPattern Sig) (hA : A.unprimed = true) :
    (A.subst θ).unprimed = true := by
  cases A <;> simp only [GActionPattern.subst, GActionPattern.unprimed_Fresh,
    GActionPattern.unprimed_K, GActionPattern.unprimed_KU,
    GActionPattern.unprimed_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.unprimed_subst hθ _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.unprimed_subst hθ q (hA q hq))

theorem GTermCondition.unprimed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstUnprimed θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.unprimed = true) : (c.subst θ).unprimed = true := by
  cases c <;> exact GTermPattern.unprimed_subst hθ _ hc

theorem GFactPattern.unprimed_replaceP {src dst : Sig.GTermPattern}
    (h : src.unprimed = true → dst.unprimed = true) (F : GFactPattern Sig)
    (hF : F.unprimed = true) : (F.replaceP src dst).unprimed = true := by
  cases F <;> simp only [GFactPattern.replaceP, GFactPattern.unprimed_In,
    GFactPattern.unprimed_Out, GFactPattern.unprimed_Fr, GFactPattern.unprimed_KD,
    GFactPattern.unprimed_KU, GFactPattern.unprimed_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.unprimed_replaceP h _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.unprimed_replaceP h q (hF q hq))

theorem GActionPattern.unprimed_replaceP {src dst : Sig.GTermPattern}
    (h : src.unprimed = true → dst.unprimed = true) (A : GActionPattern Sig)
    (hA : A.unprimed = true) : (A.replaceP src dst).unprimed = true := by
  cases A <;> simp only [GActionPattern.replaceP, GActionPattern.unprimed_Fresh,
    GActionPattern.unprimed_K, GActionPattern.unprimed_KU,
    GActionPattern.unprimed_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.unprimed_replaceP h _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.unprimed_replaceP h q (hA q hq))

/-! ## Formulas -/

theorem FormulaAtom.unprimed_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstUnprimed σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.unprimed = true) : (a.subst σ ρ).toTrace.unprimed = true := by
  cases a with
  | action A i => exact GActionPattern.unprimed_subst hσ A ha
  | tLt i j | tEq i j => rfl
  | mEq a b =>
      simp only [FormulaAtom.toTrace, TraceFormula.unprimed, Bool.and_eq_true,
        FormulaAtom.subst] at ha ⊢
      exact ⟨GTermPattern.unprimed_subst hσ a ha.1, GTermPattern.unprimed_subst hσ b ha.2⟩

theorem SubstUnprimed.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstUnprimed σ) (x : TermMetaId) : SubstUnprimed (shadowT σ x) := by
  intro y
  unfold Core.shadowT
  split
  · rfl
  · exact hσ y

theorem NNFFormula.unprimed_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
      (ρ : TimeMetaId → TimeMetaId), SubstUnprimed σ → φ.unprimed = true →
        (φ.subst σ ρ).unprimed = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .atom _ a, _, ρ, hσ, h => FormulaAtom.unprimed_subst hσ ρ a h
  | .and l r, _, ρ, hσ, h => by
      simp only [NNFFormula.unprimed, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.unprimed_subst l ρ hσ h.1, NNFFormula.unprimed_subst r ρ hσ h.2⟩
  | .or l r, _, ρ, hσ, h => by
      simp only [NNFFormula.unprimed, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.unprimed_subst l ρ hσ h.1, NNFFormula.unprimed_subst r ρ hσ h.2⟩
  | .allM _ x b, _, ρ, hσ, h => NNFFormula.unprimed_subst b ρ (hσ.shadowT x) h
  | .exM _ x b, _, ρ, hσ, h => NNFFormula.unprimed_subst b ρ (hσ.shadowT x) h
  | .allT i b, _, _, hσ, h => NNFFormula.unprimed_subst b _ hσ h
  | .exT i b, _, _, hσ, h => NNFFormula.unprimed_subst b _ hσ h

/-! ## Bindings -/

/-- **No pattern the bindings bind has a name with a prime.** -/
def Bindings.Unprimed (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.unprimed = true

theorem Bindings.Unprimed.lookup {σ : Bindings Sig} (h : σ.Unprimed) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.unprimed = true := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem Bindings.Unprimed.toSubst {σ : Bindings Sig} (h : σ.Unprimed) :
    SubstUnprimed σ.toSubst := by
  intro m
  unfold Bindings.toSubst
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.Unprimed.toSubstOffset {σ : Bindings Sig} (h : σ.Unprimed) (off : Nat) :
    SubstUnprimed (σ.toSubstOffset off) := by
  intro m
  unfold Bindings.toSubstOffset
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.Unprimed.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : σ.Unprimed) (hq : q.unprimed = true) (h : σ.bind p q = some σ') : σ'.Unprimed := by
  unfold Bindings.bind at h
  split at h
  · split at h
    · cases h; exact hσ
    · cases h
  · cases h; exact List.forall_mem_cons.mpr ⟨hq, hσ⟩

mutual

/-- **A match against a pattern whose names have no prime binds no such name**, beyond those
the bindings it extends bind: it binds a metavariable to a part of the pattern it matches. -/
theorem matchTermPat_unprimed : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → q.unprimed = true → σ.Unprimed → σ'.Unprimed
  | .metaVar p, q, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      exact hσ.bind hq h
  | .concrete t, .concrete t', σ, σ', h, _, hσ => by
      simp only [matchTermPat] at h
      split at h
      · cases h; exact hσ
      · cases h
  | .func f xs, .func g ys, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      split at h
      · exact matchTermPatList_unprimed h (GTermPattern.args_unprimed hq) hσ
      · cases h
  | .concrete _, .metaVar _, _, _, h, _, _ | .concrete _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .concrete _, _, _, h, _, _ => by
      simp [matchTermPat] at h

/-- `matchTermPat_unprimed`, argument by argument. -/
theorem matchTermPatList_unprimed : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, y.unprimed = true) → σ.Unprimed →
      σ'.Unprimed
  | [], [], σ, σ', h, _, hσ => by
      simp only [matchTermPatList, Option.some.injEq] at h; exact h ▸ hσ
  | x :: xs, y :: ys, σ, σ', h, hy, hσ => by
      simp only [matchTermPatList] at h
      obtain ⟨σ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact matchTermPatList_unprimed h₂ (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (matchTermPat_unprimed h₁ (hy y List.mem_cons_self) hσ)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h

end

theorem matchActionPat_unprimedB {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : A.unprimed = true) (hσ : σ.Unprimed) :
    σ'.Unprimed := by
  cases A₀ <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact matchTermPat_unprimed h hA hσ
      | (split at h
         · exact matchTermPatList_unprimed h (List.all_eq_true.mp hA) hσ
         · cases h)
      | cases h

theorem matchFactPat_unprimedB {F₀ F : GFactPattern Sig} {σ σ' : Bindings Sig}
    (h : matchFactPat F₀ F σ = some σ') (hF : F.unprimed = true) (hσ : σ.Unprimed) :
    σ'.Unprimed := by
  cases F₀ <;> cases F <;> simp only [matchFactPat] at h <;>
    first
      | exact matchTermPat_unprimed h hF hσ
      | (split at h
         · exact matchTermPatList_unprimed h (List.all_eq_true.mp hF) hσ
         · cases h)
      | cases h

/-- **A match against an action whose names have no prime binds no such name.** -/
theorem matchActionPat_unprimed {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.unprimed = true) :
    SubstUnprimed σ.toSubst :=
  (matchActionPat_unprimedB h hA nofun).toSubst

/-- **A match against a fact whose names have no prime binds no such name.** -/
theorem matchFactPat_unprimed {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.unprimed = true) :
    SubstUnprimed σ.toSubst :=
  (matchFactPat_unprimedB h hF nofun).toSubst

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Rules, nodes, constraints and contexts -/

/-- **No public name of the rule has a prime**: in its premises, actions and conclusions, and in
its side conditions. -/
def ruleUnprimed (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.premises.all GFactPattern.unprimed && lr.rule.actions.all GActionPattern.unprimed
    && lr.rule.conclusions.all GFactPattern.unprimed
    && lr.rule.sideConditions.all GTermCondition.unprimed

/-- **No public name of the node has a prime**: of its rule (`ruleUnprimed`), and of the pattern
of each of its parameters. -/
def Node.unprimed (n : Node Sig) : Bool :=
  ruleUnprimed n.rule && n.inst.all GTermPattern.unprimed

/-- **No public name of the constraint has a prime**, in any pattern it has, nor in the rule of
a step it records. -/
def Constraint.unprimed : Constraint Sig → Bool
  | .formula φ => φ.unprimed
  | .frPremise n _ => n.unprimed
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => F.unprimed
  | .termCondition c => c.unprimed
  | .ruleAt R _ => ruleUnprimed R
  | .node _ n => n.unprimed
  | .edge .. | .chain .. => true
  | .irreducible p | .irreducibleAC p => p.unprimed

/-- **No public name of the context has a prime** (`Constraint.unprimed`), nor one of a rule of
its steps: what every context the checker reaches from a seed of the completeness statements'
scope keeps (`Search.Reached.namesUnprimed`). -/
def NamesUnprimed (X : Ctx Sig) : Prop := ∀ c ∈ X, c.unprimed = true

/-- **No public name of a rule of the registry has a prime** (`ruleUnprimed`). -/
def RulesUnprimed (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ruleUnprimed lr = true

@[simp] theorem namesUnprimed_nil : NamesUnprimed ([] : Ctx Sig) := nofun

@[simp] theorem namesUnprimed_cons {c : Constraint Sig} {X : Ctx Sig} :
    NamesUnprimed (c :: X) ↔ c.unprimed = true ∧ NamesUnprimed X :=
  List.forall_mem_cons

@[simp] theorem namesUnprimed_append {X Y : Ctx Sig} :
    NamesUnprimed (X ++ Y) ↔ NamesUnprimed X ∧ NamesUnprimed Y :=
  List.forall_mem_append

theorem namesUnprimed_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).unprimed = true) : NamesUnprimed (L.map f) :=
  List.forall_mem_map.mpr h

theorem NamesUnprimed.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NamesUnprimed X) :
    NamesUnprimed (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem namesUnprimed_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.unprimed = true) :
    NamesUnprimed (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem namesUnprimed_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NamesUnprimed (f a)) : NamesUnprimed (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem ruleUnprimed_iff {lr : GLawfulProtocolRule Sig} :
    ruleUnprimed lr = true ↔
      (∀ F ∈ lr.rule.premises, F.unprimed = true) ∧
      (∀ A ∈ lr.rule.actions, A.unprimed = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.unprimed = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.unprimed = true := by
  simp only [ruleUnprimed, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem fr_unprimed : ruleUnprimed (AttackerRules.fr Sig) = true := rfl
theorem isend_unprimed : ruleUnprimed (AttackerRules.isend Sig) = true := rfl
theorem irecv_unprimed : ruleUnprimed (AttackerRules.irecv Sig) = true := rfl
theorem coerce_unprimed : ruleUnprimed (AttackerRules.coerce Sig) = true := rfl

/-- The construction rule of a symbol has no name: its patterns are its parameters and their
application. -/
theorem kuApply_unprimed (f : Sig.FunSym) :
    ruleUnprimed (AttackerRules.kuApplyLawful Sig f) = true := by
  simp [ruleUnprimed, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.all_map,
    Function.comp_def]

theorem Node.σ_unprimedB {n : Node Sig} (h : n.inst.all GTermPattern.unprimed = true) :
    SubstUnprimed n.σ := by
  intro m
  unfold Node.σ
  rw [List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact (List.all_eq_true.mp h) p (List.mem_of_getElem? hm)

theorem Node.unprimed_iff {n : Node Sig} :
    n.unprimed = true ↔
      ruleUnprimed n.rule = true ∧ n.inst.all GTermPattern.unprimed = true := by
  simp only [Node.unprimed, Bool.and_eq_true]

theorem Node.premise_unprimed {n : Node Sig} (h : n.unprimed = true) {F : GFactPattern Sig}
    (hF : F ∈ n.premises) : F.unprimed = true := by
  obtain ⟨hr, hi⟩ := Node.unprimed_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.unprimed_subst (Node.σ_unprimedB hi) F₀
    ((ruleUnprimed_iff.mp hr).1 F₀ hF₀)

theorem Node.action_unprimed {n : Node Sig} (h : n.unprimed = true) {A : GActionPattern Sig}
    (hA : A ∈ n.actions) : A.unprimed = true := by
  obtain ⟨hr, hi⟩ := Node.unprimed_iff.mp h
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact GActionPattern.unprimed_subst (Node.σ_unprimedB hi) A₀
    ((ruleUnprimed_iff.mp hr).2.1 A₀ hA₀)

theorem Node.conclusion_unprimed {n : Node Sig} (h : n.unprimed = true) {F : GFactPattern Sig}
    (hF : F ∈ n.conclusions) : F.unprimed = true := by
  obtain ⟨hr, hi⟩ := Node.unprimed_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.unprimed_subst (Node.σ_unprimedB hi) F₀
    ((ruleUnprimed_iff.mp hr).2.2.1 F₀ hF₀)

theorem Node.side_unprimed {n : Node Sig} (h : n.unprimed = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.unprimed = true := by
  obtain ⟨hr, hi⟩ := Node.unprimed_iff.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact GTermCondition.unprimed_subst (Node.σ_unprimedB hi) c₀
    ((ruleUnprimed_iff.mp hr).2.2.2 c₀ hc₀)

theorem Node.premise?_unprimed {n : Node Sig} (h : n.unprimed = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.unprimed = true := by
  unfold Node.premise? at hP
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hP
  exact Node.premise_unprimed h (List.mem_map_of_mem (List.mem_of_getElem? hP₀))

theorem Node.conclusion?_unprimed {n : Node Sig} (h : n.unprimed = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.unprimed = true := by
  unfold Node.conclusion? at hC
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hC
  exact Node.conclusion_unprimed h (List.mem_map_of_mem (List.mem_of_getElem? hC₀))

theorem Node.σ_unprimed {n : Node Sig} (h : n.unprimed = true) (m : TermMetaId) :
    (n.σ m).unprimed = true :=
  Node.σ_unprimedB (Node.unprimed_iff.mp h).2 m

theorem Node.unprimed_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} (hlr : ruleUnprimed lr = true)
    (hθ : SubstUnprimed θ) : (Node.ofSubst lr θ).unprimed = true := by
  refine Node.unprimed_iff.mpr ⟨hlr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact hθ _

theorem Node.unprimed_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.unprimed = true) (hθ : SubstUnprimed θ) : (n.subst θ).unprimed = true := by
  obtain ⟨hr, hi⟩ := Node.unprimed_iff.mp hn
  refine Node.unprimed_iff.mpr ⟨hr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact GTermPattern.unprimed_subst hθ q (List.all_eq_true.mp hi q hq)

theorem Node.unprimed_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.unprimed = true) (h : p.unprimed = true → q.unprimed = true) :
    (n.replaceP p q).unprimed = true := by
  obtain ⟨hr, hi⟩ := Node.unprimed_iff.mp hn
  refine Node.unprimed_iff.mpr ⟨hr, List.all_eq_true.mpr fun r hr' => ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  exact GTermPattern.unprimed_replaceP h r₀ (List.all_eq_true.mp hi r₀ hr₀)

theorem Constraint.unprimed_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).unprimed = (a.unprimed && b.unprimed) := rfl

@[simp] theorem Constraint.unprimed_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).unprimed = true := rfl

@[simp] theorem Constraint.unprimed_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).unprimed = true := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.unprimed_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).unprimed = A.unprimed := rfl

/-- **The loose record of a node has no name with a prime** where the node has none. -/
theorem Node.record_unprimed {n : Node Sig} (hn : n.unprimed = true) (s : TimeMetaId) :
    ∀ c ∈ n.record s, c.unprimed = true := by
  intro c hc
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨F, hF, hc⟩ | ⟨F, hF, rfl⟩
  · exact (Node.unprimed_iff.mp hn).1
  · have hFc := Node.premise_unprimed hn hF
    cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> exact hFc
  · unfold Node.recordedConclusions at hF
    split at hF
    · cases hF
    · exact Node.conclusion_unprimed hn hF

/-- **The expansion of a context whose names have no prime has none**: a node's record has none
where the node has none (`Node.record_unprimed`). -/
theorem NamesUnprimed.expand {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    NamesUnprimed ctx.expand := by
  intro c hc
  rcases Ctx.mem_expand hc with hc | ⟨s, n, hn, hc⟩ | ⟨s, k, t, l, -, rfl⟩
  · exact h c hc
  · exact Node.record_unprimed (h _ hn) s c hc
  · rfl

theorem NamesUnprimed.sourceView {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    NamesUnprimed ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · exact namesUnprimed_append.mpr ⟨h.expand, h.filter _⟩
  · exact h

theorem Constraint.unprimed_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.unprimed = true) :
    ∀ c : Constraint Sig, c.unprimed = true → (c.substitute T x t).unprimed = true := by
  have hθ : SubstUnprimed (substAt x t) := fun m => by
    unfold substAt; split
    · exact ht
    · rfl
  intro c hc
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.unprimed, substFormula]
      split
      · exact hc
      · split
        · exact NNFFormula.unprimed_subst φ id hθ hc
        · exact hc
  | frPremise n s => exact GTermPattern.unprimed_subst hθ n hc
  | factInState F s => exact GFactPattern.unprimed_subst hθ F hc
  | premiseAt F s => exact GFactPattern.unprimed_subst hθ F hc
  | termCondition c => exact GTermCondition.unprimed_subst hθ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.unprimed_subst hθ F hc
  | node s n => exact Node.unprimed_subst hc hθ
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact GTermPattern.unprimed_subst hθ p hc
      · exact hc

theorem replaceFormula_unprimed {p q : Sig.GTermPattern}
    (h : p.unprimed = true → q.unprimed = true) :
    ∀ φ : NNFFormula Sig, φ.unprimed = true → (replaceFormula p q φ).unprimed = true
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b (.action A i), hφ => GActionPattern.unprimed_replaceP h A hφ
  | .atom b (.mEq l r), hφ => by
      simp only [replaceFormula, NNFFormula.unprimed, FormulaAtom.toTrace,
        TraceFormula.unprimed, Bool.and_eq_true] at hφ ⊢
      exact ⟨GTermPattern.unprimed_replaceP h l hφ.1, GTermPattern.unprimed_replaceP h r hφ.2⟩
  | .atom b (.tLt i j), _ => rfl
  | .atom b (.tEq i j), _ => rfl
  | .and l r, hφ => by
      simp only [replaceFormula, NNFFormula.unprimed, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_unprimed h l hφ.1, replaceFormula_unprimed h r hφ.2⟩
  | .or l r, hφ => by
      simp only [replaceFormula, NNFFormula.unprimed, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_unprimed h l hφ.1, replaceFormula_unprimed h r hφ.2⟩
  | .allM s x b, hφ => replaceFormula_unprimed h b hφ
  | .exM s x b, hφ => replaceFormula_unprimed h b hφ
  | .allT i b, hφ => replaceFormula_unprimed h b hφ
  | .exT i b, hφ => replaceFormula_unprimed h b hφ

theorem Constraint.unprimed_replaceP {p q : Sig.GTermPattern}
    (h : p.unprimed = true → q.unprimed = true) :
    ∀ c : Constraint Sig, c.unprimed = true → (c.replaceP p q).unprimed = true := by
  intro c hc
  cases c with
  | formula φ => exact replaceFormula_unprimed h φ hc
  | frPremise n s => exact GTermPattern.unprimed_replaceP h n hc
  | factInState F s => exact GFactPattern.unprimed_replaceP h F hc
  | premiseAt F s => exact GFactPattern.unprimed_replaceP h F hc
  | termCondition c =>
      cases c <;> exact GTermPattern.unprimed_replaceP h _ hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.unprimed_replaceP h F hc
  | node s n => exact Node.unprimed_replaceP hc h
  | edge => exact hc
  | chain => exact hc
  | irreducible p₀ | irreducibleAC p₀ => exact hc

theorem Constraint.unprimed_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstUnprimed σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.unprimed = true → (c.rename σ ρ).unprimed = true := by
  intro c hc
  cases c with
  | formula φ => exact NNFFormula.unprimed_subst φ ρ hσ hc
  | frPremise n s => exact GTermPattern.unprimed_subst hσ n hc
  | factInState F s => exact GFactPattern.unprimed_subst hσ F hc
  | premiseAt F s => exact GFactPattern.unprimed_subst hσ F hc
  | termCondition c => exact GTermCondition.unprimed_subst hσ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.unprimed_subst hσ F hc
  | node s n =>
      exact Node.unprimed_ofSubst (Node.unprimed_iff.mp hc).1 fun m =>
        GTermPattern.unprimed_subst hσ _ (Node.σ_unprimed hc m)
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p => exact GTermPattern.unprimed_subst hσ p hc

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Sources -/

/-- **No public name of a case of a source has a prime**: of its equations, its ingredient
facts, the conclusions it records and the node of the step it builds its fact with, what it adds
to a context (`FactSourceCase.added`). -/
def FactSourceCase.Unprimed (c : FactSourceCase Sig) : Prop :=
  (∀ e ∈ c.equations, e.1.unprimed = true ∧ e.2.unprimed = true) ∧
    (∀ F ∈ c.ingredientFacts, F.unprimed = true) ∧
    (∀ F ∈ c.concluded, F.unprimed = true) ∧ ∀ n ∈ c.built, n.unprimed = true

/-- **A refined source query keeps a context's names without a prime**: on a registry whose rules
have no name with a prime, every case it gives for a fact and a context whose names have none,
from any supply, has none. -/
def RefinedSources.KeepsUnprimed {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  RulesUnprimed registry → F.unprimed = true → ∀ (next : Supply) (ctx : Ctx Sig)
    (cases : List (FactSourceCase Sig)), NamesUnprimed ctx →
      R.alternatives next ctx = some cases → ∀ c ∈ cases, c.Unprimed

/-- **A source set keeps a context's names without a prime**: its rules are the registry's, and
its refinement, if any, keeps them so. -/
def Sources.KeepsUnprimed {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  (∀ lr ∈ S.rules, lr ∈ registry.rules) ∧ ∀ R ∈ S.refined, R.KeepsUnprimed

/-- **A source-refinement schema keeps a context's names without a prime** when the source set
it gives for every matcher substitution does. -/
def SourceRefinement.KeepsUnprimed {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).KeepsUnprimed

/-- **Sources that keep a context's names without a prime**, found by instance search: every
refinement of `refs` does (`SourceRefinement.KeepsUnprimed`).  A requirement of the scope of the
completeness statements (`Search.Scope`), as `DestructorFreeSources` is. -/
class PrimeFreeSources {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Prop where
  keeps : ∀ r ∈ refs, r.KeepsUnprimed

instance PrimeFreeSources.nil {registry : GRuleRegistry Sig} :
    PrimeFreeSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance PrimeFreeSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : PrimeFreeSources refs]
    [h' : PrimeFreeSources refs'] : PrimeFreeSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.keeps r) (h'.keeps r)⟩

/-- The raw sources keep a context's names without a prime: their rules are the registry's, and
they have no refinement. -/
theorem GRuleRegistry.rawSources_keepsUnprimed (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsUnprimed :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => nomatch h⟩

/-- **The raw sources, refined under a condition, keep a context's names without a prime** when
the refinement does. -/
theorem GRuleRegistry.rawSources_dite_keepsUnprimed (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsUnprimed) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsUnprimed := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact ⟨fun _ hm => (List.mem_filter.mp hm).1, fun _ hm => Option.some.inj hm ▸ hR h⟩
  · rw [dite_eq_right h]
    exact registry.rawSources_keepsUnprimed F

/-- **The source set a list that keeps a context's names without a prime resolves a query to
keeps them so**: the first schema that matches gives it, and the raw sources keep them. -/
theorem GRuleRegistry.resolveSources_keepsUnprimed (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsUnprimed) →
      ∀ F, (registry.resolveSources refs F).KeepsUnprimed
  | [], _, F => registry.rawSources_keepsUnprimed F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.KeepsUnprimed → (heq ▸ S' : Sources registry F).KeepsUnprimed := by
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
      · exact registry.resolveSources_keepsUnprimed
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end Tamalean.Core
