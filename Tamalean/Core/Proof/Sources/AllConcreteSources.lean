import Tamalean.Core.Proof.Matching.MatchDom
import Tamalean.Engine.Syntax.Names
import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Engine.Normalized.FormulaInst
import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Engine.Proof.Checker.Normalize
import Tamalean.Engine.Proof.Checker.Rename
import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# Patterns, rules and sources whose concrete terms pass a test

A pattern passes a test on ground terms (`test`) when every concrete term of it does
(`GTermPattern.allConcrete`); a rule, a node and a constraint pass it when each of their patterns
does (`ruleAllConcrete`, `Node.allConcrete`, `Constraint.allConcrete`), and a context when each of
its constraints does (`AllConcrete`).  The test on a node reads its rule too, so that its loose
record, the rule's patterns under its instance, passes it too.  This module has what keeps
patterns so: a substitution whose values pass the test (`SubstAllConcrete`), a rewriting into a
pattern that passes it, a match against such a pattern, and the nodes and records of rules that
pass it.  No proof here looks inside a concrete term, so that each holds for every test.

It also states the requirement on a model's sources that keeps a context passing the test, which
the completeness statements take (`Search.Scope`, `Search.Reached.allConcrete`): every case a
refinement gives, for a fact and a context that pass the test, on a registry whose rules pass it,
passes it, and the sources' rules are the registry's (`AllConcreteSources`).  It is decided per
model, as `DestructorFreeSources` is, by instances: those below cover the empty list and appends,
and the frontend registers one for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_allConcrete`).

Two tests are in use: that no public name of a term has a prime (`GTerm.unprimed`,
`PrimeFreeSources.lean`) and that a term is a name (`GTerm.isName`, `NamesOnlySources.lean`).
Those modules state each definition and theorem of this one at their test, under their names.
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## Patterns -/

section Term

variable {test : GTerm TSig → Bool}

/-- **Every pattern the substitution gives passes the test.** -/
def SubstAllConcrete (test : GTerm TSig → Bool) (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).allConcrete test = true

theorem SubstAllConcrete.metaVar : SubstAllConcrete test (TSig := TSig) GTermPattern.metaVar :=
  fun _ => rfl

theorem GTermPattern.allConcrete_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstAllConcrete test θ) :
    ∀ p : GTermPattern TSig, p.allConcrete test = true → (p.subst θ).allConcrete test = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.allConcrete_func, List.all_eq_true] at h
      simp only [GTermPattern.subst_func, GTermPattern.allConcrete_func, List.all_eq_true,
        List.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h q hq)

/-- **A substitution brings in a concrete term that fails the test only where the pattern or a value
has one**: the pattern of an instance that passes the test passes it, and so does the value of each
of its metavariables. -/
theorem GTermPattern.allConcrete_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).allConcrete test = true →
      p.allConcrete test = true ∧ ∀ m ∈ p.metas, (θ m).allConcrete test = true := by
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
      simp only [GTermPattern.subst_func, GTermPattern.allConcrete_func, List.all_eq_true,
        List.mem_map] at h
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [GTermPattern.allConcrete_func, List.all_eq_true]
        exact fun q hq => (ih q hq (h _ ⟨q, hq, rfl⟩)).1
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h _ ⟨q, hq, rfl⟩)).2 m hmq

/-- The arguments of an application that passes the test pass it. -/
theorem GTermPattern.args_allConcrete {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).allConcrete test = true) :
    ∀ x ∈ xs, x.allConcrete test = true := by
  simpa only [GTermPattern.allConcrete_func, List.all_eq_true] using h

/-- **Rewriting `src` into `dst` brings in no concrete term that fails the test** in a pattern that
passes the test, where `dst` passes the test if `src` does: an occurrence of `src` in such a pattern
passes the test. -/
theorem GTermPattern.allConcrete_replaceP {src dst : GTermPattern TSig}
    (h : src.allConcrete test = true → dst.allConcrete test = true) :
    ∀ p : GTermPattern TSig, p.allConcrete test = true → (p.replaceP src dst).allConcrete test =
    true := by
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
      · simp only [GTermPattern.allConcrete_func, List.all_eq_true, List.mem_map] at hp ⊢
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq (hp q hq)

end Term

variable {test : Sig.GTerm → Bool}

theorem GFactPattern.allConcrete_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstAllConcrete test θ) (F : GFactPattern Sig) (hF : F.allConcrete test = true) :
    (F.subst θ).allConcrete test = true := by
  cases F <;> simp only [GFactPattern.subst, GFactPattern.allConcrete_In,
    GFactPattern.allConcrete_Out, GFactPattern.allConcrete_Fr, GFactPattern.allConcrete_KD,
    GFactPattern.allConcrete_KU, GFactPattern.allConcrete_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.allConcrete_subst hθ _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.allConcrete_subst hθ q (hF q hq))

theorem GActionPattern.allConcrete_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstAllConcrete test θ) (A : GActionPattern Sig) (hA : A.allConcrete test = true) :
    (A.subst θ).allConcrete test = true := by
  cases A <;> simp only [GActionPattern.subst, GActionPattern.allConcrete_Fresh,
    GActionPattern.allConcrete_K, GActionPattern.allConcrete_KU,
    GActionPattern.allConcrete_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.allConcrete_subst hθ _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.allConcrete_subst hθ q (hA q hq))

theorem GTermCondition.allConcrete_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstAllConcrete test θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.allConcrete test = true) : (c.subst θ).allConcrete test = true := by
  cases c <;> exact GTermPattern.allConcrete_subst hθ _ hc

theorem GFactPattern.allConcrete_replaceP {src dst : Sig.GTermPattern}
    (h : src.allConcrete test = true → dst.allConcrete test = true) (F : GFactPattern Sig)
    (hF : F.allConcrete test = true) : (F.replaceP src dst).allConcrete test = true := by
  cases F <;> simp only [GFactPattern.replaceP, GFactPattern.allConcrete_In,
    GFactPattern.allConcrete_Out, GFactPattern.allConcrete_Fr, GFactPattern.allConcrete_KD,
    GFactPattern.allConcrete_KU, GFactPattern.allConcrete_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.allConcrete_replaceP h _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.allConcrete_replaceP h q (hF q hq))

theorem GActionPattern.allConcrete_replaceP {src dst : Sig.GTermPattern}
    (h : src.allConcrete test = true → dst.allConcrete test = true) (A : GActionPattern Sig)
    (hA : A.allConcrete test = true) : (A.replaceP src dst).allConcrete test = true := by
  cases A <;> simp only [GActionPattern.replaceP, GActionPattern.allConcrete_Fresh,
    GActionPattern.allConcrete_K, GActionPattern.allConcrete_KU,
    GActionPattern.allConcrete_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.allConcrete_replaceP h _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.allConcrete_replaceP h q (hA q hq))

/-! ## Formulas -/

theorem FormulaAtom.allConcrete_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstAllConcrete test σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.allConcrete test = true) : (a.subst σ ρ).toTrace.allConcrete test = true := by
  cases a with
  | action A i => exact GActionPattern.allConcrete_subst hσ A ha
  | tLt i j | tEq i j => rfl
  | mEq a b =>
      simp only [FormulaAtom.toTrace, TraceFormula.allConcrete, Bool.and_eq_true,
        FormulaAtom.subst] at ha ⊢
      exact ⟨GTermPattern.allConcrete_subst hσ a ha.1, GTermPattern.allConcrete_subst hσ b ha.2⟩

theorem SubstAllConcrete.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstAllConcrete test σ) (x : TermMetaId) : SubstAllConcrete test (shadowT σ x) := by
  intro y
  unfold Core.shadowT
  split
  · rfl
  · exact hσ y

theorem NNFFormula.allConcrete_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
      (ρ : TimeMetaId → TimeMetaId), SubstAllConcrete test σ → φ.allConcrete test = true →
        (φ.subst σ ρ).allConcrete test = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .atom _ a, _, ρ, hσ, h => FormulaAtom.allConcrete_subst hσ ρ a h
  | .and l r, _, ρ, hσ, h => by
      simp only [NNFFormula.allConcrete, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.allConcrete_subst l ρ hσ h.1, NNFFormula.allConcrete_subst r ρ hσ h.2⟩
  | .or l r, _, ρ, hσ, h => by
      simp only [NNFFormula.allConcrete, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.allConcrete_subst l ρ hσ h.1, NNFFormula.allConcrete_subst r ρ hσ h.2⟩
  | .allM _ x b, _, ρ, hσ, h => NNFFormula.allConcrete_subst b ρ (hσ.shadowT x) h
  | .exM _ x b, _, ρ, hσ, h => NNFFormula.allConcrete_subst b ρ (hσ.shadowT x) h
  | .allT i b, _, _, hσ, h => NNFFormula.allConcrete_subst b _ hσ h
  | .exT i b, _, _, hσ, h => NNFFormula.allConcrete_subst b _ hσ h

/-! ## Bindings -/

/-- **Every pattern the bindings bind passes the test.** -/
def Bindings.AllConcrete (test : Sig.GTerm → Bool) (σ : Bindings Sig) : Prop :=
  ∀ b ∈ σ, b.2.allConcrete test = true

theorem Bindings.AllConcrete.lookup {σ : Bindings Sig} (h : σ.AllConcrete test) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.allConcrete test = true := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem Bindings.AllConcrete.toSubst {σ : Bindings Sig} (h : σ.AllConcrete test) :
    SubstAllConcrete test σ.toSubst := by
  intro m
  unfold Bindings.toSubst
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.AllConcrete.toSubstOffset {σ : Bindings Sig} (h : σ.AllConcrete test) (off : Nat) :
    SubstAllConcrete test (σ.toSubstOffset off) := by
  intro m
  unfold Bindings.toSubstOffset
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.AllConcrete.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : σ.AllConcrete test) (hq : q.allConcrete test = true) (h : σ.bind p q = some σ') :
    σ'.AllConcrete test := by
  unfold Bindings.bind at h
  split at h
  · split at h
    · cases h; exact hσ
    · cases h
  · cases h; exact List.forall_mem_cons.mpr ⟨hq, hσ⟩

mutual

/-- **A match against a pattern that passes the test binds patterns that pass the test**, beyond
those the bindings it extends bind: it binds a metavariable to a part of the pattern it matches. -/
theorem matchTermPat_allConcrete : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → q.allConcrete test = true → σ.AllConcrete test → σ'.AllConcrete
    test
  | .metaVar p, q, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      exact hσ.bind hq h
  | .fresh _, .fresh _, σ, σ', h, _, hσ | .const _, .const _, σ, σ', h, _, hσ => by
      simp only [matchTermPat] at h
      split at h
      · cases h; exact hσ
      · cases h
  | .func f xs, .func g ys, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      split at h
      · exact matchTermPatList_allConcrete h (GTermPattern.args_allConcrete hq) hσ
      · cases h
  | .fresh _, .metaVar _, _, _, h, _, _ | .fresh _, .const _, _, _, h, _, _
  | .fresh _, .func _ _, _, _, h, _, _ | .const _, .metaVar _, _, _, h, _, _
  | .const _, .fresh _, _, _, h, _, _ | .const _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .fresh _, _, _, h, _, _
  | .func _ _, .const _, _, _, h, _, _ => by
      simp [matchTermPat] at h

/-- `matchTermPat_allConcrete`, argument by argument. -/
theorem matchTermPatList_allConcrete : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, y.allConcrete test = true) → σ.AllConcrete test
    →
      σ'.AllConcrete test
  | [], [], σ, σ', h, _, hσ => by
      simp only [matchTermPatList, Option.some.injEq] at h; exact h ▸ hσ
  | x :: xs, y :: ys, σ, σ', h, hy, hσ => by
      simp only [matchTermPatList] at h
      obtain ⟨σ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact matchTermPatList_allConcrete h₂ (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (matchTermPat_allConcrete h₁ (hy y List.mem_cons_self) hσ)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h

end

theorem matchActionPat_allConcreteB {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : A.allConcrete test = true) (hσ : σ.AllConcrete test)
    :
    σ'.AllConcrete test := by
  cases A₀ <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact matchTermPat_allConcrete h hA hσ
      | (split at h
         · exact matchTermPatList_allConcrete h (List.all_eq_true.mp hA) hσ
         · cases h)
      | cases h

theorem matchFactPat_allConcreteB {F₀ F : GFactPattern Sig} {σ σ' : Bindings Sig}
    (h : matchFactPat F₀ F σ = some σ') (hF : F.allConcrete test = true) (hσ : σ.AllConcrete test) :
    σ'.AllConcrete test := by
  cases F₀ <;> cases F <;> simp only [matchFactPat] at h <;>
    first
      | exact matchTermPat_allConcrete h hF hσ
      | (split at h
         · exact matchTermPatList_allConcrete h (List.all_eq_true.mp hF) hσ
         · cases h)
      | cases h

/-- **A match against an action that passes the test binds patterns that pass the test.** -/
theorem matchActionPat_allConcrete {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.allConcrete test = true) :
    SubstAllConcrete test σ.toSubst :=
  (matchActionPat_allConcreteB h hA nofun).toSubst

/-- **A match against a fact that passes the test binds patterns that pass the test.** -/
theorem matchFactPat_allConcrete {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.allConcrete test = true) :
    SubstAllConcrete test σ.toSubst :=
  (matchFactPat_allConcreteB h hF nofun).toSubst

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Rules, nodes, constraints and contexts -/

/-- **The rule passes the test**: in its premises, actions and conclusions, and in its side
conditions. -/
def ruleAllConcrete (test : Sig.GTerm → Bool) (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.premises.all (GFactPattern.allConcrete test) && lr.rule.actions.all
    (GActionPattern.allConcrete test)
    && lr.rule.conclusions.all (GFactPattern.allConcrete test)
    && lr.rule.sideConditions.all (GTermCondition.allConcrete test)

/-- **The node passes the test**: in its rule (`ruleAllConcrete`), and in the pattern of each of its
parameters. -/
def Node.allConcrete (test : Sig.GTerm → Bool) (n : Node Sig) : Bool :=
  ruleAllConcrete test n.rule && n.inst.all (GTermPattern.allConcrete test)

/-- **The constraint passes the test**, in every pattern it has, and in the rule of a step it
records. -/
def Constraint.allConcrete (test : Sig.GTerm → Bool) : Constraint Sig → Bool
  | .formula φ => φ.allConcrete test
  | .frPremise n _ => n.allConcrete test
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => F.allConcrete test
  | .termCondition c => c.allConcrete test
  | .ruleAt R _ => ruleAllConcrete test R
  | .node _ n => n.allConcrete test
  | .edge .. | .chain .. => true
  | .irreducible p | .irreducibleAC p => p.allConcrete test

/-- **The context passes the test** (`Constraint.allConcrete`), and so do the rules of its steps: no
equation, fact, formula, sort condition or node of it has a concrete term, a name, that fails the
test.  What every context the checker reaches from a seed of the completeness statements' scope
keeps (`Search.Reached.allConcrete`). -/
def AllConcrete (test : Sig.GTerm → Bool) (X : Ctx Sig) : Prop := ∀ c ∈ X, c.allConcrete test = true

/-- **Every rule of the registry passes the test** (`ruleAllConcrete`). -/
def RulesAllConcrete (test : Sig.GTerm → Bool) (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ruleAllConcrete test lr = true

variable {test : Sig.GTerm → Bool}

@[simp] theorem allConcrete_nil : AllConcrete test ([] : Ctx Sig) := nofun

@[simp] theorem allConcrete_cons {c : Constraint Sig} {X : Ctx Sig} :
    AllConcrete test (c :: X) ↔ c.allConcrete test = true ∧ AllConcrete test X :=
  List.forall_mem_cons

@[simp] theorem allConcrete_append {X Y : Ctx Sig} :
    AllConcrete test (X ++ Y) ↔ AllConcrete test X ∧ AllConcrete test Y :=
  List.forall_mem_append

theorem allConcrete_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).allConcrete test = true) : AllConcrete test (L.map f) :=
  List.forall_mem_map.mpr h

theorem AllConcrete.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : AllConcrete test X) :
    AllConcrete test (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem allConcrete_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.allConcrete test = true) :
    AllConcrete test (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem allConcrete_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, AllConcrete test (f a)) : AllConcrete test (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem ruleAllConcrete_iff {lr : GLawfulProtocolRule Sig} :
    ruleAllConcrete test lr = true ↔
      (∀ F ∈ lr.rule.premises, F.allConcrete test = true) ∧
      (∀ A ∈ lr.rule.actions, A.allConcrete test = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.allConcrete test = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.allConcrete test = true := by
  simp only [ruleAllConcrete, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem fr_allConcrete : ruleAllConcrete test (AttackerRules.fr Sig) = true := rfl
theorem isend_allConcrete : ruleAllConcrete test (AttackerRules.isend Sig) = true := rfl
theorem irecv_allConcrete : ruleAllConcrete test (AttackerRules.irecv Sig) = true := rfl
theorem coerce_allConcrete : ruleAllConcrete test (AttackerRules.coerce Sig) = true := rfl

/-- The construction rule of a symbol has no concrete term: its patterns are its parameters and
their application. -/
theorem kuApply_allConcrete (f : Sig.FunSym) :
    ruleAllConcrete test (AttackerRules.kuApplyLawful Sig f) = true := by
  simp [ruleAllConcrete, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.all_map,
    Function.comp_def]

theorem Node.σ_allConcreteB {n : Node Sig} (h : n.inst.all (GTermPattern.allConcrete test) = true) :
    SubstAllConcrete test n.σ := by
  intro m
  unfold Node.σ
  rw [List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact (List.all_eq_true.mp h) p (List.mem_of_getElem? hm)

theorem Node.allConcrete_iff {n : Node Sig} :
    n.allConcrete test = true ↔
      ruleAllConcrete test n.rule = true ∧ n.inst.all (GTermPattern.allConcrete test) = true := by
  simp only [Node.allConcrete, Bool.and_eq_true]

theorem Node.premise_allConcrete {n : Node Sig} (h : n.allConcrete test = true)
    {F : GFactPattern Sig}
    (hF : F ∈ n.premises) : F.allConcrete test = true := by
  obtain ⟨hr, hi⟩ := Node.allConcrete_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.allConcrete_subst (Node.σ_allConcreteB hi) F₀
    ((ruleAllConcrete_iff.mp hr).1 F₀ hF₀)

theorem Node.action_allConcrete {n : Node Sig} (h : n.allConcrete test = true)
    {A : GActionPattern Sig}
    (hA : A ∈ n.actions) : A.allConcrete test = true := by
  obtain ⟨hr, hi⟩ := Node.allConcrete_iff.mp h
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact GActionPattern.allConcrete_subst (Node.σ_allConcreteB hi) A₀
    ((ruleAllConcrete_iff.mp hr).2.1 A₀ hA₀)

theorem Node.conclusion_allConcrete {n : Node Sig} (h : n.allConcrete test = true)
    {F : GFactPattern Sig}
    (hF : F ∈ n.conclusions) : F.allConcrete test = true := by
  obtain ⟨hr, hi⟩ := Node.allConcrete_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.allConcrete_subst (Node.σ_allConcreteB hi) F₀
    ((ruleAllConcrete_iff.mp hr).2.2.1 F₀ hF₀)

theorem Node.side_allConcrete {n : Node Sig} (h : n.allConcrete test = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.allConcrete test = true := by
  obtain ⟨hr, hi⟩ := Node.allConcrete_iff.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact GTermCondition.allConcrete_subst (Node.σ_allConcreteB hi) c₀
    ((ruleAllConcrete_iff.mp hr).2.2.2 c₀ hc₀)

theorem Node.premise?_allConcrete {n : Node Sig} (h : n.allConcrete test = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.allConcrete test = true := by
  unfold Node.premise? at hP
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hP
  exact Node.premise_allConcrete h (List.mem_map_of_mem (List.mem_of_getElem? hP₀))

theorem Node.conclusion?_allConcrete {n : Node Sig} (h : n.allConcrete test = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.allConcrete test = true := by
  unfold Node.conclusion? at hC
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hC
  exact Node.conclusion_allConcrete h (List.mem_map_of_mem (List.mem_of_getElem? hC₀))

theorem Node.σ_allConcrete {n : Node Sig} (h : n.allConcrete test = true) (m : TermMetaId) :
    (n.σ m).allConcrete test = true :=
  Node.σ_allConcreteB (Node.allConcrete_iff.mp h).2 m

theorem Node.allConcrete_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} (hlr : ruleAllConcrete test lr = true)
    (hθ : SubstAllConcrete test θ) : (Node.ofSubst lr θ).allConcrete test = true := by
  refine Node.allConcrete_iff.mpr ⟨hlr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact hθ _

theorem Node.allConcrete_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.allConcrete test = true) (hθ : SubstAllConcrete test θ) : (n.subst θ).allConcrete test =
    true := by
  obtain ⟨hr, hi⟩ := Node.allConcrete_iff.mp hn
  refine Node.allConcrete_iff.mpr ⟨hr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact GTermPattern.allConcrete_subst hθ q (List.all_eq_true.mp hi q hq)

theorem Node.allConcrete_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.allConcrete test = true) (h : p.allConcrete test = true → q.allConcrete test = true) :
    (n.replaceP p q).allConcrete test = true := by
  obtain ⟨hr, hi⟩ := Node.allConcrete_iff.mp hn
  refine Node.allConcrete_iff.mpr ⟨hr, List.all_eq_true.mpr fun r hr' => ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  exact GTermPattern.allConcrete_replaceP h r₀ (List.all_eq_true.mp hi r₀ hr₀)

theorem Constraint.allConcrete_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).allConcrete test = (a.allConcrete test && b.allConcrete test) := rfl

@[simp] theorem Constraint.allConcrete_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).allConcrete test = true := rfl

@[simp] theorem Constraint.allConcrete_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).allConcrete test = true := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.allConcrete_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).allConcrete test = A.allConcrete test := rfl

/-- **The loose record of a node passes the test** where the node does. -/
theorem Node.record_allConcrete {n : Node Sig} (hn : n.allConcrete test = true) (s : TimeMetaId) :
    ∀ c ∈ n.record s, c.allConcrete test = true := by
  intro c hc
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨F, hF, hc⟩ | ⟨F, hF, rfl⟩
  · exact (Node.allConcrete_iff.mp hn).1
  · have hFc := Node.premise_allConcrete hn hF
    cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> exact hFc
  · unfold Node.recordedConclusions at hF
    split at hF
    · cases hF
    · exact Node.conclusion_allConcrete hn hF

/-- **The expansion of a context that passes the test passes it**: a node's record does where the
node does (`Node.record_allConcrete`). -/
theorem AllConcrete.expand {ctx : Ctx Sig} (h : AllConcrete test ctx) :
    AllConcrete test ctx.expand := by
  intro c hc
  rcases Ctx.mem_expand hc with hc | ⟨s, n, hn, hc⟩ | ⟨s, k, t, l, -, rfl⟩
  · exact h c hc
  · exact Node.record_allConcrete (h _ hn) s c hc
  · rfl

theorem AllConcrete.sourceView {ctx : Ctx Sig} (h : AllConcrete test ctx) :
    AllConcrete test ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · exact allConcrete_append.mpr ⟨h.expand, h.filter _⟩
  · exact h

theorem Constraint.allConcrete_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.allConcrete test = true) :
    ∀ c : Constraint Sig, c.allConcrete test = true → (c.substitute T x t).allConcrete test = true
    := by
  have hθ : SubstAllConcrete test (substAt x t) := fun m => by
    unfold substAt; split
    · exact ht
    · rfl
  intro c hc
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.allConcrete, substFormula]
      split
      · exact hc
      · split
        · exact NNFFormula.allConcrete_subst φ id hθ hc
        · exact hc
  | frPremise n s => exact GTermPattern.allConcrete_subst hθ n hc
  | factInState F s => exact GFactPattern.allConcrete_subst hθ F hc
  | premiseAt F s => exact GFactPattern.allConcrete_subst hθ F hc
  | termCondition c => exact GTermCondition.allConcrete_subst hθ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.allConcrete_subst hθ F hc
  | node s n => exact Node.allConcrete_subst hc hθ
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact GTermPattern.allConcrete_subst hθ p hc
      · exact hc

theorem replaceFormula_allConcrete {p q : Sig.GTermPattern}
    (h : p.allConcrete test = true → q.allConcrete test = true) :
    ∀ φ : NNFFormula Sig, φ.allConcrete test = true → (replaceFormula p q φ).allConcrete test = true
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b (.action A i), hφ => GActionPattern.allConcrete_replaceP h A hφ
  | .atom b (.mEq l r), hφ => by
      simp only [replaceFormula, NNFFormula.allConcrete, FormulaAtom.toTrace,
        TraceFormula.allConcrete, Bool.and_eq_true] at hφ ⊢
      exact ⟨GTermPattern.allConcrete_replaceP h l hφ.1, GTermPattern.allConcrete_replaceP h r hφ.2⟩
  | .atom b (.tLt i j), _ => rfl
  | .atom b (.tEq i j), _ => rfl
  | .and l r, hφ => by
      simp only [replaceFormula, NNFFormula.allConcrete, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_allConcrete h l hφ.1, replaceFormula_allConcrete h r hφ.2⟩
  | .or l r, hφ => by
      simp only [replaceFormula, NNFFormula.allConcrete, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_allConcrete h l hφ.1, replaceFormula_allConcrete h r hφ.2⟩
  | .allM s x b, hφ => replaceFormula_allConcrete h b hφ
  | .exM s x b, hφ => replaceFormula_allConcrete h b hφ
  | .allT i b, hφ => replaceFormula_allConcrete h b hφ
  | .exT i b, hφ => replaceFormula_allConcrete h b hφ

theorem Constraint.allConcrete_replaceP {p q : Sig.GTermPattern}
    (h : p.allConcrete test = true → q.allConcrete test = true) :
    ∀ c : Constraint Sig, c.allConcrete test = true → (c.replaceP p q).allConcrete test = true := by
  intro c hc
  cases c with
  | formula φ => exact replaceFormula_allConcrete h φ hc
  | frPremise n s => exact GTermPattern.allConcrete_replaceP h n hc
  | factInState F s => exact GFactPattern.allConcrete_replaceP h F hc
  | premiseAt F s => exact GFactPattern.allConcrete_replaceP h F hc
  | termCondition c =>
      cases c <;> exact GTermPattern.allConcrete_replaceP h _ hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.allConcrete_replaceP h F hc
  | node s n => exact Node.allConcrete_replaceP hc h
  | edge => exact hc
  | chain => exact hc
  | irreducible p₀ | irreducibleAC p₀ => exact hc

theorem Constraint.allConcrete_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstAllConcrete test σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.allConcrete test = true → (c.rename σ ρ).allConcrete test = true := by
  intro c hc
  cases c with
  | formula φ => exact NNFFormula.allConcrete_subst φ ρ hσ hc
  | frPremise n s => exact GTermPattern.allConcrete_subst hσ n hc
  | factInState F s => exact GFactPattern.allConcrete_subst hσ F hc
  | premiseAt F s => exact GFactPattern.allConcrete_subst hσ F hc
  | termCondition c => exact GTermCondition.allConcrete_subst hσ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.allConcrete_subst hσ F hc
  | node s n =>
      exact Node.allConcrete_ofSubst (Node.allConcrete_iff.mp hc).1 fun m =>
        GTermPattern.allConcrete_subst hσ _ (Node.σ_allConcrete hc m)
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p => exact GTermPattern.allConcrete_subst hσ p hc

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature} {test : Sig.GTerm → Bool}

/-! ## Sources -/

/-- **A case of a source passes the test**: in its equations, its ingredient facts, the conclusions
it records and the node of the step it builds its fact with, what it adds to a context
(`FactSourceCase.added`). -/
def FactSourceCase.AllConcrete (test : Sig.GTerm → Bool) (c : FactSourceCase Sig) : Prop :=
  (∀ e ∈ c.equations, e.1.allConcrete test = true ∧ e.2.allConcrete test = true) ∧
    (∀ F ∈ c.ingredientFacts, F.allConcrete test = true) ∧
    (∀ F ∈ c.concluded, F.allConcrete test = true) ∧ ∀ n ∈ c.built, n.allConcrete test = true

/-- **A refined source query keeps a context passing the test**: on a registry whose rules pass the
test, every case it gives for a fact and a context that pass the test, from any supply, passes the
test. -/
def RefinedSources.KeepsAllConcrete (test : Sig.GTerm → Bool) {registry : GRuleRegistry Sig}
    {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  RulesAllConcrete test registry → F.allConcrete test = true → ∀ (next : Supply) (ctx : Ctx Sig)
    (cases : List (FactSourceCase Sig)), AllConcrete test ctx →
      R.alternatives next ctx = some cases → ∀ c ∈ cases, c.AllConcrete test

/-- **A source set keeps a context passing the test**: its rules are the registry's, and its
refinement, if any, keeps the context so. -/
def Sources.KeepsAllConcrete (test : Sig.GTerm → Bool) {registry : GRuleRegistry Sig}
    {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  (∀ lr ∈ S.rules, lr ∈ registry.rules) ∧ ∀ R ∈ S.refined, R.KeepsAllConcrete test

/-- **A source-refinement schema keeps a context passing the test** when the source set it gives for
every matcher substitution does. -/
def SourceRefinement.KeepsAllConcrete (test : Sig.GTerm → Bool) {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).KeepsAllConcrete test

/-- **Sources that keep a context passing the test**, found by instance search: every refinement of
`refs` does (`SourceRefinement.KeepsAllConcrete`).  A requirement of the scope of the completeness
statements (`Search.Scope`), as `DestructorFreeSources` is, for the two tests in use
(`PrimeFreeSources`, `NamesOnlySources`). -/
class AllConcreteSources (test : Sig.GTerm → Bool) {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Prop where
  keeps : ∀ r ∈ refs, r.KeepsAllConcrete test

instance AllConcreteSources.nil {registry : GRuleRegistry Sig} :
    AllConcreteSources test ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance AllConcreteSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : AllConcreteSources test refs]
    [h' : AllConcreteSources test refs'] : AllConcreteSources test (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.keeps r) (h'.keeps r)⟩

/-- The raw sources keep a context passing the test: their rules are the registry's, and they have
no refinement. -/
theorem GRuleRegistry.rawSources_keepsAllConcrete (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsAllConcrete test :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => nomatch h⟩

/-- **The raw sources, refined under a condition, keep a context passing the test** when the
refinement does. -/
theorem GRuleRegistry.rawSources_dite_keepsAllConcrete (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsAllConcrete test) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsAllConcrete test := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact ⟨fun _ hm => (List.mem_filter.mp hm).1, fun _ hm => Option.some.inj hm ▸ hR h⟩
  · rw [dite_eq_right h]
    exact registry.rawSources_keepsAllConcrete F

/-- **The source set a list that keeps a context passing the test resolves a query to keeps it so**:
the first schema that matches gives it, and the raw sources keep it so. -/
theorem GRuleRegistry.resolveSources_keepsAllConcrete (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsAllConcrete test) →
      ∀ F, (registry.resolveSources refs F).KeepsAllConcrete test
  | [], _, F => registry.rawSources_keepsAllConcrete F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.KeepsAllConcrete test → (heq ▸ S' : Sources registry F).KeepsAllConcrete test := by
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
      · exact registry.resolveSources_keepsAllConcrete
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end Tamalean.Core
