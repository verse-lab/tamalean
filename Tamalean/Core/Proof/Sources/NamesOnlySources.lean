import Tamalean.Core.Proof.Matching.MatchDom
import Tamalean.Engine.Syntax.Names
import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Engine.Normalized.FormulaInst
import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Engine.Proof.Checker.Normalize
import Tamalean.Engine.Proof.Checker.Rename
import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# Patterns, rules and sources that write names only as concrete terms

A pattern writes names only when every concrete term of it is a name (`GTermPattern.namesOnly`):
it writes no compound ground term as one concrete term, such as `.concrete (h('a'))` for
`h(.concrete 'a')`.  A rule, a node and a constraint write names only when each of their patterns
does (`ruleNamesOnly`, `Node.namesOnly`, `Constraint.namesOnly`), and a context when each of its
constraints does (`NamesOnly`).  The test on a node reads its rule too, so that its loose record,
the rule's patterns under its instance, writes names only too.  This module has what keeps
patterns so: a substitution whose values write names only (`SubstNamesOnly`), a rewriting into a
pattern that writes names only, a match against such a pattern, and the nodes and records of
rules that write names only.  It is `PrimeFreeSources.lean` for concrete terms in place of names
with a prime.

It also states the requirement on a model's sources that keeps a context writing names only,
which the completeness statements take (`Search.Scope`, `Search.Reached.namesOnly`): every case a
refinement gives, for a fact and a context that write names only, on a registry whose rules write
names only, writes names only, and the sources' rules are the registry's (`NamesOnlySources`).
It is decided per model, as `PrimeFreeSources` is, by instances: those below cover the empty list
and appends, and the frontend registers one for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_namesOnly`).
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## Patterns -/

/-- **Every pattern the substitution gives writes names only.** -/
def SubstNamesOnly (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).namesOnly = true

theorem SubstNamesOnly.metaVar : SubstNamesOnly (TSig := TSig) GTermPattern.metaVar :=
  fun _ => rfl

theorem GTermPattern.namesOnly_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstNamesOnly θ) :
    ∀ p : GTermPattern TSig, p.namesOnly = true → (p.subst θ).namesOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | concrete t => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.namesOnly_func, List.all_eq_true] at h
      simp only [GTermPattern.subst_func, GTermPattern.namesOnly_func, List.all_eq_true,
        List.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h q hq)

/-- **A substitution brings in a compound concrete term only where the pattern or a value has
one**: the pattern of an instance that writes names only writes names only, and so does the value
of each of its metavariables. -/
theorem GTermPattern.namesOnly_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).namesOnly = true →
      p.namesOnly = true ∧ ∀ m ∈ p.metas, (θ m).namesOnly = true := by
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
      simp only [GTermPattern.subst_func, GTermPattern.namesOnly_func, List.all_eq_true,
        List.mem_map] at h
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [GTermPattern.namesOnly_func, List.all_eq_true]
        exact fun q hq => (ih q hq (h _ ⟨q, hq, rfl⟩)).1
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h _ ⟨q, hq, rfl⟩)).2 m hmq

/-- The arguments of an application that writes names only write names only. -/
theorem GTermPattern.args_namesOnly {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).namesOnly = true) : ∀ x ∈ xs, x.namesOnly = true := by
  simpa only [GTermPattern.namesOnly_func, List.all_eq_true] using h

/-- **Rewriting `src` into `dst` brings in no compound concrete term** in a pattern that writes
names only, where `dst` writes names only if `src` does: an occurrence of `src` in such a pattern
writes names only. -/
theorem GTermPattern.namesOnly_replaceP {src dst : GTermPattern TSig}
    (h : src.namesOnly = true → dst.namesOnly = true) :
    ∀ p : GTermPattern TSig, p.namesOnly = true → (p.replaceP src dst).namesOnly = true := by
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
      · simp only [GTermPattern.namesOnly_func, List.all_eq_true, List.mem_map] at hp ⊢
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq (hp q hq)

theorem GFactPattern.namesOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNamesOnly θ) (F : GFactPattern Sig) (hF : F.namesOnly = true) :
    (F.subst θ).namesOnly = true := by
  cases F <;> simp only [GFactPattern.subst, GFactPattern.namesOnly_In,
    GFactPattern.namesOnly_Out, GFactPattern.namesOnly_Fr, GFactPattern.namesOnly_KD,
    GFactPattern.namesOnly_KU, GFactPattern.namesOnly_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.namesOnly_subst hθ _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.namesOnly_subst hθ q (hF q hq))

theorem GActionPattern.namesOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNamesOnly θ) (A : GActionPattern Sig) (hA : A.namesOnly = true) :
    (A.subst θ).namesOnly = true := by
  cases A <;> simp only [GActionPattern.subst, GActionPattern.namesOnly_Fresh,
    GActionPattern.namesOnly_K, GActionPattern.namesOnly_KU,
    GActionPattern.namesOnly_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.namesOnly_subst hθ _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.namesOnly_subst hθ q (hA q hq))

theorem GTermCondition.namesOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNamesOnly θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.namesOnly = true) : (c.subst θ).namesOnly = true := by
  cases c <;> exact GTermPattern.namesOnly_subst hθ _ hc

theorem GFactPattern.namesOnly_replaceP {src dst : Sig.GTermPattern}
    (h : src.namesOnly = true → dst.namesOnly = true) (F : GFactPattern Sig)
    (hF : F.namesOnly = true) : (F.replaceP src dst).namesOnly = true := by
  cases F <;> simp only [GFactPattern.replaceP, GFactPattern.namesOnly_In,
    GFactPattern.namesOnly_Out, GFactPattern.namesOnly_Fr, GFactPattern.namesOnly_KD,
    GFactPattern.namesOnly_KU, GFactPattern.namesOnly_ProtoFact] at hF ⊢ <;>
    first
      | exact GTermPattern.namesOnly_replaceP h _ hF
      | (simp only [List.all_eq_true, List.mem_map] at hF ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.namesOnly_replaceP h q (hF q hq))

theorem GActionPattern.namesOnly_replaceP {src dst : Sig.GTermPattern}
    (h : src.namesOnly = true → dst.namesOnly = true) (A : GActionPattern Sig)
    (hA : A.namesOnly = true) : (A.replaceP src dst).namesOnly = true := by
  cases A <;> simp only [GActionPattern.replaceP, GActionPattern.namesOnly_Fresh,
    GActionPattern.namesOnly_K, GActionPattern.namesOnly_KU,
    GActionPattern.namesOnly_ProtoAction] at hA ⊢ <;>
    first
      | exact GTermPattern.namesOnly_replaceP h _ hA
      | (simp only [List.all_eq_true, List.mem_map] at hA ⊢
         rintro _ ⟨q, hq, rfl⟩
         exact GTermPattern.namesOnly_replaceP h q (hA q hq))

/-! ## Formulas -/

theorem FormulaAtom.namesOnly_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNamesOnly σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.namesOnly = true) : (a.subst σ ρ).toTrace.namesOnly = true := by
  cases a with
  | action A i => exact GActionPattern.namesOnly_subst hσ A ha
  | tLt i j | tEq i j => rfl
  | mEq a b =>
      simp only [FormulaAtom.toTrace, TraceFormula.namesOnly, Bool.and_eq_true,
        FormulaAtom.subst] at ha ⊢
      exact ⟨GTermPattern.namesOnly_subst hσ a ha.1, GTermPattern.namesOnly_subst hσ b ha.2⟩

theorem SubstNamesOnly.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNamesOnly σ) (x : TermMetaId) : SubstNamesOnly (shadowT σ x) := by
  intro y
  unfold Core.shadowT
  split
  · rfl
  · exact hσ y

theorem NNFFormula.namesOnly_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
      (ρ : TimeMetaId → TimeMetaId), SubstNamesOnly σ → φ.namesOnly = true →
        (φ.subst σ ρ).namesOnly = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .atom _ a, _, ρ, hσ, h => FormulaAtom.namesOnly_subst hσ ρ a h
  | .and l r, _, ρ, hσ, h => by
      simp only [NNFFormula.namesOnly, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.namesOnly_subst l ρ hσ h.1, NNFFormula.namesOnly_subst r ρ hσ h.2⟩
  | .or l r, _, ρ, hσ, h => by
      simp only [NNFFormula.namesOnly, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.namesOnly_subst l ρ hσ h.1, NNFFormula.namesOnly_subst r ρ hσ h.2⟩
  | .allM _ x b, _, ρ, hσ, h => NNFFormula.namesOnly_subst b ρ (hσ.shadowT x) h
  | .exM _ x b, _, ρ, hσ, h => NNFFormula.namesOnly_subst b ρ (hσ.shadowT x) h
  | .allT i b, _, _, hσ, h => NNFFormula.namesOnly_subst b _ hσ h
  | .exT i b, _, _, hσ, h => NNFFormula.namesOnly_subst b _ hσ h

/-! ## Bindings -/

/-- **Every pattern the bindings bind writes names only.** -/
def Bindings.NamesOnly (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.namesOnly = true

theorem Bindings.NamesOnly.lookup {σ : Bindings Sig} (h : σ.NamesOnly) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.namesOnly = true := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem Bindings.NamesOnly.toSubst {σ : Bindings Sig} (h : σ.NamesOnly) :
    SubstNamesOnly σ.toSubst := by
  intro m
  unfold Bindings.toSubst
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.NamesOnly.toSubstOffset {σ : Bindings Sig} (h : σ.NamesOnly) (off : Nat) :
    SubstNamesOnly (σ.toSubstOffset off) := by
  intro m
  unfold Bindings.toSubstOffset
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.NamesOnly.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : σ.NamesOnly) (hq : q.namesOnly = true) (h : σ.bind p q = some σ') : σ'.NamesOnly := by
  unfold Bindings.bind at h
  split at h
  · split at h
    · cases h; exact hσ
    · cases h
  · cases h; exact List.forall_mem_cons.mpr ⟨hq, hσ⟩

mutual

/-- **A match against a pattern that writes names only binds patterns that write names only**,
beyond those the bindings it extends bind: it binds a metavariable to a part of the pattern it
matches. -/
theorem matchTermPat_namesOnly : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → q.namesOnly = true → σ.NamesOnly → σ'.NamesOnly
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
      · exact matchTermPatList_namesOnly h (GTermPattern.args_namesOnly hq) hσ
      · cases h
  | .concrete _, .metaVar _, _, _, h, _, _ | .concrete _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .concrete _, _, _, h, _, _ => by
      simp [matchTermPat] at h

/-- `matchTermPat_namesOnly`, argument by argument. -/
theorem matchTermPatList_namesOnly : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, y.namesOnly = true) → σ.NamesOnly →
      σ'.NamesOnly
  | [], [], σ, σ', h, _, hσ => by
      simp only [matchTermPatList, Option.some.injEq] at h; exact h ▸ hσ
  | x :: xs, y :: ys, σ, σ', h, hy, hσ => by
      simp only [matchTermPatList] at h
      obtain ⟨σ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact matchTermPatList_namesOnly h₂ (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (matchTermPat_namesOnly h₁ (hy y List.mem_cons_self) hσ)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h

end

theorem matchActionPat_namesOnlyB {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : A.namesOnly = true) (hσ : σ.NamesOnly) :
    σ'.NamesOnly := by
  cases A₀ <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact matchTermPat_namesOnly h hA hσ
      | (split at h
         · exact matchTermPatList_namesOnly h (List.all_eq_true.mp hA) hσ
         · cases h)
      | cases h

theorem matchFactPat_namesOnlyB {F₀ F : GFactPattern Sig} {σ σ' : Bindings Sig}
    (h : matchFactPat F₀ F σ = some σ') (hF : F.namesOnly = true) (hσ : σ.NamesOnly) :
    σ'.NamesOnly := by
  cases F₀ <;> cases F <;> simp only [matchFactPat] at h <;>
    first
      | exact matchTermPat_namesOnly h hF hσ
      | (split at h
         · exact matchTermPatList_namesOnly h (List.all_eq_true.mp hF) hσ
         · cases h)
      | cases h

/-- **A match against an action that writes names only binds patterns that write names only.** -/
theorem matchActionPat_namesOnly {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.namesOnly = true) :
    SubstNamesOnly σ.toSubst :=
  (matchActionPat_namesOnlyB h hA nofun).toSubst

/-- **A match against a fact that writes names only binds patterns that write names only.** -/
theorem matchFactPat_namesOnly {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.namesOnly = true) :
    SubstNamesOnly σ.toSubst :=
  (matchFactPat_namesOnlyB h hF nofun).toSubst

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Rules, nodes, constraints and contexts -/

/-- **The rule writes names only as concrete terms**: in its premises, actions and conclusions,
and in its side conditions. -/
def ruleNamesOnly (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.premises.all GFactPattern.namesOnly && lr.rule.actions.all GActionPattern.namesOnly
    && lr.rule.conclusions.all GFactPattern.namesOnly
    && lr.rule.sideConditions.all GTermCondition.namesOnly

/-- **The node writes names only as concrete terms**: in its rule (`ruleNamesOnly`), and in the
pattern of each of its parameters. -/
def Node.namesOnly (n : Node Sig) : Bool :=
  ruleNamesOnly n.rule && n.inst.all GTermPattern.namesOnly

/-- **The constraint writes names only as concrete terms**, in every pattern it has, and in the
rule of a step it records. -/
def Constraint.namesOnly : Constraint Sig → Bool
  | .formula φ => φ.namesOnly
  | .frPremise n _ => n.namesOnly
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => F.namesOnly
  | .termCondition c => c.namesOnly
  | .ruleAt R _ => ruleNamesOnly R
  | .node _ n => n.namesOnly
  | .edge .. | .chain .. => true
  | .irreducible p | .irreducibleAC p => p.namesOnly

/-- **The context writes names only as concrete terms** (`Constraint.namesOnly`), and so do the
rules of its steps: no equation, fact, formula, sort condition or node of it writes a compound
ground term as one concrete term, such as `.concrete (pair(a, b))` for
`pair(.concrete a, .concrete b)`.  What every context the checker reaches from a seed of the
completeness statements' scope keeps (`Search.Reached.namesOnly`). -/
def NamesOnly (X : Ctx Sig) : Prop := ∀ c ∈ X, c.namesOnly = true

/-- **Every rule of the registry writes names only as concrete terms** (`ruleNamesOnly`). -/
def RulesNamesOnly (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ruleNamesOnly lr = true

@[simp] theorem namesOnly_nil : NamesOnly ([] : Ctx Sig) := nofun

@[simp] theorem namesOnly_cons {c : Constraint Sig} {X : Ctx Sig} :
    NamesOnly (c :: X) ↔ c.namesOnly = true ∧ NamesOnly X :=
  List.forall_mem_cons

@[simp] theorem namesOnly_append {X Y : Ctx Sig} :
    NamesOnly (X ++ Y) ↔ NamesOnly X ∧ NamesOnly Y :=
  List.forall_mem_append

theorem namesOnly_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).namesOnly = true) : NamesOnly (L.map f) :=
  List.forall_mem_map.mpr h

theorem NamesOnly.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NamesOnly X) :
    NamesOnly (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem namesOnly_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.namesOnly = true) :
    NamesOnly (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem namesOnly_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NamesOnly (f a)) : NamesOnly (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem ruleNamesOnly_iff {lr : GLawfulProtocolRule Sig} :
    ruleNamesOnly lr = true ↔
      (∀ F ∈ lr.rule.premises, F.namesOnly = true) ∧
      (∀ A ∈ lr.rule.actions, A.namesOnly = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.namesOnly = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.namesOnly = true := by
  simp only [ruleNamesOnly, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem fr_namesOnly : ruleNamesOnly (AttackerRules.fr Sig) = true := rfl
theorem isend_namesOnly : ruleNamesOnly (AttackerRules.isend Sig) = true := rfl
theorem irecv_namesOnly : ruleNamesOnly (AttackerRules.irecv Sig) = true := rfl
theorem coerce_namesOnly : ruleNamesOnly (AttackerRules.coerce Sig) = true := rfl

/-- The construction rule of a symbol has no concrete term: its patterns are its parameters and
their application. -/
theorem kuApply_namesOnly (f : Sig.FunSym) :
    ruleNamesOnly (AttackerRules.kuApplyLawful Sig f) = true := by
  simp [ruleNamesOnly, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.all_map,
    Function.comp_def]

theorem Node.σ_namesOnlyB {n : Node Sig} (h : n.inst.all GTermPattern.namesOnly = true) :
    SubstNamesOnly n.σ := by
  intro m
  unfold Node.σ
  rw [List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact (List.all_eq_true.mp h) p (List.mem_of_getElem? hm)

theorem Node.namesOnly_iff {n : Node Sig} :
    n.namesOnly = true ↔
      ruleNamesOnly n.rule = true ∧ n.inst.all GTermPattern.namesOnly = true := by
  simp only [Node.namesOnly, Bool.and_eq_true]

theorem Node.premise_namesOnly {n : Node Sig} (h : n.namesOnly = true) {F : GFactPattern Sig}
    (hF : F ∈ n.premises) : F.namesOnly = true := by
  obtain ⟨hr, hi⟩ := Node.namesOnly_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.namesOnly_subst (Node.σ_namesOnlyB hi) F₀
    ((ruleNamesOnly_iff.mp hr).1 F₀ hF₀)

theorem Node.action_namesOnly {n : Node Sig} (h : n.namesOnly = true) {A : GActionPattern Sig}
    (hA : A ∈ n.actions) : A.namesOnly = true := by
  obtain ⟨hr, hi⟩ := Node.namesOnly_iff.mp h
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact GActionPattern.namesOnly_subst (Node.σ_namesOnlyB hi) A₀
    ((ruleNamesOnly_iff.mp hr).2.1 A₀ hA₀)

theorem Node.conclusion_namesOnly {n : Node Sig} (h : n.namesOnly = true) {F : GFactPattern Sig}
    (hF : F ∈ n.conclusions) : F.namesOnly = true := by
  obtain ⟨hr, hi⟩ := Node.namesOnly_iff.mp h
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.namesOnly_subst (Node.σ_namesOnlyB hi) F₀
    ((ruleNamesOnly_iff.mp hr).2.2.1 F₀ hF₀)

theorem Node.side_namesOnly {n : Node Sig} (h : n.namesOnly = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.namesOnly = true := by
  obtain ⟨hr, hi⟩ := Node.namesOnly_iff.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact GTermCondition.namesOnly_subst (Node.σ_namesOnlyB hi) c₀
    ((ruleNamesOnly_iff.mp hr).2.2.2 c₀ hc₀)

theorem Node.premise?_namesOnly {n : Node Sig} (h : n.namesOnly = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.namesOnly = true := by
  unfold Node.premise? at hP
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hP
  exact Node.premise_namesOnly h (List.mem_map_of_mem (List.mem_of_getElem? hP₀))

theorem Node.conclusion?_namesOnly {n : Node Sig} (h : n.namesOnly = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.namesOnly = true := by
  unfold Node.conclusion? at hC
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hC
  exact Node.conclusion_namesOnly h (List.mem_map_of_mem (List.mem_of_getElem? hC₀))

theorem Node.σ_namesOnly {n : Node Sig} (h : n.namesOnly = true) (m : TermMetaId) :
    (n.σ m).namesOnly = true :=
  Node.σ_namesOnlyB (Node.namesOnly_iff.mp h).2 m

theorem Node.namesOnly_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} (hlr : ruleNamesOnly lr = true)
    (hθ : SubstNamesOnly θ) : (Node.ofSubst lr θ).namesOnly = true := by
  refine Node.namesOnly_iff.mpr ⟨hlr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact hθ _

theorem Node.namesOnly_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.namesOnly = true) (hθ : SubstNamesOnly θ) : (n.subst θ).namesOnly = true := by
  obtain ⟨hr, hi⟩ := Node.namesOnly_iff.mp hn
  refine Node.namesOnly_iff.mpr ⟨hr, List.all_eq_true.mpr fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact GTermPattern.namesOnly_subst hθ q (List.all_eq_true.mp hi q hq)

theorem Node.namesOnly_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.namesOnly = true) (h : p.namesOnly = true → q.namesOnly = true) :
    (n.replaceP p q).namesOnly = true := by
  obtain ⟨hr, hi⟩ := Node.namesOnly_iff.mp hn
  refine Node.namesOnly_iff.mpr ⟨hr, List.all_eq_true.mpr fun r hr' => ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  exact GTermPattern.namesOnly_replaceP h r₀ (List.all_eq_true.mp hi r₀ hr₀)

theorem Constraint.namesOnly_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).namesOnly = (a.namesOnly && b.namesOnly) := rfl

@[simp] theorem Constraint.namesOnly_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).namesOnly = true := rfl

@[simp] theorem Constraint.namesOnly_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).namesOnly = true := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.namesOnly_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).namesOnly = A.namesOnly := rfl

/-- **The loose record of a node writes names only** where the node does. -/
theorem Node.record_namesOnly {n : Node Sig} (hn : n.namesOnly = true) (s : TimeMetaId) :
    ∀ c ∈ n.record s, c.namesOnly = true := by
  intro c hc
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨F, hF, hc⟩ | ⟨F, hF, rfl⟩
  · exact (Node.namesOnly_iff.mp hn).1
  · have hFc := Node.premise_namesOnly hn hF
    cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> exact hFc
  · unfold Node.recordedConclusions at hF
    split at hF
    · cases hF
    · exact Node.conclusion_namesOnly hn hF

/-- **The expansion of a context that writes names only writes names only**: a node's record
does where the node does (`Node.record_namesOnly`). -/
theorem NamesOnly.expand {ctx : Ctx Sig} (h : NamesOnly ctx) :
    NamesOnly ctx.expand := by
  intro c hc
  rcases Ctx.mem_expand hc with hc | ⟨s, n, hn, hc⟩ | ⟨s, k, t, l, -, rfl⟩
  · exact h c hc
  · exact Node.record_namesOnly (h _ hn) s c hc
  · rfl

theorem NamesOnly.sourceView {ctx : Ctx Sig} (h : NamesOnly ctx) :
    NamesOnly ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · exact namesOnly_append.mpr ⟨h.expand, h.filter _⟩
  · exact h

theorem Constraint.namesOnly_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.namesOnly = true) :
    ∀ c : Constraint Sig, c.namesOnly = true → (c.substitute T x t).namesOnly = true := by
  have hθ : SubstNamesOnly (substAt x t) := fun m => by
    unfold substAt; split
    · exact ht
    · rfl
  intro c hc
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.namesOnly, substFormula]
      split
      · exact hc
      · split
        · exact NNFFormula.namesOnly_subst φ id hθ hc
        · exact hc
  | frPremise n s => exact GTermPattern.namesOnly_subst hθ n hc
  | factInState F s => exact GFactPattern.namesOnly_subst hθ F hc
  | premiseAt F s => exact GFactPattern.namesOnly_subst hθ F hc
  | termCondition c => exact GTermCondition.namesOnly_subst hθ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.namesOnly_subst hθ F hc
  | node s n => exact Node.namesOnly_subst hc hθ
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact GTermPattern.namesOnly_subst hθ p hc
      · exact hc

theorem replaceFormula_namesOnly {p q : Sig.GTermPattern}
    (h : p.namesOnly = true → q.namesOnly = true) :
    ∀ φ : NNFFormula Sig, φ.namesOnly = true → (replaceFormula p q φ).namesOnly = true
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b (.action A i), hφ => GActionPattern.namesOnly_replaceP h A hφ
  | .atom b (.mEq l r), hφ => by
      simp only [replaceFormula, NNFFormula.namesOnly, FormulaAtom.toTrace,
        TraceFormula.namesOnly, Bool.and_eq_true] at hφ ⊢
      exact ⟨GTermPattern.namesOnly_replaceP h l hφ.1, GTermPattern.namesOnly_replaceP h r hφ.2⟩
  | .atom b (.tLt i j), _ => rfl
  | .atom b (.tEq i j), _ => rfl
  | .and l r, hφ => by
      simp only [replaceFormula, NNFFormula.namesOnly, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_namesOnly h l hφ.1, replaceFormula_namesOnly h r hφ.2⟩
  | .or l r, hφ => by
      simp only [replaceFormula, NNFFormula.namesOnly, Bool.and_eq_true] at hφ ⊢
      exact ⟨replaceFormula_namesOnly h l hφ.1, replaceFormula_namesOnly h r hφ.2⟩
  | .allM s x b, hφ => replaceFormula_namesOnly h b hφ
  | .exM s x b, hφ => replaceFormula_namesOnly h b hφ
  | .allT i b, hφ => replaceFormula_namesOnly h b hφ
  | .exT i b, hφ => replaceFormula_namesOnly h b hφ

theorem Constraint.namesOnly_replaceP {p q : Sig.GTermPattern}
    (h : p.namesOnly = true → q.namesOnly = true) :
    ∀ c : Constraint Sig, c.namesOnly = true → (c.replaceP p q).namesOnly = true := by
  intro c hc
  cases c with
  | formula φ => exact replaceFormula_namesOnly h φ hc
  | frPremise n s => exact GTermPattern.namesOnly_replaceP h n hc
  | factInState F s => exact GFactPattern.namesOnly_replaceP h F hc
  | premiseAt F s => exact GFactPattern.namesOnly_replaceP h F hc
  | termCondition c =>
      cases c <;> exact GTermPattern.namesOnly_replaceP h _ hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.namesOnly_replaceP h F hc
  | node s n => exact Node.namesOnly_replaceP hc h
  | edge => exact hc
  | chain => exact hc
  | irreducible p₀ | irreducibleAC p₀ => exact hc

theorem Constraint.namesOnly_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNamesOnly σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.namesOnly = true → (c.rename σ ρ).namesOnly = true := by
  intro c hc
  cases c with
  | formula φ => exact NNFFormula.namesOnly_subst φ ρ hσ hc
  | frPremise n s => exact GTermPattern.namesOnly_subst hσ n hc
  | factInState F s => exact GFactPattern.namesOnly_subst hσ F hc
  | premiseAt F s => exact GFactPattern.namesOnly_subst hσ F hc
  | termCondition c => exact GTermCondition.namesOnly_subst hσ c hc
  | ruleAt r s => exact hc
  | conclusionAt F s => exact GFactPattern.namesOnly_subst hσ F hc
  | node s n =>
      exact Node.namesOnly_ofSubst (Node.namesOnly_iff.mp hc).1 fun m =>
        GTermPattern.namesOnly_subst hσ _ (Node.σ_namesOnly hc m)
  | edge => exact hc
  | chain => exact hc
  | irreducible p | irreducibleAC p => exact GTermPattern.namesOnly_subst hσ p hc

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Sources -/

/-- **A case of a source writes names only as concrete terms**: in its equations, its ingredient
facts, the conclusions it records and the node of the step it builds its fact with, what it adds
to a context (`FactSourceCase.added`). -/
def FactSourceCase.NamesOnly (c : FactSourceCase Sig) : Prop :=
  (∀ e ∈ c.equations, e.1.namesOnly = true ∧ e.2.namesOnly = true) ∧
    (∀ F ∈ c.ingredientFacts, F.namesOnly = true) ∧
    (∀ F ∈ c.concluded, F.namesOnly = true) ∧ ∀ n ∈ c.built, n.namesOnly = true

/-- **A refined source query keeps a context writing names only**: on a registry whose rules write
names only, every case it gives for a fact and a context that write names only, from any supply,
writes names only. -/
def RefinedSources.KeepsNamesOnly {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  RulesNamesOnly registry → F.namesOnly = true → ∀ (next : Supply) (ctx : Ctx Sig)
    (cases : List (FactSourceCase Sig)), NamesOnly ctx →
      R.alternatives next ctx = some cases → ∀ c ∈ cases, c.NamesOnly

/-- **A source set keeps a context writing names only**: its rules are the registry's, and its
refinement, if any, keeps the context so. -/
def Sources.KeepsNamesOnly {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  (∀ lr ∈ S.rules, lr ∈ registry.rules) ∧ ∀ R ∈ S.refined, R.KeepsNamesOnly

/-- **A source-refinement schema keeps a context writing names only** when the source set it
gives for every matcher substitution does. -/
def SourceRefinement.KeepsNamesOnly {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).KeepsNamesOnly

/-- **Sources that keep a context writing names only**, found by instance search: every
refinement of `refs` does (`SourceRefinement.KeepsNamesOnly`).  A requirement of the scope of the
completeness statements (`Search.Scope`), as `PrimeFreeSources` is. -/
class NamesOnlySources {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Prop where
  keeps : ∀ r ∈ refs, r.KeepsNamesOnly

instance NamesOnlySources.nil {registry : GRuleRegistry Sig} :
    NamesOnlySources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance NamesOnlySources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : NamesOnlySources refs]
    [h' : NamesOnlySources refs'] : NamesOnlySources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.keeps r) (h'.keeps r)⟩

/-- The raw sources keep a context writing names only: their rules are the registry's, and they
have no refinement. -/
theorem GRuleRegistry.rawSources_keepsNamesOnly (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsNamesOnly :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => nomatch h⟩

/-- **The raw sources, refined under a condition, keep a context writing names only** when the
refinement does. -/
theorem GRuleRegistry.rawSources_dite_keepsNamesOnly (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsNamesOnly) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsNamesOnly := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact ⟨fun _ hm => (List.mem_filter.mp hm).1, fun _ hm => Option.some.inj hm ▸ hR h⟩
  · rw [dite_eq_right h]
    exact registry.rawSources_keepsNamesOnly F

/-- **The source set a list that keeps a context writing names only resolves a query to keeps
it so**: the first schema that matches gives it, and the raw sources keep it so. -/
theorem GRuleRegistry.resolveSources_keepsNamesOnly (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsNamesOnly) →
      ∀ F, (registry.resolveSources refs F).KeepsNamesOnly
  | [], _, F => registry.rawSources_keepsNamesOnly F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.KeepsNamesOnly → (heq ▸ S' : Sources registry F).KeepsNamesOnly := by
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
      · exact registry.resolveSources_keepsNamesOnly
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end Tamalean.Core
