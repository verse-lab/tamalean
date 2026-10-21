import Tamalean.Core.Proof.Sources.AllConcreteSources

/-!
# Patterns, rules and sources that write names only as concrete terms

A pattern writes names only when every concrete term of it is a name (`GTermPattern.namesOnly`):
it writes no compound ground term as one concrete term, such as `.concrete (h('a'))` for
`h(.concrete 'a')`.  A rule, a node and a constraint write names only when each of their patterns
does (`ruleNamesOnly`, `Node.namesOnly`, `Constraint.namesOnly`), and a context when each of its
constraints does (`NamesOnly`).  This module has what keeps patterns so: a substitution whose
values write names only (`SubstNamesOnly`), a rewriting into a pattern that writes names only, a
match against such a pattern, and the nodes and records of rules that write names only.  It also
states the requirement on a model's sources that keeps a context writing names only, which the
completeness statements take (`Search.Scope`, `Search.Reached.namesOnly`): every case a
refinement gives, for a fact and a context that write names only, on a registry whose rules write
names only, writes names only, and the sources' rules are the registry's (`NamesOnlySources`).
The frontend registers an instance for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_namesOnly`).

Every definition and theorem here is the one of `AllConcreteSources.lean` at the test
`GTerm.isName`, under the name the rest of the library uses: a definition keeps its text, which
unfolds to the generic one at that test, and a theorem is the generic one's instance.  The class
`NamesOnlySources` stays a class of its own, with its instances, and gives the generic one
(`NamesOnlySources.toAllConcreteSources`).
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-- **Every pattern the substitution gives writes names only.** -/
def SubstNamesOnly (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).namesOnly = true

theorem SubstNamesOnly.metaVar : SubstNamesOnly (TSig := TSig) GTermPattern.metaVar :=
  SubstAllConcrete.metaVar (test := GTerm.isName)

theorem GTermPattern.namesOnly_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstNamesOnly θ) :
    ∀ p : GTermPattern TSig, p.namesOnly = true → (p.subst θ).namesOnly = true :=
  GTermPattern.allConcrete_subst (test := GTerm.isName) hθ

theorem GTermPattern.namesOnly_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).namesOnly = true →
      p.namesOnly = true ∧ ∀ m ∈ p.metas, (θ m).namesOnly = true :=
  GTermPattern.allConcrete_of_subst (test := GTerm.isName)

theorem GTermPattern.args_namesOnly {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).namesOnly = true) : ∀ x ∈ xs, x.namesOnly = true :=
  GTermPattern.args_allConcrete (test := GTerm.isName) h

theorem GTermPattern.namesOnly_replaceP {src dst : GTermPattern TSig}
    (h : src.namesOnly = true → dst.namesOnly = true) :
    ∀ p : GTermPattern TSig, p.namesOnly = true → (p.replaceP src dst).namesOnly = true :=
  GTermPattern.allConcrete_replaceP (test := GTerm.isName) h

theorem GFactPattern.namesOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNamesOnly θ) (F : GFactPattern Sig) (hF : F.namesOnly = true) :
    (F.subst θ).namesOnly = true :=
  GFactPattern.allConcrete_subst (test := GTerm.isName) hθ F hF

theorem GActionPattern.namesOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNamesOnly θ) (A : GActionPattern Sig) (hA : A.namesOnly = true) :
    (A.subst θ).namesOnly = true :=
  GActionPattern.allConcrete_subst (test := GTerm.isName) hθ A hA

theorem GTermCondition.namesOnly_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstNamesOnly θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.namesOnly = true) : (c.subst θ).namesOnly = true :=
  GTermCondition.allConcrete_subst (test := GTerm.isName) hθ c hc

theorem GFactPattern.namesOnly_replaceP {src dst : Sig.GTermPattern}
    (h : src.namesOnly = true → dst.namesOnly = true) (F : GFactPattern Sig)
    (hF : F.namesOnly = true) : (F.replaceP src dst).namesOnly = true :=
  GFactPattern.allConcrete_replaceP (test := GTerm.isName) h F hF

theorem GActionPattern.namesOnly_replaceP {src dst : Sig.GTermPattern}
    (h : src.namesOnly = true → dst.namesOnly = true) (A : GActionPattern Sig)
    (hA : A.namesOnly = true) : (A.replaceP src dst).namesOnly = true :=
  GActionPattern.allConcrete_replaceP (test := GTerm.isName) h A hA

theorem FormulaAtom.namesOnly_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNamesOnly σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.namesOnly = true) : (a.subst σ ρ).toTrace.namesOnly = true :=
  FormulaAtom.allConcrete_subst (test := GTerm.isName) hσ ρ a ha

theorem SubstNamesOnly.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNamesOnly σ) (x : TermMetaId) : SubstNamesOnly (shadowT σ x) :=
  SubstAllConcrete.shadowT (test := GTerm.isName) hσ x

theorem NNFFormula.namesOnly_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
      (ρ : TimeMetaId → TimeMetaId), SubstNamesOnly σ → φ.namesOnly = true →
        (φ.subst σ ρ).namesOnly = true :=
  NNFFormula.allConcrete_subst (test := GTerm.isName)

/-- **Every pattern the bindings bind writes names only.** -/
def Bindings.NamesOnly (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.namesOnly = true

theorem Bindings.NamesOnly.lookup {σ : Bindings Sig} (h : σ.NamesOnly) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.namesOnly = true :=
  Bindings.AllConcrete.lookup (test := GTerm.isName) h hv

theorem Bindings.NamesOnly.toSubst {σ : Bindings Sig} (h : σ.NamesOnly) :
    SubstNamesOnly σ.toSubst :=
  Bindings.AllConcrete.toSubst (test := GTerm.isName) h

theorem Bindings.NamesOnly.toSubstOffset {σ : Bindings Sig} (h : σ.NamesOnly) (off : Nat) :
    SubstNamesOnly (σ.toSubstOffset off) :=
  Bindings.AllConcrete.toSubstOffset (test := GTerm.isName) h off

theorem Bindings.NamesOnly.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : σ.NamesOnly) (hq : q.namesOnly = true) (h : σ.bind p q = some σ') : σ'.NamesOnly :=
  Bindings.AllConcrete.bind (test := GTerm.isName) hσ hq h

theorem matchTermPat_namesOnly : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → q.namesOnly = true → σ.NamesOnly → σ'.NamesOnly :=
  matchTermPat_allConcrete (test := GTerm.isName)

theorem matchTermPatList_namesOnly : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, y.namesOnly = true) → σ.NamesOnly →
      σ'.NamesOnly :=
  matchTermPatList_allConcrete (test := GTerm.isName)

theorem matchActionPat_namesOnlyB {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : A.namesOnly = true) (hσ : σ.NamesOnly) :
    σ'.NamesOnly :=
  matchActionPat_allConcreteB (test := GTerm.isName) h hA hσ

theorem matchFactPat_namesOnlyB {F₀ F : GFactPattern Sig} {σ σ' : Bindings Sig}
    (h : matchFactPat F₀ F σ = some σ') (hF : F.namesOnly = true) (hσ : σ.NamesOnly) :
    σ'.NamesOnly :=
  matchFactPat_allConcreteB (test := GTerm.isName) h hF hσ

theorem matchActionPat_namesOnly {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.namesOnly = true) :
    SubstNamesOnly σ.toSubst :=
  matchActionPat_allConcrete (test := GTerm.isName) h hA

theorem matchFactPat_namesOnly {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.namesOnly = true) :
    SubstNamesOnly σ.toSubst :=
  matchFactPat_allConcrete (test := GTerm.isName) h hF

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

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

@[simp] theorem namesOnly_nil : NamesOnly ([] : Ctx Sig) :=
  allConcrete_nil (test := GTerm.isName)

@[simp] theorem namesOnly_cons {c : Constraint Sig} {X : Ctx Sig} :
    NamesOnly (c :: X) ↔ c.namesOnly = true ∧ NamesOnly X :=
  allConcrete_cons (test := GTerm.isName)

@[simp] theorem namesOnly_append {X Y : Ctx Sig} :
    NamesOnly (X ++ Y) ↔ NamesOnly X ∧ NamesOnly Y :=
  allConcrete_append (test := GTerm.isName)

theorem namesOnly_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).namesOnly = true) : NamesOnly (L.map f) :=
  allConcrete_map (test := GTerm.isName) h

theorem NamesOnly.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NamesOnly X) :
    NamesOnly (X.filter p) :=
  AllConcrete.filter (test := GTerm.isName) p h

theorem namesOnly_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.namesOnly = true) :
    NamesOnly (L.filterMap f) :=
  allConcrete_filterMap (test := GTerm.isName) h

theorem namesOnly_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NamesOnly (f a)) : NamesOnly (L.flatMap f) :=
  allConcrete_flatMap (test := GTerm.isName) h

theorem ruleNamesOnly_iff {lr : GLawfulProtocolRule Sig} :
    ruleNamesOnly lr = true ↔
      (∀ F ∈ lr.rule.premises, F.namesOnly = true) ∧
      (∀ A ∈ lr.rule.actions, A.namesOnly = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.namesOnly = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.namesOnly = true :=
  ruleAllConcrete_iff (test := GTerm.isName)

theorem fr_namesOnly : ruleNamesOnly (AttackerRules.fr Sig) = true :=
  fr_allConcrete (test := GTerm.isName)

theorem isend_namesOnly : ruleNamesOnly (AttackerRules.isend Sig) = true :=
  isend_allConcrete (test := GTerm.isName)

theorem irecv_namesOnly : ruleNamesOnly (AttackerRules.irecv Sig) = true :=
  irecv_allConcrete (test := GTerm.isName)

theorem coerce_namesOnly : ruleNamesOnly (AttackerRules.coerce Sig) = true :=
  coerce_allConcrete (test := GTerm.isName)

theorem kuApply_namesOnly (f : Sig.FunSym) :
    ruleNamesOnly (AttackerRules.kuApplyLawful Sig f) = true :=
  kuApply_allConcrete (test := GTerm.isName) f

theorem Node.σ_namesOnlyB {n : Node Sig} (h : n.inst.all GTermPattern.namesOnly = true) :
    SubstNamesOnly n.σ :=
  Node.σ_allConcreteB (test := GTerm.isName) h

theorem Node.namesOnly_iff {n : Node Sig} :
    n.namesOnly = true ↔
      ruleNamesOnly n.rule = true ∧ n.inst.all GTermPattern.namesOnly = true :=
  Node.allConcrete_iff (test := GTerm.isName)

theorem Node.premise_namesOnly {n : Node Sig} (h : n.namesOnly = true) {F : GFactPattern Sig}
    (hF : F ∈ n.premises) : F.namesOnly = true :=
  Node.premise_allConcrete (test := GTerm.isName) h hF

theorem Node.action_namesOnly {n : Node Sig} (h : n.namesOnly = true) {A : GActionPattern Sig}
    (hA : A ∈ n.actions) : A.namesOnly = true :=
  Node.action_allConcrete (test := GTerm.isName) h hA

theorem Node.conclusion_namesOnly {n : Node Sig} (h : n.namesOnly = true) {F : GFactPattern Sig}
    (hF : F ∈ n.conclusions) : F.namesOnly = true :=
  Node.conclusion_allConcrete (test := GTerm.isName) h hF

theorem Node.side_namesOnly {n : Node Sig} (h : n.namesOnly = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.namesOnly = true :=
  Node.side_allConcrete (test := GTerm.isName) h hc

theorem Node.premise?_namesOnly {n : Node Sig} (h : n.namesOnly = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.namesOnly = true :=
  Node.premise?_allConcrete (test := GTerm.isName) h hP

theorem Node.conclusion?_namesOnly {n : Node Sig} (h : n.namesOnly = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.namesOnly = true :=
  Node.conclusion?_allConcrete (test := GTerm.isName) h hC

theorem Node.σ_namesOnly {n : Node Sig} (h : n.namesOnly = true) (m : TermMetaId) :
    (n.σ m).namesOnly = true :=
  Node.σ_allConcrete (test := GTerm.isName) h m

theorem Node.namesOnly_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} (hlr : ruleNamesOnly lr = true)
    (hθ : SubstNamesOnly θ) : (Node.ofSubst lr θ).namesOnly = true :=
  Node.allConcrete_ofSubst (test := GTerm.isName) hlr hθ

theorem Node.namesOnly_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.namesOnly = true) (hθ : SubstNamesOnly θ) : (n.subst θ).namesOnly = true :=
  Node.allConcrete_subst (test := GTerm.isName) hn hθ

theorem Node.namesOnly_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.namesOnly = true) (h : p.namesOnly = true → q.namesOnly = true) :
    (n.replaceP p q).namesOnly = true :=
  Node.allConcrete_replaceP (test := GTerm.isName) hn h

theorem Constraint.namesOnly_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).namesOnly = (a.namesOnly && b.namesOnly) :=
  Constraint.allConcrete_eqTerm (test := GTerm.isName)

@[simp] theorem Constraint.namesOnly_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).namesOnly = true :=
  Constraint.allConcrete_ltIdx (test := GTerm.isName) s t

@[simp] theorem Constraint.namesOnly_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).namesOnly = true :=
  Constraint.allConcrete_eqIdx (test := GTerm.isName) s t

@[simp] theorem Constraint.namesOnly_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).namesOnly = A.namesOnly :=
  Constraint.allConcrete_observed (test := GTerm.isName) A s

theorem Node.record_namesOnly {n : Node Sig} (hn : n.namesOnly = true) (s : TimeMetaId) :
    ∀ c ∈ n.record s, c.namesOnly = true :=
  Node.record_allConcrete (test := GTerm.isName) hn s

/-- **The expansion of a context that writes names only writes names only**: a node's record
does where the node does (`Node.record_namesOnly`). -/
theorem NamesOnly.expand {ctx : Ctx Sig} (h : NamesOnly ctx) :
    NamesOnly ctx.expand :=
  AllConcrete.expand (test := GTerm.isName) h

theorem NamesOnly.sourceView {ctx : Ctx Sig} (h : NamesOnly ctx) :
    NamesOnly ctx.sourceView :=
  AllConcrete.sourceView (test := GTerm.isName) h

theorem Constraint.namesOnly_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.namesOnly = true) :
    ∀ c : Constraint Sig, c.namesOnly = true → (c.substitute T x t).namesOnly = true :=
  Constraint.allConcrete_substitute (test := GTerm.isName) T ht

theorem replaceFormula_namesOnly {p q : Sig.GTermPattern}
    (h : p.namesOnly = true → q.namesOnly = true) :
    ∀ φ : NNFFormula Sig, φ.namesOnly = true → (replaceFormula p q φ).namesOnly = true :=
  replaceFormula_allConcrete (test := GTerm.isName) h

theorem Constraint.namesOnly_replaceP {p q : Sig.GTermPattern}
    (h : p.namesOnly = true → q.namesOnly = true) :
    ∀ c : Constraint Sig, c.namesOnly = true → (c.replaceP p q).namesOnly = true :=
  Constraint.allConcrete_replaceP (test := GTerm.isName) h

theorem Constraint.namesOnly_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstNamesOnly σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.namesOnly = true → (c.rename σ ρ).namesOnly = true :=
  Constraint.allConcrete_rename (test := GTerm.isName) hσ ρ

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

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

/-- **Sources that keep the class keep the generic one** at `GTerm.isName`
(`AllConcreteSources`), which the generic development takes. -/
theorem NamesOnlySources.toAllConcreteSources {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} (h : NamesOnlySources refs) :
    AllConcreteSources GTerm.isName refs :=
  ⟨h.keeps⟩

/-- The raw sources keep a context writing names only: their rules are the registry's, and they
have no refinement. -/
theorem GRuleRegistry.rawSources_keepsNamesOnly (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsNamesOnly :=
  GRuleRegistry.rawSources_keepsAllConcrete (test := GTerm.isName) registry F

/-- **The raw sources, refined under a condition, keep a context writing names only** when the
refinement does. -/
theorem GRuleRegistry.rawSources_dite_keepsNamesOnly (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsNamesOnly) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsNamesOnly :=
  GRuleRegistry.rawSources_dite_keepsAllConcrete (test := GTerm.isName) registry F hR

/-- **The source set a list that keeps a context writing names only resolves a query to keeps
it so**: the first schema that matches gives it, and the raw sources keep it so. -/
theorem GRuleRegistry.resolveSources_keepsNamesOnly (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsNamesOnly) →
      ∀ F, (registry.resolveSources refs F).KeepsNamesOnly :=
  GRuleRegistry.resolveSources_keepsAllConcrete (test := GTerm.isName) registry

end Tamalean.Core
