import Tamalean.Core.Proof.Sources.AllConcreteSources

/-!
# Patterns, rules and sources whose names have no prime

A pattern's names have no prime when no public name of it has one (`GTermPattern.unprimed`); a
rule's, a node's and a constraint's when none of their patterns has one (`ruleUnprimed`,
`Node.unprimed`, `Constraint.unprimed`), and a context's when none of its constraints has one
(`NamesUnprimed`).  This module has what keeps such names so: a substitution whose values have
none (`SubstUnprimed`), a rewriting into a pattern without one, a match against a pattern without
one, and the nodes and records of rules without one.  It also states the requirement on a model's
sources that keeps a context's names without a prime, which the completeness statements take
(`Search.Scope`, `Search.Reached.namesUnprimed`): every case a refinement gives, for a fact and a
context whose names have none, on a registry whose rules have none, has none, and the sources'
rules are the registry's (`PrimeFreeSources`).  The frontend registers an instance for the
sources it derives (`RegistrySources.derivedDefaultSourcesStructural_primeFree`).

Every definition and theorem here is the one of `AllConcreteSources.lean` at the test
`GTerm.unprimed`, under the name the rest of the library uses: a definition keeps its text, which
unfolds to the generic one at that test, and a theorem is the generic one's instance.  The class
`PrimeFreeSources` stays a class of its own, with its instances, and gives the generic one
(`PrimeFreeSources.toAllConcreteSources`).
-/

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-- **No pattern the substitution gives has a name with a prime.** -/
def SubstUnprimed (θ : TermMetaId → GTermPattern TSig) : Prop :=
  ∀ m, (θ m).unprimed = true

theorem SubstUnprimed.metaVar : SubstUnprimed (TSig := TSig) GTermPattern.metaVar :=
  SubstAllConcrete.metaVar (test := GTerm.unprimed)

theorem GTermPattern.unprimed_subst {θ : TermMetaId → GTermPattern TSig}
    (hθ : SubstUnprimed θ) :
    ∀ p : GTermPattern TSig, p.unprimed = true → (p.subst θ).unprimed = true :=
  GTermPattern.allConcrete_subst (test := GTerm.unprimed) hθ

theorem GTermPattern.unprimed_of_subst {θ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (p.subst θ).unprimed = true →
      p.unprimed = true ∧ ∀ m ∈ p.metas, (θ m).unprimed = true :=
  GTermPattern.allConcrete_of_subst (test := GTerm.unprimed)

theorem GTermPattern.args_unprimed {f : TSig.FunSym} {xs : List (GTermPattern TSig)}
    (h : (GTermPattern.func f xs).unprimed = true) : ∀ x ∈ xs, x.unprimed = true :=
  GTermPattern.args_allConcrete (test := GTerm.unprimed) h

theorem GTermPattern.unprimed_replaceP {src dst : GTermPattern TSig}
    (h : src.unprimed = true → dst.unprimed = true) :
    ∀ p : GTermPattern TSig, p.unprimed = true → (p.replaceP src dst).unprimed = true :=
  GTermPattern.allConcrete_replaceP (test := GTerm.unprimed) h

theorem GFactPattern.unprimed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstUnprimed θ) (F : GFactPattern Sig) (hF : F.unprimed = true) :
    (F.subst θ).unprimed = true :=
  GFactPattern.allConcrete_subst (test := GTerm.unprimed) hθ F hF

theorem GActionPattern.unprimed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstUnprimed θ) (A : GActionPattern Sig) (hA : A.unprimed = true) :
    (A.subst θ).unprimed = true :=
  GActionPattern.allConcrete_subst (test := GTerm.unprimed) hθ A hA

theorem GTermCondition.unprimed_subst {θ : TermMetaId → Sig.GTermPattern}
    (hθ : SubstUnprimed θ) (c : GTermCondition Sig.toGTermSignature)
    (hc : c.unprimed = true) : (c.subst θ).unprimed = true :=
  GTermCondition.allConcrete_subst (test := GTerm.unprimed) hθ c hc

theorem GFactPattern.unprimed_replaceP {src dst : Sig.GTermPattern}
    (h : src.unprimed = true → dst.unprimed = true) (F : GFactPattern Sig)
    (hF : F.unprimed = true) : (F.replaceP src dst).unprimed = true :=
  GFactPattern.allConcrete_replaceP (test := GTerm.unprimed) h F hF

theorem GActionPattern.unprimed_replaceP {src dst : Sig.GTermPattern}
    (h : src.unprimed = true → dst.unprimed = true) (A : GActionPattern Sig)
    (hA : A.unprimed = true) : (A.replaceP src dst).unprimed = true :=
  GActionPattern.allConcrete_replaceP (test := GTerm.unprimed) h A hA

theorem FormulaAtom.unprimed_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstUnprimed σ) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig)
    (ha : a.toTrace.unprimed = true) : (a.subst σ ρ).toTrace.unprimed = true :=
  FormulaAtom.allConcrete_subst (test := GTerm.unprimed) hσ ρ a ha

theorem SubstUnprimed.shadowT {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstUnprimed σ) (x : TermMetaId) : SubstUnprimed (shadowT σ x) :=
  SubstAllConcrete.shadowT (test := GTerm.unprimed) hσ x

theorem NNFFormula.unprimed_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
      (ρ : TimeMetaId → TimeMetaId), SubstUnprimed σ → φ.unprimed = true →
        (φ.subst σ ρ).unprimed = true :=
  NNFFormula.allConcrete_subst (test := GTerm.unprimed)

/-- **No pattern the bindings bind has a name with a prime.** -/
def Bindings.Unprimed (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.unprimed = true

theorem Bindings.Unprimed.lookup {σ : Bindings Sig} (h : σ.Unprimed) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.unprimed = true :=
  Bindings.AllConcrete.lookup (test := GTerm.unprimed) h hv

theorem Bindings.Unprimed.toSubst {σ : Bindings Sig} (h : σ.Unprimed) :
    SubstUnprimed σ.toSubst :=
  Bindings.AllConcrete.toSubst (test := GTerm.unprimed) h

theorem Bindings.Unprimed.toSubstOffset {σ : Bindings Sig} (h : σ.Unprimed) (off : Nat) :
    SubstUnprimed (σ.toSubstOffset off) :=
  Bindings.AllConcrete.toSubstOffset (test := GTerm.unprimed) h off

theorem Bindings.Unprimed.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : σ.Unprimed) (hq : q.unprimed = true) (h : σ.bind p q = some σ') : σ'.Unprimed :=
  Bindings.AllConcrete.bind (test := GTerm.unprimed) hσ hq h

theorem matchTermPat_unprimed : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → q.unprimed = true → σ.Unprimed → σ'.Unprimed :=
  matchTermPat_allConcrete (test := GTerm.unprimed)

theorem matchTermPatList_unprimed : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, y.unprimed = true) → σ.Unprimed →
      σ'.Unprimed :=
  matchTermPatList_allConcrete (test := GTerm.unprimed)

theorem matchActionPat_unprimedB {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : A.unprimed = true) (hσ : σ.Unprimed) :
    σ'.Unprimed :=
  matchActionPat_allConcreteB (test := GTerm.unprimed) h hA hσ

theorem matchFactPat_unprimedB {F₀ F : GFactPattern Sig} {σ σ' : Bindings Sig}
    (h : matchFactPat F₀ F σ = some σ') (hF : F.unprimed = true) (hσ : σ.Unprimed) :
    σ'.Unprimed :=
  matchFactPat_allConcreteB (test := GTerm.unprimed) h hF hσ

theorem matchActionPat_unprimed {A₀ A : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat A₀ A [] = some σ) (hA : A.unprimed = true) :
    SubstUnprimed σ.toSubst :=
  matchActionPat_allConcrete (test := GTerm.unprimed) h hA

theorem matchFactPat_unprimed {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.unprimed = true) :
    SubstUnprimed σ.toSubst :=
  matchFactPat_allConcrete (test := GTerm.unprimed) h hF

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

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

@[simp] theorem namesUnprimed_nil : NamesUnprimed ([] : Ctx Sig) :=
  allConcrete_nil (test := GTerm.unprimed)

@[simp] theorem namesUnprimed_cons {c : Constraint Sig} {X : Ctx Sig} :
    NamesUnprimed (c :: X) ↔ c.unprimed = true ∧ NamesUnprimed X :=
  allConcrete_cons (test := GTerm.unprimed)

@[simp] theorem namesUnprimed_append {X Y : Ctx Sig} :
    NamesUnprimed (X ++ Y) ↔ NamesUnprimed X ∧ NamesUnprimed Y :=
  allConcrete_append (test := GTerm.unprimed)

theorem namesUnprimed_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).unprimed = true) : NamesUnprimed (L.map f) :=
  allConcrete_map (test := GTerm.unprimed) h

theorem NamesUnprimed.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NamesUnprimed X) :
    NamesUnprimed (X.filter p) :=
  AllConcrete.filter (test := GTerm.unprimed) p h

theorem namesUnprimed_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.unprimed = true) :
    NamesUnprimed (L.filterMap f) :=
  allConcrete_filterMap (test := GTerm.unprimed) h

theorem namesUnprimed_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NamesUnprimed (f a)) : NamesUnprimed (L.flatMap f) :=
  allConcrete_flatMap (test := GTerm.unprimed) h

theorem ruleUnprimed_iff {lr : GLawfulProtocolRule Sig} :
    ruleUnprimed lr = true ↔
      (∀ F ∈ lr.rule.premises, F.unprimed = true) ∧
      (∀ A ∈ lr.rule.actions, A.unprimed = true) ∧
      (∀ F ∈ lr.rule.conclusions, F.unprimed = true) ∧
      ∀ c ∈ lr.rule.sideConditions, c.unprimed = true :=
  ruleAllConcrete_iff (test := GTerm.unprimed)

theorem fr_unprimed : ruleUnprimed (AttackerRules.fr Sig) = true :=
  fr_allConcrete (test := GTerm.unprimed)

theorem isend_unprimed : ruleUnprimed (AttackerRules.isend Sig) = true :=
  isend_allConcrete (test := GTerm.unprimed)

theorem irecv_unprimed : ruleUnprimed (AttackerRules.irecv Sig) = true :=
  irecv_allConcrete (test := GTerm.unprimed)

theorem coerce_unprimed : ruleUnprimed (AttackerRules.coerce Sig) = true :=
  coerce_allConcrete (test := GTerm.unprimed)

theorem kuApply_unprimed (f : Sig.FunSym) :
    ruleUnprimed (AttackerRules.kuApplyLawful Sig f) = true :=
  kuApply_allConcrete (test := GTerm.unprimed) f

theorem Node.σ_unprimedB {n : Node Sig} (h : n.inst.all GTermPattern.unprimed = true) :
    SubstUnprimed n.σ :=
  Node.σ_allConcreteB (test := GTerm.unprimed) h

theorem Node.unprimed_iff {n : Node Sig} :
    n.unprimed = true ↔
      ruleUnprimed n.rule = true ∧ n.inst.all GTermPattern.unprimed = true :=
  Node.allConcrete_iff (test := GTerm.unprimed)

theorem Node.premise_unprimed {n : Node Sig} (h : n.unprimed = true) {F : GFactPattern Sig}
    (hF : F ∈ n.premises) : F.unprimed = true :=
  Node.premise_allConcrete (test := GTerm.unprimed) h hF

theorem Node.action_unprimed {n : Node Sig} (h : n.unprimed = true) {A : GActionPattern Sig}
    (hA : A ∈ n.actions) : A.unprimed = true :=
  Node.action_allConcrete (test := GTerm.unprimed) h hA

theorem Node.conclusion_unprimed {n : Node Sig} (h : n.unprimed = true) {F : GFactPattern Sig}
    (hF : F ∈ n.conclusions) : F.unprimed = true :=
  Node.conclusion_allConcrete (test := GTerm.unprimed) h hF

theorem Node.side_unprimed {n : Node Sig} (h : n.unprimed = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.unprimed = true :=
  Node.side_allConcrete (test := GTerm.unprimed) h hc

theorem Node.premise?_unprimed {n : Node Sig} (h : n.unprimed = true) {l : Nat}
    {P : GFactPattern Sig} (hP : n.premise? l = some P) : P.unprimed = true :=
  Node.premise?_allConcrete (test := GTerm.unprimed) h hP

theorem Node.conclusion?_unprimed {n : Node Sig} (h : n.unprimed = true) {k : Nat}
    {C : GFactPattern Sig} (hC : n.conclusion? k = some C) : C.unprimed = true :=
  Node.conclusion?_allConcrete (test := GTerm.unprimed) h hC

theorem Node.σ_unprimed {n : Node Sig} (h : n.unprimed = true) (m : TermMetaId) :
    (n.σ m).unprimed = true :=
  Node.σ_allConcrete (test := GTerm.unprimed) h m

theorem Node.unprimed_ofSubst {lr : GLawfulProtocolRule Sig}
    {θ : TermMetaId → Sig.GTermPattern} (hlr : ruleUnprimed lr = true)
    (hθ : SubstUnprimed θ) : (Node.ofSubst lr θ).unprimed = true :=
  Node.allConcrete_ofSubst (test := GTerm.unprimed) hlr hθ

theorem Node.unprimed_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.unprimed = true) (hθ : SubstUnprimed θ) : (n.subst θ).unprimed = true :=
  Node.allConcrete_subst (test := GTerm.unprimed) hn hθ

theorem Node.unprimed_replaceP {n : Node Sig} {p q : Sig.GTermPattern}
    (hn : n.unprimed = true) (h : p.unprimed = true → q.unprimed = true) :
    (n.replaceP p q).unprimed = true :=
  Node.allConcrete_replaceP (test := GTerm.unprimed) hn h

theorem Constraint.unprimed_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).unprimed = (a.unprimed && b.unprimed) :=
  Constraint.allConcrete_eqTerm (test := GTerm.unprimed)

@[simp] theorem Constraint.unprimed_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).unprimed = true :=
  Constraint.allConcrete_ltIdx (test := GTerm.unprimed) s t

@[simp] theorem Constraint.unprimed_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).unprimed = true :=
  Constraint.allConcrete_eqIdx (test := GTerm.unprimed) s t

@[simp] theorem Constraint.unprimed_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).unprimed = A.unprimed :=
  Constraint.allConcrete_observed (test := GTerm.unprimed) A s

theorem Node.record_unprimed {n : Node Sig} (hn : n.unprimed = true) (s : TimeMetaId) :
    ∀ c ∈ n.record s, c.unprimed = true :=
  Node.record_allConcrete (test := GTerm.unprimed) hn s

/-- **The expansion of a context whose names have no prime has none**: a node's record has none
where the node has none (`Node.record_unprimed`). -/
theorem NamesUnprimed.expand {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    NamesUnprimed ctx.expand :=
  AllConcrete.expand (test := GTerm.unprimed) h

theorem NamesUnprimed.sourceView {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    NamesUnprimed ctx.sourceView :=
  AllConcrete.sourceView (test := GTerm.unprimed) h

theorem Constraint.unprimed_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} (ht : t.unprimed = true) :
    ∀ c : Constraint Sig, c.unprimed = true → (c.substitute T x t).unprimed = true :=
  Constraint.allConcrete_substitute (test := GTerm.unprimed) T ht

theorem replaceFormula_unprimed {p q : Sig.GTermPattern}
    (h : p.unprimed = true → q.unprimed = true) :
    ∀ φ : NNFFormula Sig, φ.unprimed = true → (replaceFormula p q φ).unprimed = true :=
  replaceFormula_allConcrete (test := GTerm.unprimed) h

theorem Constraint.unprimed_replaceP {p q : Sig.GTermPattern}
    (h : p.unprimed = true → q.unprimed = true) :
    ∀ c : Constraint Sig, c.unprimed = true → (c.replaceP p q).unprimed = true :=
  Constraint.allConcrete_replaceP (test := GTerm.unprimed) h

theorem Constraint.unprimed_rename {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstUnprimed σ) (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.unprimed = true → (c.rename σ ρ).unprimed = true :=
  Constraint.allConcrete_rename (test := GTerm.unprimed) hσ ρ

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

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

/-- **Sources that keep the class keep the generic one** at `GTerm.unprimed`
(`AllConcreteSources`), which the generic development takes. -/
theorem PrimeFreeSources.toAllConcreteSources {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} (h : PrimeFreeSources refs) :
    AllConcreteSources GTerm.unprimed refs :=
  ⟨h.keeps⟩

theorem GRuleRegistry.rawSources_keepsUnprimed (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).KeepsUnprimed :=
  GRuleRegistry.rawSources_keepsAllConcrete (test := GTerm.unprimed) registry F

theorem GRuleRegistry.rawSources_dite_keepsUnprimed (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).KeepsUnprimed) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).KeepsUnprimed :=
  GRuleRegistry.rawSources_dite_keepsAllConcrete (test := GTerm.unprimed) registry F hR

theorem GRuleRegistry.resolveSources_keepsUnprimed (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.KeepsUnprimed) →
      ∀ F, (registry.resolveSources refs F).KeepsUnprimed :=
  GRuleRegistry.resolveSources_keepsAllConcrete (test := GTerm.unprimed) registry

end Tamalean.Core
