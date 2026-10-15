import Tamalean.Engine.Proof.Sources.SourceSets

/-!
# Sources that keep a context without destructors

The completeness statements are for searches that start from a context that applies no
destructor symbol (`Ctx.constructorOnlyB`), on a model whose rules apply none
(`Search.Scope`).  A source case adds patterns of its own to a context: its ingredient facts, its
equations, the conclusions it records and the node of the step it builds its fact with.  This module states the requirement on a model's sources that keeps a context
without destructors: every case a refinement gives, for a fact and a context without
destructors, applies none, and the sources' rules are the registry's (`DestructorFreeSources`).
It is decided per model, as `ExactSources` is, by instances: those below cover the empty list
and appends.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A case of a source applies no destructor**: its equations, its ingredient facts, the
conclusions it records and the node of the step it builds its fact with, what it adds to a
context (`FactSourceCase.added`). -/
def FactSourceCase.NoDestructor (c : FactSourceCase Sig) : Prop :=
  (∀ e ∈ c.equations, e.1.constructorOnly = true ∧ e.2.constructorOnly = true) ∧
    (∀ F ∈ c.ingredientFacts, F.constructorOnly = true) ∧
    (∀ F ∈ c.concluded, F.constructorOnly = true) ∧ ∀ n ∈ c.built, n.constructorOnly = true

/-- **A refined source query keeps a context without destructors**: on a registry whose rules
apply none, every case it gives for a fact and a context without destructors, from any supply,
applies none. -/
def RefinedSources.KeepsNoDestructor {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  registry.constructorOnlyB = true → registry.sidesConstructorOnlyB = true →
    F.constructorOnly = true → ∀ (next : Supply) (ctx : Ctx Sig)
      (cases : List (FactSourceCase Sig)), ctx.constructorOnlyB = true →
        R.alternatives next ctx = some cases → ∀ c ∈ cases, c.NoDestructor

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
refinement of `refs` does (`SourceRefinement.KeepsNoDestructor`).  A requirement of the scope of
the completeness statements (`Search.Scope`), as `ExactSources` is. -/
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

end Tamalean.Core
