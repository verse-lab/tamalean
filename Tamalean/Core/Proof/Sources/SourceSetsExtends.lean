import Tamalean.Core.Proof.Sources.SourceSetsSound
import Tamalean.Core.Normalized.Providers

/-!
# Source refinements in the extending form

The certificate of a refined source query (`RefinedSources.SoundOn`) says that a context realized
on a trace has a case realized, by some valuation.  Its form that **extends the valuation**
(`RefinedSources.ExtendsOn`) says more: from valuations under which the context holds, valuations
that agree with them below the context's ceilings under which the case, materialized on the
context, holds.  The `producer` arms of the checker in that form need it of the refinements they
read (`SourceRefinement.ExtendsOn`); the raw sources have no refinement, so they have it
(`GRuleRegistry.resolveSources_extendsOn`).
-/

namespace Tamalean.Core

open Refutation Refutation.Checker

variable {Sig : GProtocolSignature}
variable {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
  {NR : GDetailedTrace Sig → Prop}

/-- **The certificate of a refined source query in the extending form**, on the traces `NR`
keeps: from valuations under which a context with the query holds, with a provider assignment of
the trace, valuations that agree with them below the context's ceilings, under which one of the
cases, materialized on the context, holds with the same provider assignment. -/
def RefinedSources.ExtendsOn (NR : GDetailedTrace Sig → Prop) :
    RefinedSources registry F → Prop
  | ⟨alternatives⟩ =>
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → NR dt →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      alternatives ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ c ∈ ctx, c.holds registry dt tv iv π) →
        ∃ sourceCase ∈ cases, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
          ∀ c ∈ sourceCase.materialize querySlot ctx, c.holds registry dt tv' iv' π

/-- **A source set's refinement in the extending form**, on the traces `NR` keeps. -/
def Sources.ExtendsOn (NR : GDetailedTrace Sig → Prop) (S : Sources registry F) : Prop :=
  ∀ R ∈ S.refined, R.ExtendsOn NR

/-- **A source-refinement schema in the extending form**, on the traces `NR` keeps: the source
set it gives for every matcher substitution. -/
def SourceRefinement.ExtendsOn (NR : GDetailedTrace Sig → Prop)
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).ExtendsOn NR

/-- The raw sources have no refinement. -/
theorem GRuleRegistry.rawSources_extendsOn (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    (registry.rawSources F).ExtendsOn NR :=
  fun _ h => nomatch h

/-- A schema whose source sets have no refinement is in the extending form. -/
theorem SourceRefinement.extendsOn_of_unrefined {r : SourceRefinement registry}
    (h : ∀ σ, (r.sourcesFor σ).refined = none) : r.ExtendsOn NR := fun σ R hR => by
  rw [h σ] at hR
  cases hR

theorem SourceRefinement.resolve?_extendsOn {r : SourceRefinement registry}
    (hr : r.ExtendsOn NR) {S : Sources registry F} (h : r.resolve? F = some S) :
    S.ExtendsOn NR := by
  have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
      S'.ExtendsOn NR → (heq ▸ S' : Sources registry F).ExtendsOn NR := by
    intro G heq S' hS'
    subst heq
    exact hS'
  unfold SourceRefinement.resolve? at h
  split at h
  · exact nomatch h
  · exact Option.some.inj h ▸ cast _ _ (hr _)

/-- **The resolved sources of refinements in the extending form are in the extending form.** -/
theorem GRuleRegistry.resolveSources_extendsOn (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.ExtendsOn NR) →
      ∀ F, (registry.resolveSources refs F).ExtendsOn NR
  | [], _, F => registry.rawSources_extendsOn F
  | r :: rest, hrefs, F => by
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        exact SourceRefinement.resolve?_extendsOn (hrefs r (List.mem_cons_self ..)) h
      · exact registry.resolveSources_extendsOn
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end Tamalean.Core
