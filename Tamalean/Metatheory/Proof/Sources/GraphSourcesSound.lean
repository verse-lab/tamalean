module

public import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Metatheory.Proof.Constraints.Extending
public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Graph sources: the certificate, and the covering of a goal

**The certificate of a graph source** (`GraphSource.ExtendsOn`), over the valid traces a set `NR`
keeps: at every use where the source gives cases and the check at the use holds
(`GraphSource.appliesAt`), in a context that its supply bounds and that holds, with a provider
assignment of the trace, one of the cases at the use is in the extending form (`CaseExtends`).
That is the form a case of every reduction has (`checkReductionFromR_caseExtends`), so the cases
of a source compose with the reductions of a plan as theirs do.  It names no checker, and it is
proved once per source: by the plan checker for a table entry, whose certificate gives it
(`SourceEntry.graphExtendsOn`, `SourceCasesSound.lean`), and by its own covering proof for a
source that is an invariant of the model's rules.

**The covering of a goal** by the cases the checker reads: a source so certified covers its goal
at every use (`GraphSource.ExtendsOn.covers`), and so a list of certified sources covers an action
(`graphActionCases?_extends`) and a premise (`graphPremiseCases?_extends`), by the source that
gave the cases.  These are what the plan checker's soundness takes of the graph sources it reads
(`checkReductionFromG_caseExtends`, `checkLeafPlan_sound_graph`).

The code they are about is in `GraphSources.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Only a normal-form condition is found after the context's definitions
(`Constraint.foundAfterDefs`). -/
theorem Constraint.foundAfterDefs_eq_false {T : GTheory Sig} {ctx : Ctx Sig}
    {θ : TermMetaId → Sig.GTermPattern} {c : Constraint Sig} (hc : ∀ q, c ≠ .irreducible q) :
    c.foundAfterDefs T ctx θ = false := by
  cases c with
  | irreducible q => exact absurd rfl (hc q)
  | _ => rfl

/-- **A constraint of the goal that is no normal-form condition is found at a use where the goal
occurs** (`GraphSource.goalAt`): renamed by the use, in the using context, and the renaming is
safe. -/
theorem GraphSource.found_of_goalAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {ctx : Ctx Sig} {u : EntryUse Sig} (h : g.goalAt registry ctx u = true)
    {c : Constraint Sig} (hc : c ∈ g.goal) (hn : ∀ q, c ≠ .irreducible q) :
    c.renameSafe registry.theory u.termOf u.slotOf (g.knownMetas ctx u) = true ∧
      (c.rename u.termOf u.slotOf).foundInCtx ctx = true := by
  have h' := List.all_eq_true.mp h c hc
  rw [Constraint.foundAfterDefs_eq_false hn, Bool.or_false, Bool.and_eq_true] at h'
  exact h'

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The constraints of a leaf that a case at a use keeps are the leaf's without the goal's**,
renamed: a constraint of the goal, renamed, is one the case leaves out (`GraphSource.caseAt`,
`SourceEntry.caseAt`). -/
theorem mem_map_filter_of_mem_filter_map {goal leaf : Ctx Sig}
    {ren : Constraint Sig → Constraint Sig} {x : Constraint Sig}
    (hx : x ∈ (leaf.map ren).filter fun c => !(goal.map ren).contains c) :
    x ∈ (leaf.filter fun c => !goal.contains c).map ren := by
  obtain ⟨hx, hnot⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hd, ?_⟩)
  cases hg : goal.contains d
  · rfl
  · rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hg))] at hnot
    cases hnot

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The certificate of a graph source** over the valid traces `NR` keeps: where the source gives
the cases `cs` at the use `u` in a context that its supply `next` bounds, and the check at the use
holds (`GraphSource.appliesAt`), from valuations under which the context holds, with a provider
assignment of the trace, one of the cases at the use is in the extending form: it holds under
valuations that agree with them below `next`. -/
def GraphSource.ExtendsOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (NR : GDetailedTrace Sig → Prop) (g : GraphSource Sig) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
    ∀ {next : Supply} {ctx : Ctx Sig}, next.Bounds ctx →
    ∀ {u : EntryUse Sig} {cs : List (Ctx Sig)}, g.cases u ctx = some cs →
      g.appliesAt registry next ctx u cs = true →
    ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
      (∀ c ∈ ctx, c.holds registry dt tv iv π) →
      ∃ c ∈ cs, CaseExtends registry dt π next tv iv (g.caseAt registry.theory next ctx u c)

/-- A source certified over the traces `NR` keeps is certified over fewer traces. -/
theorem GraphSource.ExtendsOn.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {NR NR' : GDetailedTrace Sig → Prop} {g : GraphSource Sig} (h : g.ExtendsOn registry NR)
    (hw : ∀ dt, NR' dt → NR dt) : g.ExtendsOn registry NR' :=
  fun hv hn => h hv (hw _ hn)

/-- **A certified source covers its goal at a use**: where it gives cases there
(`GraphSource.casesAt?`), in a context that its supply bounds and that holds, one of them is in the
extending form. -/
theorem GraphSource.ExtendsOn.covers {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} {g : GraphSource Sig} (h : g.ExtendsOn registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {u : EntryUse Sig}
    {cases : List (Supply × Ctx Sig)} (hc : g.casesAt? registry next ctx u = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold GraphSource.casesAt? at hc
  split at hc
  · rename_i cs hcs
    split at hc
    · rename_i happ
      cases hc
      obtain ⟨c, hc, hext⟩ := h hv hn hπ hnext hcs happ henv
      exact ⟨_, List.mem_map_of_mem hc, hext⟩
    · cases hc
  · cases hc

/-- **Two lists of certified sources, appended, are certified**: a `using` clause's handwritten
sources in front of the model's. -/
theorem GraphSource.extendsOn_append {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} {S T : List (GraphSource Sig)}
    (hS : ∀ g ∈ S, g.ExtendsOn registry NR) (hT : ∀ g ∈ T, g.ExtendsOn registry NR) :
    ∀ g ∈ S ++ T, g.ExtendsOn registry NR :=
  List.forall_mem_append.mpr ⟨hS, hT⟩

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The empty list of graph sources gives no cases at an action. -/
theorem graphActionCases?_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} {A : GActionPattern Sig} :
    graphActionCases? registry [] next ctx s A = none :=
  rfl

/-- The empty list of graph sources gives no cases at a premise. -/
theorem graphPremiseCases?_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {t : TimeMetaId} {l : Nat} :
    graphPremiseCases? registry [] next ctx t l = none :=
  rfl

/-- **A list of certified sources covers an action** over the traces `NR` keeps: where it gives
cases for the action (`graphActionCases?`), in a context that its supply bounds and that holds,
one of them is in the extending form (`GraphSource.ExtendsOn.covers`, of the source that gave
them). -/
theorem graphActionCases?_extends {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} {sources : List (GraphSource Sig)}
    (hsources : ∀ g ∈ sources, g.ExtendsOn registry NR) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : NR dt) (hπ : Providers dt π) {next : Supply}
    {ctx : Ctx Sig} (hnext : next.Bounds ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    {cases : List (Supply × Ctx Sig)}
    (h : graphActionCases? registry sources next ctx s A = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold graphActionCases? at h
  split at h
  · cases h
  · split at h
    · obtain ⟨g, hg, hgc⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hgc
      exact (@hsources g hg).covers hv hn hπ hnext hu henv
    · cases h

/-- **A list of certified sources covers a premise** over the traces `NR` keeps: where it gives
cases for the premise (`graphPremiseCases?`), in a context that its supply bounds and that holds,
one of them is in the extending form (`GraphSource.ExtendsOn.covers`, of the source that gave
them). -/
theorem graphPremiseCases?_extends {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} {sources : List (GraphSource Sig)}
    (hsources : ∀ g ∈ sources, g.ExtendsOn registry NR) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : NR dt) (hπ : Providers dt π) {next : Supply}
    {ctx : Ctx Sig} (hnext : next.Bounds ctx) {t : TimeMetaId} {l : Nat}
    {cases : List (Supply × Ctx Sig)}
    (h : graphPremiseCases? registry sources next ctx t l = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold graphPremiseCases? at h
  split at h
  · cases h
  · split at h
    · obtain ⟨g, hg, hgc⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hgc
      exact (@hsources g hg).covers hv hn hπ hnext hu henv
    · cases h

/-! ## A model's graph sources -/

/-- **The certificate of a list of graph sources over every trace**, as an instance a tactic finds
(`DefaultGraphSources`): every source is certified over every valid trace.  A model registers it
for its source table over every trace with `SourceEntry.graphSourcesExtendOn_all`. -/
class CertifiedGraphSources (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) : Prop where
  extendsOn : ∀ g ∈ sources, g.ExtendsOn registry fun _ => True

/-- The empty list of graph sources is certified. -/
instance CertifiedGraphSources.nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] :
    CertifiedGraphSources registry [] :=
  ⟨fun _ h => nomatch h⟩

/-- **Graph sources certified over every trace are certified over the traces any predicate
keeps.** -/
theorem CertifiedGraphSources.extendsOnOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (sources : List (GraphSource Sig))
    (NR : GDetailedTrace Sig → Prop) [h : CertifiedGraphSources registry sources] :
    ∀ g ∈ sources, g.ExtendsOn registry NR := by
  intro g hg dt hv _
  exact h.extendsOn g hg hv trivial

/-- **The certificate of a list of graph sources over the traces `NR` keeps**, as an instance a
tactic finds (`DefaultGraphSourcesUnderCriteria`): for a model's criteria, with `NR` their
non-redundant traces, and for its source table under them with
`SourceEntry.graphSourcesExtendOn`. -/
class CertifiedGraphSourcesOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (NR : GDetailedTrace Sig → Prop) (sources : List (GraphSource Sig)) : Prop where
  extendsOn : ∀ g ∈ sources, g.ExtendsOn registry NR

/-- The certificate of graph sources over the traces `NR` keeps, from its instance. -/
theorem CertifiedGraphSourcesOn.extendsOnOn (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    [RegistryEvidence registry] (sources : List (GraphSource Sig))
    (NR : GDetailedTrace Sig → Prop) [h : CertifiedGraphSourcesOn registry NR sources] :
    ∀ g ∈ sources, g.ExtendsOn registry NR := by
  intro g hg dt hv hn
  exact h.extendsOn g hg hv hn

end Tamalean.Metatheory.Refutation.Checker
