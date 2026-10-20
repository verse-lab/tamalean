import Tamalean.Engine.Proof.Sources.SourceCases
import Tamalean.Core.Proof.Checker.RenameSound

/-!
# Source tables: the covering theorem

**The certificate of an entry** (`SourceEntry.CheckedOn`): the plan checker, run on the entry's
goal with its plan, returns the entry's leaves, and no valuation realizes a closed leaf on a
valid trace of the set the certificate is over.  The first is one evaluation by the kernel
(`SourceEntry.checks`); the second is one obligation per closed leaf, of the kind every plan
leaves to Lean's context (`checkLeafPlan_sound`).

**The covering theorem** (`SourceEntry.covers`): an entry so certified with a model's criteria
covers its goal at every use, on the valid traces the criteria keep.  Where the entry gives cases
for a context that holds (`SourceEntry.casesAt?`), one of them is in the extending form
(`CaseExtends`): it holds under valuations that agree with the context's below its supply, and
its supply is at least the context's and bounds it.  That is the form a case of every reduction
has (`checkReductionFromR_caseExtends`), so the cases of an entry compose with the reductions of
a plan as theirs do.  The goal holds at the use under the use's patterns and slots
(`Constraint.rename_holds`); the plan checker in the extending form gives a leaf that holds
(`checkLeafPlan_extends`); a closed leaf would be realized; an open one is a case, and the
renaming lemma puts it on the using context (`leaf_rename_holds`).  A normal-form condition of
the goal, which the using context has, gives every metavariable under it a pattern with a
normal-form instance there (`Irreducible.of_subst_meta`, the carrier's subterm law), so a case's
normal-form condition on such a metavariable renames whatever the use's pattern is
(`SourceEntry.normalMetas`).

It is one theorem for every entry of every model, and for both sets of traces: over every trace
it is the theorem at the data of no criteria (`SourceEntry.covers_all`).  A table covers an
action goal by its first entry that applies (`tableCasesAt?_covers`), which is the certificate
the checker takes of the table `solveAction` reads (`TableCoversOn`, `SourceEntry.tableCoversOn`,
and as instances `CertifiedSourceTable`, `CertifiedSourceTableOn`).  A goal's `isFresh p` found
through a step that consumes `Fr p` holds on a registry where only `fr` concludes `Fr`
(`Constraint.foundIn_holds`).  The code they are about is in `SourceCases.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The certificate of an entry**, with the sources `refs` and the criteria's data `D`, over
the valid traces `NR` keeps: the plan checker returns the entry's leaves for its plan on its
goal, and no valuation realizes a closed leaf on such a trace. -/
structure SourceEntry.CheckedOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (NR : GDetailedTrace Sig → Prop) (e : SourceEntry Sig) : Prop where
  /-- The plan checker returns the entry's leaves. -/
  checks : checkLeafPlan registry refs D e.goal e.plan = some e.leafCtxs
  /-- A closed leaf is contradictory on a valid trace that meets `NR`. -/
  closed : ∀ l ∈ e.closed, ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    CtxRealized registry dt l → False

/-- The certificate's first part from the kernel's evaluation (`SourceEntry.checks`). -/
theorem SourceEntry.checks_eq {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {e : SourceEntry Sig}
    (h : e.checks registry refs D = true) :
    checkLeafPlan registry refs D e.goal e.plan = some e.leafCtxs :=
  of_decide_eq_true h

/-- A leaf of an entry is one of its cases or one of its closed leaves. -/
theorem SourceEntry.mem_cases_or_closed {e : SourceEntry Sig} {l : Ctx Sig}
    (h : l ∈ e.leafCtxs) : l ∈ e.cases ∨ l ∈ e.closed := by
  obtain ⟨⟨l', b⟩, hmem, rfl⟩ := List.mem_map.mp h
  cases b with
  | false => exact .inl (List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)
  | true => exact .inr (List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)

/-- **What is found in an expansion that holds, holds** (`Constraint.foundIn`): a constraint of
the expansion, and, on a detailed trace of a registry whose evidence says that only the `fr`
rule concludes `Fr`, `isFresh p` where a step consumes `Fr p` (`consumed_Fr_isFresh`). -/
theorem Constraint.foundIn_holds {registry : GRuleRegistry Sig} [E : RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {xs : Ctx Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hxs : ∀ c ∈ xs, c.holds registry dt tv iv π) {c : Constraint Sig}
    (h : c.foundIn E.frFromFresh xs = true) : c.holds registry dt tv iv π := by
  unfold Constraint.foundIn at h
  split at h
  · rename_i p
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hxs _ (List.contains_iff_mem.mp h)
    obtain ⟨hff, hany⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨d, hd, hdeq⟩ := List.any_eq_true.mp hany
    cases d with
    | frPremise q s =>
        simp only [decide_eq_true_eq] at hdeq
        subst hdeq
        obtain ⟨hs, hfr⟩ := hxs _ hd
        have hfresh := consumed_Fr_isFresh (E.frFromFresh_sound hff) htr hs
          (by simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFactPattern.eval,
            GFact.mapTerms] using hfr)
        simpa [Constraint.holds, GTermCondition.evalT] using hfresh
    | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
    | conclusionAt _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _
    | irreducible _ | irreducibleAC _ => simp at hdeq
  · exact hxs _ (List.contains_iff_mem.mp h)

/-- **An entry covers its goal at a use**, over the valid traces a model's criteria keep: if the
entry is certified with the criteria's data (`SourceEntry.CheckedOn`), for sources certified
over those traces, in the extending form too, and it gives the cases `cases` at the use `u` in
a context that its supply `next` bounds (`SourceEntry.casesAt?`), then from valuations under
which the context holds, with a provider assignment of the trace, one of the cases is in the
extending form: it holds under valuations that agree with them below `next`. -/
theorem SourceEntry.covers (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
    (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    [ReductionEvidence R] [ReductionEvidenceSound R] {e : SourceEntry Sig}
    (he : e.CheckedOn registry refs R.checkerData R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {u : EntryUse Sig} {cases : List (Supply × Ctx Sig)}
    (happ : e.casesAt? registry next ctx u = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold SourceEntry.casesAt? at happ
  split at happ
  swap
  · exact absurd happ (by simp)
  rename_i happlies
  obtain rfl := Option.some.inj happ
  simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happlies
  obtain ⟨⟨⟨hgoalAt, hbelow⟩, hsafe⟩, _⟩ := happlies
  -- the goal's normal-form conditions hold at the use, renamed: the use's pattern for each
  -- metavariable under one has a normal-form instance, a subterm of a normal form
  have hexp := Ctx.expand_holds hv.1 henv
  have hknown : ∀ m ∈ e.normalMetas, m.val < ctxTermCeil e.goal ∧
      Irreducible registry.theory (u.termOf m) tv := by
    intro m hm
    obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
    have hqg : Constraint.irreducible q ∈ e.goal := by
      obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq
      cases c <;> simp at hcq
      subst hcq
      exact hc
    refine ⟨le_ctxTermCeil_of_mem hqg (by simpa [Constraint.termMetas] using hmq), ?_⟩
    have h := List.all_eq_true.mp hgoalAt _ hqg
    rw [Bool.and_eq_true] at h
    exact Irreducible.of_subst_meta registry.theory (Constraint.foundIn_holds hv.1 hexp h.2) hmq
  -- the goal holds at the use, under the use's patterns and slots
  have hgoal : ∀ c ∈ e.goal, c.holds registry dt (fun m => (u.termOf m).eval tv)
      (fun x => iv (u.slotOf x)) π := fun c hc => by
    have h := List.all_eq_true.mp hgoalAt c hc
    rw [Bool.and_eq_true] at h
    exact (Constraint.rename_holds registry dt tv iv (fun m hm => (hknown m hm).2) h.1).mp
      (Constraint.foundIn_holds hv.1 hexp h.2)
  -- a leaf of the plan holds under an extension
  obtain ⟨leaf, hleaf, tv', iv', htv, hiv, hholds⟩ :=
    checkLeafPlan_extends registry refs R hrefs hext hv hn hπ he.checks hgoal
  rcases SourceEntry.mem_cases_or_closed hleaf with hcase | hclosed
  swap
  · exact (he.closed leaf hclosed hv hn ⟨tv', iv', π, hπ, hholds⟩).elim
  -- the use is below the supply
  simp only [SourceEntry.useBelow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbelow
  have hθ : ∀ m : TermMetaId, m.val < ctxTermCeil e.goal →
      ∀ y ∈ (u.termOf m).metas, y.val < next.term := fun m hm y hy => hbelow.1 m.val hm y hy
  have hς : ∀ x : TimeMetaId, x.val < ctxSlotCeil e.goal → (u.slotOf x).val < next.slot :=
    fun x hx => hbelow.2 x.val hx
  have hsafe' : ∀ c ∈ leaf, c.renameSafe registry.theory
      (useSubst u.termOf (ctxTermCeil e.goal) next.term)
      (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot) e.normalMetas = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hsafe leaf hcase)
  -- the case, renamed, holds together with the using context
  obtain ⟨tvU, ivU, htvU, hivU, hall⟩ :=
    leaf_rename_holds henv hnext.1 hnext.2 hθ hς htv hiv hholds hknown hsafe'
  refine ⟨e.caseAt next ctx u leaf, List.mem_map_of_mem hcase, ?_⟩
  refine CaseExtends.of_agree hnext ⟨tvU, ivU, htvU, hivU, fun x hx => hall x ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (List.mem_filter.mp hx).1
  · exact List.mem_append_right _ hx

/-- **An entry covers its goal at a use over every trace**: `SourceEntry.covers` at the data of
no criteria (`RedundancyCriteria.none`, which keeps every trace), for sources certified over
every trace, in the extending form too. -/
theorem SourceEntry.covers_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    (hext : ∀ r ∈ refs, r.ExtendsOn fun _ => True) {e : SourceEntry Sig}
    (he : e.CheckedOn registry refs
      (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {u : EntryUse Sig}
    {cases : List (Supply × Ctx Sig)}
    (happ : e.casesAt? registry next ctx u = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c :=
  SourceEntry.covers registry refs RedundancyCriteria.none
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) hext he hv trivial hπ hnext happ
    henv

/-- **A realized context has a realized case of an entry that applies**: the covering theorem as
a refutation reads it (`realized_of_caseExtends`). -/
theorem SourceEntry.covers_realized (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
    (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    [ReductionEvidence R] [ReductionEvidenceSound R] {e : SourceEntry Sig}
    (he : e.CheckedOn registry refs R.checkerData R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {u : EntryUse Sig}
    {cases : List (Supply × Ctx Sig)}
    (happ : e.casesAt? registry next ctx u = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ
    (SourceEntry.covers registry refs R hrefs hext he hv hn hπ hnext happ henv)

/-- **A table covers an action goal** over the valid traces a model's criteria keep: where a
table whose entries are all certified gives cases for the goal (`tableCasesAt?`), in a context
that holds and that its supply bounds, one of them is in the extending form
(`SourceEntry.covers`, of the entry that gave them). -/
theorem tableCasesAt?_covers (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
    (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    [ReductionEvidence R] [ReductionEvidenceSound R] {table : List (SourceEntry Sig)}
    (htable : ∀ e ∈ table, e.CheckedOn registry refs R.checkerData R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s : TimeMetaId} {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)}
    (happ : tableCasesAt? registry table next ctx s A = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨e, he, hcases⟩ := List.exists_of_findSome?_eq_some happ
  obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp hcases
  exact SourceEntry.covers registry refs R hrefs hext (htable e he) hv hn hπ hnext hu henv

/-! ## A table's certificate, as the checker takes it -/

/-- **A table whose entries are certified covers its goals** (`TableCoversOn`), over the traces
the criteria keep: the certificate the checker's soundness takes of the table it reads
(`checkLeafPlan_sound_table`).  The entries are certified with sources `refs` and the criteria's
own data, which has no table, so no entry's plan reads one. -/
theorem SourceEntry.tableCoversOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
    (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    [ReductionEvidence R] [ReductionEvidenceSound R] {table : List (SourceEntry Sig)}
    (htable : ∀ e ∈ table, e.CheckedOn registry refs R.checkerData R.NonRedundant) :
    TableCoversOn registry R.NonRedundant table :=
  by
  intro _ hv hn _ hπ _ _ hnext _ _ _ happ _ _ henv
  exact tableCasesAt?_covers registry refs R hrefs hext htable hv hn hπ hnext happ henv

/-- **A table whose entries are certified over every trace covers its goals on every valid
trace**: `SourceEntry.tableCoversOn` at the data of no criteria, the certificate the checker
over every trace takes (`checkLeafPlan_sound_all_table`). -/
theorem SourceEntry.tableCoversOn_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    (hext : ∀ r ∈ refs, r.ExtendsOn fun _ => True) {table : List (SourceEntry Sig)}
    (htable : ∀ e ∈ table, e.CheckedOn registry refs
      (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True) :
    TableCoversOn registry (fun _ => True) table :=
  SourceEntry.tableCoversOn registry refs RedundancyCriteria.none
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) hext htable

/-- **The certificate of a source table over every trace** (`TableCoversOn` for the predicate
that keeps every trace), as an instance a tactic finds (`DefaultSourceTable`), as
`CertifiedSources` is the certificate of sources.  A model registers it with
`SourceEntry.tableCoversOn_all` from its entries' certificates. -/
class CertifiedSourceTable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (table : List (SourceEntry Sig)) : Prop where
  covers : TableCoversOn registry (fun _ => True) table

/-- **The certificate of a source table over the traces `NR` keeps**
(`DefaultSourceTableUnderCriteria`), with `SourceEntry.tableCoversOn` for a model's criteria. -/
class CertifiedSourceTableOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (NR : GDetailedTrace Sig → Prop) (table : List (SourceEntry Sig)) : Prop where
  covers : TableCoversOn registry NR table

/-- The empty table is certified: a registry that registers it is checked as one without a
table. -/
instance CertifiedSourceTable.nil {registry : GRuleRegistry Sig} [RegistryEvidence registry] :
    CertifiedSourceTable registry [] :=
  ⟨@TableCoversOn.nil _ registry _ _⟩

/-- A table certified over every trace covers its goals on the traces any predicate keeps. -/
theorem CertifiedSourceTable.coversOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (table : List (SourceEntry Sig)) (NR : GDetailedTrace Sig → Prop)
    [h : CertifiedSourceTable registry table] : TableCoversOn registry NR table :=
  TableCoversOn.weaken h.covers fun _ _ => trivial

end Tamalean.Core.Refutation.Checker
