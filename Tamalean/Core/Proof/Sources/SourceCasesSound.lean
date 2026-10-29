import Tamalean.Engine.Proof.Sources.SourceCases
import Tamalean.Core.Proof.Checker.RenameSound
import Tamalean.Core.Proof.Sources.GraphSourcesSound
import Tamalean.Core.Proof.Checker.LemmaReuseSound

/-!
# Source tables: the covering theorem

**The certificate of an entry** (`SourceEntry.CheckedOn`): the plan checker, run on the entry's
goal with its seeds in front (`SourceEntry.start`) and its plan, returns the entry's leaves; no
valuation realizes a closed leaf on a valid trace of the set the certificate is over; and every
seed holds on each such trace, under every valuation.  The first is one evaluation by the kernel
(`SourceEntry.checks`); the second is one obligation per closed leaf, of the kind every plan
leaves to Lean's context (`checkLeafPlan_sound`); the third cites the theorem of each seeded
lemma (`ReusableLemma.seeded_holds`), and an entry without seeds has it at once.

**The covering theorem** (`SourceEntry.covers`): an entry so certified with a model's criteria
covers its goal at every use, on the valid traces the criteria keep.  Where the entry gives cases
for a context that holds (`SourceEntry.casesAt?`), one of them is in the extending form
(`CaseExtends`): it holds under valuations that agree with the context's below its supply, and
its supply is at least the context's and bounds it.  That is the form a case of every reduction
has (`checkReductionFromR_caseExtends`), so the cases of an entry compose with the reductions of
a plan as theirs do.  The goal holds at the use under the use's patterns and slots
(`Constraint.rename_holds`), and so do the seeds, which hold under every valuation, so the
plan's start does; the plan checker in the extending form gives a leaf that holds
(`checkLeafPlan_extends`); a closed leaf would be realized; an open one without the seeds is a
case, and the renaming lemma puts it on the using context (`leaf_rename_holds`).  A normal-form
condition of the goal, which the using context has, gives every metavariable under it a pattern with a
normal-form instance there (`Irreducible.of_subst_meta`, the carrier's subterm law), so a case's
normal-form condition on such a metavariable renames whatever the use's pattern is
(`SourceEntry.normalMetas`).

It is one theorem for every entry of every model, and for both sets of traces: over every trace
it is the theorem at the data of no criteria (`SourceEntry.covers_all`).  A table covers an
action goal by its first entry that applies (`tableCasesAt?_covers`), which is the certificate
the checker takes of the table `solveAction` reads (`TableCoversOn`, `SourceEntry.tableCoversOn`,
and as instances `CertifiedSourceTable`, `CertifiedSourceTableOn`).  A goal's constraint found in the
using context's expansion holds there (`Constraint.foundIn_holds`).  The code they are about is in `SourceCases.lean`.

**A table entry as a graph source** (`SourceEntry.toGraphSource`, `GraphSources.lean`), with its
goal as an action goal or as the premise goal of the node it starts with: the entry's certificate
gives its certificate as a graph source (`SourceEntry.graphExtendsOn`, `GraphSource.ExtendsOn`),
by the covering argument the covering theorem rests on too (`SourceEntry.covers_of_goal`), where
the goal is found in the using context as a graph source finds it, a node among the context's
nodes (`Constraint.foundInCtx_holds`).  Where an entry gives cases at a use, it gives them as a
graph source (`SourceEntry.casesAt?_toGraphSource`), so a table whose entries are certified graph
sources covers its goals (`TableCoversOn.of_graphExtendsOn`), which is how the table's certificate
is proved (`SourceEntry.tableCoversOn`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The certificate of an entry**, with the criteria's data `D`, over the valid traces `NR`
keeps: the plan checker returns the entry's leaves for its plan on its goal with its seeds in
front (`SourceEntry.start`), no valuation realizes a closed leaf on such a trace, and each seed
holds on such a trace under every valuation.  An entry without seeds needs no proof of the
last. -/
structure SourceEntry.CheckedOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (NR : GDetailedTrace Sig → Prop) (e : SourceEntry Sig) : Prop where
  /-- The plan checker returns the entry's leaves. -/
  checks : checkLeafPlan registry D e.start e.plan = some e.leafCtxs
  /-- A closed leaf is contradictory on a valid trace that meets `NR`. -/
  closed : ∀ l ∈ e.closed, ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    CtxRealized registry dt l → False
  /-- Each seed holds on a valid trace that meets `NR`, under every valuation. -/
  seedsHold : ∀ φ ∈ e.seeds, ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation), φ.evalT registry.theory dt tv iv := by
    intro _ h; cases h

/-- The certificate's first part from the kernel's evaluation (`SourceEntry.checks`). -/
theorem SourceEntry.checks_eq {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {e : SourceEntry Sig} (h : e.checks registry D = true) :
    checkLeafPlan registry D e.start e.plan = some e.leafCtxs :=
  of_decide_eq_true h

/-- **A seeded lemma that holds is a seed's certificate**: the lemma with its variables moved up
(`ReusableLemma.seeded`) holds on every valid trace, under every valuation, as the lemma does
(`NNFFormula.evalT_shift_closed`). -/
theorem _root_.Tamalean.Core.ReusableLemma.seeded_holds {registry : GRuleRegistry Sig}
    (L : ReusableLemma registry) (hL : L.Holds) (offM offT : Nat) {NR : GDetailedTrace Sig → Prop}
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (_ : NR dt)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (L.seeded offM offT).evalT registry.theory dt tv iv :=
  (NNFFormula.evalT_shift_closed registry.theory dt L.closed offM offT tv iv).mpr
    (hL hv.1 hv.2 tv iv)

/-- A leaf of an entry, without the seeds, is one of its cases, or it is one of its closed
leaves. -/
theorem SourceEntry.mem_cases_or_closed {e : SourceEntry Sig} {l : Ctx Sig}
    (h : l ∈ e.leafCtxs) : e.unseed l ∈ e.cases ∨ l ∈ e.closed := by
  obtain ⟨⟨l', b⟩, hmem, rfl⟩ := List.mem_map.mp h
  cases b with
  | false => exact .inl (List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)
  | true => exact .inr (List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)

/-- **The start of an entry holds where its goal does**, on a trace where its seeds hold: the seeds
under every valuation, the goal under these. -/
theorem SourceEntry.start_holds {registry : GRuleRegistry Sig} {e : SourceEntry Sig}
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hseeds : ∀ φ ∈ e.seeds, φ.evalT registry.theory dt tv iv)
    (hgoal : ∀ c ∈ e.goal, c.holds registry dt tv iv π) :
    ∀ c ∈ e.start, c.holds registry dt tv iv π := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hc
    exact hseeds φ hφ
  · exact hgoal c hc

/-- The constraints of a leaf without the seeds are the leaf's. -/
theorem SourceEntry.mem_of_mem_unseed {e : SourceEntry Sig} {l : Ctx Sig} {c : Constraint Sig}
    (h : c ∈ e.unseed l) : c ∈ l :=
  (List.mem_filter.mp h).1

/-- **What is found in an expansion that holds, holds** (`Constraint.foundIn`): a constraint of
the expansion. -/
theorem Constraint.foundIn_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {xs : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hxs : ∀ c ∈ xs, c.holds registry dt tv iv π) {c : Constraint Sig}
    (h : c.foundIn xs = true) : c.holds registry dt tv iv π :=
  hxs _ (List.contains_iff_mem.mp h)

/-- **A goal at a use, from a test that finds it**: where every constraint of the goal `goal` is
safe to rename at the use `u` and, renamed, is found by a test `found` whose findings hold, the
use's pattern for each metavariable under the goal's normal-form conditions has a normal-form
instance (a subterm of a normal form), and the goal holds under the use's patterns and slots.  An
entry finds its goal in the using context's expansion (`SourceEntry.goalAt`), a graph source a
node of it among the context's nodes too (`GraphSource.goalAt`). -/
theorem goal_holds_at_use_of_found {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {goal : Ctx Sig} {u : EntryUse Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (found : Constraint Sig → Bool)
    (hfound : ∀ c, found c = true → c.holds registry dt tv iv π)
    (h : (goal.all fun c =>
      c.renameSafe registry.theory u.termOf u.slotOf ((irreducibles goal).flatMap (·.metas)) &&
        found (c.rename u.termOf u.slotOf)) = true) :
    (∀ m ∈ (irreducibles goal).flatMap (·.metas), m.val < ctxTermCeil goal ∧
      Irreducible registry.theory (u.termOf m) tv) ∧
    ∀ c ∈ goal,
      c.holds registry dt (fun m => (u.termOf m).eval tv) (fun x => iv (u.slotOf x)) π := by
  -- the goal's normal-form conditions hold at the use, renamed: the use's pattern for each
  -- metavariable under one has a normal-form instance, a subterm of a normal form
  have hknown : ∀ m ∈ (irreducibles goal).flatMap (·.metas), m.val < ctxTermCeil goal ∧
      Irreducible registry.theory (u.termOf m) tv := by
    intro m hm
    obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
    have hqg : Constraint.irreducible q ∈ goal := by
      obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq
      cases c <;> simp at hcq
      subst hcq
      exact hc
    refine ⟨le_ctxTermCeil_of_mem hqg (by simpa [Constraint.termMetas] using hmq), ?_⟩
    have h := List.all_eq_true.mp h _ hqg
    rw [Bool.and_eq_true] at h
    exact Irreducible.of_subst_meta registry.theory (hfound _ h.2) hmq
  -- the goal holds at the use, under the use's patterns and slots
  refine ⟨hknown, fun c hc => ?_⟩
  have h := List.all_eq_true.mp h c hc
  rw [Bool.and_eq_true] at h
  exact (Constraint.rename_holds registry dt tv iv (fun m hm => (hknown m hm).2) h.1).mp
    (hfound _ h.2)

/-- **The covering argument of an entry**: if the entry is certified with the criteria's data
(`SourceEntry.CheckedOn`), for sources certified over the traces the criteria keep, in the
extending form too, then in a context that its supply `next` bounds and that holds, with a
provider assignment of the trace, where the goal holds under the use's patterns and slots, the
use's pattern for each metavariable under the goal's normal-form conditions has a normal-form
instance, the use is below the supply and the renaming is safe for every case, one of the entry's
cases at the use is in the extending form.  The seeds hold under every valuation, so the plan's
start holds; the plan checker in the extending form gives a leaf that holds
(`checkLeafPlan_extends`); a closed leaf would be realized; an open one without the seeds is a
case, and the renaming lemma puts it on the using context (`leaf_rename_holds`).  The covering
theorem (`SourceEntry.covers`) and the entry's certificate as a graph source
(`SourceEntry.graphExtendsOn`) both rest on it. -/
theorem SourceEntry.covers_of_goal (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] {e : SourceEntry Sig}
    (he : e.CheckedOn registry R.checkerData R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {u : EntryUse Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hknown : ∀ m ∈ e.normalMetas, m.val < ctxTermCeil e.goal ∧
      Irreducible registry.theory (u.termOf m) tv)
    (hgoal : ∀ c ∈ e.goal, c.holds registry dt (fun m => (u.termOf m).eval tv)
      (fun x => iv (u.slotOf x)) π)
    (hbelow : e.useBelow next u = true) (hsafe : e.casesSafe registry.theory next u = true) :
    ∃ leaf ∈ e.cases, CaseExtends registry dt π next tv iv (e.caseAt next ctx u leaf) := by
  -- a leaf of the plan holds under an extension: the seeds hold, so the plan's start does
  obtain ⟨raw, hraw, tv', iv', htv₀, hiv₀, hraw'⟩ :=
    checkLeafPlan_extends registry R hv hn hπ he.checks
      (SourceEntry.start_holds (fun φ hφ => he.seedsHold φ hφ hv hn _ _) hgoal)
  rcases SourceEntry.mem_cases_or_closed hraw with hcase | hclosed
  swap
  · exact (he.closed raw hclosed hv hn ⟨tv', iv', π, hπ, hraw'⟩).elim
  -- the case is the leaf without the seeds, which holds where the leaf does; the extension
  -- agrees below the start's ceilings, which are at least the goal's
  obtain ⟨leaf, hleaf⟩ : ∃ leaf, leaf = e.unseed raw := ⟨_, rfl⟩
  rw [← hleaf] at hcase
  have hholds : ∀ c ∈ leaf, c.holds registry dt tv' iv' π :=
    fun c hc => hraw' c (SourceEntry.mem_of_mem_unseed (hleaf ▸ hc))
  have htv : ∀ m : TermMetaId, m.val < ctxTermCeil e.goal → tv' m = (u.termOf m).eval tv :=
    fun m hm => htv₀ m (by
      rw [SourceEntry.start, ctxTermCeil_append]
      exact Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
  have hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil e.goal → iv' x = iv (u.slotOf x) :=
    fun x hx => hiv₀ x (by
      rw [SourceEntry.start, ctxSlotCeil_append]
      exact Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _))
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
  refine ⟨leaf, hcase, CaseExtends.of_agree hnext ⟨tvU, ivU, htvU, hivU, fun x hx => hall x ?_⟩⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (List.mem_filter.mp hx).1
  · exact List.mem_append_right _ hx

/-- **An entry covers its goal at a use**, over the valid traces a model's criteria keep: if the
entry is certified with the criteria's data (`SourceEntry.CheckedOn`), for sources certified
over those traces, in the extending form too, and it gives the cases `cases` at the use `u` in
a context that its supply `next` bounds (`SourceEntry.casesAt?`), then from valuations under
which the context holds, with a provider assignment of the trace, one of the cases is in the
extending form: it holds under valuations that agree with them below `next`.  The goal is found
in the context's expansion, which holds (`Ctx.expand_holds`), so it holds at the use
(`goal_holds_at_use_of_found`), and the covering argument applies
(`SourceEntry.covers_of_goal`). -/
theorem SourceEntry.covers (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] {e : SourceEntry Sig}
    (he : e.CheckedOn registry R.checkerData R.NonRedundant)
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
  have hexp := Ctx.expand_holds hv.1 henv
  obtain ⟨hknown, hgoal⟩ := goal_holds_at_use_of_found
    (fun c => c.foundIn ctx.expand)
    (fun _ h => Constraint.foundIn_holds hexp h) hgoalAt
  obtain ⟨leaf, hcase, h⟩ :=
    SourceEntry.covers_of_goal registry R he hv hn hπ hnext henv hknown hgoal
      hbelow hsafe
  exact ⟨_, List.mem_map_of_mem hcase, h⟩

/-- **An entry covers its goal at a use over every trace**: `SourceEntry.covers` at the data of
no criteria (`RedundancyCriteria.none`, which keeps every trace), for sources certified over
every trace, in the extending form too. -/
theorem SourceEntry.covers_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} (he : e.CheckedOn registry
      (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {u : EntryUse Sig}
    {cases : List (Supply × Ctx Sig)}
    (happ : e.casesAt? registry next ctx u = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c :=
  SourceEntry.covers registry RedundancyCriteria.none
    he hv trivial hπ hnext happ
    henv

/-- **A realized context has a realized case of an entry that applies**: the covering theorem as
a refutation reads it (`realized_of_caseExtends`). -/
theorem SourceEntry.covers_realized (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] {e : SourceEntry Sig}
    (he : e.CheckedOn registry R.checkerData R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {u : EntryUse Sig}
    {cases : List (Supply × Ctx Sig)}
    (happ : e.casesAt? registry next ctx u = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ
    (SourceEntry.covers registry R he hv hn hπ hnext happ henv)

/-- **A table covers an action goal** over the valid traces a model's criteria keep: where a
table whose entries are all certified gives cases for the goal (`tableCasesAt?`), in a context
that holds and that its supply bounds, one of them is in the extending form
(`SourceEntry.covers`, of the entry that gave them). -/
theorem tableCasesAt?_covers (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] {table : List (SourceEntry Sig)}
    (htable : ∀ e ∈ table, e.CheckedOn registry R.checkerData R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s : TimeMetaId} {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)}
    (happ : tableCasesAt? registry table next ctx s A = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨e, he, hcases⟩ := List.exists_of_findSome?_eq_some happ
  obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp hcases
  exact SourceEntry.covers registry R (htable e he) hv hn hπ hnext hu henv

/-! ## A table entry as a graph source -/

/-- **No constraint of an expansion is a node**: a node is read as its loose record, an edge or a
chain as itself and its ordering, every other constraint as itself; a context without a node is
its own expansion. -/
theorem Ctx.isNode_eq_false_of_mem_expand {ctx : Ctx Sig} {c : Constraint Sig}
    (hc : c ∈ ctx.expand) : c.isNode = false := by
  unfold Ctx.expand at hc
  split at hc
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hc
    cases d with
    | node s n =>
        simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append,
          List.mem_flatMap, List.mem_map] at hd
        rcases hd with rfl | ⟨F, -, hF⟩ | ⟨F, -, rfl⟩
        · rfl
        · cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil,
            or_false] at hF <;> rcases hF with rfl | rfl <;> rfl
        · rfl
    | edge s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | chain s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
    | conclusionAt _ _ | irreducible _ | irreducibleAC _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- **What is found in a using context that holds, holds** (`Constraint.foundInCtx`): a node of
the context, and what is found in the context's expansion, which holds too (`Ctx.expand_holds`,
`Constraint.foundIn_holds`). -/
theorem Constraint.foundInCtx_holds {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {ctx : Ctx Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {c : Constraint Sig}
    (h : c.foundInCtx ctx = true) : c.holds registry dt tv iv π := by
  unfold Constraint.foundInCtx at h
  split at h
  · exact henv c (List.contains_iff_mem.mp h)
  · exact Constraint.foundIn_holds (Ctx.expand_holds htr henv) h

/-- **A certified entry is a certified graph source** (`SourceEntry.toGraphSource`), with its goal
as an action goal or as the premise goal of the node it starts with: its certificate as a graph
source (`GraphSource.ExtendsOn`) over the traces the criteria keep, from its certificate
(`SourceEntry.CheckedOn`).  Where the check at a use holds, the goal is found in the using context
(a node among its nodes, the rest in its expansion), so it holds at the use
(`goal_holds_at_use_of_found`, `Constraint.foundInCtx_holds`), and the covering argument of the
entry applies (`SourceEntry.covers_of_goal`), as for the covering theorem. -/
theorem SourceEntry.graphExtendsOn (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] {e : SourceEntry Sig}
    (he : e.CheckedOn registry R.checkerData R.NonRedundant) (premise : Option Nat := none) :
    (e.toGraphSource premise).ExtendsOn registry R.NonRedundant := by
  intro dt hv hn π hπ next ctx hnext u cs hcs happ tv iv henv
  -- the entry's guard holds there, and the cases are its open leaves
  have hcs' : cs = e.cases := by
    simp only [SourceEntry.toGraphSource] at hcs
    split at hcs
    · exact (Option.some.inj hcs).symm
    · cases hcs
  subst hcs'
  simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
  obtain ⟨⟨hgoalAt, hbelow⟩, hsafe⟩ := happ
  obtain ⟨hknown, hgoal⟩ := goal_holds_at_use_of_found
    (fun c => c.foundInCtx ctx)
    (fun _ h => Constraint.foundInCtx_holds hv.1 henv h) hgoalAt
  exact SourceEntry.covers_of_goal registry R he hv hn hπ hnext henv hknown hgoal
    hbelow hsafe

/-- **A certified entry over every trace is a certified graph source over every trace**:
`SourceEntry.graphExtendsOn` at the data of no criteria, which keeps every trace. -/
theorem SourceEntry.graphExtendsOn_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} (he : e.CheckedOn registry
      (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True)
    (premise : Option Nat := none) :
    (e.toGraphSource premise).ExtendsOn registry fun _ => True :=
  SourceEntry.graphExtendsOn registry RedundancyCriteria.none he premise

/-- **A table of certified entries is certified as graph sources** (`SourceEntry.graphSources`),
over the traces the criteria keep: each entry by its own certificate
(`SourceEntry.graphExtendsOn`). -/
theorem SourceEntry.graphSourcesExtendOn (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (R : RedundancyCriteria registry) [ReductionEvidence R]
    [ReductionEvidenceSound R] {table : List (SourceEntry Sig)}
    (h : ∀ e ∈ table, e.CheckedOn registry R.checkerData R.NonRedundant) :
    ∀ g ∈ SourceEntry.graphSources table, g.ExtendsOn registry R.NonRedundant := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact SourceEntry.graphExtendsOn registry R (h e he)

/-- **A table of entries certified over every trace is certified as graph sources over every
trace** (`SourceEntry.graphExtendsOn_all`). -/
theorem SourceEntry.graphSourcesExtendOn_all (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {table : List (SourceEntry Sig)}
    (h : ∀ e ∈ table, e.CheckedOn registry
      (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True) :
    ∀ g ∈ SourceEntry.graphSources table, g.ExtendsOn registry fun _ => True := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact SourceEntry.graphExtendsOn_all registry (h e he)

/-- **Where an entry gives cases at a use, it gives them as a graph source** (with its goal as an
action goal, `SourceEntry.toGraphSource`): the same cases.  The entry's guard holds, so the
source's cases are the entry's; the use is below the supply and the renaming is safe, as the
entry's check says; and the goal occurs as the source finds it, since every constraint of the goal,
renamed, is found in the using context's expansion, which has no node
(`Ctx.isNode_eq_false_of_mem_expand`), and so is found as the source finds a constraint that is
no node (`Constraint.foundInCtx`). -/
theorem SourceEntry.casesAt?_toGraphSource {registry : GRuleRegistry Sig}
    [E : RegistryEvidence registry] {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig}
    {u : EntryUse Sig} {cases : List (Supply × Ctx Sig)}
    (h : e.casesAt? registry next ctx u = some cases) :
    e.toGraphSource.casesAt? registry next ctx u = some cases := by
  unfold SourceEntry.casesAt? at h
  split at h
  swap
  · cases h
  rename_i happ
  cases h
  simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
  obtain ⟨⟨⟨hgoalAt, hbelow⟩, hsafe⟩, hguard⟩ := happ
  -- the goal occurs as the source finds it: a constraint found in the expansion is no node
  have hgoalAt' : e.toGraphSource.goalAt registry ctx u = true := by
    unfold SourceEntry.goalAt at hgoalAt
    unfold GraphSource.goalAt
    simp only [List.all_eq_true, Bool.and_eq_true] at hgoalAt ⊢
    intro c hc
    have h := hgoalAt c hc
    refine ⟨h.1, ?_⟩
    have hfound := h.2
    unfold Constraint.foundInCtx
    split
    · rename_i hnode
      revert hfound hnode
      generalize c.rename u.termOf u.slotOf = d
      intro hfound hnode
      cases d <;> simp [Constraint.isNode] at hnode
      unfold Constraint.foundIn at hfound
      exact absurd (Ctx.isNode_eq_false_of_mem_expand (List.contains_iff_mem.mp hfound))
        (by simp [Constraint.isNode])
    · exact hfound
  have hcs : e.toGraphSource.cases u ctx = some e.cases := by
    simp [SourceEntry.toGraphSource, hguard]
  have happ' : e.toGraphSource.appliesAt registry next ctx u e.cases = true := by
    simp only [GraphSource.appliesAt, hgoalAt', Bool.true_and, Bool.and_eq_true]
    exact ⟨hbelow, hsafe⟩
  simp only [GraphSource.casesAt?, hcs, happ', ite_true]
  rfl

/-- **An entry and its graph source give the same cases at every use**, where its goal has no
node: the source finds every constraint of the goal in the using context's expansion, as the entry
does (`Constraint.foundInCtx`), the guard decides both, and the renaming is the same. -/
theorem SourceEntry.casesAt?_toGraphSource_eq {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {e : SourceEntry Sig} (hgoal : ∀ c ∈ e.goal, c.isNode = false)
    (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) :
    e.toGraphSource.casesAt? registry next ctx u = e.casesAt? registry next ctx u := by
  have hgoalAt : e.toGraphSource.goalAt registry ctx u = e.goalAt registry ctx u := by
    simp only [GraphSource.goalAt, SourceEntry.goalAt, SourceEntry.toGraphSource,
      GraphSource.normalMetas, SourceEntry.normalMetas]
    refine Bool.eq_iff_iff.mpr ⟨fun h => List.all_eq_true.mpr fun c hc => ?_,
      fun h => List.all_eq_true.mpr fun c hc => ?_⟩ <;>
    · have hc' := List.all_eq_true.mp h c hc
      have hn : (c.rename u.termOf u.slotOf).isNode = false := by
        have := hgoal c hc
        cases c <;> simp_all [Constraint.rename, Constraint.isNode]
      simp only [Constraint.foundInCtx, hn] at hc' ⊢
      exact hc'
  have happ : e.toGraphSource.appliesAt registry next ctx u e.cases =
      (e.goalAt registry ctx u && e.useBelow next u && e.casesSafe registry.theory next u) := by
    simp only [GraphSource.appliesAt, hgoalAt]
    rfl
  have hcs : e.toGraphSource.cases u ctx = if e.guard u.termOf ctx then some e.cases else none :=
    rfl
  unfold GraphSource.casesAt? SourceEntry.casesAt?
  rw [hcs]
  by_cases hg : e.guard u.termOf ctx = true
  · simp only [hg, ↓reduceIte]
    rw [happ]
    simp only [SourceEntry.appliesAt, hg, Bool.and_true]
    rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, SourceEntry.appliesAt, Bool.and_false]

/-- An entry's goal action is its graph source's. -/
theorem SourceEntry.useAtAction?_toGraphSource (e : SourceEntry Sig) (A : GActionPattern Sig)
    (s : TimeMetaId) : e.toGraphSource.useAtAction? A s = e.useAt? A s := by
  have h : e.toGraphSource.goalAction? = e.goalAction? := by
    rcases e with ⟨goal, plan, leaves, guard, seeds⟩
    simp only [GraphSource.goalAction?, SourceEntry.goalAction?, SourceEntry.toGraphSource]
    split <;> split <;> simp_all
  unfold GraphSource.useAtAction? SourceEntry.useAt?
  rw [h]
  cases e.goalAction? with
  | none => rfl
  | some p => rfl

/-- The first entry of a list that gives cases at an action goal, as graph sources and as
entries, where no entry's goal has a node. -/
theorem findSome?_toGraphSource {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} {A : GActionPattern Sig} :
    ∀ (table : List (SourceEntry Sig)), (∀ e ∈ table, ∀ c ∈ e.goal, c.isNode = false) →
      table.findSome? (fun e => (e.toGraphSource.useAtAction? A s).bind
          (e.toGraphSource.casesAt? registry next ctx)) =
        table.findSome? fun e => (e.useAt? A s).bind (e.casesAt? registry next ctx)
  | [], _ => rfl
  | e :: rest, hgoal => by
      simp only [List.findSome?_cons, SourceEntry.useAtAction?_toGraphSource]
      have ih := findSome?_toGraphSource (registry := registry) (next := next) (ctx := ctx)
        (s := s) (A := A) rest fun x hx => hgoal x (List.mem_cons_of_mem _ hx)
      simp only [SourceEntry.useAtAction?_toGraphSource] at ih
      cases e.useAt? A s with
      | none => simpa using ih
      | some u =>
          simp only [Option.bind_some, SourceEntry.casesAt?_toGraphSource_eq (registry := registry)
            (hgoal e List.mem_cons_self)]
          cases e.casesAt? registry next ctx u with
          | some _ => rfl
          | none => simpa using ih

/-- **The cases of a table's graph sources at an action goal are the table's**, where no entry's
goal has a node (`SourceEntry.graphSources`, `tableSolveActionCases?`): each entry gives, as a
graph source, the cases it gives (`SourceEntry.casesAt?_toGraphSource_eq`) at the same use, and
the first that applies is the same.  So a table reaches the search as graph sources with the
cases it gave on the table path. -/
theorem graphActionCases?_graphSources {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {table : List (SourceEntry Sig)}
    (hgoal : ∀ e ∈ table, ∀ c ∈ e.goal, c.isNode = false) (next : Supply) (ctx : Ctx Sig)
    (s : TimeMetaId) (A : GActionPattern Sig) :
    graphActionCases? registry (SourceEntry.graphSources table) next ctx s A =
      tableSolveActionCases? registry table next ctx s A := by
  cases table with
  | nil => rfl
  | cons e rest =>
      simp only [graphActionCases?, tableSolveActionCases?, SourceEntry.graphSources,
        List.map_cons, tableCasesAt?]
      split
      · show List.findSome? _ ((e :: rest).map fun e => e.toGraphSource) = _
        rw [List.findSome?_map]
        simpa [Function.comp_def] using findSome?_toGraphSource (registry := registry) (next := next)
          (ctx := ctx) (s := s) (A := A) (e :: rest) hgoal
      · rfl

/-- **A table whose entries are certified graph sources covers its goals** (`TableCoversOn`, the
table's certificate the checker takes): where the table gives cases for an action goal, an entry
gave them, which gives them as a graph source (`SourceEntry.casesAt?_toGraphSource`), and its
certificate as one covers them (`GraphSource.ExtendsOn.covers`). -/
theorem TableCoversOn.of_graphExtendsOn {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} {table : List (SourceEntry Sig)}
    (h : ∀ e ∈ table, e.toGraphSource.ExtendsOn registry NR) : TableCoversOn registry NR table := by
  intro _ hv hn _ hπ _ _ hnext _ _ _ happ _ _ henv
  obtain ⟨e, he, hcases⟩ := List.exists_of_findSome?_eq_some happ
  obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp hcases
  exact (@h e he).covers hv hn hπ hnext (SourceEntry.casesAt?_toGraphSource hu) henv

/-! ## A table's certificate, as the checker takes it -/

/-- **A table whose entries are certified covers its goals** (`TableCoversOn`), over the traces
the criteria keep: the certificate the checker's soundness takes of the table it reads
(`checkLeafPlan_sound_table`).  The entries are certified with sources `refs` and the criteria's
own data, which has no table, so no entry's plan reads one.  Each entry is a certified graph
source (`SourceEntry.graphExtendsOn`), and a table of those covers its goals
(`TableCoversOn.of_graphExtendsOn`). -/
theorem SourceEntry.tableCoversOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] {table : List (SourceEntry Sig)}
    (htable : ∀ e ∈ table, e.CheckedOn registry R.checkerData R.NonRedundant) :
    TableCoversOn registry R.NonRedundant table :=
  TableCoversOn.of_graphExtendsOn fun e he =>
    SourceEntry.graphExtendsOn registry R (htable e he)

/-- **A table whose entries are certified over every trace covers its goals on every valid
trace**: `SourceEntry.tableCoversOn` at the data of no criteria, the certificate the checker
over every trace takes (`checkLeafPlan_sound_all_table`). -/
theorem SourceEntry.tableCoversOn_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)}
    (htable : ∀ e ∈ table, e.CheckedOn registry
      (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True) :
    TableCoversOn registry (fun _ => True) table :=
  SourceEntry.tableCoversOn registry RedundancyCriteria.none htable

/-- **The certificate of a source table over every trace** (`TableCoversOn` for the predicate
that keeps every trace), as an instance a tactic finds (`DefaultSourceTable`), as
`CertifiedGraphSources` is the certificate of graph sources.  A model registers it with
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
