module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
public import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
public import Tamalean.Core.Proof.Leaves.Lemmas
public import Tamalean.Core.Proof.Constraints.ClashCloserSound
public import Tamalean.Core.Proof.Constraints.OpenEqualitySound
public import Tamalean.Core.Proof.Constraints.AtomDistinctSound
public import Tamalean.Core.Proof.Constraints.FreshTwiceSound
public import Tamalean.Core.Proof.Constraints.SortedClashSound
public import Tamalean.Core.Proof.Constraints.TimeGuardSound
public import Tamalean.Core.Proof.Constraints.SlotClassesSound
public import Tamalean.Core.Proof.Constraints.OccursCheckSound
public import Tamalean.Core.Proof.Checker.SyntacticCloserSound
public import Tamalean.Core.Normalized.NodeSound
public import Tamalean.Core.Search.SeedSound

/-!
# The plan checker: the proofs

A named reflected closer is sound on the valid traces the criteria keep
(`NamedCloser.check_sound`), by the soundness theorem of the search's test it is named for: the
syntactic closer on the context's expansion and its nodes (`checkCloserF_sourceView_sound`); a
comparison modulo the theory, a clash of sorts or heads, a test on time points, the occurs check
and a sort condition no term meets on the context's expansion, which a realized context realizes
(`CtxRealized.expand`), by `clashEquation_sound`, `openContra_sound`, `atomDistinctClash_sound`,
`sortedClash_sound`, `timeGuardClash_sound`, `orderClash_sound`, `cyclicOrder_sound`,
`slotEqClash_sound`, `adjacentClash_sound`, `occursClash_sound`, `sortConflict_sound` and
`irreducibleHead_sound`; a step that takes one fresh name twice on the context, by
`freshTwiceClash_sound`; a forbidden pattern on the context, by its own certificate.  A leaf
gives its closer the constraints at the positions its hint names (`Ctx.atPositions`), which are
constraints of the leaf, so a realization of the leaf realizes them (`CtxRealized.atPositions`);
so does a step tactic that closes a case by a closer (`NamedCloser.closes`).
A reduction is checked as over non-redundant traces, with graph sources first
(`checkReductionFromG_sound`).  So `checkLeafPlan` is sound: if it accepts a plan in a context and
every obligation it returns is contradictory on a valid trace the criteria keep, so is the
context (`checkLeafPlan_sound`).  With the data of no criteria the same holds on every valid trace,
for sources certified over every trace (`checkLeafPlan_sound_all`).  A step tactic applies one
reduction and keeps every case (`checkReductionR_step`).  The obligations are where Lean's own
automation works (`Leaf.closeLeaf`).

A plan run on a goal, with leaves left to Lean's context, is also a **checked partial plan**,
whose leaves are the cases of the goal.  In the form that **extends the valuation**
(`Extending.lean`): on a valid trace the criteria keep, from valuations under which the root
holds, with a provider assignment of the trace, valuations under which one of the leaves holds,
with the same provider assignment, that agree with them below the root's ceilings
(`checkLeafPlan_extends`); over every trace with the data of no criteria
(`checkLeafPlan_extends_all`).  Each reduction has a case in that form, with a supply at least
its context's (`checkReductionFromG_caseExtends`), so the agreements compose along the plan
(`checkLeafPlanFrom_extends`).

**The supply.**  The checker carries the supply of new names down the plan (`checkLeafPlanFrom`),
from the root's ceilings (`checkLeafPlan`).  Both inductions are over `checkLeafPlanFrom`, with
the invariant that the supply bounds the context (`Supply.Bounds`): the root's ceilings bound the
root, and a reduction gives each case a supply that bounds it.  A supply only grows, so a name
stays taken when its last occurrence leaves a context: the case of `solveFor` drops the equation
it solves, and with it a metavariable that may occur nowhere else, and a reduction after it takes
its new metavariables above that one all the same.  So the extending form holds of every plan.

`checkLeafPlan_sound` is not a corollary of that theorem, and keeps its induction
(`checkLeafPlanFrom_sound`): the extending form asks more of the graph sources, that they are
certified in it (`GraphSource.ExtendsOn`).

**A source table and graph sources.**  The induction is over plans checked with the criteria's
data, a source table (`CriteriaData.withTable`), which `solveAction` reads before the rules, and
graph sources (`CriteriaData.withGraphSources`), which `solveAction` and `solvePremise` read
before the table and the rules: it takes the table's certificate, that the table covers its goals
on the traces the criteria keep (`TableCoversOn`), and each graph source's
(`GraphSource.ExtendsOn`).  A plan that uses graph sources is proved by
`checkLeafPlan_sound_graph`, over every trace by `checkLeafPlan_sound_all_graph`; one that uses a
table and no graph source by `checkLeafPlan_sound_table` (`checkLeafPlan_sound_all_table`);
`checkLeafPlan_sound` is the theorem with the criteria's own data, which has neither.

The module imports the leaf tactics' lemma set (`Leaves/Lemmas.lean`): a file that can state a
proof by `checkLeafPlan_sound` has what the tactics close its obligations with.  The code it is
about is in `LeafPlanChecker.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A named reflected closer is sound** on the valid traces the criteria keep: the search's
tests read on the context's expansion, which a context realized on a valid trace realizes, the
syntactic closer on the expansion and the nodes, and a step that takes one fresh name twice, read
on the context, on every valid trace; a forbidden pattern, read on the context, on the traces the
criteria that forbid it keep. -/
theorem _root_.Tamalean.Core.Refutation.NamedCloser.check_sound {registry : GRuleRegistry Sig}
    [RegistryEvidence registry]
    {R : RedundancyCriteria registry} [ReductionEvidence R] {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {ctx : Ctx Sig} {c : NamedCloser}
    (h : c.check registry R.checkerData ctx = true) (hreal : CtxRealized registry dt ctx) :
    False := by
  cases c with
  | syntactic => exact checkCloserF_sourceView_sound registry ctx h hreal
  | clashEquation =>
      exact clashEquation_sound registry ctx.expand h (CtxRealized.expand hreal)
  | openContra => exact openContra_sound registry ctx.expand h (CtxRealized.expand hreal)
  | sortedClash => exact sortedClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | atomDistinct =>
      exact atomDistinctClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | timeGuard => exact timeGuardClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | order => exact orderClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | cyclic => exact cyclicOrder_sound registry ctx.expand h (CtxRealized.expand hreal)
  | slotEq => exact slotEqClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | adjacent => exact adjacentClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | occurs => exact occursClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | sortConflict => exact sortConflict_sound registry ctx.expand h (CtxRealized.expand hreal)
  | freshTwice =>
      obtain ⟨tv, iv, π, _, henv⟩ := hreal
      exact freshTwiceClash_sound registry hv.1 hv.2 h henv
  | pattern k =>
      simp only [NamedCloser.check] at h
      split at h
      · rename_i p hp
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hp)
        exact q.sound hv hn ctx h hreal
      · exact absurd h (by simp)
  | irreducibleHead =>
      exact irreducibleHead_sound registry ctx.expand h (CtxRealized.expand hreal)

/-- Every constraint at a position of `ctx` is a constraint of `ctx`. -/
theorem Ctx.mem_of_mem_atPositions {ctx : Ctx Sig} {keep : List Nat} {c : Constraint Sig}
    (h : c ∈ ctx.atPositions keep) : c ∈ ctx := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

/-- **A closer on some of a leaf's constraints**: a realization of a context realizes its
constraints at any positions, so a closer that holds of them closes the context
(`checkLeafPlanFrom_sound`, at a leaf hinted to a reflected closer). -/
theorem CtxRealized.atPositions {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (keep : List Nat) :
    CtxRealized registry dt ctx → CtxRealized registry dt (ctx.atPositions keep) :=
  fun ⟨tv, iv, π, hπ, hc⟩ => ⟨tv, iv, π, hπ, fun _ h => hc _ (Ctx.mem_of_mem_atPositions h)⟩

/-- **A named closer on some of a context's constraints closes the context** on a valid trace the
criteria keep: what a step tactic proves a case the search judges closed by, from the kernel's
evaluation of the closer on the constraints at the positions the search names. -/
theorem _root_.Tamalean.Core.Refutation.NamedCloser.closes {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {R : RedundancyCriteria registry} [ReductionEvidence R]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (c : NamedCloser) (keep : List Nat) (ctx : Ctx Sig)
    (h : c.check registry R.checkerData (ctx.atPositions keep) = true) :
    CtxRealized registry dt ctx → False :=
  fun hreal => NamedCloser.check_sound hv hn h (CtxRealized.atPositions keep hreal)

/-- A named closer reads no source table. -/
theorem _root_.Tamalean.Core.Refutation.NamedCloser.check_withTable
    {registry : GRuleRegistry Sig} [RegistryEvidence registry] {D : CriteriaData Sig}
    {T : List (SourceEntry Sig)}
    {ctx : Ctx Sig} (c : NamedCloser) :
    c.check registry (D.withTable T) ctx = c.check registry D ctx := by
  cases c <;> rfl

/-- A named closer reads no graph source. -/
theorem _root_.Tamalean.Core.Refutation.NamedCloser.check_withGraphSources
    {registry : GRuleRegistry Sig} [RegistryEvidence registry] {D : CriteriaData Sig}
    {S : List (GraphSource Sig)} {ctx : Ctx Sig} (c : NamedCloser) :
    c.check registry (D.withGraphSources S) ctx = c.check registry D ctx := by
  cases c <;> rfl

section SoundGraph

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
  (T : List (SourceEntry Sig)) (htable : TableCoversOn registry R.NonRedundant T)
  (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)

include htable hsources

-- the companion theorem uses `htable` and `hsources` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **The checker of plans with explicit, hinted leaves is sound from a supply** that bounds the
context, over non-redundant traces, for sources certified over the traces the criteria keep, a
source table that covers its goals there and graph sources certified there: if
`checkLeafPlanFrom` accepts a plan in a context, with the obligations `leaves`, and no valuation
realizes an obligation on a valid trace the criteria keep, then none realizes the context.  Each
case of a reduction is bounded by its supply (`checkReductionFromG_sound`), so the new names of
the reductions below it are new to it. -/
theorem checkLeafPlanFrom_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkLeafPlanFrom registry ((R.checkerData.withTable T).withGraphSources S) next ctx
        plan = some leaves →
      next.Bounds ctx →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      CtxRealized registry dt ctx → False
  | .leaf .lean, _, ctx, leaves, hchk, _, hleaves, hreal => by
      simp only [checkLeafPlanFrom, Option.some.injEq] at hchk
      subst hchk
      exact hleaves ctx (List.mem_singleton.mpr rfl) hreal
  | .leaf (.closer c keep), _, ctx, leaves, hchk, _, _, hreal => by
      simp only [checkLeafPlanFrom] at hchk
      split at hchk
      · rename_i hc
        exact NamedCloser.check_sound hv hn
          (by rwa [NamedCloser.check_withGraphSources, NamedCloser.check_withTable] at hc)
          (CtxRealized.atPositions keep hreal)
      · exact absurd hchk (by simp)
  | .reduce r plans, next, ctx, leaves, hchk, hnext, hleaves, hreal => by
      simp only [checkLeafPlanFrom] at hchk
      cases hred : checkReductionFromG registry
          ((R.checkerData.withTable T).withGraphSources S) next ctx r with
      | none => rw [hred] at hchk; exact absurd hchk (by simp)
      | some cases =>
          rw [hred] at hchk
          exact checkLeafPlanListFrom_sound hv hn cases plans leaves hchk hleaves
            (checkReductionFromG_sound registry R T htable S hsources hv hn hnext hred
              hreal)
/-- Companion induction for `checkLeafPlanFrom_sound`: the obligations of the realized case,
which its supply bounds, are among the collected ones. -/
theorem checkLeafPlanListFrom_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (cases : List (Supply × Ctx Sig)) (plans : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      checkLeafPlanListFrom registry ((R.checkerData.withTable T).withGraphSources S) cases
        plans = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      (∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2) → False
  | c₀ :: rest, plan :: plans, leaves, hchk, hleaves, hex => by
      simp only [checkLeafPlanListFrom] at hchk
      cases h₁ : checkLeafPlanFrom registry ((R.checkerData.withTable T).withGraphSources S)
          c₀.1 c₀.2 plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkLeafPlanListFrom registry
            ((R.checkerData.withTable T).withGraphSources S) rest plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          obtain ⟨c, hmem, hbounds, hreal'⟩ := hex
          rcases List.mem_cons.mp hmem with h | h
          · exact checkLeafPlanFrom_sound hv hn plan c₀.1 c₀.2 l₁ h₁ (h ▸ hbounds)
              (fun l hl => hleaves l (List.mem_append.mpr (.inl hl))) (h ▸ hreal')
          · exact checkLeafPlanListFrom_sound hv hn rest plans l₂ h₂
              (fun l hl => hleaves l (List.mem_append.mpr (.inr hl))) ⟨c, h, hbounds, hreal'⟩
  | [], [], _, _, _, hex => by
      obtain ⟨_, hmem, _⟩ := hex
      exact absurd hmem (by simp)
  | [], _ :: _, _, hchk, _, _ => by simp [checkLeafPlanListFrom] at hchk
  | _ :: _, [], _, hchk, _, _ => by simp [checkLeafPlanListFrom] at hchk
end

/-- **The checker of plans with explicit, hinted leaves is sound with graph sources** over
non-redundant traces, for sources certified over the traces the criteria keep, a table that
covers its goals there (`TableCoversOn`) and graph sources each certified there
(`GraphSource.ExtendsOn`, which a table entry's certificate gives of it,
`SourceEntry.graphExtendsOn`): if `checkLeafPlan` with the criteria's data, the table and the
graph sources accepts a plan in a context, with the obligations `leaves`, and no valuation
realizes an obligation on a valid trace the criteria keep, then none realizes the context. -/
theorem checkLeafPlan_sound_graph {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (plan : LeafPlan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry ((R.checkerData.withTable T).withGraphSources S) ctx plan =
      some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlanFrom_sound registry R T htable S hsources hv hn plan (Supply.ofCtx ctx)
    ctx leaves hchk (Supply.ofCtx_bounds ctx) hleaves

/-- **One reduction with graph sources, every case** (the step tactics, where the registry has a
source table or graph sources): if the reduction applies to a context realized on a valid trace
the criteria keep, with the criteria's data, the table and the graph sources, and no case is
realized, neither is the context. -/
theorem checkReductionG_step {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionG registry ((R.checkerData.withTable T).withGraphSources S) ctx r =
      some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False := fun hreal =>
  let ⟨_, hred, hctxs⟩ := Option.map_eq_some_iff.mp hred
  let ⟨ctx', hmem, hreal'⟩ := realized_caseCtxs hctxs
    ((checkReductionFromG_sound registry R T htable S hsources hv hn
      (Supply.ofCtx_bounds ctx) hred hreal).imp fun _ h => ⟨h.1, h.2.2⟩)
  hcases ctx' hmem hreal'

end SoundGraph

section Sound

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
  (T : List (SourceEntry Sig)) (htable : TableCoversOn registry R.NonRedundant T)

include htable

/-- **The checker of plans with explicit, hinted leaves is sound with a source table** over
non-redundant traces, for sources certified over the traces the criteria keep and a table that
covers its goals there (`TableCoversOn`, which a table whose entries are certified does,
`SourceEntry.tableCoversOn`): if `checkLeafPlan` with the criteria's data and the table accepts a
plan in a context, with the obligations `leaves`, and no valuation realizes an obligation on a
valid trace the criteria keep, then none realizes the context.  The data has no graph source
(`checkLeafPlan_sound_graph` with none). -/
theorem checkLeafPlan_sound_table {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (plan : LeafPlan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry (R.checkerData.withTable T) ctx plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlan_sound_graph registry R T htable [] (fun _ h => nomatch h) hv hn plan
    ctx leaves hchk hleaves

end Sound

section Sound

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]

/-- **The checker of plans with explicit, hinted leaves is sound** over non-redundant traces, for
sources certified over the traces the criteria keep: if `checkLeafPlan` accepts a plan in a
context, with the obligations `leaves`, and no valuation realizes an obligation on a valid trace
the criteria keep, then none realizes the context.  The plan is checked from the context's
ceilings, which bound it (`checkLeafPlanFrom_sound`), with the criteria's data, which has no
source table (`checkLeafPlan_sound_table` with the empty one). -/
theorem checkLeafPlan_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (plan : LeafPlan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry R.checkerData ctx plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlan_sound_table registry R [] TableCoversOn.nil hv hn plan ctx leaves hchk
    hleaves

/-- **One reduction, every case** (the step tactics): if the reduction applies to a context realized
on a valid trace the criteria keep, and no case is realized, neither is the context. -/
theorem checkReductionR_step {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionR registry R.checkerData ctx r = some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False := fun hreal =>
  let ⟨ctx', hmem, hreal'⟩ :=
    checkReductionR_sound registry R hv hn ctx r ctxs hred hreal
  hcases ctx' hmem hreal'

end Sound

/-- **The checker over every trace**: with the data of no criteria (`RedundancyCriteria.none`,
which keeps every trace), for sources certified over every trace, `checkLeafPlan` is sound on
every valid trace.  `certify_all_traces` proves its lemmas so. -/
theorem checkLeafPlan_sound_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (plan : LeafPlan Sig) (ctx : Ctx Sig)
    (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry (RedundancyCriteria.none (registry := registry)).checkerData
      ctx plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlan_sound registry RedundancyCriteria.none
    hv trivial plan ctx leaves hchk
    hleaves

/-- **The checker over every trace with a source table**: `checkLeafPlan_sound_all`, with the
data of no criteria and a table that covers its goals on every valid trace (`TableCoversOn` for
the predicate that keeps every trace, which a table whose entries are certified over every trace
does, `SourceEntry.tableCoversOn_all`).  A table certified only over the traces some criteria
keep is not one. -/
theorem checkLeafPlan_sound_all_table (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (T : List (SourceEntry Sig)) (htable : TableCoversOn registry (fun _ => True) T)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (plan : LeafPlan Sig) (ctx : Ctx Sig)
    (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry
      ((RedundancyCriteria.none (registry := registry)).checkerData.withTable T) ctx plan =
        some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlan_sound_table registry RedundancyCriteria.none
    T htable hv trivial plan ctx leaves
    hchk hleaves

/-- **The checker over every trace with graph sources**: `checkLeafPlan_sound_graph`, with the data
of no criteria, a table that covers its goals on every valid trace, and graph sources each
certified over every trace (`GraphSource.ExtendsOn` for the predicate that keeps every trace,
which a table entry certified over every trace gives of it, `SourceEntry.graphExtendsOn_all`). -/
theorem checkLeafPlan_sound_all_graph (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (T : List (SourceEntry Sig)) (htable : TableCoversOn registry (fun _ => True) T)
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (plan : LeafPlan Sig) (ctx : Ctx Sig)
    (leaves : List (Ctx Sig))
    (hchk : checkLeafPlan registry
      (((RedundancyCriteria.none (registry := registry)).checkerData.withTable T).withGraphSources
        S) ctx plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkLeafPlan_sound_graph registry RedundancyCriteria.none
    T htable S hsources hv trivial plan
    ctx leaves hchk hleaves

/-! ## The plan checker in the extending form -/

variable {π : Nat → Nat → Option (Nat × Nat)}

section Extends

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]

-- the companion theorem uses `ReductionEvidenceSound R` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **A checked partial plan has a leaf in the extending form**: if `checkLeafPlanFrom` accepts a
plan in a context that its supply bounds, with the leaves `leaves`, then on a valid trace the
criteria keep, from valuations under which the context holds with a provider assignment of the
trace, one of the leaves holds under valuations that agree with them below the context's supply.
A case of a reduction has a supply at least its context's (`checkReductionFromR_caseExtends`),
and a supply only grows, so the agreements compose down the plan, whatever a reduction drops
from its context. -/
theorem checkLeafPlanFrom_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) :
    ∀ (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkLeafPlanFrom registry R.checkerData next ctx plan = some leaves →
      next.Bounds ctx →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ctx, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
          ∀ x ∈ leaf, x.holds registry dt tv' iv' π
  | .leaf .lean, _, ctx, leaves, hchk, _, tv, iv, henv => by
      simp only [checkLeafPlanFrom, Option.some.injEq] at hchk
      subst hchk
      exact ⟨ctx, List.mem_singleton_self _, tv, iv, fun _ _ => rfl, fun _ _ => rfl, henv⟩
  | .leaf (.closer c keep), _, ctx, leaves, hchk, _, tv, iv, henv => by
      simp only [checkLeafPlanFrom] at hchk
      split at hchk
      · rename_i hc
        exact (NamedCloser.check_sound hv hn hc
          (CtxRealized.atPositions keep ⟨tv, iv, π, hπ, henv⟩)).elim
      · exact absurd hchk (by simp)
  | .reduce r plans, next, ctx, leaves, hchk, hnext, tv, iv, henv => by
      simp only [checkLeafPlanFrom] at hchk
      cases hred : checkReductionFromG registry R.checkerData next ctx r with
      | none => rw [hred] at hchk; exact absurd hchk (by simp)
      | some cases =>
          rw [hred] at hchk
          obtain ⟨c, hmem, hT, hS, hbounds, tv₁, iv₁, htv, hiv, henv'⟩ :=
            checkReductionFromG_caseExtends registry R [] TableCoversOn.nil []
              (fun _ h => nomatch h) hv hn hπ hnext hred henv
          obtain ⟨leaf, hleaf, tv', iv', htv', hiv', h⟩ :=
            checkLeafPlanListFrom_extends hv hn hπ cases plans leaves hchk c hmem hbounds henv'
          exact ⟨leaf, hleaf, tv', iv',
            fun m hm => (htv' m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
            fun x hx => (hiv' x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), h⟩
/-- Companion of `checkLeafPlanFrom_extends`: a case that holds, and that its supply bounds, has
a leaf among the collected ones. -/
theorem checkLeafPlanListFrom_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) :
    ∀ (cases : List (Supply × Ctx Sig)) (plans : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      checkLeafPlanListFrom registry R.checkerData cases plans = some leaves →
      ∀ c ∈ cases, c.1.Bounds c.2 → ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ c.2, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < c.1.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < c.1.slot → iv' x = iv x) ∧
          ∀ x ∈ leaf, x.holds registry dt tv' iv' π
  | c₀ :: rest, plan :: plans, leaves, hchk, c, hmem, hbounds, tv, iv, henv => by
      simp only [checkLeafPlanListFrom] at hchk
      cases h₁ : checkLeafPlanFrom registry R.checkerData c₀.1 c₀.2 plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkLeafPlanListFrom registry R.checkerData rest plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          rcases List.mem_cons.mp hmem with rfl | hmem
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkLeafPlanFrom_extends hv hn hπ plan c.1 c.2 l₁ h₁ hbounds henv
            exact ⟨leaf, List.mem_append_left _ hleaf, h⟩
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkLeafPlanListFrom_extends hv hn hπ rest plans l₂ h₂ c hmem hbounds henv
            exact ⟨leaf, List.mem_append_right _ hleaf, h⟩
  | [], [], _, _, _, hmem, _, _, _, _ => by simp at hmem
  | [], _ :: _, _, hchk, _, _, _, _, _, _ => by simp [checkLeafPlanListFrom] at hchk
  | _ :: _, [], _, hchk, _, _, _, _, _, _ => by simp [checkLeafPlanListFrom] at hchk
end

/-- **The plan checker in the extending form**: if `checkLeafPlan` accepts a plan in a context,
with the leaves `leaves`, then on a valid trace the criteria keep, valuations under which the
context holds, with a provider assignment of the trace, extend to valuations under which one of
the leaves holds, with the same provider assignment; the two agree below the context's ceilings,
the supply the plan is checked from (`checkLeafPlanFrom_extends`). -/
theorem checkLeafPlan_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {plan : LeafPlan Sig} {ctx : Ctx Sig}
    {leaves : List (Ctx Sig)}
    (hchk : checkLeafPlan registry R.checkerData ctx plan = some leaves)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ leaf ∈ leaves, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ leaf, x.holds registry dt tv' iv' π :=
  checkLeafPlanFrom_extends registry R hv hn hπ plan (Supply.ofCtx ctx) ctx leaves
    hchk (Supply.ofCtx_bounds ctx) henv

end Extends

/-- **The plan checker over every trace in the extending form**: with the data of no criteria,
for sources certified over every trace, in the extending form over every trace too,
`checkLeafPlan_extends` on every valid trace. -/
theorem checkLeafPlan_extends_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hπ : Providers dt π)
    {plan : LeafPlan Sig} {ctx : Ctx Sig} {leaves : List (Ctx Sig)}
    (hchk : checkLeafPlan registry
      (RedundancyCriteria.none (registry := registry)).checkerData ctx plan = some leaves)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ leaf ∈ leaves, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ leaf, x.holds registry dt tv' iv' π :=
  checkLeafPlan_extends registry RedundancyCriteria.none
    hv trivial hπ hchk henv

end Tamalean.Core.Refutation.Checker
