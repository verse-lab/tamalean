module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
public import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Proof.Leaves.Lemmas
import Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import Tamalean.Metatheory.Proof.Constraints.FreshTwiceSound
import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
import Tamalean.Metatheory.Proof.Constraints.OccursCheckSound
import Tamalean.Metatheory.Proof.Checker.SyntacticCloserSound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Search.SeedSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleClashSound
import Tamalean.Metatheory.Proof.Constraints.GroupConflictSound
import Tamalean.Metatheory.Proof.Constraints.LastSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound

/-!
# The plan checker: the proofs

A named reflected closer is sound on the valid traces the criteria keep
(`NamedCloser.check_sound`), by the soundness theorem of the search's test it is named for: the
syntactic closer on the context's expansion and its nodes (`checkCloserF_sourceView_sound`); a
comparison modulo the theory, a clash of sorts or heads, a test on time points, the occurs check
and a sort condition no term meets on the context's expansion, which a realized context realizes
(`CtxRealized.expand`), by `clashEquation_sound`, `openContra_sound`, `atomDistinctClash_sound`,
`sortedClash_sound`, `timeGuardClash_sound`, `orderClash_sound`, `cyclicOrder_sound`,
`slotEqClash_sound`, `adjacentClash_sound`, `occursClash_sound`, `sortConflict_sound`,
`irreducibleHead_sound`, `variantSortClash_sound`, and, from the laws of the carrier's tables and
groups, `irreducibleClash_sound`, `groupConflict_sound` and `atomConflict_sound`; a fresh name
taken twice on the context, by `freshTwiceClash_sound`; a step after the last position on the
context's expansion and its nodes, by `lastClash_sound`; a forbidden pattern on the
context, by its own certificate.  A leaf
gives its closer the constraints at the positions its hint names (`Ctx.atPositions`), which are
constraints of the leaf, so a realization of the leaf realizes them (`CtxRealized.atPositions`);
so does a step tactic that closes a case by a closer (`NamedCloser.closes`).
A reduction is checked as over non-redundant traces, with graph sources first, in the form
that **extends the valuation** (`Extending.lean`, `checkReductionFromG_caseExtendsOn`): on a valid
trace the criteria keep, from valuations under which the context holds, with a provider assignment
of the trace, valuations under which one of its cases holds, with the same provider assignment,
that agree with them below the context's supply.  The agreements compose down the plan, so a plan
the checker accepts has a leaf in that form (`checkTreeFrom_extends`), whatever the frame it is
checked with: a reduction run on a part of the context has a case that holds with the context's
other constraints (`holds_of_agree`), and a closer runs on constraints of the context.  So the
checker is sound (`checkTree_sound`): if it accepts a plan in a context and every obligation it
returns is contradictory on a valid trace the criteria keep, so is the context.  The graph
sources, `solveAction`'s and `solvePremise`'s first cases (a model's source table among them,
`SourceEntry.graphSources`), are certified over the traces some `NR` keeps
(`GraphSource.ExtendsOn`), and the trace is one `NR` keeps.  Over every trace the criteria are
`RedundancyCriteria.none`.  A step tactic applies one reduction and keeps every case
(`checkReductionR_step`).  The obligations are where Lean's own automation works
(`Leaf.closeLeaf`).

**The supply.**  The checker carries the supply of new names down the plan (`checkTreeFrom`),
from the root's ceilings (`checkLeafPlan`).  The induction keeps the invariant that the supply
bounds the context (`Supply.Bounds`): the root's ceilings bound the root, and a reduction gives
each case a supply that bounds it.  A supply only grows, so a name stays taken when its last
occurrence leaves a context: the case of `solveFor` drops the equation it solves, and with it a
metavariable that may occur nowhere else, and a reduction after it takes its new metavariables
above that one all the same.

The module imports the leaf tactics' lemma set (`Leaves/Lemmas.lean`): a file that can state a
proof by `checkTree_sound` has what the tactics close its obligations with.  The code it is
about is in `LeafPlanChecker.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A named reflected closer is sound** on the valid traces the criteria keep: the search's
tests read on the context's expansion, which a context realized on a valid trace realizes, the
syntactic closer on the expansion and the nodes, and a fresh name taken twice, read
on the context, on every valid trace; a forbidden pattern, read on the context, on the traces the
criteria that forbid it keep. -/
theorem _root_.Tamalean.Engine.Refutation.NamedCloser.check_sound {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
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
        rw [RedundancyCriteria.checkerData_patterns] at hp
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hp)
        exact q.sound hv hn ctx h hreal
      · exact absurd h (by simp)
  | irreducibleHead =>
      exact irreducibleHead_sound registry ctx.expand h (CtxRealized.expand hreal)
  | variantSort => exact variantSortClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | irreducible =>
      exact irreducibleClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | groupConflict =>
      exact groupConflict_sound registry ctx.expand h (CtxRealized.expand hreal)
  | atomConflict =>
      exact atomConflict_sound registry ctx.expand h (CtxRealized.expand hreal)
  | last =>
      obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
      exact lastClash_sound registry ctx.sourceView h ⟨tv, iv, π, hπ, Ctx.sourceView_holds henv⟩

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every constraint at a position of `ctx` is a constraint of `ctx`. -/
theorem Ctx.mem_of_mem_atPositions {ctx : Ctx Sig} {keep : List Nat} {c : Constraint Sig}
    (h : c ∈ ctx.atPositions keep) : c ∈ ctx := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A closer on some of a leaf's constraints**: a realization of a context realizes its
constraints at any positions, so a closer that holds of them closes the context
(`checkTreeFrom_extends`, at a leaf hinted to a reflected closer). -/
theorem CtxRealized.atPositions {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (keep : List Nat) :
    CtxRealized registry dt ctx → CtxRealized registry dt (ctx.atPositions keep) :=
  fun ⟨tv, iv, π, hπ, hc⟩ => ⟨tv, iv, π, hπ, fun _ h => hc _ (Ctx.mem_of_mem_atPositions h)⟩

/-- **A named closer on some of a context's constraints closes the context** on a valid trace the
criteria keep: what a step tactic proves a case the search judges closed by, from the kernel's
evaluation of the closer on the constraints at the positions the search names. -/
theorem _root_.Tamalean.Engine.Refutation.NamedCloser.closes {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [RegistryEvidence registry] {R : RedundancyCriteria registry} [ReductionEvidence R]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (c : NamedCloser) (keep : List Nat) (ctx : Ctx Sig)
    (h : c.check registry R.checkerData (ctx.atPositions keep) = true) :
    CtxRealized registry dt ctx → False :=
  fun hreal => NamedCloser.check_sound hv hn h (CtxRealized.atPositions keep hreal)

/-- **A closer that is sound on every trace** (`NamedCloser.anyTrace`), on some of a context's
constraints, closes the context on every trace, with any data: what `rclose` proves a leaf stated
without the trace's hypotheses by.  Each case is the closer's soundness theorem, as in
`NamedCloser.check_sound`. -/
theorem _root_.Tamalean.Engine.Refutation.NamedCloser.closes_anyTrace
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig}
    {dt : GDetailedTrace Sig} (c : NamedCloser) (hc : c.anyTrace = true) (keep : List Nat)
    (ctx : Ctx Sig) (h : c.check registry D (ctx.atPositions keep) = true) :
    CtxRealized registry dt ctx → False := by
  intro hreal
  have hreal := CtxRealized.atPositions keep hreal
  generalize ctx.atPositions keep = ctx at h hreal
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
  | irreducibleHead =>
      exact irreducibleHead_sound registry ctx.expand h (CtxRealized.expand hreal)
  | variantSort => exact variantSortClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | irreducible =>
      exact irreducibleClash_sound registry ctx.expand h (CtxRealized.expand hreal)
  | groupConflict =>
      exact groupConflict_sound registry ctx.expand h (CtxRealized.expand hreal)
  | atomConflict =>
      exact atomConflict_sound registry ctx.expand h (CtxRealized.expand hreal)
  | last =>
      obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
      exact lastClash_sound registry ctx.sourceView h ⟨tv, iv, π, hπ, Ctx.sourceView_holds henv⟩
  | freshTwice | pattern _ => exact absurd hc Bool.false_ne_true

/-- A named closer reads no graph source. -/
theorem _root_.Tamalean.Engine.Refutation.NamedCloser.check_withGraphSources
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig}
    {S : List (GraphSource Sig)} {ctx : Ctx Sig} (c : NamedCloser) :
    c.check registry (D.withGraphSources S) ctx = c.check registry D ctx := by
  cases c <;> rfl

/-! ### What the plan checker does not read

The search's data carry two fields for the search alone: the order in which it takes its moves
(`CriteriaData.heuristic`, `certify … ranked_by h` or a model's `DefaultHeuristic`) and the
induction hypotheses of a step case (`CriteriaData.hypotheses`, `certify by_induction`).  The plan
checker reads neither: its verdict on a plan is the same with the data the search ran with and
with the criteria's data and graph sources alone. -/

/-- A named closer reads neither the search's heuristic nor the induction hypotheses. -/
theorem _root_.Tamalean.Engine.Refutation.NamedCloser.check_withSearch
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig}
    {h : Heuristic Sig} {H : List (NNFFormula Sig)} {ctx : Ctx Sig} (c : NamedCloser) :
    c.check registry ((D.withHeuristic h).withHypotheses H) ctx = c.check registry D ctx := by
  cases c <;> rfl

/-- A reduction of a plan reads neither the search's heuristic nor the induction hypotheses. -/
theorem checkReductionFromG_withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {h : Heuristic Sig} {H : List (NNFFormula Sig)} {next : Supply}
    {ctx : Ctx Sig} (r : Reduction Sig) :
    checkReductionFromG registry ((D.withHeuristic h).withHypotheses H) next ctx r =
      checkReductionFromG registry D next ctx r := by
  cases r <;> rfl

/-- **A plan the checker accepts at a reduction has its sub-plans accepted**: the check on a
reduction that marks a construction node (`LeafPlan.closesAll`) only rejects. -/
theorem LeafPlan.unguard {α : Type} {r : Reduction Sig} {ps : List (LeafPlan Sig)}
    {x : Option α} {y : α}
    (h : (if (r.marksConstruction && !LeafPlan.closesAllList ps) = true then none else x) =
      some y) : x = some y := by
  split at h
  · cases h
  · exact h

mutual
/-- **The plan checker reads neither the search's heuristic nor the induction hypotheses**, from
a supply, whatever the frame. -/
theorem checkTreeFrom_withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {h : Heuristic Sig}
    {H : List (NNFFormula Sig)} :
    ∀ (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig),
      checkTreeFrom registry ((D.withHeuristic h).withHypotheses H) next ctx f plan =
        checkTreeFrom registry D next ctx f plan
  | .lean, _, _, _ => rfl
  | .hint, plan, _, ctx => by
      cases plan with
      | reduce r ps => rfl
      | leaf h =>
          cases h with
          | lean => rfl
          | closer c keep => simp only [checkTreeFrom, NamedCloser.check_withSearch]
  | .close gaps perm, plan, _, ctx => by
      cases plan with
      | reduce r ps => rfl
      | leaf h =>
          cases h with
          | lean => rfl
          | closer c keep => simp only [checkTreeFrom, NamedCloser.check_withSearch]
  | .trim gaps f, plan, next, ctx => by
      simp only [checkTreeFrom]
      exact checkTreeFrom_withSearch f plan next _
  | .bump term slot f, plan, next, ctx => by
      simp only [checkTreeFrom]
      exact checkTreeFrom_withSearch f plan _ ctx
  | .whole fs, plan, next, ctx => by
      cases plan with
      | leaf h => cases h <;> rfl
      | reduce r ps =>
          simp only [checkTreeFrom, checkReductionFromG_withSearch]
          cases checkReductionFromG registry D next ctx r with
          | none => rfl
          | some cs => simp only [checkTreeListFrom_withSearch cs fs ps]
  | .reduce gaps perm whole fs, plan, next, ctx => by
      cases plan with
      | leaf h => cases h <;> rfl
      | reduce r ps =>
          simp only [checkTreeFrom, checkReductionFromG_withSearch]
          cases checkReductionFromG registry D next (ctx.reads gaps perm) r with
          | none => rfl
          | some cs => exact checkTreeListFrom_withSearch _ fs ps
/-- Companion of `checkTreeFrom_withSearch`. -/
theorem checkTreeListFrom_withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {h : Heuristic Sig}
    {H : List (NNFFormula Sig)} :
    ∀ (cases : List (Supply × Ctx Sig)) (fs : List Frame) (plans : List (LeafPlan Sig)),
      checkTreeListFrom registry ((D.withHeuristic h).withHypotheses H) cases fs plans =
        checkTreeListFrom registry D cases fs plans
  | [], [], [] => rfl
  | c :: cs, f :: fs, p :: ps => by
      simp only [checkTreeListFrom, checkTreeFrom_withSearch f p c.1 c.2,
        checkTreeListFrom_withSearch cs fs ps]
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
end

/-- **The plan checker reads neither the search's heuristic nor the induction hypotheses**: it
accepts a plan with the data the search ran with exactly where it accepts it with the data
without them. -/
theorem checkLeafPlan_withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {h : Heuristic Sig} {H : List (NNFFormula Sig)} (ctx : Ctx Sig)
    (plan : LeafPlan Sig) :
    checkLeafPlan registry ((D.withHeuristic h).withHypotheses H) ctx plan =
      checkLeafPlan registry D ctx plan :=
  checkTreeFrom_withSearch (Frame.ofPlan plan) plan _ ctx

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every constraint `Ctx.pick` gives is a constraint of the context. -/
theorem Ctx.mem_of_mem_pick : ∀ (gaps : List Nat) (ctx : Ctx Sig) {c : Constraint Sig},
    c ∈ Ctx.pick gaps ctx → c ∈ ctx
  | [], _, _, h => by simp [Ctx.pick] at h
  | g :: gs, ctx, c, h => by
      unfold Ctx.pick at h
      split at h
      · simp at h
      · rename_i x rest heq
        have hsub : ∀ y ∈ x :: rest, y ∈ ctx := fun y hy => List.mem_of_mem_drop (heq ▸ hy)
        rcases List.mem_cons.mp h with rfl | h
        · exact hsub _ List.mem_cons_self
        · exact hsub _ (List.mem_cons_of_mem _ (Ctx.mem_of_mem_pick gs rest h))

/-- Every constraint a node of a frame names is a constraint of the context. -/
theorem Ctx.mem_of_mem_reads {ctx : Ctx Sig} {gaps perm : List Nat} {c : Constraint Sig}
    (h : c ∈ ctx.reads gaps perm) : c ∈ ctx := by
  unfold Ctx.reads at h
  split at h
  · exact Ctx.mem_of_mem_pick gaps ctx h
  · exact Ctx.mem_of_mem_pick gaps ctx (Ctx.mem_of_mem_atPositions h)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A constraint of a framed case is one of the case or one of the context. -/
theorem mem_frameCase {whole : Bool} {n : Nat} {ctx c : Ctx Sig} {x : Constraint Sig}
    (h : x ∈ frameCase whole n ctx c) : x ∈ c ∨ x ∈ ctx := by
  unfold frameCase at h
  rcases List.mem_append.mp h with h | h
  · cases whole
    · exact .inl (List.mem_of_mem_take h)
    · exact .inl h
  · exact .inr h

/-! ## The plan checker in the extending form -/

variable {π : Nat → Nat → Option (Nat × Nat)}

section Extends

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
  (S : List (GraphSource Sig)) {NR : GDetailedTrace Sig → Prop}
  (hsources : ∀ g ∈ S, g.ExtendsOn registry NR)

include hsources

/-- **A closer the checker runs on constraints of a context that holds** does not close them, on a
valid trace the criteria keep. -/
theorem closer_holds {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {c : NamedCloser} {ctx part : Ctx Sig}
    (hpart : ∀ x ∈ part, x ∈ ctx)
    (hc : c.check registry (R.checkerData.withGraphSources S) part = true)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) : False :=
  NamedCloser.check_sound hv hn (by rwa [NamedCloser.check_withGraphSources] at hc)
    ⟨tv, iv, π, hπ, fun x hx => henv x (hpart x hx)⟩

-- the companion theorem uses `hsources` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **A checked plan has a leaf in the extending form**, whatever the frame: if `checkTreeFrom`
accepts a plan in a context that its supply bounds, with the leaves `leaves`, with the criteria's
data and graph sources certified over the traces `NR` keeps, then on a valid trace the criteria
keep that `NR` keeps, from valuations under which the context holds with a provider assignment of
the trace, one of the leaves holds under valuations that agree with them below the supply.  A
case of a reduction has a supply at least its context's (`checkReductionFromG_caseExtendsOn`), and
a supply only grows, so the agreements compose down the plan, whatever a reduction drops from its
context.  A reduction the frame runs on a part of the context has a case that holds with the
context's other constraints, which hold under valuations that agree below the supply
(`holds_of_agree`); a closer runs on constraints of the context; so the frame is never trusted. -/
theorem checkTreeFrom_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt) (hπ : Providers dt π) :
    ∀ (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkTreeFrom registry (R.checkerData.withGraphSources S) next ctx f plan = some leaves →
      next.Bounds ctx →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ctx, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
          ∀ x ∈ leaf, x.holds registry dt tv' iv' π
  | .lean, _, _, ctx, leaves, hchk, _, tv, iv, henv => by
      simp only [checkTreeFrom, Option.some.injEq] at hchk
      subst hchk
      exact ⟨ctx, List.mem_singleton_self _, tv, iv, fun _ _ => rfl, fun _ _ => rfl, henv⟩
  | .hint, plan, _, ctx, leaves, hchk, _, tv, iv, henv => by
      cases plan with
      | reduce r ps => simp [checkTreeFrom] at hchk
      | leaf h =>
          cases h with
          | lean => simp [checkTreeFrom] at hchk
          | closer c keep =>
              simp only [checkTreeFrom] at hchk
              split at hchk
              · exact (closer_holds registry R S hsources hv hn hπ
                  (fun _ h => Ctx.mem_of_mem_atPositions h) ‹_› henv).elim
              · exact absurd hchk (by simp)
  | .close gaps perm, plan, _, ctx, leaves, hchk, _, tv, iv, henv => by
      cases plan with
      | reduce r ps => simp [checkTreeFrom] at hchk
      | leaf h =>
          cases h with
          | lean => simp [checkTreeFrom] at hchk
          | closer c keep =>
              simp only [checkTreeFrom] at hchk
              split at hchk
              · exact (closer_holds registry R S hsources hv hn hπ
                  (fun _ h => Ctx.mem_of_mem_reads h) ‹_› henv).elim
              · exact absurd hchk (by simp)
  | .trim gaps f, plan, next, ctx, leaves, hchk, hnext, tv, iv, henv => by
      simp only [checkTreeFrom] at hchk
      exact checkTreeFrom_extends hv hn hnr hπ f plan next _ leaves hchk
        (hnext.of_subset fun _ h => Ctx.mem_of_mem_pick gaps ctx h)
        fun x hx => henv x (Ctx.mem_of_mem_pick gaps ctx hx)
  | .bump term slot f, plan, next, ctx, leaves, hchk, hnext, tv, iv, henv => by
      simp only [checkTreeFrom] at hchk
      obtain ⟨leaf, hleaf, tv', iv', htv, hiv, h⟩ := checkTreeFrom_extends hv hn hnr hπ f plan _
        ctx leaves hchk
        ⟨Nat.le_trans hnext.1 (Nat.le_max_left _ _), Nat.le_trans hnext.2 (Nat.le_max_left _ _)⟩
        henv
      exact ⟨leaf, hleaf, tv', iv',
        fun m hm => htv m (Nat.lt_of_lt_of_le hm (Nat.le_max_left _ _)),
        fun x hx => hiv x (Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)), h⟩
  | .whole fs, plan, next, ctx, leaves, hchk, hnext, tv, iv, henv => by
      cases plan with
      | leaf h => cases h <;> simp [checkTreeFrom] at hchk
      | reduce r ps =>
          simp only [checkTreeFrom] at hchk
          cases hred : checkReductionFromG registry (R.checkerData.withGraphSources S) next ctx
              r with
          | none => rw [hred] at hchk; exact absurd hchk (by simp)
          | some cases =>
              rw [hred] at hchk
              obtain ⟨c, hmem, hT, hS, hbounds, tv₁, iv₁, htv, hiv, henv'⟩ :=
                checkReductionFromG_caseExtendsOn registry R S hsources hv hn hnr hπ hnext hred
                  henv
              obtain ⟨leaf, hleaf, tv', iv', htv', hiv', h⟩ :=
                checkTreeListFrom_extends hv hn hnr hπ cases fs ps leaves
                  (LeafPlan.unguard hchk) c hmem hbounds henv'
              exact ⟨leaf, hleaf, tv', iv',
                fun m hm => (htv' m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
                fun x hx => (hiv' x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), h⟩
  | .reduce gaps perm whole fs, plan, next, ctx, leaves, hchk, hnext, tv, iv, henv => by
      cases plan with
      | leaf h => cases h <;> simp [checkTreeFrom] at hchk
      | reduce r ps =>
          simp only [checkTreeFrom] at hchk
          cases hred : checkReductionFromG registry (R.checkerData.withGraphSources S) next
              (ctx.reads gaps perm) r with
          | none => rw [hred] at hchk; exact absurd hchk (by simp)
          | some cases =>
              rw [hred] at hchk
              obtain ⟨c, hmem, hT, hS, hb, tv₁, iv₁, htv, hiv, hholds⟩ :=
                checkReductionFromG_caseExtendsOn registry R S hsources hv hn hnr hπ
                  (hnext.of_subset fun _ h => Ctx.mem_of_mem_reads h) hred
                  fun x hx => henv x (Ctx.mem_of_mem_reads hx)
              have hb' : c.1.Bounds (frameCase whole (readsLength gaps perm) ctx c.2) :=
                .of_lt (fun x hx m hm => by
                    rcases mem_frameCase hx with hx | hx
                    · exact hb.term_lt hx hm
                    · exact Nat.lt_of_lt_of_le (hnext.term_lt hx hm) hT)
                  (fun x hx s hs => by
                    rcases mem_frameCase hx with hx | hx
                    · exact hb.slot_lt hx hs
                    · exact Nat.lt_of_lt_of_le (hnext.slot_lt hx hs) hS)
              obtain ⟨leaf, hleaf, tv', iv', htv', hiv', h⟩ :=
                checkTreeListFrom_extends hv hn hnr hπ _ fs ps leaves hchk
                  (c.1, frameCase whole (readsLength gaps perm) ctx c.2)
                  (List.mem_map_of_mem hmem) hb' fun x hx => by
                    rcases mem_frameCase hx with hx | hx
                    · exact hholds x hx
                    · exact holds_of_agree hnext htv hiv hx (henv x hx)
              exact ⟨leaf, hleaf, tv', iv',
                fun m hm => (htv' m (Nat.lt_of_lt_of_le hm hT)).trans (htv m hm),
                fun x hx => (hiv' x (Nat.lt_of_lt_of_le hx hS)).trans (hiv x hx), h⟩
/-- Companion of `checkTreeFrom_extends`: a case that holds, and that its supply bounds, has a
leaf among the collected ones. -/
theorem checkTreeListFrom_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt) (hπ : Providers dt π) :
    ∀ (cases : List (Supply × Ctx Sig)) (fs : List Frame) (plans : List (LeafPlan Sig))
      (leaves : List (Ctx Sig)),
      checkTreeListFrom registry (R.checkerData.withGraphSources S) cases fs plans =
        some leaves →
      ∀ c ∈ cases, c.1.Bounds c.2 → ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ c.2, x.holds registry dt tv iv π) →
        ∃ leaf ∈ leaves, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < c.1.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < c.1.slot → iv' x = iv x) ∧
          ∀ x ∈ leaf, x.holds registry dt tv' iv' π
  | c₀ :: rest, f :: fs, plan :: plans, leaves, hchk, c, hmem, hbounds, tv, iv, henv => by
      simp only [checkTreeListFrom] at hchk
      cases h₁ : checkTreeFrom registry (R.checkerData.withGraphSources S) c₀.1 c₀.2 f plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkTreeListFrom registry (R.checkerData.withGraphSources S) rest fs plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          rcases List.mem_cons.mp hmem with rfl | hmem
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkTreeFrom_extends hv hn hnr hπ f plan c.1 c.2 l₁ h₁ hbounds henv
            exact ⟨leaf, List.mem_append_left _ hleaf, h⟩
          · obtain ⟨leaf, hleaf, h⟩ :=
              checkTreeListFrom_extends hv hn hnr hπ rest fs plans l₂ h₂ c hmem hbounds henv
            exact ⟨leaf, List.mem_append_right _ hleaf, h⟩
  | [], _, _, _, _, _, hmem, _, _, _, _ => by simp at hmem
  | _ :: _, [], _, _, hchk, _, _, _, _, _, _ => by simp [checkTreeListFrom] at hchk
  | _ :: _, _ :: _, [], _, hchk, _, _, _, _, _, _ => by simp [checkTreeListFrom] at hchk
end

end Extends

/-- No graph source needs a certificate: the sources of the empty list, over any traces.  What
`checkTree_sound` takes of a plan checked with no graph source. -/
theorem extendsOn_nil (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (NR : GDetailedTrace Sig → Prop) :
    ∀ g ∈ ([] : List (GraphSource Sig)), g.ExtendsOn registry NR := fun _ h => nomatch h

/-- **The plan checker is sound**, from a supply that bounds the context, whatever the frame:
with the criteria's data and graph sources certified over the traces `NR` keeps, if
`checkTreeFrom` accepts a plan with the obligations `leaves`, and no valuation realizes an
obligation on a valid trace the criteria keep that `NR` keeps, then none realizes the context
(`checkTreeFrom_extends`).  What the tactics close a goal, or a piece of a plan the kernel checks
in a declaration of its own, with: a whole plan from the root's ceilings with the frame that
reads the whole context (`checkLeafPlan`), over every trace with the data of no criteria
(`RedundancyCriteria.none`, `NR` keeping every trace), and with no graph source as `S = []`. -/
theorem checkTree_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    (S : List (GraphSource Sig)) {NR : GDetailedTrace Sig → Prop}
    (hsources : ∀ g ∈ S, g.ExtendsOn registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hnr : NR dt)
    (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : next.Bounds ctx ∧
      checkTreeFrom registry (R.checkerData.withGraphSources S) next ctx f plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False := fun ⟨_, _, π, hπ, henv⟩ =>
  let ⟨leaf, hleaf, tv', iv', _, _, h⟩ :=
    checkTreeFrom_extends registry R S hsources hv hn hnr hπ f plan next ctx leaves hchk.2
      hchk.1 henv
  hleaves leaf hleaf ⟨tv', iv', π, hπ, h⟩

/-- **One reduction with graph sources, every case** (the step tactics, where the registry has
graph sources): if the reduction applies to a context realized on a valid trace the criteria
keep, with the criteria's data and the graph sources, and no case is realized, neither is the
context. -/
theorem checkReductionG_step (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionG registry (R.checkerData.withGraphSources S) ctx r =
      some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False := fun hreal =>
  let ⟨_, hred, hctxs⟩ := Option.map_eq_some_iff.mp hred
  let ⟨ctx', hmem, hreal'⟩ := realized_caseCtxs hctxs
    ((checkReductionFromG_sound registry R S hsources hv hn
      (Supply.ofCtx_bounds ctx) hred hreal).imp fun _ h => ⟨h.1, h.2.2⟩)
  hcases ctx' hmem hreal'

/-- **One reduction, every case** (the step tactics): if the reduction applies to a context realized
on a valid trace the criteria keep, and no case is realized, neither is the context. -/
theorem checkReductionR_step (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionR registry R.checkerData ctx r = some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False := fun hreal =>
  let ⟨ctx', hmem, hreal'⟩ :=
    checkReductionR_sound registry R hv hn ctx r ctxs hred hreal
  hcases ctx' hmem hreal'

end Tamalean.Metatheory.Refutation.Checker
