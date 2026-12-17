module

public import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.Driver
public import Tamalean.Engine.Search.SearchGoals
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound

/-!
# What `certify` takes from the search

`certify` runs the search compiled and takes its answer from `certifyData`: the trace of the
first open leaf the search stops at for want of a move, not of fuel, on which the Boolean the
kernel then evaluates is true (`leafTrace`, `Wanted.accepts`), where the search stops at one
(`synthPlanUntil`); else the plan with an explicit leaf for every case (`leafPlanData`,
`leafPlanOf`), which the kernel checks.  Where the search stops nowhere, it answers what
`synthPlanE` answers (`synthPlanUntil_eq`, in `Driver.lean`), so the statements about
`synthPlanE` are about it.  This module proves that the glue between the two loses nothing the
search found:

* **The search's plans fit.**  Every plan the search returns is one it keeps at the root
  (`synthPlanE_kept`, `planKept`: its own judgement, `planChecksR`, the checker over the traces
  the criteria keep with the search's pruning and leaf test, accepts it, and its steps' data apply
  no destructor): each move it takes is one the checker accepts with the cases the search
  explored (`mem_acceptedMoves_pruned`), a leaf it closes at once is closed by its leaf test, a
  forbidden pattern, or a closing suffix kept only where that test accepts it
  (`closingSuffix_kept`), and a chain of one-case steps it settles is settled by a walk that
  takes each step it keeps with the cases that test gives it and closes each leaf by that test
  (`draftWalk_checks`, `settleChain_kept`), and else step by step, a step left out only where
  such a walk accepts the rest (`chainSteps_kept`).  So the minimisation needs no proof: it stays untrusted.  A plan the
  judgement accepts is one `leafPlanOf` converts (`leafPlanOf_of_planChecksR`): the oracle hints
  every leaf the search's tests close, its list of tests being theirs
  (`leafHint_isSome_of_closes`, `leafHint_isSome_of_pruned`).  So `leafPlanOf` converts every
  plan the search returns (`synthPlanE_leafPlanOf`), and the leaves it records are contexts the
  checker reaches (`synthPlanE_leaves_reached`); `leafPlanData` encodes the plan
  where the registry's tables have every symbol and those leaves name the registry's rules
  (`leafPlanData_ok_of_tables`), which `Completeness.lean` gets from the scope
  (`synthPlanE_leafPlanData`).
* **The plan checker accepts the converted plan.**  `leafPlanOf` walks a plan as the checker
  does, with the same reductions from the same supplies, so the checker accepts the plan it
  converts, and the obligations it returns are the leaves the conversion hands to Lean's context,
  in their order (`checkLeafPlan_leafPlanOf`): a leaf hinted to a reflected closer is one that
  closer accepts on the constraints at the positions the hint names (`leafHint_closer_check`),
  since the test that judged the leaf closed holds of the constraints it needs, which the search
  finds by turning constraints off while the test holds (`shrinkMask_holds`).  The data
  `certify` gets encode that plan and those leaves (`leafPlanData_accepted`).
* **The attack of the first stuck leaf is reported.**  The search stops at the first open leaf
  it reaches for want of a move, not of fuel, whose trace the kernel's Boolean accepts: a leaf's
  trace is taken exactly when that Boolean is true on it (`leafTrace_eq_ok`, `leafTake_eq_some`),
  and a trace always encodes (`encodeWitness_isSome`).  So where `synthPlanE` fails and the first
  leaf it stopped at for want of a move gives a trace on which that Boolean is true,
  `certifyData` returns that trace (`certifyData_trace`), and every trace it returns is one on
  which that Boolean is true (`certifyData_trace_accepts`).  Whatever the model, where it
  reports a failure although a trace is asked for, the trace of no leaf the search stopped at for
  want of a move is accepted (`certifyData_failure_rejected`).  On a model and a seed of the
  scope of `Completeness.lean` that leaf's trace is accepted (`certifyData_first_stuck`, there).
  A goal a trace proves is asked the same way, from the seed of the opposite lemma.
* **A search that builds no trace loses no plan.**  `certify_all_traces`, and `certify` where it
  asks for no attack, build no trace, and their search stops at the first leaf with no move
  (`allTracesData`), where the plan search fails too: its answer is the plan search's plan
  wherever that finds one (`allTracesData_of_plan`, `allTracesData_plan`), and else the report of
  that first leaf (`allTracesData_first_stuck`).

* **No leaf goes to Lean's context.**  The conversion records every leaf with the oracle's hint
  (`leafPlanOf_hinted`), and the oracle hints every leaf it judges closed to a reflected closer,
  so a plan not given by hand hands none to Lean's context (`leafPlanOf_leanLeaves_nil`).

The rebuilding of the data as the terms the kernel checks is the tactic's: nothing here says it
succeeds, and a wrong term is one the kernel refuses.  The search and the conversion read the
registry's evidence as the checks themselves (`RegistryEvidence.ofChecks`), and so do the
statements.  The kernel checks with the model's record, which is the same record where its
Booleans are the checks' values (`RegistryEvidence.eq_ofChecks`), as for every model the frontend
builds (`RegistryEvidence.ofSplit_eq_ofChecks`, `<registry>Evidence_eq`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The oracle hints every leaf the search closes -/

/-- **The oracle hints a leaf one of its closers closes**, by the first reflected closer that
closes it. -/
theorem leafHint_isSome {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : NamedCloser} (hc : c ∈ closerOrder D) (h : c.check registry D ctx = true) :
    (leafHint registry D ctx).isSome = true := by
  unfold leafHint
  cases h1 : (closerOrder D).find? (·.check registry D ctx) with
  | some c' => simp
  | none =>
      have := List.find?_eq_none.mp h1 c hc
      simp [h] at this

/-- **The oracle hints no leaf to Lean's context**: it hints a leaf only to a reflected closer. -/
theorem leafHint_ne_lean {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : NamedCloser} : leafHint registry D ctx ≠ some (.lean, c) := by
  unfold leafHint
  split <;> simp

/-- The search's leaf test is the disjunction of the oracle's closers but the patterns and the
comparison of heads, in its own order. -/
theorem leafCloses_eq_any (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx =
      ([NamedCloser.syntactic, .clashEquation, .openContra, .sortedClash, .atomDistinct,
        .timeGuard, .order, .cyclic, .slotEq, .adjacent, .occurs, .irreducible, .sortConflict,
        .variantSort, .groupConflict, .atomConflict, .freshTwice, .last]).any
        (·.check registry D ctx) := by
  simp only [leafCloses_eq, NamedCloser.check, readCtx, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_assoc]

/-- **A leaf the search's leaf test or a forbidden pattern of the criteria closes is hinted**: the
search judges a leaf closed by the oracle's tests (`leafCloses`, `patternCloses`). -/
theorem leafHint_isSome_of_closes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} (h : (leafCloses registry ctx || patternCloses D ctx) = true) :
    (leafHint registry D ctx).isSome = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [leafCloses_eq_any registry D ctx, List.any_eq_true] at h
    obtain ⟨c, hc, hh⟩ := h
    refine leafHint_isSome ?_ hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp [closerOrder]
  · obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    refine leafHint_isSome (c := .pattern k) (by simp [closerOrder, hk]) ?_
    simp [NamedCloser.check, hk, hpc]

/-- **A case the search prunes is hinted**: the syntactic closer is the oracle's first test. -/
theorem leafHint_isSome_of_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} (h : prunedCase registry ctx = true) :
    (leafHint registry D ctx).isSome = true :=
  leafHint_isSome (c := .syntactic) (by simp [closerOrder])
    (by rw [NamedCloser.check, ← prunedCase_eq]; exact h)

/-! ## The positions the oracle names: the closer accepts them

A leaf the oracle hints to a reflected closer names the constraints its test needs
(`closerPositions`): `shrinkMask` turns a position off only where the test still holds without
it, from a mask of which it holds (`leafKeepWide`), so the closer holds of the constraints at
those positions (`closerPositions_holds`).  So the kernel's closer accepts what the oracle names
(`leafHint_closer_check`). -/

private theorem foldl_inv {α β : Type _} (P : β → Prop) (f : β → α → β)
    (hf : ∀ b a, P b → P (f b a)) : ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_inv P f hf l (f b a) (hf b a h)

/-- **`shrinkMask` keeps the test true**: it turns positions off only while `holds` stays true. -/
theorem shrinkMask_holds {holds : List Bool → Bool} {mask : List Bool}
    (h : holds mask = true) : holds (shrinkMask holds mask) = true := by
  unfold shrinkMask
  refine foldl_inv (holds · = true) _ (fun m size hm => ?_) _ _ h
  refine foldl_inv (holds · = true) _ (fun m chunk hm => ?_) _ _ hm
  dsimp only
  split <;> assumption

/-- The constraints at the positions of a mask are those it keeps. -/
theorem atPositions_maskPositions (mask : List Bool) (ctx : Ctx Sig) :
    ctx.atPositions (maskPositions mask) = keptWhere mask ctx := by
  induction mask generalizing ctx with
  | nil => simp [Ctx.atPositions, maskPositions, keptWhere]
  | cons b mask ih =>
      cases ctx with
      | nil => simp [Ctx.atPositions, keptWhere]
      | cons x ctx =>
          have h := ih ctx
          simp only [Ctx.atPositions] at h
          cases b <;>
            simp [Ctx.atPositions, maskPositions, keptWhere, List.filterMap_map, h]

/-- A mask of a context by a predicate keeps the constraints it holds of. -/
theorem keptWhere_map (p : Constraint Sig → Bool) (ctx : Ctx Sig) :
    keptWhere (ctx.map p) ctx = ctx.filter p := by
  induction ctx with
  | nil => rfl
  | cons x ctx ih =>
      cases hp : p x <;> simp_all [keptWhere]

/-- **The closer holds of the constraints it needs** (`leafKeep`), where it holds of the leaf. -/
theorem leafKeep_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : NamedCloser} (h : c.check registry D ctx = true) :
    c.check registry D (keptWhere (leafKeep registry D (some c) ctx) ctx) = true := by
  refine shrinkMask_holds (holds := fun m => c.check registry D (keptWhere m ctx)) ?_
  simp only [leafKeepWide]
  split
  · rename_i hw
    rw [keptWhere_map]
    exact (Bool.and_eq_true_iff.mp hw).2
  · rw [keptWhere_map, List.filter_true]
    exact h

/-- **The closer holds of the constraints at the positions it names** (`closerPositions`), where
it holds of the leaf. -/
theorem closerPositions_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {c : NamedCloser} (h : c.check registry D ctx = true) :
    c.check registry D (ctx.atPositions (closerPositions registry D c ctx)) = true := by
  rw [closerPositions, atPositions_maskPositions]
  exact leafKeep_holds h

/-- **A leaf the oracle hints to a reflected closer**: the closer that judged the leaf closed is
that closer, and it holds of the constraints at the positions the hint names. -/
theorem leafHint_closer {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {n : NamedCloser} {keep : List Nat} {c : NamedCloser}
    (h : leafHint registry D ctx = some (.closer n keep, c)) :
    c = n ∧ n.check registry D (ctx.atPositions keep) = true := by
  unfold leafHint at h
  split at h
  · rename_i c' hc'
    simp only [Option.some.injEq, Prod.mk.injEq, LeafHint.closer.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    have hf := List.find?_some hc'
    exact ⟨rfl, closerPositions_holds hf⟩
  · simp at h

/-- **The kernel's closer accepts the positions the oracle names**: at a leaf the oracle hints to
a reflected closer, `checkLeafPlanFrom` evaluates the closer on the constraints at the hint's
positions (`Ctx.atPositions`), and it accepts them (`leafHint_closer`). -/
theorem leafHint_closer_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {n : NamedCloser} {keep : List Nat} {c : NamedCloser}
    (h : leafHint registry D ctx = some (.closer n keep, c)) :
    n.check registry D (ctx.atPositions keep) = true :=
  (leafHint_closer h).2

/-! ## A plan the search's judgement accepts converts -/

/-- **The oracle hints a leaf to a reflected closer**, never to Lean's context. -/
theorem leafHint_closesAll {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {hh : LeafHint} {c : NamedCloser} (h : leafHint registry D ctx = some (hh, c)) :
    (LeafPlan.leaf (Sig := Sig) hh).closesAll = true := by
  unfold leafHint at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · simp at h

mutual
/-- **A plan the search's judgement accepts is one `leafPlanOf` converts** (`planChecksR`): every
reduction applies, with the cases the plan's sub-plans and the pruned cases make up, and every
leaf is hinted to a reflected closer (`LeafPlan.closesAll`), so a reduction that marks a
construction node has no leaf in Lean's context below it. -/
theorem leafPlanOf_of_planChecksR {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig),
      planChecksR registry D next ctx p = true →
      ∃ lp acc', leafPlanOf registry D openLeaves acc next ctx p = some (lp, acc') ∧
        lp.closesAll = true
  | .close _, acc, next, ctx, h => by
      have hs := leafHint_isSome_of_closes (D := D) (by simpa [planChecksR] using h)
      obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨.leaf hh, acc.add hh (some cc) ctx, by simp [leafPlanOf, he],
        leafHint_closesAll he⟩
  | .reduce r cases, acc, next, ctx, h => by
      simp only [planChecksR] at h
      split at h
      · cases h
      · rename_i ctxs hctxs
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hctxs
        obtain ⟨lps, acc', hl, hc⟩ :=
          leafPlanOfList_of_planChecksListR openLeaves cs cases acc h.1 h.2
        exact ⟨.reduce r lps, acc'.tally registry D next ctx r cases,
          by simp [leafPlanOf, hcs, hl, hc], hc⟩
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_of_planChecksR`: the cases, the pruned ones leaves, the others with
the sub-plans in order. -/
theorem leafPlanOfList_of_planChecksListR {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig),
      (cs.filter (fun br => !prunedCase registry br.2)).length = ps.length →
      planChecksListR registry D (cs.filter (fun br => !prunedCase registry br.2)) ps =
        true →
      ∃ lps acc', leafPlanOfList registry D openLeaves acc cs ps = some (lps, acc') ∧
        LeafPlan.closesAllList lps = true
  | [], [], acc, _, _ => ⟨[], acc, by simp [leafPlanOfList], rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | br :: brs, [], acc, hl, h => by
      by_cases hp : prunedCase registry br.2 = true
      · obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp
          (leafHint_isSome_of_pruned (D := D) hp)
        have hl' : (brs.filter (fun br => !prunedCase registry br.2)).length = 0 := by
          simpa [List.filter_cons, hp] using hl
        obtain ⟨lps, acc', hrest, hc⟩ := leafPlanOfList_of_planChecksListR (D := D)
          openLeaves brs [] (acc.add hh (some cc) br.2) hl'
          (by cases brs.filter _ <;> simp [planChecksListR])
        exact ⟨.leaf hh :: lps, acc', by simp [leafPlanOfList, hp, he, hrest],
          by simp [LeafPlan.closesAllList, leafHint_closesAll he, hc]⟩
      · simp [hp] at hl
  | br :: brs, p :: ps, acc, hl, h => by
      by_cases hp : prunedCase registry br.2 = true
      · obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp
          (leafHint_isSome_of_pruned (D := D) hp)
        have hl' : (brs.filter (fun br => !prunedCase registry br.2)).length = (p :: ps).length :=
          by simpa [List.filter_cons, hp] using hl
        have h' : planChecksListR registry D (brs.filter (fun br => !prunedCase registry br.2))
            (p :: ps) = true := by simpa [List.filter_cons, hp] using h
        obtain ⟨lps, acc', hrest, hc⟩ := leafPlanOfList_of_planChecksListR openLeaves brs
          (p :: ps) (acc.add hh (some cc) br.2) hl' h'
        exact ⟨.leaf hh :: lps, acc', by simp [leafPlanOfList, hp, he, hrest],
          by simp [LeafPlan.closesAllList, leafHint_closesAll he, hc]⟩
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp only [List.filter_cons, hp', Bool.not_false, ite_true, List.length_cons,
          Nat.add_right_cancel_iff, planChecksListR, Bool.and_eq_true] at hl h
        obtain ⟨sub, acc1, hsub, hc₁⟩ :=
          leafPlanOf_of_planChecksR openLeaves p acc br.1 br.2 h.1
        obtain ⟨lps, acc2, hrest, hc₂⟩ :=
          leafPlanOfList_of_planChecksListR openLeaves brs ps acc1 hl h.2
        exact ⟨sub :: lps, acc2, by simp [leafPlanOfList, hp', hsub, hrest],
          by simp [LeafPlan.closesAllList, hc₁, hc₂]⟩
termination_by cs ps => (sizeOf ps, cs.length)
end

/-! ## The search's plans are accepted by its judgement -/

/-- A step of a respelled plan is taken at its context with the cases the search's judgement
reads, as many as the plan has sub-plans. -/
theorem respellStep_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {x : TermMetaId} {t : Sig.GTermPattern} {next : Supply}
    {ctx : Ctx Sig} {r r' : Reduction Sig} {n : Nat} {ctxs : List (Supply × Ctx Sig)}
    (h : respellStep registry D x t next ctx r n = some (r', ctxs)) :
    prunedCasesR registry D next ctx r' = some ctxs ∧ ctxs.length = n := by
  have key : ∀ r₀ : Reduction Sig, casesOfLength registry D next ctx n r₀ = some (r', ctxs) →
      prunedCasesR registry D next ctx r' = some ctxs ∧ ctxs.length = n := by
    intro r₀ h₀
    unfold casesOfLength at h₀
    split at h₀
    · rename_i cs hcs
      split at h₀
      · rename_i hn
        cases h₀
        exact ⟨hcs, by simpa using hn⟩
      · cases h₀
    · cases h₀
  unfold respellStep at h
  cases h₁ : casesOfLength registry D next ctx n (substituteHere registry ctx r) with
  | some v =>
      rw [h₁] at h
      simp only [Option.orElse, Option.some.injEq] at h
      subst h
      exact key _ h₁
  | none =>
      rw [h₁] at h
      simp only [Option.orElse] at h
      exact key _ h

mutual
/-- **A respelled plan is one the search's judgement accepts** (`planChecksR`): `respell` takes
each step with the cases that judgement reads, and closes each leaf by its test. -/
theorem respell_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {x : TermMetaId} :
    ∀ (p : Plan Sig) {t : Sig.GTermPattern} {next : Supply} {ctx : Ctx Sig} {q : Plan Sig},
      respell registry D x t next ctx p = some q → planChecksR registry D next ctx q = true
  | .close c, t, next, ctx, q, h => by
      simp only [respell] at h
      split at h
      · rename_i hc
        cases h
        simpa [planChecksR] using hc
      · cases h
  | .reduce r cases, t, next, ctx, q, h => by
      simp only [respell] at h
      split at h
      · cases h
      · rename_i r' ctxs hs
        obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hpr, hlen⟩ := respellStep_cases hs
        obtain ⟨hl, hql⟩ := respellList_checks cases hqs
        simp only [planChecksR, hpr, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hql.symm, hl⟩
termination_by p => sizeOf p
/-- Companion of `respell_checks`: the sub-plans, one for each case, each accepted at its
case. -/
theorem respellList_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {x : TermMetaId} :
    ∀ (ps : List (Plan Sig)) {t : Sig.GTermPattern} {cs : List (Supply × Ctx Sig)}
      {qs : List (Plan Sig)},
      respellList registry D x t cs ps = some qs →
        planChecksListR registry D cs qs = true ∧ qs.length = cs.length
  | [], t, [], qs, h => by
      simp only [respellList, Option.some.injEq] at h
      subst h
      simp [planChecksListR]
  | [], t, _ :: _, qs, h => by simp [respellList] at h
  | _ :: _, t, [], qs, h => by simp [respellList] at h
  | p :: ps, t, c :: cs, qs, h => by
      simp only [respellList] at h
      split at h
      · rename_i q hq
        obtain ⟨qs', hqs', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hl, hlen⟩ := respellList_checks ps hqs'
        simp only [planChecksListR, respell_checks p hq, hl, Bool.and_self, List.length_cons,
          hlen, and_self]
      · cases h
termination_by ps => sizeOf ps
end

/-- A plan the search's judgement accepts, whose data pass the search's tests, is one it
keeps. -/
theorem planKept_of_dataKept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig}
    (hc : planChecksR registry D next ctx p = true) (hd : dataKept p = true) :
    planKept registry D next ctx p = true := by
  simp only [dataKept, Bool.and_eq_true] at hd
  simp only [planKept, hc, hd, Bool.and_self]

/-- **A step `dropStep` drops, or a substitution it respells, leaves a plan the search keeps**
(`planKept`), where it kept the plan: a step is dropped only where the search's judgement accepts
the rest, and a respelled plan is one that judgement accepts (`respell_checks`), kept where its
data pass the search's tests. -/
theorem dropStep_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig}
    (h : planKept registry D next ctx p = true) :
    planKept registry D next ctx (dropStep registry D next ctx p) = true := by
  unfold dropStep
  split
  · rename_i x t _ sub
    cases hr : (respell registry D x t next ctx sub).filter dataKept with
    | none => simpa using h
    | some q =>
        simp only [Option.getD_some]
        obtain ⟨hq, hd⟩ := Option.filter_eq_some_iff.mp hr
        exact planKept_of_dataKept (respell_checks sub hq) hd
  · rename_i r sub _
    split
    · rename_i hc
      simp only [planKept, Plan.dataPasses, Plan.dataPassesList, Bool.and_true,
        Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨hc, h.1.1.2.2⟩, h.1.2.2⟩, h.2.2⟩
    · exact h
  · exact h

/-- **A leaf the search closes at once is closed by a plan it keeps** (`planKept`): by its leaf
test or a forbidden pattern, or by the closing suffix, which is kept only where that test accepts
it (`closingSuffix_kept`). -/
theorem searchStep_closes_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {memo : Memo Sig} {q : Plan Sig}
    (h : searchStep registry D next ctx memo = .closes q) :
    planKept registry D next ctx q = true := by
  unfold searchStep at h
  cases hc : contradiction? registry D next ctx with
  | some p =>
      rw [hc] at h
      cases h
      unfold contradiction? at hc
      split at hc
      · cases hc
        rename_i hl
        simpa [planKept, planChecksR, Plan.dataPasses] using hl
      · exact closingSuffix_kept hc
  | none =>
      rw [hc] at h
      cases hm : pickedMove? registry D ctx memo next with
      | none =>
          rw [hm] at h
          cases h
      | some m =>
          obtain ⟨r, cs⟩ := m
          rw [hm] at h
          cases h

/-- A step's plans are its results', in order. -/
theorem combineBranches_ok_map {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
      {subs : List (Thunk (FoundPlan Sig))},
      combineBranches next ctx r n k results = .ok subs → results = subs.map Except.ok
  | _, [], _, h => by
      simp only [combineBranches, Except.ok.injEq] at h
      subst h
      rfl
  | k, res :: rest, subs, h => by
      cases res with
      | ok p =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps =>
              simp only [combineBranches, hr, Except.ok.injEq] at h
              subst h
              simp [combineBranches_ok_map hr]
          | error ls => simp [combineBranches, hr] at h
      | error ls0 =>
          cases hr : combineBranches next ctx r n (k + 1) rest <;>
            simp [combineBranches, hr] at h

/-- The judgement accepts the sub-plans of the cases where it accepts each at its case. -/
theorem planChecksListR_of_forall {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)), cs.length = ps.length →
      (∀ (i : Nat) (c : Supply × Ctx Sig) (p : Plan Sig), cs[i]? = some c → ps[i]? = some p →
        planChecksR registry D c.1 c.2 p = true) →
      planChecksListR registry D cs ps = true
  | cs, [], _, _ => by cases cs <;> simp [planChecksListR]
  | [], _ :: _, hl, _ => by simp at hl
  | c :: cs, p :: ps, hl, hall => by
      simp only [planChecksListR, Bool.and_eq_true]
      exact ⟨hall 0 c p rfl rfl, planChecksListR_of_forall cs ps (by simpa using hl)
        fun i c' p' h₁ h₂ => hall (i + 1) c' p' h₁ h₂⟩

/-- The steps of the sub-plans pass a test in their data where those of each do. -/
theorem Plan.dataPassesList_of_forall (P : ShapeTest Sig) :
    ∀ (ps : List (Plan Sig)), (∀ p ∈ ps, p.dataPasses P = true) →
      Plan.dataPassesList P ps = true
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Plan.dataPassesList, Bool.and_eq_true]
      exact ⟨h p List.mem_cons_self, Plan.dataPassesList_of_forall P ps
        fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

mutual
/-- **The data of a plan that pass two tests pass both.** -/
theorem Plan.dataPasses_inf {P Q : ShapeTest Sig} :
    ∀ {p : Plan Sig}, p.dataPasses P = true → p.dataPasses Q = true →
      p.dataPasses (P.inf Q) = true
  | .close _, _, _ => rfl
  | .reduce _ _, hP, hQ => by
      simp only [Plan.dataPasses, Bool.and_eq_true] at hP hQ ⊢
      exact ⟨Reduction.dataPasses_inf hP.1 hQ.1, Plan.dataPassesList_inf hP.2 hQ.2⟩
/-- `Plan.dataPasses_inf` of every plan of the list. -/
theorem Plan.dataPassesList_inf {P Q : ShapeTest Sig} :
    ∀ {ps : List (Plan Sig)}, Plan.dataPassesList P ps = true →
      Plan.dataPassesList Q ps = true → Plan.dataPassesList (P.inf Q) ps = true
  | [], _, _ => rfl
  | _ :: _, hP, hQ => by
      simp only [Plan.dataPassesList, Bool.and_eq_true] at hP hQ ⊢
      exact ⟨Plan.dataPasses_inf hP.1 hQ.1, Plan.dataPassesList_inf hP.2 hQ.2⟩
end

/-- What the search keeps: a plan its judgement accepts whose data apply no destructor, have no
name with a prime and have every application at its arity, each test on its own. -/
theorem planKept_iff {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig} :
    planKept registry D next ctx p = true ↔ planChecksR registry D next ctx p = true ∧
      p.dataPasses .noDestructor = true ∧ p.dataPasses (.concrete GTerm.unprimed) = true ∧
        p.dataPasses .wellFormed = true := by
  simp only [planKept, Bool.and_eq_true, and_assoc]

/-- **The data of a plan the search keeps pass the shape tests of the scope.** -/
theorem dataPasses_scope_of_planKept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig}
    (h : planKept registry D next ctx p = true) : p.dataPasses ShapeTest.scope = true := by
  obtain ⟨-, hd, hn, hw⟩ := planKept_iff.mp h
  exact Plan.dataPasses_inf hd (Plan.dataPasses_inf hw hn)

/-! ## Settling a chain of one-case steps with one walk -/

/-- `casesOfLength` gives the step it is asked about, with the cases the search's judgement
reads, as many as asked. -/
theorem casesOfLength_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {n : Nat} {r r' : Reduction Sig}
    {ctxs : List (Supply × Ctx Sig)}
    (h : casesOfLength registry D next ctx n r = some (r', ctxs)) :
    r' = r ∧ prunedCasesR registry D next ctx r = some ctxs ∧ ctxs.length = n := by
  unfold casesOfLength at h
  split at h
  · rename_i cs hcs
    split at h
    · rename_i hn
      cases h
      exact ⟨rfl, hcs, by simpa using hn⟩
    · cases h
  · cases h

/-- A step of a draft is taken at its context with the cases the search's judgement reads, as
many as asked. -/
theorem pendingStep_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {pend : List (TermMetaId × Sig.GTermPattern)} {next : Supply}
    {ctx : Ctx Sig} {r r' : Reduction Sig} {n : Nat} {ctxs : List (Supply × Ctx Sig)}
    (h : pendingStep registry D pend next ctx r n = some (r', ctxs)) :
    prunedCasesR registry D next ctx r' = some ctxs ∧ ctxs.length = n := by
  unfold pendingStep at h
  cases h₁ : casesOfLength registry D next ctx n (substituteHere registry ctx r) with
  | some v =>
      rw [h₁] at h
      simp only [Option.orElse, Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hpr, hlen⟩ := casesOfLength_cases h₁
      exact ⟨hpr, hlen⟩
  | none =>
      rw [h₁] at h
      simp only [Option.orElse] at h
      obtain ⟨r₀, -, h₀⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨rfl, hpr, hlen⟩ := casesOfLength_cases h₀
      exact ⟨hpr, hlen⟩

mutual
/-- **A walked draft is a plan the search's judgement accepts** (`planChecksR`): `draftWalk`
takes each step it keeps with the cases that judgement reads, leaves out of the plan each step it
leaves out, and closes each leaf by its test. -/
theorem draftWalk_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} :
    ∀ (p : DraftPlan Sig) {pend : List (TermMetaId × Sig.GTermPattern)} {next : Supply}
      {ctx : Ctx Sig} {q : Plan Sig},
      draftWalk registry D pend next ctx p = some q → planChecksR registry D next ctx q = true
  | .left _ sub, _, _, _, _, h => by
      simp only [draftWalk] at h
      exact draftWalk_checks sub h
  | .close c _, pend, next, ctx, q, h => by
      simp only [draftWalk] at h
      split at h
      · rename_i hc
        cases h
        simpa [planChecksR] using sameCloserCloses_sound hc
      · cases h
  | .reduce r cases, pend, next, ctx, q, h => by
      simp only [draftWalk] at h
      split at h
      · cases h
      · rename_i r' ctxs hs
        obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hpr, -⟩ := pendingStep_cases hs
        obtain ⟨hl, hql⟩ := draftWalkList_checks cases hqs
        simp only [planChecksR, hpr, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hql.symm, hl⟩
termination_by p => sizeOf p
/-- Companion of `draftWalk_checks`: the sub-plans, one for each case, each accepted at its
case. -/
theorem draftWalkList_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} :
    ∀ (ps : List (DraftPlan Sig)) {pend : List (TermMetaId × Sig.GTermPattern)}
      {cs : List (Supply × Ctx Sig)} {qs : List (Plan Sig)},
      draftWalkList registry D pend cs ps = some qs →
        planChecksListR registry D cs qs = true ∧ qs.length = cs.length
  | [], _, [], qs, h => by
      simp only [draftWalkList, Option.some.injEq] at h
      subst h
      simp [planChecksListR]
  | [], _, _ :: _, qs, h => by simp [draftWalkList] at h
  | _ :: _, _, [], qs, h => by simp [draftWalkList] at h
  | p :: ps, pend, c :: cs, qs, h => by
      simp only [draftWalkList] at h
      split at h
      · rename_i q hq
        obtain ⟨qs', hqs', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hl, hlen⟩ := draftWalkList_checks ps hqs'
        simp only [planChecksListR, draftWalk_checks p hq, hl, Bool.and_self, List.length_cons,
          hlen, and_self]
      · cases h
termination_by ps => sizeOf ps
end

/-- The plans of a walk's cases, mapped into the step's plan: a step's plan where the walk of
its cases gives plans. -/
private theorem except_map_eq_ok {ε α β : Type _} {f : α → β} {e : Except ε α} {b : β}
    (h : e.map f = .ok b) : ∃ a, e = .ok a ∧ f a = b := by
  cases e with
  | error x => simp [Except.map] at h
  | ok a =>
      simp only [Except.map, Except.ok.injEq] at h
      exact ⟨a, rfl, h⟩

mutual
/-- **A plan the walk of a plan below a chain returns is one the search's judgement accepts**
(`planChecksR`): `fixedWalk` takes each step with the cases that judgement gives it
(`pendingStep_cases`), and closes each leaf by its test. -/
theorem fixedWalk_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} :
    ∀ (p : DraftPlan Sig) {trail : List (WalkFrame Sig)}
      {pend : List (TermMetaId × Sig.GTermPattern)} {next : Supply} {ctx : Ctx Sig}
      {q : Plan Sig},
      fixedWalk registry D trail pend next ctx p = .ok q →
        planChecksR registry D next ctx q = true
  | .left _ sub, trail, pend, next, ctx, q, h => by
      simp only [fixedWalk] at h
      exact fixedWalk_checks sub h
  | .close c _, trail, pend, next, ctx, q, h => by
      simp only [fixedWalk] at h
      split at h
      · rename_i hc
        cases h
        simpa [planChecksR] using sameCloserCloses_sound hc
      · cases h
  | .reduce r cases, trail, pend, next, ctx, q, h => by
      simp only [fixedWalk] at h
      split at h
      · cases h
      · rename_i r' cs hs
        obtain ⟨qs, hqs, rfl⟩ := except_map_eq_ok h
        obtain ⟨hpr, -⟩ := pendingStep_cases hs
        obtain ⟨hl, hql⟩ := fixedWalkList_checks cases hqs
        simp only [planChecksR, hpr, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hql.symm, hl⟩
termination_by p => sizeOf p
/-- Companion of `fixedWalk_checks`: the plans of the cases, each accepted at its case, one for
each. -/
theorem fixedWalkList_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} :
    ∀ (ps : List (DraftPlan Sig)) {trail : List (WalkFrame Sig)}
      {pend : List (TermMetaId × Sig.GTermPattern)} {r : Reduction Sig} {n k : Nat}
      {cs : List (Supply × Ctx Sig)} {qs : List (Plan Sig)},
      fixedWalkList registry D trail pend r n k cs ps = .ok qs →
        planChecksListR registry D cs qs = true ∧ qs.length = cs.length
  | [], _, _, _, _, _, [], qs, h => by
      simp only [fixedWalkList, Except.ok.injEq] at h
      subst h
      simp [planChecksListR]
  | [], _, _, _, _, _, _ :: _, qs, h => by simp [fixedWalkList] at h
  | _ :: _, _, _, _, _, _, [], qs, h => by simp [fixedWalkList] at h
  | p :: ps, trail, pend, r, n, k, c :: cs, qs, h => by
      simp only [fixedWalkList] at h
      split at h
      · rename_i q hq
        obtain ⟨qs', hqs', rfl⟩ := except_map_eq_ok h
        obtain ⟨hl, hlen⟩ := fixedWalkList_checks ps hqs'
        simp only [planChecksListR, fixedWalk_checks p hq, hl, Bool.and_self, List.length_cons,
          hlen, and_self]
      · cases h
termination_by ps => sizeOf ps
end

/-- **A plan the walk that confirms the probes' choices on a chain returns is one the search's
judgement accepts** (`planChecksR`): the walk takes each step of the chain it keeps with the
cases that judgement gives it (`pendingStep_cases`), leaves out of the plan each step it leaves
out, the rest walked at the step's context, and walks the plan below the chain
(`fixedWalk_checks`). -/
theorem chainWalk_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {below : DraftPlan Sig} :
    ∀ (steps : List (Reduction Sig × Bool)) {trail : List (WalkFrame Sig)}
      {pend : List (TermMetaId × Sig.GTermPattern)} {next : Supply} {ctx : Ctx Sig}
      {q : Plan Sig},
      chainWalk registry D below trail pend next ctx steps = .ok q →
        planChecksR registry D next ctx q = true
  | [], trail, pend, next, ctx, q, h => by
      simp only [chainWalk] at h
      exact fixedWalk_checks below h
  | (r, true) :: rs, trail, pend, next, ctx, q, h => by
      simp only [chainWalk] at h
      split at h
      · rename_i q' hq
        cases h
        exact chainWalk_checks rs hq
      · split at h
        · split at h
          · rename_i r' c hs
            obtain ⟨q', hq', rfl⟩ := except_map_eq_ok h
            obtain ⟨hpr, -⟩ := pendingStep_cases hs
            simp only [planChecksR, hpr, planChecksListR, chainWalk_checks rs hq',
              List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self]
          · cases h
        · cases h
      · cases h
  | (r, false) :: rs, trail, pend, next, ctx, q, h => by
      simp only [chainWalk] at h
      split at h
      · rename_i r' c hs
        obtain ⟨q', hq', rfl⟩ := except_map_eq_ok h
        obtain ⟨hpr, -⟩ := pendingStep_cases hs
        simp only [planChecksR, hpr, planChecksListR, chainWalk_checks rs hq',
          List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self]
      · cases h

/-- **The parts of a step's plan the search keeps**: where the judgement gives the step the
cases `cs`, the sub-plans are accepted there, as many as the cases, and the data of the step and
of the sub-plans pass the search's tests. -/
theorem planKept_reduce_parts {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {ps : List (Plan Sig)}
    {cs : List (Supply × Ctx Sig)}
    (h : planKept registry D next ctx (.reduce r ps) = true)
    (hpr : prunedCasesR registry D next ctx r = some cs) :
    cs.length = ps.length ∧ planChecksListR registry D cs ps = true ∧
      r.dataPasses .noDestructor = true ∧ r.dataPasses (.concrete GTerm.unprimed) = true ∧
      r.dataPasses .wellFormed = true ∧ Plan.dataPassesList .noDestructor ps = true ∧
      Plan.dataPassesList (.concrete GTerm.unprimed) ps = true ∧
      Plan.dataPassesList .wellFormed ps = true := by
  obtain ⟨hc, hd₁, hd₂, hd₃⟩ := planKept_iff.mp h
  simp only [planChecksR, hpr, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [Plan.dataPasses, Bool.and_eq_true] at hd₁ hd₂ hd₃
  exact ⟨hc.1, hc.2, hd₁.1, hd₂.1, hd₃.1, hd₁.2, hd₂.2, hd₃.2⟩

/-- **A step's plan the search keeps, from its parts**: the converse of
`planKept_reduce_parts`. -/
theorem planKept_reduce_of {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {ps : List (Plan Sig)}
    {cs : List (Supply × Ctx Sig)}
    (hpr : prunedCasesR registry D next ctx r = some cs) (hl : cs.length = ps.length)
    (hc : planChecksListR registry D cs ps = true)
    (hr₁ : r.dataPasses .noDestructor = true) (hr₂ : r.dataPasses (.concrete GTerm.unprimed) = true)
    (hr₃ : r.dataPasses .wellFormed = true) (hp₁ : Plan.dataPassesList .noDestructor ps = true)
    (hp₂ : Plan.dataPassesList (.concrete GTerm.unprimed) ps = true)
    (hp₃ : Plan.dataPassesList .wellFormed ps = true) :
    planKept registry D next ctx (.reduce r ps) = true := by
  refine planKept_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [planChecksR, hpr, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hl, hc⟩
  · simp only [Plan.dataPasses, hr₁, hp₁, Bool.and_self]
  · simp only [Plan.dataPasses, hr₂, hp₂, Bool.and_self]
  · simp only [Plan.dataPasses, hr₃, hp₃, Bool.and_self]

/-- **A step's plan the search keeps, from its cases**: the judgement gives the step the cases
`cs`, its data pass the search's tests, and each sub-plan is one the search keeps at its case. -/
theorem planKept_reduce_of_forall {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {ps : List (Plan Sig)}
    {cs : List (Supply × Ctx Sig)}
    (hpr : prunedCasesR registry D next ctx r = some cs) (hl : cs.length = ps.length)
    (hr₁ : r.dataPasses .noDestructor = true) (hr₂ : r.dataPasses (.concrete GTerm.unprimed) = true)
    (hr₃ : r.dataPasses .wellFormed = true)
    (hsub : ∀ (i : Nat) (c : Supply × Ctx Sig) (q : Plan Sig), cs[i]? = some c → ps[i]? = some q →
      planKept registry D c.1 c.2 q = true) :
    planKept registry D next ctx (.reduce r ps) = true := by
  have hsubq : ∀ q ∈ ps, q.dataPasses .noDestructor = true ∧
      q.dataPasses (.concrete GTerm.unprimed) = true ∧ q.dataPasses .wellFormed = true := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    have hil : i < cs.length := by
      rw [hl]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨c, hc'⟩ : ∃ c, cs[i]? = some c := ⟨_, List.getElem?_eq_getElem hil⟩
    exact (planKept_iff.mp (hsub i c q hc' hi)).2
  exact planKept_reduce_of hpr hl
    (planChecksListR_of_forall _ _ hl fun i c q hc' hq => (planKept_iff.mp (hsub i c q hc' hq)).1)
    hr₁ hr₂ hr₃ (Plan.dataPassesList_of_forall _ _ fun q hq => (hsubq q hq).1)
    (Plan.dataPassesList_of_forall _ _ fun q hq => (hsubq q hq).2.1)
    (Plan.dataPassesList_of_forall _ _ fun q hq => (hsubq q hq).2.2)

/-- **Each step of a chain tested on its own leaves a plan the search keeps**, where it kept the
plan: `chainSteps` leaves a step out, at the case the judgement gives the one above, only where
the walk of the plan below without it accepts it (`draftWalk_checks`) and its data pass the
search's tests. -/
theorem chainSteps_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {hints : List (Option NamedCloser)} {below : Plan Sig} :
    ∀ (rs : List (Reduction Sig)) {next : Supply} {ctx : Ctx Sig},
      planKept registry D next ctx (chainPlan rs below) = true →
        planKept registry D next ctx (chainSteps registry D hints next ctx rs below) = true
  | [], next, ctx, h => by simpa [chainSteps, chainPlan] using h
  | r :: rs, next, ctx, h => by
      simp only [chainSteps]
      split
      · rename_i r₀ c hcl
        obtain ⟨-, hpr, -⟩ := casesOfLength_cases hcl
        have hkept : planKept registry D next ctx
            (.reduce r [chainSteps registry D hints c.1 c.2 rs below]) = true := by
          simp only [chainPlan] at h
          obtain ⟨-, hc, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃⟩ := planKept_reduce_parts h hpr
          simp only [planChecksListR, Plan.dataPassesList, Bool.and_true] at hc hp₁ hp₂ hp₃
          have hs := chainSteps_kept (hints := hints) rs (next := c.1) (ctx := c.2)
            (planKept_iff.mpr ⟨hc, hp₁, hp₂, hp₃⟩)
          obtain ⟨hs₀, hs₁, hs₂, hs₃⟩ := planKept_iff.mp hs
          exact planKept_reduce_of hpr rfl (by simp [planChecksListR, hs₀]) hr₁ hr₂ hr₃
            (by simp [Plan.dataPassesList, hs₁]) (by simp [Plan.dataPassesList, hs₂])
            (by simp [Plan.dataPassesList, hs₃])
        split
        · rename_i q hq
          obtain ⟨hw, hd⟩ := Option.filter_eq_some_iff.mp hq
          exact planKept_of_dataKept (draftWalk_checks _ hw) hd
        · exact hkept
      · exact h

/-- **A settled chain leaves a plan the search keeps** (`planKept`), where the found plan is one:
the walk of the chain's draft without its steps, or the walk that confirms the probes' choices,
gives a plan the search's judgement accepts (`draftWalk_checks`, `chainWalk_checks`), kept where
its data pass the search's tests; where the probes leave no step out, the found plan is kept as
it is; else each step is tested as `dropStep` tests it (`chainSteps_kept`).  A search that does
not settle (`CriteriaData.settle`) keeps the found plan. -/
theorem settleChain_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {p : FoundPlan Sig} (h : planKept registry D next ctx p.toPlan = true) :
    planKept registry D next ctx (settleChain registry D next ctx p) = true := by
  unfold settleChain
  split
  · exact h
  split
  · rename_i hc
    simpa [FoundPlan.toPlan, hc, chainPlan] using h
  · rename_i r rs hc
    have h' : planKept registry D next ctx (chainPlan (r :: rs) p.below) = true := by
      simpa [FoundPlan.toPlan, hc] using h
    dsimp (config := { zetaHave := true }) only
    split
    · rename_i q hq
      obtain ⟨hw, hd⟩ := Option.filter_eq_some_iff.mp hq
      exact planKept_of_dataKept (draftWalk_checks _ hw) hd
    · split
      · exact h
      · split
        · rename_i q hq
          split
          · rename_i hd
            exact planKept_of_dataKept (chainWalk_checks _ hq) hd
          · exact chainSteps_kept (r :: rs) h'
        · exact chainSteps_kept (r :: rs) h'

/-- `settleChain` gives one plan for each case, where there are as many cases as found plans. -/
theorem settleChains_length {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (FoundPlan Sig)), cs.length = ps.length →
      (settleChains registry D cs ps).length = cs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: cs, _ :: ps, h => by
      simp [settleChains, settleChains_length cs ps (by simpa using h)]

/-- `settleChain_kept` on each found plan at its case: a settled plan is one the search keeps at
its case, where the found plan is. -/
theorem settleChains_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} :
    ∀ (ps : List (FoundPlan Sig)) {cs : List (Supply × Ctx Sig)},
      (∀ (i : Nat) (c : Supply × Ctx Sig) (q : FoundPlan Sig), cs[i]? = some c → ps[i]? = some q →
        planKept registry D c.1 c.2 q.toPlan = true) →
      cs.length = ps.length →
      ∀ (i : Nat) (c : Supply × Ctx Sig) (q : Plan Sig), cs[i]? = some c →
        (settleChains registry D cs ps)[i]? = some q → planKept registry D c.1 c.2 q = true
  | [], [], _, _, i, c, q, hc, _ => by simp at hc
  | [], _ :: _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _, _ => by simp at hl
  | p :: ps, c₀ :: cs, hall, hl, i, c, q, hc, hq => by
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc
          simp only [settleChains, List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq
          exact settleChain_kept (hall 0 c₀ p rfl rfl)
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hc
          simp only [settleChains, List.getElem?_cons_succ] at hq
          exact settleChains_kept ps (fun i c q hc hq => hall (i + 1) c q hc hq)
            (by simpa using hl) j c q hc hq

/-- **The plan the search hands up from a step is one it keeps** (`foundStep`): where the
judgement gives the move `r` the cases `cs`, the move's data pass the search's tests, and the
plans of the cases are ones it keeps at the cases: a one-case step joins its case's chain, and at
another step the chains at the tops of the cases are settled where they are kept
(`settleChains_kept`). -/
theorem foundStep_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)} {ps : List (FoundPlan Sig)}
    (hpr : prunedCasesR registry D next ctx r = some cs) (hl : cs.length = ps.length)
    (hr₁ : r.dataPasses .noDestructor = true) (hr₂ : r.dataPasses (.concrete GTerm.unprimed) = true)
    (hr₃ : r.dataPasses .wellFormed = true)
    (hsub : ∀ (i : Nat) (c : Supply × Ctx Sig) (q : FoundPlan Sig), cs[i]? = some c →
      ps[i]? = some q → planKept registry D c.1 c.2 q.toPlan = true) :
    planKept registry D next ctx (foundStep registry D r cs ps).toPlan = true := by
  -- the plan of the step with every sub-plan kept, as the search found it
  have hfound : planKept registry D next ctx (.reduce r (ps.map FoundPlan.toPlan)) = true :=
    planKept_reduce_of_forall hpr (by simpa using hl) hr₁ hr₂ hr₃ fun i c q hc hq => by
      rw [List.getElem?_map] at hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      exact hsub i c q' hc hq'
  unfold foundStep
  split
  · simpa [FoundPlan.toPlan, FoundPlan.steps, chainPlan] using hfound
  · simp only [FoundPlan.toPlan, FoundPlan.steps, List.map_nil, chainPlan]
    -- the closers of the leaves are read at the cases; the plans stay as they are
    have hl' : cs.length = (List.zipWith (FoundPlan.withHints registry D) cs ps).length := by
      simp [hl]
    have hsub' : ∀ (i : Nat) (c : Supply × Ctx Sig) (q : FoundPlan Sig), cs[i]? = some c →
        (List.zipWith (FoundPlan.withHints registry D) cs ps)[i]? = some q →
          planKept registry D c.1 c.2 q.toPlan = true := by
      intro i c q hc hq
      rw [List.getElem?_zipWith, hc] at hq
      cases hp : ps[i]? with
      | none => simp [hp] at hq
      | some q' =>
          simp only [hp, Option.some.injEq] at hq
          subst hq
          rw [FoundPlan.withHints_toPlan]
          exact hsub i c q' hc hp
    exact planKept_reduce_of_forall hpr (settleChains_length cs _ hl').symm hr₁ hr₂ hr₃
      (settleChains_kept _ hsub' hl')

mutual
/-- **Every plan the search returns from a state is one it keeps there** (`planKept`: its
judgement, `planChecksR`, accepts it, and its steps' data apply no destructor, have no name
with a prime and have every application at its arity), from a state with the invariant whose
decision is the model's step, at a context the checker reaches whose supply bounds it, where the
search's moves supply no such name at the contexts the checker reaches (`SearchNamesUnprimed`): by
induction along the search, step by step. -/
theorem goGreedy_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) {ctx₀ : Ctx Sig} (hsn : SearchNamesUnprimed registry D ctx₀)
    (budget : Option Nat) (fuel : Nat) (S : SearchState Sig X.T) (d : Decision Sig)
    (hinv : X.Inv S) (hd : d.toStep = searchStep registry D S.next S.ctx S.memo)
    (hreach : Reached registry D ctx₀ S.ctx) (hnext : S.next.Bounds S.ctx)
    {p : Thunk (FoundPlan Sig)} (h : (goGreedy X budget fuel S d).1 = .ok p) :
    planKept registry D S.next S.ctx p.get.toPlan = true := by
  obtain ⟨hcl, -, -⟩ := searchStep_of_step hd
  cases hs : step X S d with
  | closed q =>
      rw [goGreedy_closed hs] at h
      cases h
      exact searchStep_closes_kept (hcl q hs)
  | stuck => rw [goGreedy_stuck hs] at h; cases h
  | move r cases t =>
      cases hf : fuelAfter (S.memo.freeStep S.ctx r) fuel with
      | none => rw [goGreedy_outOfFuel hs hf] at h; cases h
      | some fuel' =>
          rw [goGreedy_move hs hf] at h
          exact goGreedyTree_kept X hsn budget fuel' _ S t.get _ (step_sound hinv hd hs) hreach
            hnext h
termination_by (fuel, freeRunBound - S.memo.freeRun, 0, 0)
decreasing_by exact runFloor_lt hf _ _ _ _

/-- **Every plan the search returns from a step's tree is one it keeps** at the state where the
tree stands. -/
theorem goGreedyTree_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) {ctx₀ : Ctx Sig} (hsn : SearchNamesUnprimed registry D ctx₀)
    (budget : Option Nat) (fuel k : Nat) (S : SearchState Sig X.T)
    (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun) (hsound : t.Sound X S)
    (hreach : Reached registry D ctx₀ S.ctx) (hnext : S.next.Bounds S.ctx)
    {p : Thunk (FoundPlan Sig)} (h : (goGreedyTree X budget fuel k t ht).1 = .ok p) :
    planKept registry D S.next S.ctx p.get.toPlan = true := by
  match t with
  | .open q =>
      have _hk := ht.open_inv
      rw [goGreedyTree_open] at h
      obtain ⟨hS, hinv, hd⟩ := hsound.open_inv
      subst hS
      exact goGreedy_kept X hsn budget fuel q.2 q.1 hinv hd hreach hnext h
  | .closed q =>
      rw [goGreedyTree_closed] at h
      cases h
      exact searchStep_closes_kept hsound.closed_inv
  | .reduce next ctx r cases subs =>
      rw [goGreedyTree_reduce] at h
      dsimp only at h
      obtain ⟨rfl, rfl, hinv, hmove, hlen, hsub⟩ := hsound.reduce_inv
      -- a move `acceptedMoves` offers, or a substitution of a round
      have hpr : prunedCasesR registry D S.next S.ctx r = some cases :=
        Or.elim hmove (fun h => mem_acceptedMoves_pruned h) fun h => h.pruned
      have hd : r.dataPasses .noDestructor = true :=
        Or.elim hmove (fun h => (dataChecked_of_mem_acceptedMoves h).1) fun h => h.dataPasses _
      have hdu : r.dataPasses (.concrete GTerm.unprimed) = true :=
        Or.elim hmove (fun h => hsn _ _ _ _ hreach h) fun h => h.dataPasses _
      have hdw : r.dataPasses .wellFormed = true :=
        Or.elim hmove (fun h => (dataChecked_of_mem_acceptedMoves h).2) fun h => h.dataPasses _
      -- every case is a context the checker reaches, bounded by its supply
      have hcs : ∀ c ∈ cases, Reached registry D ctx₀ c.2 ∧ c.1.Bounds c.2 := by
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
        intro c hc
        have hc' := (List.mem_filter.mp hc).1
        have hds := Reduction.dataPasses_scope hd hdu hdw
        exact ⟨.step hreach hds hnext hcs hc',
          checkReductionFromG_bounds registry D hnext hcs c hc'⟩
      have hcase := goGreedyTreeCases_kept X hsn
        (if budget.isNone && rawMove registry D S.ctx S.next r then some rawLeafBound
          else budget) fuel k subs ht.subs
      unfold stepResult at h
      split at h
      · cases h
      · rename_i subs' hc
        split at h
        · rename_i hn
          cases h
          have hres := combineBranches_ok_map hc
          simp only [beq_iff_eq] at hn
          show planKept registry D S.next S.ctx
            (foundStep registry D r cases (subs'.map (·.get))).toPlan = true
          -- each sub-plan is kept at its case
          refine foundStep_kept hpr (by simpa using hn.symm) hd hdu hdw ?_
          intro i c q hc' hq
          rw [List.getElem?_map] at hq
          obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
          have hi : (goGreedyTreeCases X
              (if budget.isNone && rawMove registry D S.ctx S.next r then some rawLeafBound
                else budget) fuel k subs ht.subs).1[i]? = some (.ok q') := by
            rw [hres, List.getElem?_map, hq']
            rfl
          obtain ⟨t', ht', hp⟩ := hcase i q' hi
          obtain ⟨hr', hb'⟩ := hcs c (List.mem_of_getElem? hc')
          exact hp _ (hsub i c t' hc' ht') hr' hb'
        · cases h
termination_by (fuel, freeRunBound - k, 1, sizeOf t)
decreasing_by
  all_goals first
    | exact open_lex _ _ _ _ _hk
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [Steps.reduce.sizeOf_spec]; omega)))

/-- **The plans the trees of a move's cases give**: the `i`-th result is the `i`-th tree's, and a
plan there is one the search keeps at the state where the tree stands, where that state's context
is one the checker reaches, bounded by its supply. -/
theorem goGreedyTreeCases_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) {ctx₀ : Ctx Sig} (hsn : SearchNamesUnprimed registry D ctx₀)
    (budget : Option Nat) (fuel k : Nat)
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    ∀ (i : Nat) (p : Thunk (FoundPlan Sig)),
      (goGreedyTreeCases X budget fuel k ts h).1[i]? = some (.ok p) →
      ∃ t, ts[i]? = some t ∧ ∀ S : SearchState Sig X.T, t.Sound X S →
        Reached registry D ctx₀ S.ctx → S.next.Bounds S.ctx →
        planKept registry D S.next S.ctx p.get.toPlan = true := by
  intro i p hi
  match ts with
  | [] => simp [goGreedyTreeCases_nil] at hi
  | t :: ts =>
      rw [goGreedyTreeCases_cons] at hi
      dsimp only at hi
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          refine ⟨t, rfl, fun S hsound hreach hnext => ?_⟩
          exact goGreedyTree_kept X hsn budget (caseFuel budget fuel) k S t _ hsound hreach hnext hi
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨t', ht', hp⟩ := goGreedyTreeCases_kept X hsn _ fuel k ts _ j p hi
          exact ⟨t', by simpa using ht', hp⟩
termination_by (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  all_goals first
    | exact caseFuel_lex_size _ _ _ _ _ (by simp only [List.cons.sizeOf_spec]; omega)
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
end

/-- **The plan `certify`'s search finds is one it keeps at the root** (`planKept`), from the
root's ceilings, where the data has no graph source and the search's moves supply no name with a
prime at the contexts the checker reaches. -/
theorem synthPlanE_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig} {p : Plan Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (h : synthPlanE registry D fuel ctx₀ = .ok p) :
    planKept registry D (Supply.ofCtx ctx₀) ctx₀ p = true := by
  simp only [synthPlanE] at h
  cases hg : (goGreedyFrom (StateSpec.none registry D) none fuel (Supply.ofCtx ctx₀) ctx₀
      {}).1 with
  | error ls => simp [hg, Except.map] at h
  | ok pt =>
      simp only [hg, Except.map, Except.ok.injEq] at h
      subst h
      obtain ⟨hinv, hd⟩ := start_decide (StateSpec.none registry D) (Supply.ofCtx ctx₀) ctx₀ {}
      exact settleChain_kept (goGreedy_kept (StateSpec.none registry D) hsn none fuel _ _ hinv hd
        .seed (Supply.ofCtx_bounds ctx₀) hg)

/-- **`leafPlanOf` converts the plan `certify`'s search finds**: with an explicit leaf for every
case, each hinted, from the root's ceilings, as `leafPlanData` asks. -/
theorem synthPlanE_leafPlanOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig} {p : Plan Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (h : synthPlanE registry D fuel ctx₀ = .ok p) :
    ∃ lp acc, leafPlanOf registry D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc) :=
  let ⟨lp, acc, h, _⟩ :=
    leafPlanOf_of_planChecksR false p {} _ _ (planKept_iff.mp (synthPlanE_kept hsn h)).1
  ⟨lp, acc, h⟩

/-! ## The leaves of the plan are contexts the checker reaches -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A leaf recorded after others is one of them, or the new one. -/
theorem LeafAcc.mem_add {acc : LeafAcc Sig} {h : LeafHint} {c : Option NamedCloser}
    {ctx : Ctx Sig} {x : Ctx Sig × LeafHint × Option NamedCloser}
    (hx : x ∈ (acc.add h c ctx).leaves.toList) : x ∈ acc.leaves.toList ∨ x.1 = ctx := by
  simp only [LeafAcc.add, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr rfl

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

mutual
/-- **The leaves `leafPlanOf` records are contexts the checker reaches** (`Reached`), from a
context it reaches whose supply bounds it, where the data of the plan's steps pass the shape
tests of the scope: each is a case of a reduction the checker accepts, case
after case down the plan, as `checkLeafPlanFrom_reached` says of the plan checker's leaves. -/
theorem leafPlanOf_reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (openLeaves : Bool)
    :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig) (lp : LeafPlan Sig)
      (acc' : LeafAcc Sig),
      leafPlanOf registry D openLeaves acc next ctx p = some (lp, acc') →
      p.dataPasses ShapeTest.scope = true → next.Bounds ctx → Reached registry D ctx₀ ctx →
      ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨ Reached registry D ctx₀ x.1
  | .close _, acc, next, ctx, lp, acc', h, _, _, hctx => by
      simp only [leafPlanOf] at h
      have key : ∀ hh c, acc' = acc.add hh c ctx →
          ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨ Reached registry D ctx₀ x.1 := by
        rintro hh c rfl x hx
        rcases LeafAcc.mem_add hx with hx | hx
        · exact .inl hx
        · exact .inr (hx ▸ hctx)
      split at h
      · cases h
        exact key _ _ rfl
      · split at h
        · cases h
          exact key _ _ rfl
        · cases h
  | .reduce r cases, acc, next, ctx, lp, acc', h, hd, hnext, hctx => by
      simp only [Plan.dataPasses, Bool.and_eq_true] at hd
      simp only [leafPlanOf] at h
      cases hcs : checkReductionFromG registry D next ctx r with
      | none => simp [hcs] at h
      | some cs =>
          cases hl : leafPlanOfList registry D openLeaves acc cs cases with
          | none => simp [hcs, hl] at h
          | some res =>
              obtain ⟨subs, acc''⟩ := res
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some] at h
              split at h
              · cases h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact leafPlanOfList_reached openLeaves cs cases acc subs acc'' hl hd.2
                fun c hc =>
                  ⟨.step hctx hd.1 hnext hcs hc,
                  checkReductionFromG_bounds registry D hnext hcs c hc⟩
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_reached`: the cases, each reached and bounded by its supply. -/
theorem leafPlanOfList_reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (openLeaves : Bool)
    :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig)
      (lps : List (LeafPlan Sig)) (acc' : LeafAcc Sig),
      leafPlanOfList registry D openLeaves acc cs ps = some (lps, acc') →
      Plan.dataPassesList ShapeTest.scope ps = true →
      (∀ c ∈ cs, Reached registry D ctx₀ c.2 ∧ c.1.Bounds c.2) →
      ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨ Reached registry D ctx₀ x.1
  | [], [], acc, lps, acc', h, _, _ => by
      simp only [leafPlanOfList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact fun x hx => .inl hx
  | [], _ :: _, _, _, _, h, _, _ => by simp [leafPlanOfList] at h
  | br :: brs, [], acc, lps, acc', h, hd, hcs => by
      have hbr := hcs br List.mem_cons_self
      have hbrs := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      by_cases hp : prunedCase registry br.2 = true
      · simp only [leafPlanOfList, hp, ite_true] at h
        cases hh : leafHint registry D br.2 with
        | none => simp [hh] at h
        | some hc =>
            obtain ⟨hh', c⟩ := hc
            cases hr : leafPlanOfList registry D openLeaves (acc.add hh' (some c) br.2) brs
                [] with
            | none => simp [hh, hr] at h
            | some res =>
                obtain ⟨subs, acc''⟩ := res
                simp only [hh, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_reached openLeaves brs [] _ subs acc'' hr hd hbrs x hx
                  with hx | hx
                · rcases LeafAcc.mem_add hx with hx | hx
                  · exact .inl hx
                  · exact .inr (hx ▸ hbr.1)
                · exact .inr hx
      · simp [leafPlanOfList, hp] at h
  | br :: brs, p :: ps, acc, lps, acc', h, hd, hcs => by
      have hbr := hcs br List.mem_cons_self
      have hbrs := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      simp only [Plan.dataPassesList, Bool.and_eq_true] at hd
      by_cases hp : prunedCase registry br.2 = true
      · simp only [leafPlanOfList, hp, ite_true] at h
        cases hh : leafHint registry D br.2 with
        | none => simp [hh] at h
        | some hc =>
            obtain ⟨hh', c⟩ := hc
            cases hr : leafPlanOfList registry D openLeaves (acc.add hh' (some c) br.2) brs
                (p :: ps) with
            | none => simp [hh, hr] at h
            | some res =>
                obtain ⟨subs, acc''⟩ := res
                simp only [hh, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_reached openLeaves brs (p :: ps) _ subs acc'' hr
                    (by simp [Plan.dataPassesList, hd.1, hd.2]) hbrs x hx with hx | hx
                · rcases LeafAcc.mem_add hx with hx | hx
                  · exact .inl hx
                  · exact .inr (hx ▸ hbr.1)
                · exact .inr hx
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp only [leafPlanOfList, hp', Bool.false_eq_true, ite_false] at h
        cases hsub : leafPlanOf registry D openLeaves acc br.1 br.2 p with
        | none => simp [hsub] at h
        | some res₁ =>
            obtain ⟨sub, acc₁⟩ := res₁
            cases hr : leafPlanOfList registry D openLeaves acc₁ brs ps with
            | none => simp [hsub, hr] at h
            | some res₂ =>
                obtain ⟨subs, acc₂⟩ := res₂
                simp only [hsub, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_reached openLeaves brs ps acc₁ subs acc₂ hr hd.2
                  hbrs x hx with hx | hx
                · exact leafPlanOf_reached openLeaves p acc br.1 br.2 sub acc₁ hsub hd.1
                    hbr.2 hbr.1 x hx
                · exact .inr hx
termination_by cs ps => (sizeOf ps, cs.length)
end

/-- **The leaves of the plan `certify`'s search finds are contexts the checker reaches**, those
`leafPlanOf` hands to Lean's context among them, where the data has no graph source and the
search's moves supply no name with a prime at the contexts the checker reaches: the plan's steps
apply no destructor in their data and have no such name (`synthPlanE_kept`). -/
theorem synthPlanE_leaves_reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (h : synthPlanE registry D fuel ctx₀ = .ok p)
    (hlp : leafPlanOf registry D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc)) :
    ∀ x ∈ acc.leanLeaves, Reached registry D ctx₀ x.1 := by
  intro x hx
  simp only [LeafAcc.leanLeaves, List.mem_filterMap] at hx
  obtain ⟨⟨c, hh, r⟩, hmem, hx⟩ := hx
  have hc : c = x.1 := by
    split at hx
    · cases hx; rfl
    · cases hx
  rcases leafPlanOf_reached false p {} _ ctx₀ lp acc hlp
      (dataPasses_scope_of_planKept (synthPlanE_kept hsn h)) (Supply.ofCtx_bounds ctx₀) .seed _
      hmem with
    hm | hm
  · simp at hm
  · exact hc ▸ hm

/-- **`leafPlanData` gives the plan converted**, where it and its leaves in Lean's context
encode. -/
theorem leafPlanData_ok {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (h : leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx p = some (lp, acc))
    (hp : (encodeLeafPlan registry lp).isSome = true)
    (hl : ∀ x ∈ acc.leanLeaves, (encodeCtx registry x.1).isSome = true) :
    ∃ d, leafPlanData registry D ctx p = .ok d := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := fun x : Ctx Sig × Option NamedCloser => encodeCtx registry x.1)
      acc.leanLeaves hl)
  simp [leafPlanData, h, hd, hls]

/-- **`leafPlanData` gives the plan converted where the registry's tables have every symbol**,
and the leaves it hands to Lean's context name the registry's rules (`encodeLeafPlan_isSome`,
`encodeCtx_isSome`). -/
theorem leafPlanData_ok_of_tables {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig} (ht : TablesComplete registry)
    (h : leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx p = some (lp, acc))
    (hl : ∀ x ∈ acc.leanLeaves, ∀ c ∈ x.1, c.RuleIn registry) :
    ∃ d, leafPlanData registry D ctx p = .ok d :=
  leafPlanData_ok h (encodeLeafPlan_isSome ht lp) fun x hx => encodeCtx_isSome ht (hl x hx)

/-! ## The plan checker accepts the converted plan -/

/-- **The checker returns a hinted leaf as an obligation exactly where it is hinted to Lean's
context**: a leaf hinted to a reflected closer is accepted with none, the closer accepting the
constraints at the positions the hint names (`leafHint_closer_check`). -/
theorem checkLeafPlanFrom_leaf_of_hint {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {h : LeafHint} {c : NamedCloser} (hh : leafHint registry D ctx = some (h, c))
    (next : Supply) :
    checkLeafPlanFrom registry D next ctx (.leaf h) = some (if h = .lean then [ctx] else []) := by
  cases h with
  | lean => simp [checkLeafPlanFrom]
  | closer n keep => simp [checkLeafPlanFrom, leafHint_closer_check hh]

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Recording a leaf adds it to the leaves in Lean's context where it is hinted there. -/
theorem LeafAcc.leanLeaves_add (acc : LeafAcc Sig) (h : LeafHint) (c : Option NamedCloser)
    (ctx : Ctx Sig) :
    (acc.add h c ctx).leanLeaves = acc.leanLeaves ++ if h = .lean then [(ctx, c)] else [] := by
  cases h <;> simp [LeafAcc.add, LeafAcc.leanLeaves]

/-- The statistics of a reduction record no leaf. -/
theorem LeafAcc.leanLeaves_tally (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (cases : List (Plan Sig)) :
    (acc.tally registry D next ctx r cases).leanLeaves = acc.leanLeaves := rfl

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A case the syntactic closer closes is a leaf of the converted plan**, hinted by the oracle,
which the plan checker accepts with the leaf as an obligation where it is hinted to Lean's
context (`checkLeafPlanFrom_leaf_of_hint`); the other cases as `ih` says. -/
theorem checkLeafPlanListFrom_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {openLeaves : Bool} {br : Supply × Ctx Sig} {brs : List (Supply × Ctx Sig)}
    {ps : List (Plan Sig)} {acc acc' : LeafAcc Sig} {lps : List (LeafPlan Sig)}
    (hp : prunedCase registry br.2 = true)
    (h : leafPlanOfList registry D openLeaves acc (br :: brs) ps = some (lps, acc'))
    (ih : ∀ acc₀ lps₀ acc₀', leafPlanOfList registry D openLeaves acc₀ brs ps = some (lps₀, acc₀') →
      ∃ obs, checkLeafPlanListFrom registry D brs lps₀ = some obs ∧
        acc₀'.leanLeaves.map Prod.fst = acc₀.leanLeaves.map Prod.fst ++ obs) :
    ∃ obs, checkLeafPlanListFrom registry D (br :: brs) lps = some obs ∧
      acc'.leanLeaves.map Prod.fst = acc.leanLeaves.map Prod.fst ++ obs := by
  unfold leafPlanOfList at h
  simp only [hp, ite_true] at h
  cases hh : leafHint registry D br.2 with
  | none => simp [hh] at h
  | some hc =>
      obtain ⟨hh', c⟩ := hc
      cases hr : leafPlanOfList registry D openLeaves (acc.add hh' (some c) br.2) brs ps with
      | none => simp [hh, hr] at h
      | some res =>
          obtain ⟨subs, acc''⟩ := res
          simp only [hh, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨obs, hchk, hobs⟩ := ih _ subs acc'' hr
          refine ⟨(if hh' = .lean then [br.2] else []) ++ obs,
            by simp [checkLeafPlanListFrom, checkLeafPlanFrom_leaf_of_hint hh, hchk], ?_⟩
          rw [hobs, LeafAcc.leanLeaves_add]
          cases hh' <;> simp

mutual
/-- **The plan checker accepts the plan `leafPlanOf` converts, with the leaves it hands to Lean's
context as the obligations**: from the supply the conversion starts from, `checkLeafPlanFrom`
accepts the converted plan, and the obligations it returns are the leaves the conversion records
in Lean's context, in their order.  The conversion walks the plan as the checker does: the same
reduction (`checkReductionFromG`) from the same supply gives the same cases, a pruned case is a
leaf of its own on both sides, and a leaf hinted to a reflected closer is one the closer accepts
(`leafHint_closer_check`).  The same holds of a plan given by hand (`openLeaves`): a leaf no test
closes is then one of the obligations. -/
theorem checkLeafPlanFrom_leafPlanOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig) (lp : LeafPlan Sig)
      (acc' : LeafAcc Sig),
      leafPlanOf registry D openLeaves acc next ctx p = some (lp, acc') →
      ∃ obs, checkLeafPlanFrom registry D next ctx lp = some obs ∧
        acc'.leanLeaves.map Prod.fst = acc.leanLeaves.map Prod.fst ++ obs
  | .close _, acc, next, ctx, lp, acc', h => by
      simp only [leafPlanOf] at h
      split at h
      · rename_i hh c hl
        cases h
        refine ⟨_, checkLeafPlanFrom_leaf_of_hint hl next, ?_⟩
        rw [LeafAcc.leanLeaves_add]
        cases hh <;> simp
      · split at h
        · cases h
          exact ⟨[ctx], by simp [checkLeafPlanFrom], by simp [LeafAcc.leanLeaves_add]⟩
        · cases h
  | .reduce r cases, acc, next, ctx, lp, acc', h => by
      simp only [leafPlanOf] at h
      cases hcs : checkReductionFromG registry D next ctx r with
      | none => simp [hcs] at h
      | some cs =>
          cases hl : leafPlanOfList registry D openLeaves acc cs cases with
          | none => simp [hcs, hl] at h
          | some res =>
              obtain ⟨subs, acc''⟩ := res
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some] at h
              split at h
              · cases h
              rename_i hg
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨obs, hchk, hobs⟩ :=
                checkLeafPlanListFrom_leafPlanOfList openLeaves cs cases acc subs acc'' hl
              exact ⟨obs, by simp [checkLeafPlanFrom, hcs, hchk, hg],
                by rw [LeafAcc.leanLeaves_tally]; exact hobs⟩
termination_by p => (sizeOf p, 0)
/-- Companion of `checkLeafPlanFrom_leafPlanOf`: the cases, each from its supply, the pruned ones
leaves. -/
theorem checkLeafPlanListFrom_leafPlanOfList {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig)
      (lps : List (LeafPlan Sig)) (acc' : LeafAcc Sig),
      leafPlanOfList registry D openLeaves acc cs ps = some (lps, acc') →
      ∃ obs, checkLeafPlanListFrom registry D cs lps = some obs ∧
        acc'.leanLeaves.map Prod.fst = acc.leanLeaves.map Prod.fst ++ obs
  | [], [], acc, lps, acc', h => by
      simp only [leafPlanOfList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp [checkLeafPlanListFrom], by simp⟩
  | [], _ :: _, _, _, _, h => by simp [leafPlanOfList] at h
  | br :: brs, [], acc, lps, acc', h => by
      by_cases hp : prunedCase registry br.2 = true
      · exact checkLeafPlanListFrom_pruned hp h fun acc₀ lps₀ acc₀' h₀ =>
          checkLeafPlanListFrom_leafPlanOfList openLeaves brs [] acc₀ lps₀ acc₀' h₀
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp [leafPlanOfList, hp'] at h
  | br :: brs, p :: ps, acc, lps, acc', h => by
      by_cases hp : prunedCase registry br.2 = true
      · exact checkLeafPlanListFrom_pruned hp h fun acc₀ lps₀ acc₀' h₀ =>
          checkLeafPlanListFrom_leafPlanOfList openLeaves brs (p :: ps) acc₀ lps₀ acc₀' h₀
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp only [leafPlanOfList, hp', Bool.false_eq_true, ite_false] at h
        cases hsub : leafPlanOf registry D openLeaves acc br.1 br.2 p with
        | none => simp [hsub] at h
        | some res₁ =>
            obtain ⟨sub, acc₁⟩ := res₁
            cases hr : leafPlanOfList registry D openLeaves acc₁ brs ps with
            | none => simp [hsub, hr] at h
            | some res₂ =>
                obtain ⟨subs, acc₂⟩ := res₂
                simp only [hsub, hr, Option.bind_eq_bind, Option.bind_some,
                  Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨obs₁, hchk₁, hobs₁⟩ :=
                  checkLeafPlanFrom_leafPlanOf openLeaves p acc br.1 br.2 sub acc₁ hsub
                obtain ⟨obs₂, hchk₂, hobs₂⟩ :=
                  checkLeafPlanListFrom_leafPlanOfList openLeaves brs ps acc₁ subs acc₂ hr
                exact ⟨obs₁ ++ obs₂, by simp [checkLeafPlanListFrom, hchk₁, hchk₂],
                  by rw [hobs₂, hobs₁, List.append_assoc]⟩
termination_by cs ps => (sizeOf ps, cs.length)
end

/-- **The plan checker accepts the plan `leafPlanOf` converts from the root's ceilings**
(`checkLeafPlan`), with the leaves the conversion hands to Lean's context, in their order, as the
obligations (`checkLeafPlanFrom_leafPlanOf`). -/
theorem checkLeafPlan_leafPlanOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {openLeaves : Bool} {ctx : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (h : leafPlanOf registry D openLeaves {} (Supply.ofCtx ctx) ctx p = some (lp, acc)) :
    checkLeafPlan registry D ctx lp = some (acc.leanLeaves.map Prod.fst) := by
  obtain ⟨obs, hchk, hobs⟩ := checkLeafPlanFrom_leafPlanOf openLeaves p {} _ ctx lp acc h
  have h0 : ({} : LeafAcc Sig).leanLeaves = [] := rfl
  rw [h0, List.map_nil, List.nil_append] at hobs
  rw [hobs]
  exact hchk

/-- **The data `certify` gets is the converted plan the checker accepts**: where `leafPlanData`
gives the data `d`, `d.plan` encodes the plan `leafPlanOf` converts, which the plan checker
accepts with the leaves the conversion hands to Lean's context as the obligations
(`checkLeafPlan_leafPlanOf`), and `d.leaves` encodes those obligations, in their order: the goals
the tactic closes in Lean's context. -/
theorem leafPlanData_accepted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {p : Plan Sig} {d : LeafPlanData}
    (h : leafPlanData registry D ctx p = .ok d) :
    ∃ lp acc, leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx p = some (lp, acc) ∧
      encodeLeafPlan registry lp = some d.plan ∧
      (acc.leanLeaves.map Prod.fst).mapM (encodeCtx registry) = some d.leaves ∧
      checkLeafPlan registry D ctx lp = some (acc.leanLeaves.map Prod.fst) := by
  unfold leafPlanData at h
  cases hlp : leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx p with
  | none => simp [hlp] at h
  | some res =>
      obtain ⟨lp, acc⟩ := res
      cases hdp : encodeLeafPlan registry lp with
      | none => simp [hlp, hdp] at h
      | some dp =>
          cases hls : acc.leanLeaves.mapM (fun x => encodeCtx registry x.1) with
          | none => simp [hlp, hdp, hls] at h
          | some ls =>
              simp only [hlp, hdp, hls, Except.ok.injEq] at h
              subst h
              exact ⟨lp, acc, rfl, hdp, by rw [List.mapM_map]; exact hls,
                checkLeafPlan_leafPlanOf hlp⟩

/-- **An evidence record whose Booleans are the checks' values is the checks' own record**
(`RegistryEvidence.ofChecks`): the rest of a record is proofs.  The search, `leafPlanOf` and the
statements here read the checks' own record.  The kernel checks a plan with the model's record
(`RegistryEvidence`), whose Booleans are literals with the checks' values on every model the
frontend builds (`RegistryEvidence.ofSplit`), so that it is the same record
(`RegistryEvidence.ofSplit_eq_ofChecks`). -/
theorem _root_.Tamalean.Engine.RegistryEvidence.eq_ofChecks {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (E : RegistryEvidence registry) (hkd : E.kdFromOutputs = registry.kdFromOutputsB)
    (hku : E.kuLogged = registry.kuLoggedB) (hkc : E.kuConcluded = registry.kuConcludedB)
    (hio : E.inOnlyFromSend = registry.inOnlyFromSendB)
    (hff : E.frFromFresh = registry.frFromFreshB) (hfo : E.frOnlyFromFr = registry.frOnlyFromFrB) :
    E = RegistryEvidence.ofChecks registry := by
  cases E
  simp only at hkd hku hkc hio hff hfo
  subst hkd hku hkc hio hff hfo
  rfl

/-! ## The converted plan hands no leaf to Lean's context

The conversion of a plan the search found records every leaf with the oracle's hint
(`leafPlanOf_hinted`), and the oracle hints every leaf to a reflected closer
(`leafHint_ne_lean`), so the converted plan hands no leaf to Lean's context
(`leafPlanOf_leanLeaves_nil`). -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Recording a leaf with the oracle's hint keeps every recorded leaf hinted. -/
theorem LeafAcc.mem_add_hinted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {acc : LeafAcc Sig} {h : LeafHint} {c : NamedCloser} {ctx : Ctx Sig}
    (hh : leafHint registry D ctx = some (h, c)) {x : Ctx Sig × LeafHint × Option NamedCloser}
    (hx : x ∈ (acc.add h (some c) ctx).leaves.toList) :
    x ∈ acc.leaves.toList ∨ ∃ c, leafHint registry D x.1 = some (x.2.1, c) ∧ x.2.2 = some c := by
  simp only [LeafAcc.add, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr ⟨c, hh, rfl⟩

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A case the syntactic closer closes is recorded with the oracle's hint**; the other cases as
`ih` says. -/
theorem leafPlanOfList_hinted_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {br : Supply × Ctx Sig} {brs : List (Supply × Ctx Sig)} {ps : List (Plan Sig)}
    {acc acc' : LeafAcc Sig} {lps : List (LeafPlan Sig)}
    (hp : prunedCase registry br.2 = true)
    (h : leafPlanOfList registry D false acc (br :: brs) ps = some (lps, acc'))
    (ih : ∀ acc₀ lps₀ acc₀', leafPlanOfList registry D false acc₀ brs ps = some (lps₀, acc₀') →
      ∀ x ∈ acc₀'.leaves.toList, x ∈ acc₀.leaves.toList ∨
        ∃ c, leafHint registry D x.1 = some (x.2.1, c) ∧ x.2.2 = some c) :
    ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨
      ∃ c, leafHint registry D x.1 = some (x.2.1, c) ∧ x.2.2 = some c := by
  unfold leafPlanOfList at h
  simp only [hp, ite_true] at h
  cases hh : leafHint registry D br.2 with
  | none => simp [hh] at h
  | some hc =>
      obtain ⟨hh', c⟩ := hc
      cases hr : leafPlanOfList registry D false (acc.add hh' (some c) br.2) brs ps with
      | none => simp [hh, hr] at h
      | some res =>
          obtain ⟨subs, acc''⟩ := res
          simp only [hh, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          intro x hx
          rcases ih _ subs acc'' hr x hx with hx | hx
          · exact LeafAcc.mem_add_hinted hh hx
          · exact .inr hx

mutual
/-- **Every leaf `leafPlanOf` records is hinted by the oracle**, for a plan not given by hand: it
is recorded with the oracle's hint (`leafHint`) and the test that judged it closed. -/
theorem leafPlanOf_hinted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig) (lp : LeafPlan Sig)
      (acc' : LeafAcc Sig),
      leafPlanOf registry D false acc next ctx p = some (lp, acc') →
      ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨
        ∃ c, leafHint registry D x.1 = some (x.2.1, c) ∧ x.2.2 = some c
  | .close _, acc, next, ctx, lp, acc', h => by
      simp only [leafPlanOf] at h
      split at h
      · rename_i hh c hl
        cases h
        exact fun x hx => LeafAcc.mem_add_hinted hl hx
      · simp at h
  | .reduce r cases, acc, next, ctx, lp, acc', h => by
      simp only [leafPlanOf] at h
      cases hcs : checkReductionFromG registry D next ctx r with
      | none => simp [hcs] at h
      | some cs =>
          cases hl : leafPlanOfList registry D false acc cs cases with
          | none => simp [hcs, hl] at h
          | some res =>
              obtain ⟨subs, acc''⟩ := res
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some] at h
              split at h
              · cases h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact leafPlanOfList_hinted cs cases acc subs acc'' hl
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_hinted`: the cases, the pruned ones leaves. -/
theorem leafPlanOfList_hinted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig)
      (lps : List (LeafPlan Sig)) (acc' : LeafAcc Sig),
      leafPlanOfList registry D false acc cs ps = some (lps, acc') →
      ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨
        ∃ c, leafHint registry D x.1 = some (x.2.1, c) ∧ x.2.2 = some c
  | [], [], acc, lps, acc', h => by
      simp only [leafPlanOfList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact fun x hx => .inl hx
  | [], _ :: _, _, _, _, h => by simp [leafPlanOfList] at h
  | br :: brs, [], acc, lps, acc', h => by
      by_cases hp : prunedCase registry br.2 = true
      · exact leafPlanOfList_hinted_pruned hp h fun acc₀ lps₀ acc₀' h₀ =>
          leafPlanOfList_hinted brs [] acc₀ lps₀ acc₀' h₀
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp [leafPlanOfList, hp'] at h
  | br :: brs, p :: ps, acc, lps, acc', h => by
      by_cases hp : prunedCase registry br.2 = true
      · exact leafPlanOfList_hinted_pruned hp h fun acc₀ lps₀ acc₀' h₀ =>
          leafPlanOfList_hinted brs (p :: ps) acc₀ lps₀ acc₀' h₀
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp only [leafPlanOfList, hp', Bool.false_eq_true, ite_false] at h
        cases hsub : leafPlanOf registry D false acc br.1 br.2 p with
        | none => simp [hsub] at h
        | some res₁ =>
            obtain ⟨sub, acc₁⟩ := res₁
            cases hr : leafPlanOfList registry D false acc₁ brs ps with
            | none => simp [hsub, hr] at h
            | some res₂ =>
                obtain ⟨subs, acc₂⟩ := res₂
                simp only [hsub, hr, Option.bind_eq_bind, Option.bind_some,
                  Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_hinted brs ps acc₁ subs acc₂ hr x hx with hx | hx
                · exact leafPlanOf_hinted p acc br.1 br.2 sub acc₁ hsub x hx
                · exact .inr hx
termination_by cs ps => (sizeOf ps, cs.length)
end

/-- **The converted plan hands no leaf to Lean's context**, for a plan not given by hand: every
leaf is recorded with the oracle's hint (`leafPlanOf_hinted`), which is a reflected closer
(`leafHint_ne_lean`).  So every leaf of the plan `certify` gets goes to the reflected closer of
the test that judged it closed. -/
theorem leafPlanOf_leanLeaves_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (h : leafPlanOf registry D false {} next ctx p = some (lp, acc)) :
    acc.leanLeaves = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  simp only [LeafAcc.leanLeaves, List.mem_filterMap] at hx
  obtain ⟨⟨l, hh, r⟩, hmem, hx⟩ := hx
  rcases leafPlanOf_hinted p {} next ctx lp acc h _ hmem with hm | ⟨c, hc, -⟩
  · simp at hm
  · split at hx
    · rename_i hl
      rw [beq_iff_eq.mp hl] at hc
      exact leafHint_ne_lean hc
    · cases hx

/-! ## The attack of the first stuck leaf is reported -/

/-- **A leaf's trace is taken exactly when the kernel's Boolean is true on it**: the
construction's trace, on which `Wanted.accepts` is true. -/
theorem leafTrace_eq_ok {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {want : Wanted Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)} :
    leafTrace registry D want l = .ok w ↔
      SolvedForm.build registry l = .ok w ∧ want.accepts registry D w = true := by
  unfold leafTrace
  cases hb : SolvedForm.build registry l with
  | error e => simp
  | ok w' =>
      simp only [Except.ok.injEq]
      by_cases ha : want.accepts registry D w' = true
      · simp only [ha, ite_true, Except.ok.injEq]
        constructor
        · rintro rfl; exact ⟨rfl, ha⟩
        · rintro ⟨rfl, -⟩; rfl
      · simp only [ha, Bool.false_eq_true, ite_false]
        constructor
        · intro h
          split at h
          · cases h
          · split at h <;> cases h
        · rintro ⟨rfl, h⟩; exact absurd h ha

/-- **A trace always encodes**: its values are ground terms (`encTerm_isSome`). -/
theorem encodeWitness_isSome (w : List (StepD Sig)) : (encodeWitness w).isSome = true :=
  mapM_isSome w fun st _ => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encTermList_isSome Sig st.vals)
    simp [hd]

/-- **What `certify`'s search takes at a leaf is the leaf's trace**, on which the kernel's Boolean
is true (`leafTrace_eq_ok`). -/
theorem leafTake_eq_some {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {want : Option (Wanted Sig)} {l : OpenLeaf Sig} {w : List (StepD Sig)} :
    leafTake registry D want l = some w ↔
      ∃ want', want = some want' ∧ leafTrace registry D want' l = .ok w := by
  unfold leafTake
  cases want with
  | none => simp
  | some want' =>
      simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
      cases leafTrace registry D want' l <;> simp [Except.toOption]

/-- **A leaf's trace does not read its path**: the construction reads the leaf's context, and the
certificate of a leaf is read off its nodes (`SolvedForm.certificate`). -/
theorem leafTrace_path {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {want : Wanted Sig}
    (l : OpenLeaf Sig) (p : List (PathStep Sig)) :
    leafTrace registry D want { l with path := p } = leafTrace registry D want l :=
  rfl

/-- **Where the search fails and the first leaf it stopped at for want of a move gives a trace the
kernel's Boolean accepts, `certifyData` returns that trace**, encoded: the search `certify` runs
stops at that leaf (`synthPlanUntil_first`), the leaves before it having run out of fuel, and the
trace encodes. -/
theorem certifyData_trace {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {ls : List (OpenLeaf Sig)}
    {l : OpenLeaf Sig} {w : List (StepD Sig)}
    (h : synthPlanE registry D fuel ctx₀ = .error ls) (hl : ls.find? (!·.fuelOut) = some l)
    (hb : SolvedForm.build registry l = .ok w) (ha : want.accepts registry D w = true) :
    ∃ d, encodeWitness w = some d ∧
      certifyData registry D lemmas fuel ctx₀ raise (some want) probablyFalse =
        .trace d (String.intercalate "\n" (renderTrace registry w)) := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encodeWitness_isSome w)
  have ht : leafTake registry D (some want) { l with path := [] } = some w :=
    leafTake_eq_some.mpr ⟨want, rfl, (leafTrace_path l []).trans (leafTrace_eq_ok.mpr ⟨hb, ha⟩)⟩
  have hu := synthPlanUntil_first h hl ht
  exact ⟨d, hd, by unfold certifyData; rw [hu]; simp [hd]⟩

/-- **`certifyData` reports a failure, where a trace is asked for, only where no leaf gives one**:
where the search fails, the trace of no leaf it stopped at for want of a move, not of fuel, is
accepted (`leafTrace`), whatever the model: the search tries every such leaf, and a leaf whose
trace is rejected does not end it. -/
theorem certifyData_failure_rejected {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {msg : String} {ls : List (OpenLeaf Sig)}
    (h : certifyData registry D lemmas fuel ctx₀ raise (some want) probablyFalse = .failure msg)
    (hs : synthPlanE registry D fuel ctx₀ = .error ls) :
    ∀ l ∈ ls, l.fuelOut = false → ∀ w, leafTrace registry D want l ≠ .ok w := by
  intro l hl hf w hw
  have ht : leafTake registry D (some want) { l with path := [] } = some w :=
    leafTake_eq_some.mpr ⟨want, rfl, (leafTrace_path l []).trans hw⟩
  have hfirst : firstTaken (leafTake registry D (some want)) ls ≠ none := by
    rw [firstTaken, ne_eq, List.findSome?_eq_none_iff]
    intro hall
    have := hall l hl
    rw [ite_eq_right_of_eq_false _ _ (by simp [hf]), ht] at this
    cases this
  obtain ⟨⟨l', w'⟩, hsome⟩ := Option.ne_none_iff_exists'.mp hfirst
  have hu : synthPlanUntil registry D (leafTake registry D (some want)) fuel ctx₀ =
      .error (l', w') := by
    rw [synthPlanUntil_eq, hs]
    simp only [hsome]
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encodeWitness_isSome w')
  unfold certifyData at h
  rw [hu] at h
  simp [hd] at h

/-- **A plan `synthPlanE` finds is `certifyData`'s answer**, converted and encoded, where
`leafPlanData` converts it. -/
theorem certifyData_of_plan {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Option (Wanted Sig)} {probablyFalse : List String} {p : Plan Sig}
    {d : LeafPlanData}
    (h : synthPlanE registry D fuel ctx₀ = .ok p) (hd : leafPlanData registry D ctx₀ p = .ok d) :
    certifyData registry D lemmas fuel ctx₀ raise want probablyFalse = .plan d := by
  unfold certifyData
  rw [synthPlanUntil_of_plan h]
  simp [hd]

/-- **A plan `certifyData` returns is `leafPlanData`'s of the plan the search found.** -/
theorem certifyData_plan {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Option (Wanted Sig)} {probablyFalse : List String} {d : LeafPlanData}
    (h : certifyData registry D lemmas fuel ctx₀ raise want probablyFalse = .plan d) :
    ∃ p, synthPlanE registry D fuel ctx₀ = .ok p ∧ leafPlanData registry D ctx₀ p = .ok d := by
  unfold certifyData at h
  split at h
  · split at h <;> cases h
  · rename_i p hp
    split at h
    · rename_i d' hd
      cases h
      exact ⟨p, synthPlanE_of_until hp, hd⟩
    · cases h
  · dsimp only at h
    repeat' split at h
    all_goals cases h

/-- **A trace `certifyData` returns is one on which the kernel's Boolean is true**
(`Wanted.accepts`), encoded: the trace of the leaf the search stopped at (`take_of_synthPlanUntil`,
`leafTake_eq_some`). -/
theorem certifyData_trace_accepts {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {d : WitnessD} {text : String}
    (h : certifyData registry D lemmas fuel ctx₀ raise (some want) probablyFalse =
      .trace d text) :
    ∃ w, encodeWitness w = some d ∧ want.accepts registry D w = true := by
  unfold certifyData at h
  split at h
  · rename_i l w hu
    split at h
    · rename_i d' hd
      cases h
      obtain ⟨want', hw, ht⟩ := leafTake_eq_some.mp (take_of_synthPlanUntil hu)
      cases hw
      exact ⟨w, hd, (leafTrace_eq_ok.mp ht).2⟩
    · cases h
  · split at h <;> cases h
  · dsimp only at h
    repeat' split at h
    all_goals cases h

/-! ## A search that builds no trace stops at the first stuck leaf -/

/-- **A plan `synthPlanE` finds is `allTracesData`'s answer**, converted and encoded, where
`leafPlanData` converts it: the stop at the first leaf with no move, where no trace is built,
loses no plan. -/
theorem allTracesData_of_plan {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {probablyFalse : List String} {p : Plan Sig} {d : LeafPlanData}
    (h : synthPlanE registry D fuel ctx₀ = .ok p) (hd : leafPlanData registry D ctx₀ p = .ok d) :
    allTracesData registry D lemmas fuel ctx₀ raise probablyFalse = .plan d := by
  unfold allTracesData
  rw [synthPlanUntil_of_plan h]
  simp [hd]

/-- **A plan `allTracesData` returns is `leafPlanData`'s of the plan the search found.** -/
theorem allTracesData_plan {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {probablyFalse : List String} {d : LeafPlanData}
    (h : allTracesData registry D lemmas fuel ctx₀ raise probablyFalse = .plan d) :
    ∃ p, synthPlanE registry D fuel ctx₀ = .ok p ∧ leafPlanData registry D ctx₀ p = .ok d := by
  unfold allTracesData at h
  split at h
  · cases h
  · rename_i p hp
    split at h
    · rename_i d' hd
      cases h
      exact ⟨p, synthPlanE_of_until hp, hd⟩
    · cases h
  · cases h

/-- **Where the plan search fails at a leaf with no move, `allTracesData` reports the first such
leaf**, alone, with the note that the search stopped there: the search that builds no trace
stops at it (`synthPlanUntil_firstLeafStop`). -/
theorem allTracesData_first_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {probablyFalse : List String} {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig}
    (h : synthPlanE registry D fuel ctx₀ = .error ls) (hl : ls.find? (!·.fuelOut) = some l) :
    allTracesData registry D lemmas fuel ctx₀ raise probablyFalse =
      .failure (failureReport registry D fuel raise probablyFalse [stoppedNote]
        (pickFailure registry D (ReusableLemma.seededFormulas lemmas ctx₀) [l])) := by
  unfold allTracesData
  rw [synthPlanUntil_firstLeafStop, h]
  simp only [hl]

end Tamalean.Metatheory.Refutation.Search
