module

public import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.Driver
public import Tamalean.Engine.Search.SearchGoals
import Tamalean.Core.Proof.Constraints.ConstraintSound

/-!
# What `certify` takes from the search

`certify` runs the search compiled (`synthPlanE`) and takes its answer from `certifyData`: the
plan with an explicit leaf for every case (`leafPlanData`, `leafPlanOf`), which the kernel checks,
or, when the search fails, the trace of the first open leaf on which the Boolean the kernel then
evaluates is true (`leafTrace`, `Wanted.accepts`).  This module proves that the glue between the
two loses nothing the search found:

* **The search's plans fit.**  Every plan the search returns is one it keeps at the root
  (`synthPlanE_kept`, `planKept`: its own judgement, `planChecksR`, the checker over the traces
  the criteria keep with the search's pruning and leaf test, accepts it, and its steps' data apply
  no destructor): each move it takes is one the checker accepts with the cases the search
  explored (`mem_acceptedMoves_pruned`), a leaf it closes at once is closed by its leaf test, a
  forbidden pattern, or a closing suffix kept only where that test accepts it
  (`tryCloseSuffixMin_kept`), and a step it drops, or a substitution it respells, is dropped only
  where that test accepts the rest (`dropStep_kept`).  So the minimisation needs no proof: it
  stays untrusted.  A plan the judgement accepts is one `leafPlanOf` converts
  (`leafPlanOf_of_planChecksR`): the oracle hints every leaf the search's tests close, its list of
  tests being theirs (`leafHint_isSome_of_closes`, `leafHint_isSome_of_pruned`).  So `leafPlanOf`
  converts every plan the search returns (`synthPlanE_leafPlanOf`), and the leaves it records are
  contexts the checker reaches (`synthPlanE_leaves_reached`); `leafPlanData` encodes the plan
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
* **An attack the search reaches is reported.**  The open leaves are tried in an order that keeps
  every one (`mem_leavesByPriority`), a leaf's trace is taken exactly when the kernel's Boolean is
  true on it (`leafTrace_eq_ok`), and a trace always encodes (`encodeWitness_isSome`).  So where
  the search fails and one of its leaves gives a trace on which that Boolean is true, `certifyData`
  returns a trace on which it is true (`certifyData_trace`).  On a goal a trace proves, `certify`
  asks `witnessData`, which answers `certifyData`'s answer or a trace on which that Boolean is
  true (`witnessData_cases`).

* **The leaves in Lean's context are the oracle's.**  The conversion records every leaf with the
  oracle's hint (`leafPlanOf_hinted`), so a leaf it hands to Lean's context is one only a test of
  a theory without a reflected closer closes (`leafPlanOf_leanLeaves`: `LeafTest.irreducible`,
  `LeafTest.groupConflict`).  Neither fires in the scope of the completeness statements, so their
  plans hand none there (`synthPlanE_leanLeaves_nil`, in `Completeness.lean`).

The rebuilding of the data as the terms the kernel checks is the tactic's: nothing here says it
succeeds, and a wrong term is one the kernel refuses.  The search and the conversion read the
registry's evidence as the checks themselves (`RegistryEvidence.ofChecks`), and so do the
statements.  The kernel checks with the model's record, which is the same record where its
Booleans are the checks' values (`RegistryEvidence.eq_ofChecks`), as the frontend records them.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The oracle hints every leaf the search closes -/

/-- The oracle's tests, in its order: the reflected closers, then the two tests of a theory. -/
abbrev oracleTests (D : CriteriaData Sig) : List LeafTest :=
  (closerOrder D).map LeafTest.closer ++ [.irreducible, .groupConflict]

/-- **The oracle hints a leaf one of its tests closes**: by the first reflected closer that
closes it, or in Lean's context. -/
theorem leafHint_isSome {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : LeafTest} (hc : c ∈ oracleTests D) (h : c.holds registry D ctx = true) :
    (leafHint registry D ctx).isSome = true := by
  unfold leafHint
  cases h1 : (closerOrder D).find? (·.check registry D ctx) with
  | some c' => simp
  | none =>
      simp only
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
        have := List.find?_eq_none.mp h1 n hn
        simp [LeafTest.holds] at h
        simp [h] at this
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp [h]
        · split <;> simp_all

/-- The search's leaf test is the disjunction of the oracle's tests but the patterns and the
comparison of heads, in its own order. -/
theorem leafCloses_eq_any (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx =
      ([LeafTest.closer .syntactic, .closer .clashEquation, .closer .openContra,
        .closer .sortedClash, .closer .atomDistinct, .closer .timeGuard, .closer .order,
        .closer .cyclic, .closer .slotEq, .closer .adjacent, .closer .occurs, .irreducible,
        .closer .sortConflict, .closer .variantSort, .groupConflict, .closer .freshTwice]).any
        (·.holds registry D ctx) := by
  simp only [leafCloses, LeafTest.holds, NamedCloser.check, readCtx, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_assoc]

/-- **A leaf the search's leaf test or a forbidden pattern of the criteria closes is hinted**: the
search judges a leaf closed by the oracle's tests (`leafCloses`, `patternCloses`). -/
theorem leafHint_isSome_of_closes {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} (h : (leafCloses registry ctx || patternCloses D ctx) = true) :
    (leafHint registry D ctx).isSome = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [leafCloses_eq_any registry D ctx, List.any_eq_true] at h
    obtain ⟨c, hc, hh⟩ := h
    refine leafHint_isSome ?_ hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp [oracleTests, closerOrder]
  · obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    refine leafHint_isSome (c := .closer (.pattern k)) (by simp [oracleTests, closerOrder, hk]) ?_
    simp [LeafTest.holds, NamedCloser.check, hk, hpc]

/-- **A case the search prunes is hinted**: the syntactic closer is the oracle's first test. -/
theorem leafHint_isSome_of_pruned {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} (h : prunedCase registry ctx = true) :
    (leafHint registry D ctx).isSome = true :=
  leafHint_isSome (c := .closer .syntactic) (by simp [oracleTests, closerOrder]) h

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

/-- **The test holds of the constraints it needs** (`leafKeep`), where it holds of the leaf. -/
theorem leafKeep_holds {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : LeafTest} (h : c.holds registry D ctx = true) :
    c.holds registry D (keptWhere (leafKeep registry D (some c) ctx) ctx) = true := by
  refine shrinkMask_holds (holds := fun m => c.holds registry D (keptWhere m ctx)) ?_
  simp only [leafKeepWide]
  split
  · rename_i hw
    rw [keptWhere_map]
    exact (Bool.and_eq_true_iff.mp hw).2
  · rw [keptWhere_map, List.filter_true]
    exact h

/-- **The closer holds of the constraints at the positions it names** (`closerPositions`), where
it holds of the leaf. -/
theorem closerPositions_holds {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {c : NamedCloser} (h : c.check registry D ctx = true) :
    c.check registry D (ctx.atPositions (closerPositions registry D c ctx)) = true := by
  rw [closerPositions, atPositions_maskPositions]
  exact leafKeep_holds (c := .closer c) h

/-- **A leaf the oracle hints to a reflected closer**: the test that judged the leaf closed is
that closer, and the closer holds of the constraints at the positions the hint names. -/
theorem leafHint_closer {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {n : NamedCloser} {keep : List Nat} {c : LeafTest}
    (h : leafHint registry D ctx = some (.closer n keep, c)) :
    c = .closer n ∧ n.check registry D (ctx.atPositions keep) = true := by
  unfold leafHint at h
  split at h
  · rename_i c' hc'
    simp only [Option.some.injEq, Prod.mk.injEq, LeafHint.closer.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    have hf := List.find?_some hc'
    exact ⟨rfl, closerPositions_holds hf⟩
  · split at h
    · simp at h
    · split at h <;> simp at h

/-- **The kernel's closer accepts the positions the oracle names**: at a leaf the oracle hints to
a reflected closer, `checkLeafPlanFrom` evaluates the closer on the constraints at the hint's
positions (`Ctx.atPositions`), and it accepts them (`leafHint_closer`). -/
theorem leafHint_closer_check {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {n : NamedCloser} {keep : List Nat} {c : LeafTest}
    (h : leafHint registry D ctx = some (.closer n keep, c)) :
    n.check registry D (ctx.atPositions keep) = true :=
  (leafHint_closer h).2

/-! ## A plan the search's judgement accepts converts -/

mutual
/-- **A plan the search's judgement accepts is one `leafPlanOf` converts** (`planChecksR`): every
reduction applies, with the cases the plan's sub-plans and the pruned cases make up, and every
leaf is hinted. -/
theorem leafPlanOf_of_planChecksR {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig),
      planChecksR registry D next ctx p = true →
      ∃ lp acc', leafPlanOf registry D openLeaves acc next ctx p = some (lp, acc')
  | .close _, acc, next, ctx, h => by
      have hs := leafHint_isSome_of_closes (D := D) (by simpa [planChecksR] using h)
      obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp hs
      simp [leafPlanOf, he]
  | .reduce r cases, acc, next, ctx, h => by
      simp only [planChecksR] at h
      split at h
      · cases h
      · rename_i ctxs hctxs
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hctxs
        obtain ⟨lps, acc', hl⟩ :=
          leafPlanOfList_of_planChecksListR openLeaves cs cases acc h.1 h.2
        simp [leafPlanOf, hcs, hl]
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_of_planChecksR`: the cases, the pruned ones leaves, the others with
the sub-plans in order. -/
theorem leafPlanOfList_of_planChecksListR {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig),
      (cs.filter (fun br => !prunedCase registry br.2)).length = ps.length →
      planChecksListR registry D (cs.filter (fun br => !prunedCase registry br.2)) ps =
        true →
      ∃ lps acc', leafPlanOfList registry D openLeaves acc cs ps = some (lps, acc')
  | [], [], acc, _, _ => ⟨[], acc, by simp [leafPlanOfList]⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | br :: brs, [], acc, hl, h => by
      by_cases hp : prunedCase registry br.2 = true
      · obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp
          (leafHint_isSome_of_pruned (D := D) hp)
        have hl' : (brs.filter (fun br => !prunedCase registry br.2)).length = 0 := by
          simpa [List.filter_cons, hp] using hl
        obtain ⟨lps, acc', hrest⟩ := leafPlanOfList_of_planChecksListR (D := D)
          openLeaves brs [] (acc.add hh (some cc) br.2) hl'
          (by cases brs.filter _ <;> simp [planChecksListR])
        simp [leafPlanOfList, hp, he, hrest]
      · simp [hp] at hl
  | br :: brs, p :: ps, acc, hl, h => by
      by_cases hp : prunedCase registry br.2 = true
      · obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp
          (leafHint_isSome_of_pruned (D := D) hp)
        have hl' : (brs.filter (fun br => !prunedCase registry br.2)).length = (p :: ps).length :=
          by simpa [List.filter_cons, hp] using hl
        have h' : planChecksListR registry D (brs.filter (fun br => !prunedCase registry br.2))
            (p :: ps) = true := by simpa [List.filter_cons, hp] using h
        obtain ⟨lps, acc', hrest⟩ := leafPlanOfList_of_planChecksListR openLeaves brs (p :: ps)
          (acc.add hh (some cc) br.2) hl' h'
        simp [leafPlanOfList, hp, he, hrest]
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp only [List.filter_cons, hp', Bool.not_false, ite_true, List.length_cons,
          Nat.add_right_cancel_iff, planChecksListR, Bool.and_eq_true] at hl h
        obtain ⟨sub, acc1, hsub⟩ := leafPlanOf_of_planChecksR openLeaves p acc br.1 br.2 h.1
        obtain ⟨lps, acc2, hrest⟩ := leafPlanOfList_of_planChecksListR openLeaves brs ps acc1 hl h.2
        simp [leafPlanOfList, hp', hsub, hrest]
termination_by cs ps => (sizeOf ps, cs.length)
end

/-! ## The search's plans are accepted by its judgement -/

/-- **A step `dropStep` drops, or a substitution it respells, leaves a plan the search keeps**
(`planKept`), where it kept the plan: each is kept only where that test accepts it. -/
theorem dropStep_kept {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig}
    (h : planKept registry D next ctx p = true) :
    planKept registry D next ctx (dropStep registry D next ctx p) = true := by
  unfold dropStep
  split
  · rename_i x t sub
    cases hr : (respell registry D x t next ctx sub).filter
        (planKept registry D next ctx) with
    | none => simpa using h
    | some q =>
        simp only [Option.getD_some]
        exact (Option.filter_eq_some_iff.mp hr).2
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
it (`tryCloseSuffixMin_kept`). -/
theorem searchStep_closes_kept {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {memo : Memo Sig} {q : Plan Sig}
    (h : searchStep registry D next ctx memo = .closes q) :
    planKept registry D next ctx q = true := by
  unfold searchStep at h
  split at h
  · cases h
    rename_i hc
    simpa [planKept, planChecksR, Plan.dataPasses] using hc
  · split at h
    · cases h
      exact tryCloseSuffixMin_kept ‹_›
    · split at h <;> cases h

/-- A step's plans are its results', in order. -/
theorem combineBranches_ok_map {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))}
      {subs : List (Plan Sig)},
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
theorem planChecksListR_of_forall {registry : GRuleRegistry Sig}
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
theorem planKept_iff {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig} :
    planKept registry D next ctx p = true ↔ planChecksR registry D next ctx p = true ∧
      p.dataPasses .noDestructor = true ∧ p.dataPasses (.concrete GTerm.unprimed) = true ∧
        p.dataPasses .wellFormed = true := by
  simp only [planKept, Bool.and_eq_true, and_assoc]

/-- **The data of a plan the search keeps pass the shape tests of the scope.** -/
theorem dataPasses_scope_of_planKept {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig}
    (h : planKept registry D next ctx p = true) : p.dataPasses ShapeTest.scope = true := by
  obtain ⟨-, hd, hn, hw⟩ := planKept_iff.mp h
  exact Plan.dataPasses_inf hd (Plan.dataPasses_inf hw hn)

mutual
/-- **Every plan the search returns from a context is one it keeps there** (`planKept`: its
judgement, `planChecksR`, accepts it, and its steps' data apply no destructor, have no name
with a prime and have every application at its arity), from a context the checker reaches whose supply bounds it, where the search's
moves supply no such name at the contexts the checker reaches (`SearchNamesUnprimed`): by
induction along the search, step by step. -/
theorem goGreedyBudget_kept (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) {ctx₀ : Ctx Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) {p : Plan Sig}
    (hreach : Reached registry D ctx₀ ctx) (hnext : next.Bounds ctx)
    (h : (goGreedyBudget registry D budget fuel next ctx memo).1 = .ok p) :
    planKept registry D next ctx p = true := by
  cases hs : searchStep registry D next ctx memo with
  | closes q =>
      rw [goGreedyBudget_closes hs] at h
      cases h
      exact searchStep_closes_kept hs
  | stuck => rw [goGreedyBudget_stuck hs] at h; cases h
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep ctx r) fuel with
      | none => rw [goGreedyBudget_outOfFuel hs hf] at h; cases h
      | some fuel' =>
          rw [goGreedyBudget_move hs hf] at h
          have hmem := List.mem_of_head? (searchStep_eq_move hs).2
          have hpr : prunedCasesR registry D next ctx r = some cases :=
            mem_acceptedMoves_pruned hmem
          have hd := (dataChecked_of_mem_acceptedMoves hmem).1
          have hdu := hsn _ _ _ _ hreach hmem
          have hdw := (dataChecked_of_mem_acceptedMoves hmem).2
          -- every case is a context the checker reaches, bounded by its supply
          have hcs : ∀ c ∈ cases, Reached registry D ctx₀ c.2 ∧ c.1.Bounds c.2 := by
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
            intro c hc
            have hc' := (List.mem_filter.mp hc).1
            exact ⟨.step hreach (Reduction.dataPasses_scope hd hdu hdw) hnext hcs hc',
              checkReductionFromG_bounds registry D hnext hcs c hc'⟩
          have hcase := goGreedyCases_kept registry D hsn
            (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
              else budget) fuel' (Memo.step registry D ctx memo r next)
            cases hcs
          simp only at h
          unfold stepResult at h
          split at h
          · cases h
          · rename_i subs hc
            split at h
            · rename_i hn
              cases h
              apply dropStep_kept
              have hres := combineBranches_ok_map hc
              simp only [beq_iff_eq] at hn
              -- each sub-plan is kept at its case
              have hsub : ∀ (i : Nat) (c : Supply × Ctx Sig) (q : Plan Sig), cases[i]? = some c →
                  subs[i]? = some q → planKept registry D c.1 c.2 q = true := by
                intro i c q hc' hq
                have hi : (goGreedyCases registry D
                    (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
                      else budget) fuel' (Memo.step registry D ctx memo r next)
                      cases).1[i]? =
                    some (.ok q) := by
                  rw [hres, List.getElem?_map, hq]
                  rfl
                obtain ⟨c', hc'', hq'⟩ := hcase i q hi
                rw [hc'] at hc''
                cases hc''
                exact hq'
              have hsubq : ∀ q ∈ subs, q.dataPasses .noDestructor = true ∧
                  q.dataPasses (.concrete GTerm.unprimed) = true ∧
                  q.dataPasses .wellFormed = true := by
                intro q hq
                obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
                have hil : i < cases.length := by
                  rw [← hn]; exact (List.getElem?_eq_some_iff.mp hi).1
                obtain ⟨c, hc'⟩ : ∃ c, cases[i]? = some c :=
                  ⟨_, List.getElem?_eq_getElem hil⟩
                exact (planKept_iff.mp (hsub i c q hc' hi)).2
              refine planKept_iff.mpr ⟨?_, ?_, ?_, ?_⟩
              · simp only [planChecksR, hpr, Bool.and_eq_true, beq_iff_eq]
                exact ⟨hn.symm, planChecksListR_of_forall _ _ hn.symm fun i c q hc' hq =>
                  (planKept_iff.mp (hsub i c q hc' hq)).1⟩
              · simp only [Plan.dataPasses, hd, Bool.true_and]
                exact Plan.dataPassesList_of_forall _ _ fun q hq => (hsubq q hq).1
              · simp only [Plan.dataPasses, hdu, Bool.true_and]
                exact Plan.dataPassesList_of_forall _ _ fun q hq => (hsubq q hq).2.1
              · simp only [Plan.dataPasses, hdw, Bool.true_and]
                exact Plan.dataPassesList_of_forall _ _ fun q hq => (hsubq q hq).2.2
            · cases h
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **The plans the cases of a step give**: the `i`-th result is the `i`-th case's, and a plan
there is one the search keeps at that case, where each case is a context the checker reaches
bounded by its supply. -/
theorem goGreedyCases_kept (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) {ctx₀ : Ctx Sig} (hsn : SearchNamesUnprimed registry D ctx₀)
    (budget : Option Nat) (fuel : Nat) (memo : Memo Sig)
    (cs : List (Supply × Ctx Sig))
    (hcs : ∀ c ∈ cs, Reached registry D ctx₀ c.2 ∧ c.1.Bounds c.2) :
    ∀ (i : Nat) (p : Plan Sig),
      (goGreedyCases registry D budget fuel memo cs).1[i]? = some (.ok p) →
      ∃ c : Supply × Ctx Sig, cs[i]? = some c ∧ planKept registry D c.1 c.2 p = true := by
  intro i p hi
  match cs with
  | [] => simp [goGreedyCases] at hi
  | c :: cs =>
      rw [goGreedyCases] at hi
      dsimp only at hi
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          have hc := hcs c List.mem_cons_self
          exact ⟨c, rfl, goGreedyBudget_kept registry D hsn budget
            (caseFuel budget fuel) c.1 c.2 _ hc.1 hc.2 hi⟩
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨c', hc', hp⟩ := goGreedyCases_kept registry D hsn _ fuel memo
            cs (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) j p hi
          exact ⟨c', by simpa using hc', hp⟩
termination_by (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  all_goals first
    | exact caseFuel_lex budget fuel _ _
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The plan `certify`'s search finds is one it keeps at the root** (`planKept`), from the
root's ceilings, where the data has no graph source and the search's moves supply no name with a
prime at the contexts the checker reaches. -/
theorem synthPlanE_kept {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig} {p : Plan Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀) (h : synthPlanE registry D fuel ctx₀ = .ok p) :
    planKept registry D (Supply.ofCtx ctx₀) ctx₀ p = true :=
  goGreedyBudget_kept registry D hsn none fuel (Supply.ofCtx ctx₀) ctx₀ {} .seed
    (Supply.ofCtx_bounds ctx₀) h

/-- **`leafPlanOf` converts the plan `certify`'s search finds**: with an explicit leaf for every
case, each hinted, from the root's ceilings, as `leafPlanData` asks. -/
theorem synthPlanE_leafPlanOf {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig} {p : Plan Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀) (h : synthPlanE registry D fuel ctx₀ = .ok p) :
    ∃ lp acc, leafPlanOf registry D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc) :=
  leafPlanOf_of_planChecksR false p {} _ _ (planKept_iff.mp (synthPlanE_kept hsn h)).1

/-! ## The leaves of the plan are contexts the checker reaches -/

/-- A leaf recorded after others is one of them, or the new one. -/
theorem LeafAcc.mem_add {acc : LeafAcc Sig} {h : LeafHint} {c : Option LeafTest}
    {ctx : Ctx Sig} {x : Ctx Sig × LeafHint × Option LeafTest}
    (hx : x ∈ (acc.add h c ctx).leaves.toList) : x ∈ acc.leaves.toList ∨ x.1 = ctx := by
  simp only [LeafAcc.add, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr rfl

mutual
/-- **The leaves `leafPlanOf` records are contexts the checker reaches** (`Reached`), from a
context it reaches whose supply bounds it, where the data of the plan's steps pass the shape
tests of the scope: each is a case of a reduction the checker accepts, case
after case down the plan, as `checkLeafPlanFrom_reached` says of the plan checker's leaves. -/
theorem leafPlanOf_reached {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (openLeaves : Bool) :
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
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact leafPlanOfList_reached openLeaves cs cases acc subs acc'' hl hd.2
                fun c hc => ⟨.step hctx hd.1 hnext hcs hc,
                  checkReductionFromG_bounds registry D hnext hcs c hc⟩
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_reached`: the cases, each reached and bounded by its supply. -/
theorem leafPlanOfList_reached {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (openLeaves : Bool) :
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
theorem synthPlanE_leaves_reached {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (hsn : SearchNamesUnprimed registry D ctx₀) (h : synthPlanE registry D fuel ctx₀ = .ok p)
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
theorem leafPlanData_ok {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (h : leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx p = some (lp, acc))
    (hp : (encodeLeafPlan registry lp).isSome = true)
    (hl : ∀ x ∈ acc.leanLeaves, (encodeCtx registry x.1).isSome = true) :
    ∃ d, leafPlanData registry D ctx p = .ok d := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := fun x : Ctx Sig × Option LeafTest => encodeCtx registry x.1)
      acc.leanLeaves hl)
  simp [leafPlanData, h, hd, hls]

/-- **`leafPlanData` gives the plan converted where the registry's tables have every symbol**,
and the leaves it hands to Lean's context name the registry's rules (`encodeLeafPlan_isSome`,
`encodeCtx_isSome`). -/
theorem leafPlanData_ok_of_tables {registry : GRuleRegistry Sig}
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
theorem checkLeafPlanFrom_leaf_of_hint {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {h : LeafHint} {c : LeafTest} (hh : leafHint registry D ctx = some (h, c))
    (next : Supply) :
    checkLeafPlanFrom registry D next ctx (.leaf h) = some (if h = .lean then [ctx] else []) := by
  cases h with
  | lean => simp [checkLeafPlanFrom]
  | closer n keep => simp [checkLeafPlanFrom, leafHint_closer_check hh]

/-- Recording a leaf adds it to the leaves in Lean's context where it is hinted there. -/
theorem LeafAcc.leanLeaves_add (acc : LeafAcc Sig) (h : LeafHint) (c : Option LeafTest)
    (ctx : Ctx Sig) :
    (acc.add h c ctx).leanLeaves = acc.leanLeaves ++ if h = .lean then [(ctx, c)] else [] := by
  cases h <;> simp [LeafAcc.add, LeafAcc.leanLeaves]

/-- The statistics of a reduction record no leaf. -/
theorem LeafAcc.leanLeaves_tally (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (cases : List (Plan Sig)) :
    (acc.tally registry D next ctx r cases).leanLeaves = acc.leanLeaves := rfl

/-- **A case the syntactic closer closes is a leaf of the converted plan**, hinted by the oracle,
which the plan checker accepts with the leaf as an obligation where it is hinted to Lean's
context (`checkLeafPlanFrom_leaf_of_hint`); the other cases as `ih` says. -/
theorem checkLeafPlanListFrom_pruned {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
theorem checkLeafPlanFrom_leafPlanOf {registry : GRuleRegistry Sig}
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
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨obs, hchk, hobs⟩ :=
                checkLeafPlanListFrom_leafPlanOfList openLeaves cs cases acc subs acc'' hl
              exact ⟨obs, by simp [checkLeafPlanFrom, hcs, hchk],
                by rw [LeafAcc.leanLeaves_tally]; exact hobs⟩
termination_by p => (sizeOf p, 0)
/-- Companion of `checkLeafPlanFrom_leafPlanOf`: the cases, each from its supply, the pruned ones
leaves. -/
theorem checkLeafPlanListFrom_leafPlanOfList {registry : GRuleRegistry Sig}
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
theorem checkLeafPlan_leafPlanOf {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
theorem leafPlanData_accepted {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
(`RegistryEvidence`), which the frontend fills with the values the kernel computes for the checks
(`RegistryEvidence.decided`), so that it is the same record. -/
theorem _root_.Tamalean.Core.RegistryEvidence.eq_ofChecks {registry : GRuleRegistry Sig}
    (E : RegistryEvidence registry) (hkd : E.kdFromOutputs = registry.kdFromOutputsB)
    (hku : E.kuLogged = registry.kuLoggedB) (hkc : E.kuConcluded = registry.kuConcludedB)
    (hio : E.inOnlyFromSend = registry.inOnlyFromSendB)
    (hff : E.frFromFresh = registry.frFromFreshB) (hfo : E.frOnlyFromFr = registry.frOnlyFromFrB) :
    E = RegistryEvidence.ofChecks registry := by
  cases E
  simp only at hkd hku hkc hio hff hfo
  subst hkd hku hkc hio hff hfo
  rfl

/-! ## The leaves the converted plan hands to Lean's context

The conversion of a plan the search found records every leaf with the oracle's hint
(`leafPlanOf_hinted`), so a leaf it hands to Lean's context is one the oracle hints there
(`leafPlanOf_leanLeaves`): no reflected closer closes it, and a test of a theory with a table of
variants or a group does.  `Completeness.lean` shows that neither test fires on a context the
checker reaches from a seed of the scope, so that the converted plan hands no leaf to Lean's
context (`synthPlanE_leanLeaves_nil`). -/

/-- Recording a leaf with the oracle's hint keeps every recorded leaf hinted. -/
theorem LeafAcc.mem_add_hinted {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {acc : LeafAcc Sig} {h : LeafHint} {c : LeafTest} {ctx : Ctx Sig}
    (hh : leafHint registry D ctx = some (h, c)) {x : Ctx Sig × LeafHint × Option LeafTest}
    (hx : x ∈ (acc.add h (some c) ctx).leaves.toList) :
    x ∈ acc.leaves.toList ∨ ∃ c, leafHint registry D x.1 = some (x.2.1, c) ∧ x.2.2 = some c := by
  simp only [LeafAcc.add, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr ⟨c, hh, rfl⟩

/-- **A case the syntactic closer closes is recorded with the oracle's hint**; the other cases as
`ih` says. -/
theorem leafPlanOfList_hinted_pruned {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
theorem leafPlanOf_hinted {registry : GRuleRegistry Sig} {D : CriteriaData Sig} :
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
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact leafPlanOfList_hinted cs cases acc subs acc'' hl
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_hinted`: the cases, the pruned ones leaves. -/
theorem leafPlanOfList_hinted {registry : GRuleRegistry Sig} {D : CriteriaData Sig} :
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

/-- **A leaf the converted plan hands to Lean's context is one the oracle hints there**, for a
plan not given by hand: the oracle hints `.lean` only where no reflected closer closes the leaf,
and the irreducibility test beyond heads or the group conflict does (`leafHint`). -/
theorem leafPlanOf_leanLeaves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (h : leafPlanOf registry D false {} next ctx p = some (lp, acc)) :
    ∀ x ∈ acc.leanLeaves, ∃ c, leafHint registry D x.1 = some (.lean, c) := by
  intro x hx
  simp only [LeafAcc.leanLeaves, List.mem_filterMap] at hx
  obtain ⟨⟨l, hh, r⟩, hmem, hx⟩ := hx
  rcases leafPlanOf_hinted p {} next ctx lp acc h _ hmem with hm | ⟨c, hc, -⟩
  · simp at hm
  · split at hx
    · rename_i hl
      cases hx
      rw [beq_iff_eq.mp hl] at hc
      exact ⟨c, hc⟩
    · cases hx

/-! ## An attack the search reaches is reported -/

/-- What blocks a goal ranks at most 4. -/
theorem Blocked.priority_le (b : Blocked Sig) : b.priority ≤ 4 := by
  cases b <;> simp [Blocked.priority]

/-- **A leaf's rank is at most 5**, so the order in which leaves are tried for a trace drops
none. -/
theorem tableRank_le (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : tableRank registry D l ≤ 5 := by
  simp only [tableRank]
  repeat' split
  all_goals first | omega | exact Nat.le_trans (Blocked.priority_le _) (by omega)

/-- **Every open leaf is tried for a trace** (`leavesByPriority`). -/
theorem mem_leavesByPriority {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {leaves : List (OpenLeaf Sig)} {l : OpenLeaf Sig} (hl : l ∈ leaves) :
    l ∈ leavesByPriority registry D leaves := by
  unfold leavesByPriority
  have hr := tableRank_le registry D l
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map, List.mem_filter,
    beq_iff_eq, Prod.exists]
  exact ⟨tableRank registry D l, by omega, l, tableRank registry D l,
    ⟨⟨l, hl, rfl⟩, rfl⟩, rfl⟩

/-- **A leaf's trace is taken exactly when the kernel's Boolean is true on it**: the
construction's trace, on which `Wanted.accepts` is true. -/
theorem leafTrace_eq_ok {registry : GRuleRegistry Sig}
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

/-- **The first leaf that gives a trace gives `firstTrace`'s**, and where a leaf of the list
gives one, `firstTrace` returns one. -/
theorem firstTrace_ok {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {want : Wanted Sig} :
    ∀ {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig} {w : List (StepD Sig)}, l ∈ ls →
      leafTrace registry D want l = .ok w →
      ∃ w', firstTrace registry D want ls = .ok w' ∧
        ∃ l' ∈ ls, leafTrace registry D want l' = .ok w'
  | l₀ :: ls, l, w, hl, hw => by
      cases h₀ : leafTrace registry D want l₀ with
      | ok w₀ => exact ⟨w₀, by simp [firstTrace, h₀], l₀, List.mem_cons_self, h₀⟩
      | error e =>
          rcases List.mem_cons.mp hl with rfl | hl
          · rw [h₀] at hw; cases hw
          · obtain ⟨w', hw', l', hl', hlw⟩ := firstTrace_ok hl hw
            exact ⟨w', by simp [firstTrace, h₀, hw'], l', List.mem_cons_of_mem _ hl', hlw⟩

/-- **`firstTrace`'s trace is a leaf's.** -/
theorem firstTrace_eq_ok {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {want : Wanted Sig} :
    ∀ {ls : List (OpenLeaf Sig)} {w : List (StepD Sig)},
      firstTrace registry D want ls = .ok w →
      ∃ l ∈ ls, leafTrace registry D want l = .ok w
  | [], w, h => by simp [firstTrace] at h
  | l :: ls, w, h => by
      simp only [firstTrace] at h
      split at h
      · rename_i w' hw
        cases h
        exact ⟨l, List.mem_cons_self, hw⟩
      · split at h
        · rename_i w' hw
          cases h
          obtain ⟨l', hl', h'⟩ := firstTrace_eq_ok hw
          exact ⟨l', List.mem_cons_of_mem _ hl', h'⟩
        · cases h

/-- **A trace always encodes**: its values are ground terms (`encTerm_isSome`). -/
theorem encodeWitness_isSome (w : List (StepD Sig)) : (encodeWitness w).isSome = true :=
  mapM_isSome w fun st _ => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encTermList_isSome Sig st.vals)
    simp [hd]

/-- **Where the search fails at a leaf whose trace the kernel's Boolean accepts, `certifyData`
returns a trace it accepts**: the leaves are tried in an order that keeps them all, the first
whose trace it accepts gives the trace, and the trace encodes. -/
theorem certifyData_trace {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {ls : List (OpenLeaf Sig)}
    {l : OpenLeaf Sig} {w : List (StepD Sig)}
    (h : synthPlanE registry D fuel ctx₀ = .error ls) (hl : l ∈ ls)
    (hb : SolvedForm.build registry l = .ok w) (ha : want.accepts registry D w = true) :
    ∃ w' d text, encodeWitness w' = some d ∧ want.accepts registry D w' = true ∧
      certifyData registry D lemmas fuel ctx₀ raise (some want) probablyFalse =
        .trace d text := by
  obtain ⟨w', hw', l', -, hlw⟩ := firstTrace_ok (mem_leavesByPriority (registry := registry)
    (D := D) hl) (leafTrace_eq_ok.mpr ⟨hb, ha⟩)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encodeWitness_isSome w')
  exact ⟨w', d, String.intercalate "\n" (renderTrace registry w'), hd, (leafTrace_eq_ok.mp hlw).2,
    by simp [certifyData, h, hw', hd]⟩

/-- **`certify` on a goal a trace proves answers what the plan search answers, or a trace the
kernel's Boolean accepts**: `witnessData` takes the trace of the search for a trace (`hunt`) only
where `Wanted.accepts` is true on it, and else answers `certifyData`. -/
theorem witnessData_cases {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} :
    witnessData registry D lemmas fuel ctx₀ raise want probablyFalse =
        certifyData registry D lemmas fuel ctx₀ raise (some want) probablyFalse ∨
      ∃ w d text, encodeWitness w = some d ∧ want.accepts registry D w = true ∧
        witnessData registry D lemmas fuel ctx₀ raise want probablyFalse = .trace d text := by
  unfold witnessData
  split
  · rename_i w _
    by_cases ha : want.accepts registry D w = true
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encodeWitness_isSome w)
      exact .inr ⟨w, d, String.intercalate "\n" (renderTrace registry w), hd, ha,
        by simp [ha, hd]⟩
    · exact .inl (by simp [ha])
  · exact .inl rfl

/-- **A plan `certifyData` returns is `leafPlanData`'s of the plan the search found.** -/
theorem certifyData_plan {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Option (Wanted Sig)} {probablyFalse : List String} {d : LeafPlanData}
    (h : certifyData registry D lemmas fuel ctx₀ raise want probablyFalse = .plan d) :
    ∃ p, synthPlanE registry D fuel ctx₀ = .ok p ∧ leafPlanData registry D ctx₀ p = .ok d := by
  unfold certifyData at h
  split at h
  · rename_i p hp
    split at h
    · rename_i d' hd
      cases h
      exact ⟨p, hp, hd⟩
    · cases h
  · dsimp only at h
    repeat' split at h
    all_goals cases h

/-- **A trace `certifyData` returns is one on which the kernel's Boolean is true**
(`Wanted.accepts`), encoded. -/
theorem certifyData_trace_accepts {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {d : WitnessD} {text : String}
    (h : certifyData registry D lemmas fuel ctx₀ raise (some want) probablyFalse =
      .trace d text) :
    ∃ w, encodeWitness w = some d ∧ want.accepts registry D w = true := by
  unfold certifyData at h
  split at h
  · split at h <;> cases h
  · rename_i ls hls
    simp only [Option.map_some] at h
    split at h
    · rename_i w hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      split at h
      · rename_i d' hd
        cases h
        obtain ⟨_, -, hl⟩ := firstTrace_eq_ok hw.2
        exact ⟨w, hd, (leafTrace_eq_ok.mp hl).2⟩
      · cases h
    · repeat' split at h
      all_goals cases h

end Tamalean.Core.Refutation.Search
