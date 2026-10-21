import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.Driver
import Tamalean.Engine.Search.SearchGoals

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
* **An attack the search reaches is reported.**  The open leaves are tried in an order that keeps
  every one (`mem_leavesByPriority`), a leaf's trace is taken exactly when the kernel's Boolean is
  true on it (`leafTrace_eq_ok`), and a trace always encodes (`encodeWitness_isSome`).  So where
  the search fails and one of its leaves gives a trace on which that Boolean is true, `certifyData`
  returns a trace on which it is true (`certifyData_trace`).  On a goal a trace proves, `certify`
  asks `witnessData`, which answers `certifyData`'s answer or a trace on which that Boolean is
  true (`witnessData_cases`).

Both are about what the search answers, which is only data.  The kernel's check of the plan is the
tactic's, and so are the obligations of the leaves hinted to Lean's context, which `grind` and
`omega` close: nothing here says they do.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The oracle hints every leaf the search closes -/

/-- Every test of the oracle is one Lean's automation stands in for, or a reflected closer. -/
theorem SearchCloser.inLean_or_named (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) (c : SearchCloser) :
    (c.inLean registry D ctx || c.named?.isSome) = true := by
  cases c <;> simp [SearchCloser.inLean, SearchCloser.named?]

/-- The oracle's tests, in its order. -/
abbrev oracleTests (D : CriteriaData Sig) : List SearchCloser :=
  closerOrder ++ [SearchCloser.sortConflict, .groupConflict, .freshTwice] ++
    [SearchCloser.irreducibleHead] ++
    (List.range D.patterns.length).map SearchCloser.pattern

/-- **The oracle hints a leaf one of its tests closes**: in Lean's context, or by the first
reflected closer that closes it. -/
theorem leafHint_isSome {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : SearchCloser} (hc : c ∈ oracleTests D) (h : c.holds registry D ctx = true) :
    (leafHint registry D ctx).isSome = true := by
  unfold leafHint
  cases h1 : firstCloser registry D ctx (·.inLean registry D ctx) with
  | some c' =>
      cases c' <;> try simp
      split <;> simp
  | none =>
      have hin : c.inLean registry D ctx = false := by
        unfold firstCloser at h1
        have := List.find?_eq_none.mp h1 c hc
        simpa [h] using this
      have hn : c.named?.isSome = true := by
        have := SearchCloser.inLean_or_named registry D ctx c
        simpa [hin] using this
      cases h2 : firstCloser registry D ctx (·.named?.isSome) with
      | none =>
          unfold firstCloser at h2
          have := List.find?_eq_none.mp h2 c hc
          simp [hn, h] at this
      | some c' =>
          have := List.find?_some h2
          simp only [Bool.and_eq_true] at this
          obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp this.1
          simp [hn']

/-- The search's leaf test is the disjunction of the oracle's tests but the patterns. -/
theorem leafCloses_eq_any (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx =
      (closerOrder ++ [SearchCloser.sortConflict, .groupConflict, .freshTwice]).any
        (·.holds registry D ctx) := by
  simp only [leafCloses, closerOrder, SearchCloser.holds, List.cons_append, List.nil_append,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

/-- **A leaf the search's leaf test or a forbidden pattern of the criteria closes is hinted**: the
search judges a leaf closed by the oracle's tests (`leafCloses`, `patternCloses`). -/
theorem leafHint_isSome_of_closes {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} (h : (leafCloses registry ctx || patternCloses D ctx) = true) :
    (leafHint registry D ctx).isSome = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [leafCloses_eq_any registry D ctx, List.any_eq_true] at h
    obtain ⟨c, hc, hh⟩ := h
    exact leafHint_isSome (List.mem_append_left _ (List.mem_append_left _ hc)) hh
  · obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    refine leafHint_isSome (c := .pattern k)
      (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)) ?_
    simp [SearchCloser.holds, hk, hpc]

/-- **A case the search prunes is hinted**: the syntactic closer is the oracle's first test. -/
theorem leafHint_isSome_of_pruned {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} (h : prunedCase registry ctx = true) :
    (leafHint registry D ctx).isSome = true :=
  leafHint_isSome (c := .syntactic) (by simp [closerOrder]) h

/-! ## A plan the search's judgement accepts converts -/

mutual
/-- **A plan the search's judgement accepts is one `leafPlanOf` converts** (`planChecksR`): every
reduction applies, with the cases the plan's sub-plans and the pruned cases make up, and every
leaf is hinted. -/
theorem leafPlanOf_of_planChecksR {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig),
      planChecksR registry refs D next ctx p = true →
      ∃ lp acc', leafPlanOf registry refs D openLeaves acc next ctx p = some (lp, acc')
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
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} (openLeaves : Bool) :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig),
      (cs.filter (fun br => !prunedCase registry br.2)).length = ps.length →
      planChecksListR registry refs D (cs.filter (fun br => !prunedCase registry br.2)) ps =
        true →
      ∃ lps acc', leafPlanOfList registry refs D openLeaves acc cs ps = some (lps, acc')
  | [], [], acc, _, _ => ⟨[], acc, by simp [leafPlanOfList]⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | br :: brs, [], acc, hl, h => by
      by_cases hp : prunedCase registry br.2 = true
      · obtain ⟨⟨hh, cc⟩, he⟩ := Option.isSome_iff_exists.mp
          (leafHint_isSome_of_pruned (D := D) hp)
        have hl' : (brs.filter (fun br => !prunedCase registry br.2)).length = 0 := by
          simpa [List.filter_cons, hp] using hl
        obtain ⟨lps, acc', hrest⟩ := leafPlanOfList_of_planChecksListR (refs := refs) (D := D)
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
        have h' : planChecksListR registry refs D (brs.filter (fun br => !prunedCase registry br.2))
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
theorem dropStep_kept {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig}
    (h : planKept registry refs D next ctx p = true) :
    planKept registry refs D next ctx (dropStep registry refs D next ctx p) = true := by
  unfold dropStep
  split
  · rename_i x t sub
    cases hr : (respell registry refs D x t next ctx sub).filter
        (planKept registry refs D next ctx) with
    | none => simpa using h
    | some q =>
        simp only [Option.getD_some]
        exact (Option.filter_eq_some_iff.mp hr).2
  · rename_i r sub _
    split
    · rename_i hc
      simp only [planKept, Plan.dataConstructorOnly, Plan.dataConstructorOnlyList,
        Plan.dataUnprimed, Plan.dataUnprimedList, Plan.dataNamesOnly, Plan.dataNamesOnlyList,
        Bool.and_true, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨hc, h.1.1.2.2⟩, h.1.2.2⟩, h.2.2⟩
    · exact h
  · exact h

/-- **A leaf the search closes at once is closed by a plan it keeps** (`planKept`): by its leaf
test or a forbidden pattern, or by the closing suffix, which is kept only where that test accepts
it (`tryCloseSuffixMin_kept`). -/
theorem searchStep_closes_kept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {memo : Memo Sig} {q : Plan Sig}
    (h : searchStep registry refs D next ctx memo = .closes q) :
    planKept registry refs D next ctx q = true := by
  unfold searchStep at h
  split at h
  · cases h
    rename_i hc
    simpa [planKept, planChecksR, Plan.dataConstructorOnly, Plan.dataUnprimed,
      Plan.dataNamesOnly] using hc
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
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)), cs.length = ps.length →
      (∀ (i : Nat) (c : Supply × Ctx Sig) (p : Plan Sig), cs[i]? = some c → ps[i]? = some p →
        planChecksR registry refs D c.1 c.2 p = true) →
      planChecksListR registry refs D cs ps = true
  | cs, [], _, _ => by cases cs <;> simp [planChecksListR]
  | [], _ :: _, hl, _ => by simp at hl
  | c :: cs, p :: ps, hl, hall => by
      simp only [planChecksListR, Bool.and_eq_true]
      exact ⟨hall 0 c p rfl rfl, planChecksListR_of_forall cs ps (by simpa using hl)
        fun i c' p' h₁ h₂ => hall (i + 1) c' p' h₁ h₂⟩

/-- The steps of the sub-plans apply no destructor in their data where those of each do. -/
theorem Plan.dataConstructorOnlyList_of_forall :
    ∀ (ps : List (Plan Sig)), (∀ p ∈ ps, p.dataConstructorOnly = true) →
      Plan.dataConstructorOnlyList ps = true
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Plan.dataConstructorOnlyList, Bool.and_eq_true]
      exact ⟨h p List.mem_cons_self, Plan.dataConstructorOnlyList_of_forall ps
        fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- The steps of the sub-plans have no name with a prime in their data where those of each have
none. -/
theorem Plan.dataUnprimedList_of_forall :
    ∀ (ps : List (Plan Sig)), (∀ p ∈ ps, p.dataUnprimed = true) →
      Plan.dataUnprimedList ps = true
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Plan.dataUnprimedList, Bool.and_eq_true]
      exact ⟨h p List.mem_cons_self, Plan.dataUnprimedList_of_forall ps
        fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- The steps of the sub-plans write names only in their data where those of each do. -/
theorem Plan.dataNamesOnlyList_of_forall :
    ∀ (ps : List (Plan Sig)), (∀ p ∈ ps, p.dataNamesOnly = true) →
      Plan.dataNamesOnlyList ps = true
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Plan.dataNamesOnlyList, Bool.and_eq_true]
      exact ⟨h p List.mem_cons_self, Plan.dataNamesOnlyList_of_forall ps
        fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- What the search keeps: a plan its judgement accepts whose data apply no destructor, have no
name with a prime and write names only. -/
theorem planKept_iff {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {p : Plan Sig} :
    planKept registry refs D next ctx p = true ↔ planChecksR registry refs D next ctx p = true ∧
      p.dataConstructorOnly = true ∧ p.dataUnprimed = true ∧ p.dataNamesOnly = true := by
  simp only [planKept, Bool.and_eq_true, and_assoc]

mutual
/-- **Every plan the search returns from a context is one it keeps there** (`planKept`: its
judgement, `planChecksR`, accepts it, and its steps' data apply no destructor, have no name with
a prime and write names only), from a context the checker reaches whose supply bounds it, where
the search's moves supply no such name and write names only at the contexts the checker reaches
(`SearchNamesUnprimed`, `SearchNamesOnly`): by induction along the search, step by step. -/
theorem goGreedyBudget_kept (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) {ctx₀ : Ctx Sig}
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) {p : Plan Sig}
    (hreach : Reached registry refs D ctx₀ ctx) (hnext : next.Bounds ctx)
    (h : (goGreedyBudget registry refs D budget fuel next ctx memo).1 = .ok p) :
    planKept registry refs D next ctx p = true := by
  cases hs : searchStep registry refs D next ctx memo with
  | closes q =>
      rw [goGreedyBudget_closes hs] at h
      cases h
      exact searchStep_closes_kept hs
  | stuck => rw [goGreedyBudget_stuck hs] at h; cases h
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none => rw [goGreedyBudget_outOfFuel hs hf] at h; cases h
      | some fuel' =>
          rw [goGreedyBudget_move hs hf] at h
          have hmem := List.mem_of_head? (searchStep_eq_move hs).2
          have hpr : prunedCasesR registry refs D next ctx r = some cases :=
            mem_acceptedMoves_pruned hmem
          have hd : r.dataConstructorOnly = true := dataConstructorOnly_of_mem_acceptedMoves hmem
          have hdu : r.dataUnprimed = true := hsn _ _ _ _ hreach hmem
          have hdo : r.dataNamesOnly = true := hso _ _ _ _ hreach hmem
          -- every case is a context the checker reaches, bounded by its supply
          have hcs : ∀ c ∈ cases, Reached registry refs D ctx₀ c.2 ∧ c.1.Bounds c.2 := by
            obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
            intro c hc
            have hc' := (List.mem_filter.mp hc).1
            exact ⟨.step hreach hd hdu hdo hnext hcs hc',
              checkReductionFromR_bounds registry refs D hnext hcs c hc'⟩
          have hcase := goGreedyCases_kept registry refs D hsn hso
            (if budget.isNone && rawMove registry refs ctx next r then some rawLeafBound
              else budget) fuel' (Memo.step registry refs ctx memo r next)
            (SolvedForm.caseExplanations registry refs next ctx r) cases hcs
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
                  subs[i]? = some q → planKept registry refs D c.1 c.2 q = true := by
                intro i c q hc' hq
                have hi : (goGreedyCases registry refs D
                    (if budget.isNone && rawMove registry refs ctx next r then some rawLeafBound
                      else budget) fuel' (Memo.step registry refs ctx memo r next)
                      (SolvedForm.caseExplanations registry refs next ctx r) cases).1[i]? =
                    some (.ok q) := by
                  rw [hres, List.getElem?_map, hq]
                  rfl
                obtain ⟨c', hc'', hq'⟩ := hcase i q hi
                rw [hc'] at hc''
                cases hc''
                exact hq'
              have hsubq : ∀ q ∈ subs, q.dataConstructorOnly = true ∧ q.dataUnprimed = true ∧
                  q.dataNamesOnly = true := by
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
              · simp only [Plan.dataConstructorOnly, hd, Bool.true_and]
                exact Plan.dataConstructorOnlyList_of_forall _ fun q hq => (hsubq q hq).1
              · simp only [Plan.dataUnprimed, hdu, Bool.true_and]
                exact Plan.dataUnprimedList_of_forall _ fun q hq => (hsubq q hq).2.1
              · simp only [Plan.dataNamesOnly, hdo, Bool.true_and]
                exact Plan.dataNamesOnlyList_of_forall _ fun q hq => (hsubq q hq).2.2
            · cases h
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **The plans the cases of a step give**: the `i`-th result is the `i`-th case's, and a plan
there is one the search keeps at that case, where each case is a context the checker reaches
bounded by its supply. -/
theorem goGreedyCases_kept (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) {ctx₀ : Ctx Sig}
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    (budget : Option Nat) (fuel : Nat) (memo : Memo Sig)
    (anns : List (Option (SolvedForm.Explanation Sig))) (cs : List (Supply × Ctx Sig))
    (hcs : ∀ c ∈ cs, Reached registry refs D ctx₀ c.2 ∧ c.1.Bounds c.2) :
    ∀ (i : Nat) (p : Plan Sig),
      (goGreedyCases registry refs D budget fuel memo anns cs).1[i]? = some (.ok p) →
      ∃ c : Supply × Ctx Sig, cs[i]? = some c ∧ planKept registry refs D c.1 c.2 p = true := by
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
          exact ⟨c, rfl, goGreedyBudget_kept registry refs D hsn hso budget
            (caseFuel budget fuel) c.1 c.2 _ hc.1 hc.2 hi⟩
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨c', hc', hp⟩ := goGreedyCases_kept registry refs D hsn hso _ fuel memo anns.tail
            cs (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) j p hi
          exact ⟨c', by simpa using hc', hp⟩
termination_by (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  all_goals first
    | exact caseFuel_lex budget fuel _ _
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The plan `certify`'s search finds is one it keeps at the root** (`planKept`), from the
root's ceilings, where the search's moves supply no name with a prime and write names only at
the contexts the checker reaches. -/
theorem synthPlanE_kept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} (hsn : SearchNamesUnprimed registry refs D ctx₀)
    (hso : SearchNamesOnly registry refs D ctx₀)
    (h : synthPlanE registry refs D fuel ctx₀ = .ok p) :
    planKept registry refs D (Supply.ofCtx ctx₀) ctx₀ p = true :=
  goGreedyBudget_kept registry refs D hsn hso none fuel (Supply.ofCtx ctx₀) ctx₀ {} .seed
    (Supply.ofCtx_bounds ctx₀) h

/-- **`leafPlanOf` converts the plan `certify`'s search finds**: with an explicit leaf for every
case, each hinted, from the root's ceilings, as `leafPlanData` asks. -/
theorem synthPlanE_leafPlanOf {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} (hsn : SearchNamesUnprimed registry refs D ctx₀)
    (hso : SearchNamesOnly registry refs D ctx₀)
    (h : synthPlanE registry refs D fuel ctx₀ = .ok p) :
    ∃ lp acc, leafPlanOf registry refs D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc) :=
  leafPlanOf_of_planChecksR false p {} _ _ (planKept_iff.mp (synthPlanE_kept hsn hso h)).1

/-! ## The leaves of the plan are contexts the checker reaches -/

/-- A leaf recorded after others is one of them, or the new one. -/
theorem LeafAcc.mem_add {acc : LeafAcc Sig} {h : LeafHint} {c : Option SearchCloser}
    {ctx : Ctx Sig} {x : Ctx Sig × LeafHint × Option SearchCloser}
    (hx : x ∈ (acc.add h c ctx).leaves.toList) : x ∈ acc.leaves.toList ∨ x.1 = ctx := by
  simp only [LeafAcc.add, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr rfl

mutual
/-- **The leaves `leafPlanOf` records are contexts the checker reaches** (`Reached`), from a
context it reaches whose supply bounds it, where the data of the plan's steps apply no
destructor, have no name with a prime and write names only: each is a case of a reduction the
checker accepts, case after case down the plan, as `checkLeafPlanFrom_reached` says of the plan
checker's leaves. -/
theorem leafPlanOf_reached {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (openLeaves : Bool) :
    ∀ (p : Plan Sig) (acc : LeafAcc Sig) (next : Supply) (ctx : Ctx Sig) (lp : LeafPlan Sig)
      (acc' : LeafAcc Sig),
      leafPlanOf registry refs D openLeaves acc next ctx p = some (lp, acc') →
      p.dataConstructorOnly = true → p.dataUnprimed = true → p.dataNamesOnly = true →
      next.Bounds ctx → Reached registry refs D ctx₀ ctx →
      ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨ Reached registry refs D ctx₀ x.1
  | .close _, acc, next, ctx, lp, acc', h, _, _, _, _, hctx => by
      simp only [leafPlanOf] at h
      have key : ∀ hh c, acc' = acc.add hh c ctx →
          ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨ Reached registry refs D ctx₀ x.1 := by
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
  | .reduce r cases, acc, next, ctx, lp, acc', h, hd, hn, hno, hnext, hctx => by
      simp only [Plan.dataConstructorOnly, Bool.and_eq_true] at hd
      simp only [Plan.dataUnprimed, Bool.and_eq_true] at hn
      simp only [Plan.dataNamesOnly, Bool.and_eq_true] at hno
      simp only [leafPlanOf] at h
      cases hcs : checkReductionFromR registry refs D next ctx r with
      | none => simp [hcs] at h
      | some cs =>
          cases hl : leafPlanOfList registry refs D openLeaves acc cs cases with
          | none => simp [hcs, hl] at h
          | some res =>
              obtain ⟨subs, acc''⟩ := res
              simp only [hcs, hl, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact leafPlanOfList_reached openLeaves cs cases acc subs acc'' hl hd.2 hn.2 hno.2
                fun c hc => ⟨.step hctx hd.1 hn.1 hno.1 hnext hcs hc,
                  checkReductionFromR_bounds registry refs D hnext hcs c hc⟩
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf_reached`: the cases, each reached and bounded by its supply. -/
theorem leafPlanOfList_reached {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (openLeaves : Bool) :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (Plan Sig)) (acc : LeafAcc Sig)
      (lps : List (LeafPlan Sig)) (acc' : LeafAcc Sig),
      leafPlanOfList registry refs D openLeaves acc cs ps = some (lps, acc') →
      Plan.dataConstructorOnlyList ps = true → Plan.dataUnprimedList ps = true →
      Plan.dataNamesOnlyList ps = true →
      (∀ c ∈ cs, Reached registry refs D ctx₀ c.2 ∧ c.1.Bounds c.2) →
      ∀ x ∈ acc'.leaves.toList, x ∈ acc.leaves.toList ∨ Reached registry refs D ctx₀ x.1
  | [], [], acc, lps, acc', h, _, _, _, _ => by
      simp only [leafPlanOfList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact fun x hx => .inl hx
  | [], _ :: _, _, _, _, h, _, _, _, _ => by simp [leafPlanOfList] at h
  | br :: brs, [], acc, lps, acc', h, hd, hn, hno, hcs => by
      have hbr := hcs br List.mem_cons_self
      have hbrs := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      by_cases hp : prunedCase registry br.2 = true
      · simp only [leafPlanOfList, hp, ite_true] at h
        cases hh : leafHint registry D br.2 with
        | none => simp [hh] at h
        | some hc =>
            obtain ⟨hh', c⟩ := hc
            cases hr : leafPlanOfList registry refs D openLeaves (acc.add hh' (some c) br.2) brs
                [] with
            | none => simp [hh, hr] at h
            | some res =>
                obtain ⟨subs, acc''⟩ := res
                simp only [hh, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_reached openLeaves brs [] _ subs acc'' hr hd hn hno hbrs x hx
                  with hx | hx
                · rcases LeafAcc.mem_add hx with hx | hx
                  · exact .inl hx
                  · exact .inr (hx ▸ hbr.1)
                · exact .inr hx
      · simp [leafPlanOfList, hp] at h
  | br :: brs, p :: ps, acc, lps, acc', h, hd, hn, hno, hcs => by
      have hbr := hcs br List.mem_cons_self
      have hbrs := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      simp only [Plan.dataConstructorOnlyList, Bool.and_eq_true] at hd
      simp only [Plan.dataUnprimedList, Bool.and_eq_true] at hn
      simp only [Plan.dataNamesOnlyList, Bool.and_eq_true] at hno
      by_cases hp : prunedCase registry br.2 = true
      · simp only [leafPlanOfList, hp, ite_true] at h
        cases hh : leafHint registry D br.2 with
        | none => simp [hh] at h
        | some hc =>
            obtain ⟨hh', c⟩ := hc
            cases hr : leafPlanOfList registry refs D openLeaves (acc.add hh' (some c) br.2) brs
                (p :: ps) with
            | none => simp [hh, hr] at h
            | some res =>
                obtain ⟨subs, acc''⟩ := res
                simp only [hh, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_reached openLeaves brs (p :: ps) _ subs acc'' hr
                    (by simp [Plan.dataConstructorOnlyList, hd.1, hd.2])
                    (by simp [Plan.dataUnprimedList, hn.1, hn.2])
                    (by simp [Plan.dataNamesOnlyList, hno.1, hno.2]) hbrs x hx with hx | hx
                · rcases LeafAcc.mem_add hx with hx | hx
                  · exact .inl hx
                  · exact .inr (hx ▸ hbr.1)
                · exact .inr hx
      · have hp' : prunedCase registry br.2 = false := by simpa using hp
        simp only [leafPlanOfList, hp', Bool.false_eq_true, ite_false] at h
        cases hsub : leafPlanOf registry refs D openLeaves acc br.1 br.2 p with
        | none => simp [hsub] at h
        | some res₁ =>
            obtain ⟨sub, acc₁⟩ := res₁
            cases hr : leafPlanOfList registry refs D openLeaves acc₁ brs ps with
            | none => simp [hsub, hr] at h
            | some res₂ =>
                obtain ⟨subs, acc₂⟩ := res₂
                simp only [hsub, hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                intro x hx
                rcases leafPlanOfList_reached openLeaves brs ps acc₁ subs acc₂ hr hd.2 hn.2 hno.2
                  hbrs x hx with hx | hx
                · exact leafPlanOf_reached openLeaves p acc br.1 br.2 sub acc₁ hsub hd.1 hn.1
                    hno.1 hbr.2 hbr.1 x hx
                · exact .inr hx
termination_by cs ps => (sizeOf ps, cs.length)
end

/-- **The leaves of the plan `certify`'s search finds are contexts the checker reaches**, those
`leafPlanOf` hands to Lean's context among them, where the search's moves supply no name with a
prime and write names only at the contexts the checker reaches: the plan's steps apply no
destructor in their data, have no such name and write names only (`synthPlanE_kept`). -/
theorem synthPlanE_leaves_reached {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    (h : synthPlanE registry refs D fuel ctx₀ = .ok p)
    (hlp : leafPlanOf registry refs D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc)) :
    ∀ x ∈ acc.leanLeaves, Reached registry refs D ctx₀ x.1 := by
  intro x hx
  simp only [LeafAcc.leanLeaves, List.mem_filterMap] at hx
  obtain ⟨⟨c, hh, r⟩, hmem, hx⟩ := hx
  have hc : c = x.1 := by
    split at hx
    · cases hx; rfl
    · cases hx
  have hk := planKept_iff.mp (synthPlanE_kept hsn hso h)
  rcases leafPlanOf_reached false p {} _ ctx₀ lp acc hlp hk.2.1 hk.2.2.1 hk.2.2.2
      (Supply.ofCtx_bounds ctx₀) .seed _ hmem with
    hm | hm
  · simp at hm
  · exact hc ▸ hm

/-- **`leafPlanData` gives the plan converted**, where it and its leaves in Lean's context
encode. -/
theorem leafPlanData_ok {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig}
    (h : leafPlanOf registry refs D false {} (Supply.ofCtx ctx) ctx p = some (lp, acc))
    (hp : (encodeLeafPlan registry lp).isSome = true)
    (hl : ∀ x ∈ acc.leanLeaves, (encodeCtx registry x.1).isSome = true) :
    ∃ d, leafPlanData registry refs D ctx p = .ok d := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp
    (mapM_isSome (f := fun x : Ctx Sig × Option SearchCloser => encodeCtx registry x.1)
      acc.leanLeaves hl)
  simp [leafPlanData, h, hd, hls]

/-- **`leafPlanData` gives the plan converted where the registry's tables have every symbol**,
and the leaves it hands to Lean's context name the registry's rules (`encodeLeafPlan_isSome`,
`encodeCtx_isSome`). -/
theorem leafPlanData_ok_of_tables {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {p : Plan Sig} {lp : LeafPlan Sig} {acc : LeafAcc Sig} (ht : TablesComplete registry)
    (h : leafPlanOf registry refs D false {} (Supply.ofCtx ctx) ctx p = some (lp, acc))
    (hl : ∀ x ∈ acc.leanLeaves, ∀ c ∈ x.1, c.RuleIn registry) :
    ∃ d, leafPlanData registry refs D ctx p = .ok d :=
  leafPlanData_ok h (encodeLeafPlan_isSome ht lp) fun x hx => encodeCtx_isSome ht (hl x hx)

/-! ## An attack the search reaches is reported -/

/-- What blocks a goal ranks at most 4. -/
theorem Blocked.priority_le (b : Blocked Sig) : b.priority ≤ 4 := by
  cases b <;> simp [Blocked.priority]

/-- **A leaf's rank is at most 5**, so the order in which leaves are tried for a trace drops
none. -/
theorem tableRank_le (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : tableRank registry refs D l ≤ 5 := by
  simp only [tableRank]
  repeat' split
  all_goals first | omega | exact Nat.le_trans (Blocked.priority_le _) (by omega)

/-- **Every open leaf is tried for a trace** (`leavesByPriority`). -/
theorem mem_leavesByPriority {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {leaves : List (OpenLeaf Sig)} {l : OpenLeaf Sig} (hl : l ∈ leaves) :
    l ∈ leavesByPriority registry refs D leaves := by
  unfold leavesByPriority
  have hr := tableRank_le registry refs D l
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map, List.mem_filter,
    beq_iff_eq, Prod.exists]
  exact ⟨tableRank registry refs D l, by omega, l, tableRank registry refs D l,
    ⟨⟨l, hl, rfl⟩, rfl⟩, rfl⟩

/-- **A leaf's trace is taken exactly when the kernel's Boolean is true on it**: the
construction's trace, on which `Wanted.accepts` is true. -/
theorem leafTrace_eq_ok {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {want : Wanted Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)} :
    leafTrace registry refs D want l = .ok w ↔
      SolvedForm.build registry refs D l = .ok w ∧ want.accepts registry D w = true := by
  unfold leafTrace
  cases hb : SolvedForm.build registry refs D l with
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
theorem firstTrace_ok {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {want : Wanted Sig} :
    ∀ {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig} {w : List (StepD Sig)}, l ∈ ls →
      leafTrace registry refs D want l = .ok w →
      ∃ w', firstTrace registry refs D want ls = .ok w' ∧
        ∃ l' ∈ ls, leafTrace registry refs D want l' = .ok w'
  | l₀ :: ls, l, w, hl, hw => by
      cases h₀ : leafTrace registry refs D want l₀ with
      | ok w₀ => exact ⟨w₀, by simp [firstTrace, h₀], l₀, List.mem_cons_self, h₀⟩
      | error e =>
          rcases List.mem_cons.mp hl with rfl | hl
          · rw [h₀] at hw; cases hw
          · obtain ⟨w', hw', l', hl', hlw⟩ := firstTrace_ok hl hw
            exact ⟨w', by simp [firstTrace, h₀, hw'], l', List.mem_cons_of_mem _ hl', hlw⟩

/-- **`firstTrace`'s trace is a leaf's.** -/
theorem firstTrace_eq_ok {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {want : Wanted Sig} :
    ∀ {ls : List (OpenLeaf Sig)} {w : List (StepD Sig)},
      firstTrace registry refs D want ls = .ok w →
      ∃ l ∈ ls, leafTrace registry refs D want l = .ok w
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
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {ls : List (OpenLeaf Sig)}
    {l : OpenLeaf Sig} {w : List (StepD Sig)}
    (h : synthPlanE registry refs D fuel ctx₀ = .error ls) (hl : l ∈ ls)
    (hb : SolvedForm.build registry refs D l = .ok w) (ha : want.accepts registry D w = true) :
    ∃ w' d text, encodeWitness w' = some d ∧ want.accepts registry D w' = true ∧
      certifyData registry refs D lemmas fuel ctx₀ raise (some want) probablyFalse =
        .trace d text := by
  obtain ⟨w', hw', l', -, hlw⟩ := firstTrace_ok (mem_leavesByPriority (registry := registry)
    (refs := refs) (D := D) hl) (leafTrace_eq_ok.mpr ⟨hb, ha⟩)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (encodeWitness_isSome w')
  exact ⟨w', d, String.intercalate "\n" (renderTrace registry w'), hd, (leafTrace_eq_ok.mp hlw).2,
    by simp [certifyData, h, hw', hd]⟩

/-- **`certify` on a goal a trace proves answers what the plan search answers, or a trace the
kernel's Boolean accepts**: `witnessData` takes the trace of the search for a trace (`hunt`) only
where `Wanted.accepts` is true on it, and else answers `certifyData`. -/
theorem witnessData_cases {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} :
    witnessData registry refs D lemmas fuel ctx₀ raise want probablyFalse =
        certifyData registry refs D lemmas fuel ctx₀ raise (some want) probablyFalse ∨
      ∃ w d text, encodeWitness w = some d ∧ want.accepts registry D w = true ∧
        witnessData registry refs D lemmas fuel ctx₀ raise want probablyFalse = .trace d text := by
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
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Option (Wanted Sig)} {probablyFalse : List String} {d : LeafPlanData}
    (h : certifyData registry refs D lemmas fuel ctx₀ raise want probablyFalse = .plan d) :
    ∃ p, synthPlanE registry refs D fuel ctx₀ = .ok p ∧ leafPlanData registry refs D ctx₀ p = .ok d := by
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
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (ReusableLemma registry)} {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String}
    {want : Wanted Sig} {probablyFalse : List String} {d : WitnessD} {text : String}
    (h : certifyData registry refs D lemmas fuel ctx₀ raise (some want) probablyFalse =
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
