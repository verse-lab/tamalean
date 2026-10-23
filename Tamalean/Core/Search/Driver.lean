import Tamalean.Engine.Search.Reachable

/-!
# The search takes the steps of its model

`certify`'s search (`synthPlanE`, `goGreedyMin`) is a total function: each step goes down in its
fuel, and else in its run of steps that cost none (`goGreedyBudget`, `Memo.step_lt`).  At each
context it takes the search's step (`searchStep`), which is the step `SearchReachable` takes
(`searchStep_eq_move`), and records it as the model does (`Memo.step`), each case with the
explanation it adds to the certificate (`Memo.withCase`).  So:

* **the leaves it fails with are leaves of `SearchReachable`**, and it stopped at each because it
  has no move there, or because its move costs fuel and none was left, which the leaf's flag
  `fuelOut` says (`synthPlanE_leaves`); and a failure has a leaf.  No bound of the search makes it
  stop with a move left: past each bound it defers the move to a later tier (`deferredMoves`,
  `backstopMoves`), and it explores every case of a step (`goGreedyCases_length`), past the leaf
  budget with no fuel.  So a leaf at which the search has a move left is a leaf out of fuel.  With the two statements of
  `Completeness.lean` this says where `certify`'s search ends (`synthPlanE_never_stuck`, there);
* **with more fuel it gives the same answer, unless it ran out of fuel** (`synthPlanE_more_fuel`):
  a plan it finds it finds with more (`synthPlanE_fuel_le`), and so does a failure at leaves
  where it has no move.  Where it did run out, more fuel can change the leaves it fails with
  in either direction: below an attacker move by the rules or a chain its cases share a budget of
  open leaves (`rawLeafBound`), and past that budget the search explores a case with no fuel.  So
  an earlier case that leaves more open leaves with more fuel leaves a later case with less.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The step -/

/-- **A move of the search is a step of its model**: where the search takes the move `r`, it does
not close the leaf at once, and `r` is the first move `acceptedMoves` offers. -/
theorem searchStep_eq_move {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : searchStep registry refs D next ctx memo = .move r cases) :
    searchCloses registry refs D next ctx = false ∧
      (acceptedMoves registry refs D ctx memo next).head? = some (r, cases) := by
  unfold searchStep at h
  unfold searchCloses
  by_cases hc : (leafCloses registry ctx || patternCloses D ctx) = true
  · simp only [hc, ite_true] at h
    cases h
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    cases hs : tryCloseSuffixMin registry refs D next ctx with
    | some p =>
        rw [hs] at h
        cases h
    | none =>
        rw [hs] at h
        cases hm : acceptedMoves registry refs D ctx memo next with
        | nil =>
            rw [hm] at h
            cases h
        | cons m ms =>
            rw [hm] at h
            obtain ⟨r', cases'⟩ := m
            cases h
            simp only [Bool.not_eq_true] at hc
            simp [hc]

/-- **Where the search has no move, its model has none**: it does not close the leaf at once, and
`acceptedMoves` offers nothing. -/
theorem searchStep_eq_stuck {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {memo : Memo Sig}
    (h : searchStep registry refs D next ctx memo = .stuck) :
    searchCloses registry refs D next ctx = false ∧
      acceptedMoves registry refs D ctx memo next = [] := by
  unfold searchStep at h
  unfold searchCloses
  by_cases hc : (leafCloses registry ctx || patternCloses D ctx) = true
  · simp only [hc, ite_true] at h
    cases h
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    cases hs : tryCloseSuffixMin registry refs D next ctx with
    | some p =>
        rw [hs] at h
        cases h
    | none =>
        rw [hs] at h
        cases hm : acceptedMoves registry refs D ctx memo next with
        | nil =>
            simp only [Bool.not_eq_true] at hc
            simp [hc]
        | cons m ms =>
            rw [hm] at h
            cases h

/-! ## The leaves the search fails with -/

/-- The leaf as `SearchReachable` records it: no flag that says why the search stopped there. -/
def _root_.Tamalean.Core.Refutation.Search.OpenLeaf.reset (l : OpenLeaf Sig) : OpenLeaf Sig :=
  { l with fuelOut := false, unexplored := false }

/-- **The search has a move at the leaf, which costs fuel** (`Memo.freeStep`): where the search
stops when it has none left. -/
def OutOfFuel (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Prop :=
  ∃ r cases, searchStep registry refs D l.next l.ctx l.memo = .move r cases ∧
    l.memo.freeStep registry l.ctx r = false

/-- **A leaf the search fails with, as its model sees it**: a leaf `SearchReachable` reaches from
`ctx₀` (without the flags), at which the search has no move, or a move that costs fuel; the flag
`fuelOut` says which. -/
def DriverLeaf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig) : Prop :=
  SearchReachable registry refs D ctx₀ l.reset ∧
    (searchStep registry refs D l.next l.ctx l.memo = .stuck ∧ l.fuelOut = false ∨
      OutOfFuel registry refs D l ∧ l.fuelOut = true)

/-- The leaves of a step's failure: each is a leaf of the `i`-th result, below the step and the
`k + i`-th case. -/
theorem combineBranches_error {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))}
      {ls : List (OpenLeaf Sig)},
      combineBranches next ctx r n k results = .error ls →
      ∀ l ∈ ls, ∃ (i : Nat) (ls' : List (OpenLeaf Sig)) (l' : OpenLeaf Sig),
        results[i]? = some (Except.error ls') ∧
        l' ∈ ls' ∧ l = { l' with path := ⟨next, ctx, r, k + i, n⟩ :: l'.path }
  | _, [], _, h => by simp [combineBranches] at h
  | k, res :: rest, ls, h => by
      intro l hl
      have ih := @combineBranches_error next ctx r n (k + 1) rest
      cases res with
      | ok p =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps => simp [combineBranches, hr] at h
          | error ls'' =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              obtain ⟨i, ls', l', hi, hl', rfl⟩ := ih hr l hl
              exact ⟨i + 1, ls', l', by simpa using hi, hl', by
                rw [show k + 1 + i = k + (i + 1) by omega]⟩
      | error ls0 =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
              exact ⟨0, ls0, l', rfl, hl', by simp⟩
          | error ls'' =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              rcases List.mem_append.mp hl with hl | hl
              · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
                exact ⟨0, ls0, l', rfl, hl', by simp⟩
              · obtain ⟨i, ls', l', hi, hl', rfl⟩ := ih hr l hl
                exact ⟨i + 1, ls', l', by simpa using hi, hl', by
                  rw [show k + 1 + i = k + (i + 1) by omega]⟩

/-- A step's failure has a leaf where each failure of its results has one. -/
theorem combineBranches_error_ne_nil {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))}
      {ls : List (OpenLeaf Sig)},
      combineBranches next ctx r n k results = .error ls →
      (∀ res ∈ results, ∀ ls', res = .error ls' → ls' ≠ []) → ls ≠ []
  | _, [], _, h, _ => by simp [combineBranches] at h
  | k, res :: rest, ls, h, hne => by
      have ih := @combineBranches_error_ne_nil next ctx r n (k + 1) rest
      cases res with
      | ok p =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps => simp [combineBranches, hr] at h
          | error ls'' =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              exact ih hr fun res hres => hne res (List.mem_cons_of_mem _ hres)
      | error ls0 =>
          have h0 := hne (.error ls0) List.mem_cons_self ls0 rfl
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              simpa using h0
          | error ls'' =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              simp only [ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and]
              exact fun h => absurd h h0

/-- A step's plans: every result is a plan, one for each. -/
theorem combineBranches_ok {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))}
      {subs : List (Plan Sig)},
      combineBranches next ctx r n k results = .ok subs →
      (∀ res ∈ results, ∃ p, res = .ok p) ∧ subs.length = results.length
  | _, [], _, h => by simp [combineBranches] at h; subst h; simp
  | k, res :: rest, subs, h => by
      have ih := @combineBranches_ok next ctx r n (k + 1) rest
      cases res with
      | ok p =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps =>
              simp only [combineBranches, hr, Except.ok.injEq] at h
              subst h
              obtain ⟨hall, hlen⟩ := ih hr
              refine ⟨fun res hres => ?_, by simp [hlen]⟩
              rcases List.mem_cons.mp hres with rfl | hres
              · exact ⟨p, rfl⟩
              · exact hall res hres
          | error ls'' => simp [combineBranches, hr] at h
      | error ls0 =>
          cases hr : combineBranches next ctx r n (k + 1) rest <;> simp [combineBranches, hr] at h

/-! ## The search, step by step

What the search does at a context, one lemma for each kind of step: it closes the leaf, fails with
it (no move, or out of fuel), or takes the move and goes to its cases. -/

/-- No fuel is left after a step that costs some, where none was. -/
theorem fuelAfter_eq_none {free : Bool} {fuel : Nat} (h : fuelAfter free fuel = none) :
    free = false ∧ fuel = 0 := by
  unfold fuelAfter at h
  cases free <;> cases fuel <;> simp_all

/-- More fuel before a step leaves more after it. -/
theorem fuelAfter_mono {free : Bool} {fuel fuel' f : Nat} (h : fuelAfter free fuel = some f)
    (hle : fuel ≤ fuel') : ∃ f', fuelAfter free fuel' = some f' ∧ f ≤ f' := by
  unfold fuelAfter at h ⊢
  cases free <;> cases fuel <;> cases fuel' <;> simp_all <;> omega

section Steps

variable {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
  {D : CriteriaData Sig} {budget : Option Nat} {fuel : Nat} {next : Supply} {ctx : Ctx Sig}
  {memo : Memo Sig}

/-- **A leaf the search closes at once** gives the plan that closes it. -/
theorem goGreedyBudget_closes {p : Plan Sig}
    (hs : searchStep registry refs D next ctx memo = .closes p) :
    goGreedyBudget registry refs D budget fuel next ctx memo = (.ok p, budget) := by
  rw [goGreedyBudget]
  split <;> simp_all

/-- **A leaf where the search has no move** is the failure's one leaf. -/
theorem goGreedyBudget_stuck (hs : searchStep registry refs D next ctx memo = .stuck) :
    goGreedyBudget registry refs D budget fuel next ctx memo =
      (.error [{ next, ctx, memo, fuelOut := false }], budget.map (· - 1)) := by
  rw [goGreedyBudget]
  split <;> simp_all

/-- **A leaf where the search's move costs fuel and none is left** is the failure's one leaf; the
search marks it as not explored where the budget is spent. -/
theorem goGreedyBudget_outOfFuel {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hs : searchStep registry refs D next ctx memo = .move r cases)
    (hf : fuelAfter (memo.freeStep registry ctx r) fuel = none) :
    goGreedyBudget registry refs D budget fuel next ctx memo =
      (.error [{ next, ctx, memo, fuelOut := true, unexplored := budget == some 0 }],
        budget.map (· - 1)) := by
  rw [goGreedyBudget]
  split
  · simp_all
  · simp_all
  · rename_i r' cases' hs'
    rw [hs] at hs'
    cases hs'
    split
    · rfl
    · simp_all

/-- **A move the search takes**: its cases, with the fuel the move leaves and the bookkeeping it
records (`Memo.step`), each with the explanation it adds to the certificate
(`SolvedForm.caseExplanations`), under the budget they share, give the step's result
(`stepResult`). -/
theorem goGreedyBudget_move {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {fuel' : Nat}
    (hs : searchStep registry refs D next ctx memo = .move r cases)
    (hf : fuelAfter (memo.freeStep registry ctx r) fuel = some fuel') :
    goGreedyBudget registry refs D budget fuel next ctx memo =
      (stepResult registry refs D next ctx r cases.length
        (goGreedyCases registry refs D
          (if budget.isNone && rawMove registry refs D ctx next r then some rawLeafBound else budget)
          fuel' (Memo.step registry refs D ctx memo r next)
          (SolvedForm.caseExplanations registry refs next ctx r) cases).1,
        if budget.isNone then none else
          (goGreedyCases registry refs D
            (if budget.isNone && rawMove registry refs D ctx next r then some rawLeafBound
              else budget)
            fuel' (Memo.step registry refs D ctx memo r next)
            (SolvedForm.caseExplanations registry refs next ctx r) cases).2) := by
  rw [goGreedyBudget]
  split
  · simp_all
  · simp_all
  · rename_i r' cases' hs'
    rw [hs] at hs'
    cases hs'
    split
    · simp_all
    · rename_i f hf'
      rw [hf] at hf'
      cases hf'
      rfl

end Steps

/-- A step's result is a plan where every case gives one, and there are `n` of them. -/
theorem stepResult_ok {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat}
    {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))} {p : Plan Sig}
    (h : stepResult registry refs D next ctx r n results = .ok p) :
    (∀ res ∈ results, ∃ p, res = .ok p) ∧ results.length = n := by
  unfold stepResult at h
  split at h
  · cases h
  · rename_i subs hc
    obtain ⟨hall, hlen⟩ := combineBranches_ok hc
    split at h
    · rename_i hn
      exact ⟨hall, by simp_all⟩
    · cases h

/-- A step's result is a failure with the leaves of its cases' failures, or with none, where a
case was not explored and the others give plans. -/
theorem stepResult_error {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat}
    {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))} {ls : List (OpenLeaf Sig)}
    (h : stepResult registry refs D next ctx r n results = .error ls) :
    combineBranches next ctx r n 0 results = .error ls ∨
      ((∀ res ∈ results, ∃ p, res = .ok p) ∧ results.length ≠ n) := by
  unfold stepResult at h
  split at h
  · rename_i ls' hc
    cases h
    exact .inl hc
  · rename_i subs hc
    obtain ⟨hall, hlen⟩ := combineBranches_ok hc
    split at h
    · cases h
    · rename_i hn
      exact .inr ⟨hall, by simp_all⟩

/-! ## The budget of open leaves -/

mutual
/-- **A search that finds a plan spends none of its budget**: only a leaf it fails with does. -/
theorem goGreedyBudget_ok_left (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) {p : Plan Sig}
    (h : (goGreedyBudget registry refs D budget fuel next ctx memo).1 = .ok p) :
    (goGreedyBudget registry refs D budget fuel next ctx memo).2 = budget := by
  cases hs : searchStep registry refs D next ctx memo with
  | closes q => rw [goGreedyBudget_closes hs]
  | stuck => rw [goGreedyBudget_stuck hs] at h; cases h
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none => rw [goGreedyBudget_outOfFuel hs hf] at h; cases h
      | some fuel' =>
          rw [goGreedyBudget_move hs hf] at h ⊢
          obtain ⟨hall, -⟩ := stepResult_ok h
          cases budget with
          | none => rfl
          | some b =>
              simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
                at hall ⊢
              exact (goGreedyCases_ok_left registry refs D (some b) fuel' _ _ cases hall)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **Cases that all give a plan spend none of their budget.** -/
theorem goGreedyCases_ok_left (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (memo : Memo Sig) (anns : List (Option (SolvedForm.Explanation Sig)))
    (cs : List (Supply × Ctx Sig))
    (h : ∀ res ∈ (goGreedyCases registry refs D budget fuel memo anns cs).1, ∃ p, res = .ok p) :
    (goGreedyCases registry refs D budget fuel memo anns cs).2 = budget := by
  match cs with
  | [] => simp [goGreedyCases]
  | c :: cs =>
      rw [goGreedyCases] at h ⊢
      obtain ⟨p, hp⟩ := h _ List.mem_cons_self
      have hl := goGreedyBudget_ok_left registry refs D budget (caseFuel budget fuel) c.1 c.2
        (memo.withCase anns.head?.join) hp
      dsimp only at h ⊢
      rw [hl] at h ⊢
      exact goGreedyCases_ok_left registry refs D budget fuel memo anns.tail cs
        (fun res hres => h res (List.mem_cons_of_mem _ hres))
termination_by (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  all_goals first
    | exact caseFuel_lex budget fuel _ _
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The search explores every case of a step**: the cases give one result each. -/
theorem goGreedyCases_length (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (memo : Memo Sig) :
    ∀ (anns : List (Option (SolvedForm.Explanation Sig))) (cs : List (Supply × Ctx Sig)),
      (goGreedyCases registry refs D budget fuel memo anns cs).1.length = cs.length
  | _, [] => by simp [goGreedyCases]
  | anns, c :: cs => by
      rw [goGreedyCases]
      simp only [List.length_cons]
      rw [goGreedyCases_length registry refs D _ fuel memo anns.tail cs]

/-! ## The leaves the search fails with are its model's -/

/-- The leaf at `next`, `ctx`, `memo` whose path is `pre`, with no flag set. -/
abbrev OpenLeaf.at (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) (pre : List (PathStep Sig)) :
    OpenLeaf Sig :=
  { next, ctx, memo, fuelOut := false, path := pre }

mutual
/-- **The leaves the search fails with, from a context its model reaches**, are leaves its model
reaches, each with the path from that context appended to the context's, at which the search
has no move or a move that costs fuel; and the failure has one. -/
theorem goGreedyBudget_leaves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx₀ : Ctx Sig)
    (budget : Option Nat) (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig)
    (pre : List (PathStep Sig))
    (hreach : SearchReachable registry refs D ctx₀ (OpenLeaf.at next ctx memo pre))
    {ls : List (OpenLeaf Sig)}
    (h : (goGreedyBudget registry refs D budget fuel next ctx memo).1 = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry refs D ctx₀ { l with path := pre ++ l.path } := by
  cases hs : searchStep registry refs D next ctx memo with
  | closes q => rw [goGreedyBudget_closes hs] at h; cases h
  | stuck =>
      rw [goGreedyBudget_stuck hs] at h
      cases h
      refine ⟨by simp, fun l hl => ?_⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨by simpa [OpenLeaf.reset] using hreach, .inl ⟨hs, rfl⟩⟩
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          rw [goGreedyBudget_outOfFuel hs hf] at h
          cases h
          refine ⟨by simp, fun l hl => ?_⟩
          rw [List.mem_singleton] at hl
          subst hl
          exact ⟨by simpa [OpenLeaf.reset] using hreach,
            .inr ⟨⟨r, cases, hs, (fuelAfter_eq_none hf).1⟩, rfl⟩⟩
      | some fuel' =>
          rw [goGreedyBudget_move hs hf] at h
          obtain ⟨hopen, hhead⟩ := searchStep_eq_move hs
          -- each case is a leaf of the model, below the step, with the explanation it adds
          have hcase := goGreedyCases_leaves registry refs D ctx₀
            (if budget.isNone && rawMove registry refs D ctx next r then some rawLeafBound
              else budget) fuel' (Memo.step registry refs D ctx memo r next)
            (SolvedForm.caseExplanations registry refs next ctx r) cases
          have hchild : ∀ i c, cases[i]? = some c →
              SearchReachable registry refs D ctx₀ (OpenLeaf.at c.1 c.2
                ((Memo.step registry refs D ctx memo r next).withCase
                  (SolvedForm.caseExplanations registry refs next ctx r)[i]?.join)
                (pre ++ [⟨next, ctx, r, i, cases.length⟩])) :=
            fun i c hc => SearchReachable.step hreach hopen hhead hc
          simp only at h
          rcases stepResult_error h with hc | ⟨hall, hlen⟩
          · refine ⟨combineBranches_error_ne_nil hc fun res hres ls' hls' => ?_, fun l hl => ?_⟩
            · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hres
              obtain ⟨c, hc', hp⟩ := hcase i res hi
              exact (hp _ (hchild i c hc') ls' hls').1
            · obtain ⟨i, ls', l', hi, hl', rfl⟩ := combineBranches_error hc l hl
              obtain ⟨c, hc', hp⟩ := hcase i _ hi
              have := (hp _ (hchild i c hc') ls' rfl).2 l' hl'
              simpa using this
          · exact absurd (goGreedyCases_length registry refs D _ fuel' _ _ cases) hlen
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **The leaves the cases of a step fail with**: the `i`-th result is the `i`-th case's, with
the `i`-th explanation of `anns`, and its leaves are as `goGreedyBudget_leaves` says, from that
case. -/
theorem goGreedyCases_leaves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx₀ : Ctx Sig)
    (budget : Option Nat) (fuel : Nat) (memo : Memo Sig)
    (anns : List (Option (SolvedForm.Explanation Sig))) (cs : List (Supply × Ctx Sig)) :
    ∀ (i : Nat) (res : Except (List (OpenLeaf Sig)) (Plan Sig)),
      (goGreedyCases registry refs D budget fuel memo anns cs).1[i]? = some res →
      ∃ c : Supply × Ctx Sig, cs[i]? = some c ∧ ∀ pre,
        SearchReachable registry refs D ctx₀ (OpenLeaf.at c.1 c.2 (memo.withCase anns[i]?.join)
          pre) →
        ∀ ls : List (OpenLeaf Sig), res = .error ls →
          ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry refs D ctx₀ { l with path := pre ++ l.path } := by
  intro i res hi
  match cs with
  | [] => simp [goGreedyCases] at hi
  | c :: cs =>
      rw [goGreedyCases] at hi
      dsimp only at hi
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          refine ⟨c, rfl, fun pre hreach ls hls => ?_⟩
          rw [← List.head?_eq_getElem?] at hreach
          exact goGreedyBudget_leaves registry refs D ctx₀ budget (caseFuel budget fuel) c.1 c.2
            _ pre hreach hls
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨c', hc', hp⟩ :=
            goGreedyCases_leaves registry refs D ctx₀ _ fuel memo anns.tail cs j res hi
          rw [List.getElem?_tail] at hp
          exact ⟨c', by simpa using hc', hp⟩
termination_by (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  all_goals first
    | exact caseFuel_lex budget fuel _ _
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The leaves `certify`'s search fails with are its model's** (`SearchReachable`, without the
flags), and at each it has no move, or a move that costs fuel, where it found none left; and a
failure has a leaf. -/
theorem synthPlanE_leaves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig}
    {ls : List (OpenLeaf Sig)} (h : synthPlanE registry refs D fuel ctx₀ = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry refs D ctx₀ l := by
  have := goGreedyBudget_leaves registry refs D ctx₀ none fuel (Supply.ofCtx ctx₀) ctx₀ {}
    [] SearchReachable.root h
  simpa using this

/-! ## More fuel: the same answer, unless the fuel ran out -/

/-- **The search did not run out of fuel**: it found a plan, or at every leaf it fails with it has
no move. -/
def NoFuelStop (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) → Prop
  | .ok _ => True
  | .error ls => ∀ l ∈ ls, searchStep registry refs D l.next l.ctx l.memo = .stuck

/-- A leaf of a result's failure is, with a step on its path, a leaf of the step's failure. -/
theorem combineBranches_error_mem {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))}
      {ls : List (OpenLeaf Sig)},
      combineBranches next ctx r n k results = .error ls →
      ∀ res ∈ results, ∀ ls' l', res = .error ls' → l' ∈ ls' →
        ∃ st, ({ l' with path := st :: l'.path } : OpenLeaf Sig) ∈ ls
  | _, [], _, _, _, hres, _, _, _, _ => by simp at hres
  | k, res₀ :: rest, ls, h, res, hres, ls', l', hr, hl' => by
      have ih := @combineBranches_error_mem next ctx r n (k + 1) rest
      rcases List.mem_cons.mp hres with rfl | hres
      · subst hr
        cases hc : combineBranches next ctx r n (k + 1) rest with
        | ok ps =>
            simp only [combineBranches, hc, Except.error.injEq] at h
            subst h
            exact ⟨_, List.mem_map.mpr ⟨l', hl', rfl⟩⟩
        | error ls'' =>
            simp only [combineBranches, hc, Except.error.injEq] at h
            subst h
            exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨l', hl', rfl⟩)⟩
      · cases hc : combineBranches next ctx r n (k + 1) rest with
        | ok ps =>
            -- no result of `rest` fails
            exact absurd (combineBranches_ok hc).1 fun hall => by
              obtain ⟨p, hp⟩ := hall res hres
              rw [hp] at hr
              cases hr
        | error ls'' =>
            obtain ⟨st, hst⟩ := ih hc res hres ls' l' hr hl'
            cases res₀ with
            | ok p =>
                simp only [combineBranches, hc, Except.error.injEq] at h
                subst h
                exact ⟨st, hst⟩
            | error ls0 =>
                simp only [combineBranches, hc, Except.error.injEq] at h
                subst h
                exact ⟨st, List.mem_append_right _ hst⟩

/-- The results of a step that did not run out of fuel did not either. -/
theorem NoFuelStop.of_stepResult {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat}
    {results : List (Except (List (OpenLeaf Sig)) (Plan Sig))}
    (h : NoFuelStop registry refs D (stepResult registry refs D next ctx r n results)) :
    ∀ res ∈ results, NoFuelStop registry refs D res := by
  intro res hres
  cases hs : stepResult registry refs D next ctx r n results with
  | ok p =>
      obtain ⟨p', hp'⟩ := (stepResult_ok hs).1 res hres
      subst hp'
      trivial
  | error ls =>
      rw [hs] at h
      cases res with
      | ok p => trivial
      | error ls' =>
          intro l' hl'
          rcases stepResult_error hs with hc | ⟨hall, -⟩
          · obtain ⟨st, hst⟩ := combineBranches_error_mem hc _ hres ls' l' rfl hl'
            exact h { l' with path := st :: l'.path } hst
          · obtain ⟨p, hp⟩ := hall _ hres
            cases hp

mutual
/-- **A search that did not run out of fuel gives the same with more**: the same plan, or the same
failure, and the same budget left: its steps are the same, and it took every step it was asked
for. -/
theorem goGreedyBudget_fuel_le (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) {fuel' : Nat}
    (hle : fuel ≤ fuel')
    (h : NoFuelStop registry refs D (goGreedyBudget registry refs D budget fuel next ctx memo).1) :
    goGreedyBudget registry refs D budget fuel' next ctx memo =
      goGreedyBudget registry refs D budget fuel next ctx memo := by
  cases hs : searchStep registry refs D next ctx memo with
  | closes q => rw [goGreedyBudget_closes hs, goGreedyBudget_closes hs]
  | stuck => rw [goGreedyBudget_stuck hs, goGreedyBudget_stuck hs]
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          rw [goGreedyBudget_outOfFuel hs hf] at h
          have := h _ List.mem_cons_self
          simp only [hs] at this
          cases this
      | some f =>
          obtain ⟨f', hf', hff⟩ := fuelAfter_mono hf hle
          rw [goGreedyBudget_move hs hf] at h ⊢
          rw [goGreedyBudget_move hs hf']
          rw [goGreedyCases_fuel_le registry refs D _ f _ _ cases hff (NoFuelStop.of_stepResult h)]
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **Cases that did not run out of fuel give the same with more.** -/
theorem goGreedyCases_fuel_le (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (memo : Memo Sig) (anns : List (Option (SolvedForm.Explanation Sig)))
    (cs : List (Supply × Ctx Sig)) {fuel' : Nat} (hle : fuel ≤ fuel')
    (h : ∀ res ∈ (goGreedyCases registry refs D budget fuel memo anns cs).1,
      NoFuelStop registry refs D res) :
    goGreedyCases registry refs D budget fuel' memo anns cs =
      goGreedyCases registry refs D budget fuel memo anns cs := by
  match cs with
  | [] => simp [goGreedyCases]
  | c :: cs =>
      rw [goGreedyCases] at h ⊢
      rw [goGreedyCases]
      dsimp only at h ⊢
      -- with more fuel the case gets more: the step's fuel, or none past the budget
      have hcase : caseFuel budget fuel ≤ caseFuel budget fuel' := by
        unfold caseFuel
        split <;> omega
      rw [goGreedyBudget_fuel_le registry refs D budget (caseFuel budget fuel) c.1 c.2
        (memo.withCase anns.head?.join) hcase (h _ List.mem_cons_self)]
      rw [goGreedyCases_fuel_le registry refs D _ fuel memo anns.tail cs hle
        (fun res hres => h res (List.mem_cons_of_mem _ hres))]
termination_by (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  all_goals first
    | exact caseFuel_lex budget fuel _ _
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **With more fuel, `certify`'s search gives the same answer, unless it ran out of fuel**: the
same plan, or the same failure where it has no move at every leaf it fails with (on a model and a
seed of the scope, each such leaf gives an attack: `synthPlanE_never_stuck`).  More fuel changes
only a search that stopped somewhere for want of it. -/
theorem synthPlanE_more_fuel {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel fuel' : Nat}
    {ctx₀ : Ctx Sig} (h : NoFuelStop registry refs D (synthPlanE registry refs D fuel ctx₀))
    (hle : fuel ≤ fuel') :
    synthPlanE registry refs D fuel' ctx₀ = synthPlanE registry refs D fuel ctx₀ := by
  simp only [synthPlanE, goGreedyMin] at h ⊢
  rw [goGreedyBudget_fuel_le registry refs D none fuel (Supply.ofCtx ctx₀) ctx₀ {} hle h]

/-- **A plan `certify`'s search finds with some fuel, it finds with more**: the same plan. -/
theorem synthPlanE_fuel_le {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel fuel' : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} (h : synthPlanE registry refs D fuel ctx₀ = .ok p)
    (hle : fuel ≤ fuel') : synthPlanE registry refs D fuel' ctx₀ = .ok p := by
  rw [synthPlanE_more_fuel (by rw [h]; trivial) hle, h]

end Tamalean.Core.Refutation.Search
