module

public import Tamalean.Engine.Search.Reachable

/-!
# The search takes the steps of its model

The search is one driver (`goUntilBudget`), which stops at the first leaf with no move that its
stop takes; the plan search is the driver with a stop that never fires (`goGreedyBudget`,
`synthPlanE`), and the statements here are about it.  Where the stop fires nowhere, the driver
answers what the plan search answers (`goUntilBudget_eq`, `synthPlanUntil_eq`), so they are about
the search `certify` runs (`synthPlanUntil`) too, and about the one a tactic that builds no trace
runs on a lemma (`certify_all_traces`, and `certify` where it asks for no attack), which stops at
the first leaf with no move (`synthPlanUntil_firstLeafStop`).

`certify`'s search (`synthPlanE`, `goGreedyMin`) is a total function: each step goes down in its
fuel, and else in its run of steps that cost none (`goGreedyBudget`, `Memo.step_lt`).  At each
context it takes the search's step (`searchStep`), which is the step `SearchReachable` takes
(`searchStep_eq_move`), and records it as the model does (`Memo.step`).  So:

* **the leaves it fails with are leaves of `SearchReachable`**, and it stopped at each because it
  has no move there, or because its move costs fuel and none was left, which the leaf's flag
  `fuelOut` says (`synthPlanE_leaves`); and a failure has a leaf.  No bound of the search makes it
  stop with a move left: past each bound it defers the move to a later tier (`goalTiers`), and it explores every case of a step (`goGreedyCases_length`), past the leaf
  budget with no fuel.  So a leaf at which the search has a move left is a leaf out of fuel.  With the two statements of
  `Completeness.lean` this says where `certify`'s search ends (`synthPlanE_never_stuck`, there);
* **with more fuel it gives the same answer, unless it ran out of fuel** (`synthPlanE_more_fuel`):
  a plan it finds it finds with more (`synthPlanE_fuel_le`), and so does a failure at leaves
  where it has no move.  Where it did run out, more fuel can change the leaves it fails with
  in either direction: below an attacker move by the rules or a chain its cases share a budget of
  open leaves (`rawLeafBound`), and past that budget the search explores a case with no fuel.  So
  an earlier case that leaves more open leaves with more fuel leaves a later case with less.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The move the search picks -/

/-- **The heuristic only reorders**: the goal moves in its order are the goal moves. -/
theorem mem_orderGoalMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {gs : List (GoalMove Sig)} {g : GoalMove Sig} :
    g ∈ orderGoalMoves registry D ctx memo next gs ↔ g ∈ gs := by
  unfold orderGoalMoves
  split
  · rfl
  · simp only [List.mem_map, List.mem_mergeSort]
    constructor
    · rintro ⟨_, ⟨⟨g', i⟩, hp, rfl⟩, rfl⟩
      exact List.fst_mem_of_mem_zipIdx hp
    · intro hg
      rw [← List.zipIdx_map_fst 0 gs] at hg
      obtain ⟨⟨g', i⟩, hp, rfl⟩ := List.mem_map.mp hg
      exact ⟨_, ⟨(g', i), hp, rfl⟩, rfl⟩

/-- **A goal move of the splits** (`splitGoals`) is the search's acceptance of an identification of
nonces or of a binary split, where it takes the move. -/
theorem mem_splitGoals {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {g : GoalMove Sig} (h : g ∈ splitGoals registry D next ctx) :
    ∃ r, (r ∈ splitAtomsMoves registry ctx ∨ r ∈ splitEqMoves registry ctx) ∧
      ∀ m, g.run.get = some m → searchAccept registry D next ctx r = some m := by
  unfold splitGoals at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact ⟨r, .inl hr, fun _ hm => hm⟩
  · refine ⟨r, .inr hr, fun m hm => ?_⟩
    have hm' : (if ((splitAtomsMoves registry ctx).map (acceptedGoal registry D next ctx)).any
        (·.run.get.isSome) then none else searchAccept registry D next ctx r) = some m := hm
    split at hm'
    · cases hm'
    · exact hm'

/-- The identification of nonces `r` is among the goal moves of the splits, with the search's
acceptance. -/
theorem acceptedGoal_mem_splitGoals {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} (hr : r ∈ splitAtomsMoves registry ctx) :
    acceptedGoal registry D next ctx r ∈ splitGoals registry D next ctx := by
  unfold splitGoals
  simp only [List.mem_append, List.mem_map]
  exact .inl ⟨r, hr, rfl⟩

/-- **A goal move**, of every goal tier (`goalMovesAcross`): one of the splits, one the search
accepts of a chase or a later tier's generator (`laterTierMoves`), the naming of a sorted group
term, the evaluation by variants, or the instance past `reuseChainBound`. -/
theorem mem_goalMovesAcross {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {g : GoalMove Sig}
    (h : g ∈ goalMovesAcross registry D ctx memo next) :
    g ∈ splitGoals registry D next ctx ∨
      (∃ r, (r ∈ chaseMoves registry D ctx memo next ∨
          r ∈ laterTierMoves registry D ctx memo next) ∧
        g = acceptedGoal registry D next ctx r) ∨
      g ∈ readyGoal (nameTermMove? registry ctx next) ∨
      g ∈ readyGoal (evaluationMove? registry ctx next) ∨
      g ∈ instGoal registry next ctx
        (saturationStep? registry ctx memo next (chainBound := false)) := by
  unfold goalMovesAcross at h
  rw [laterTierMovesFast_eq] at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((h | ⟨r, hr, rfl⟩) | h) | h) | h) | ⟨r, hr, rfl⟩
  · exact .inl h
  · exact .inr (.inl ⟨r, .inl hr, rfl⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inl ⟨r, .inr (mem_of_mem_keepFirst hr), rfl⟩)

/-- **A goal move of a tier** (`goalTiers`) is a move the search accepts (`acceptedGoal`) of a
split, a chase or a later tier's generator (`laterTierMoves`), the naming of a sorted group term,
the evaluation by variants, or the instance past `reuseChainBound`. -/
theorem mem_goalTiers {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {t : Thunk (List (GoalMove Sig))}
    (ht : t ∈ goalTiers registry D ctx memo next) {g : GoalMove Sig} (hg : g ∈ t.get) :
    g ∈ splitGoals registry D next ctx ∨
      (∃ r, (r ∈ chaseMoves registry D ctx memo next ∨
          r ∈ laterTierMoves registry D ctx memo next) ∧
        g = acceptedGoal registry D next ctx r) ∨
      g ∈ readyGoal (nameTermMove? registry ctx next) ∨
      g ∈ readyGoal (evaluationMove? registry ctx next) ∨
      g ∈ instGoal registry next ctx
        (saturationStep? registry ctx memo next (chainBound := false)) := by
  have later : ∀ (rs : List (Reduction Sig)),
      (∀ r ∈ rs, r ∈ laterTierMoves registry D ctx memo next) →
      g ∈ rs.map (acceptedGoal registry D next ctx) →
      ∃ r, (r ∈ chaseMoves registry D ctx memo next ∨
          r ∈ laterTierMoves registry D ctx memo next) ∧
        g = acceptedGoal registry D next ctx r := by
    intro rs hrs hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact ⟨r, .inr (hrs r hr), rfl⟩
  unfold goalTiers at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · rcases List.mem_append.mp hg with hg | hg
    · exact .inl hg
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      exact .inr (.inl ⟨r, .inl hr, rfl⟩)
  · exact .inr (.inr (.inl hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inr (.inr (.inl hg)))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inr (.inr (.inr hg)))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))
  · exact .inr (.inl (later _ (fun r hr => by simp [laterTierMoves, hr]) hg))

/-- **The tiers hold the moves of every goal tier**: each goal move of a tier has the cases of one
of `goalMovesAcross`. -/
theorem goalTiers_sub_across {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {t : Thunk (List (GoalMove Sig))}
    (ht : t ∈ goalTiers registry D ctx memo next) {g : GoalMove Sig} (hg : g ∈ t.get) :
    ∃ g' ∈ goalMovesAcross registry D ctx memo next, g'.run.get = g.run.get := by
  unfold goalMovesAcross
  simp only [laterTierMovesFast_eq, List.mem_append, List.mem_map]
  rcases mem_goalTiers ht hg with hg | ⟨r, hr, rfl⟩ | hg | hg | hg
  · exact ⟨g, .inl (.inl (.inl (.inl (.inl hg)))), rfl⟩
  · rcases hr with hr | hr
    · exact ⟨_, .inl (.inl (.inl (.inl (.inr ⟨r, hr, rfl⟩)))), rfl⟩
    · rcases mem_keepFirst (seen := chaseMoves registry D ctx memo next) hr with hk | hk
      · exact ⟨_, .inr ⟨r, hk, rfl⟩, rfl⟩
      · exact ⟨_, .inl (.inl (.inl (.inl (.inr ⟨r, hk, rfl⟩)))), rfl⟩
  · exact ⟨g, .inl (.inl (.inl (.inr hg))), rfl⟩
  · exact ⟨g, .inl (.inl (.inr hg)), rfl⟩
  · exact ⟨g, .inl (.inr hg), rfl⟩

/-- **Every goal move is in a tier**: each of `goalMovesAcross` has the cases of a goal move of
one of the tiers (`goalTiers`). -/
theorem across_sub_goalTiers {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {g : GoalMove Sig}
    (hg : g ∈ goalMovesAcross registry D ctx memo next) :
    ∃ t ∈ goalTiers registry D ctx memo next, ∃ g' ∈ t.get, g'.run.get = g.run.get := by
  -- a tier of moves the search accepts holds each of them
  have tier : ∀ (rs : List (Reduction Sig)),
      (Thunk.mk fun _ => rs.map (acceptedGoal registry D next ctx)) ∈
        goalTiers registry D ctx memo next →
      ∀ r ∈ rs, ∃ t ∈ goalTiers registry D ctx memo next, ∃ g' ∈ t.get,
        g'.run.get = (acceptedGoal registry D next ctx r).run.get :=
    fun rs ht r hr => ⟨_, ht, _, List.mem_map_of_mem hr, rfl⟩
  -- a tier of one generator's move holds it
  have self : ∀ (gs : List (GoalMove Sig)), (Thunk.mk fun _ => gs) ∈
      goalTiers registry D ctx memo next → g ∈ gs →
      ∃ t ∈ goalTiers registry D ctx memo next, ∃ g' ∈ t.get, g'.run.get = g.run.get :=
    fun gs ht h => ⟨_, ht, g, h, rfl⟩
  have t0 : (Thunk.mk fun _ => splitGoals registry D next ctx
      ++ (chaseMoves registry D ctx memo next).map (acceptedGoal registry D next ctx)) ∈
      goalTiers registry D ctx memo next := by
    simp [goalTiers]
  rcases mem_goalMovesAcross hg with hg | ⟨r, hr, rfl⟩ | hg | hg | hg
  · exact ⟨_, t0, g, List.mem_append_left _ hg, rfl⟩
  · rcases hr with hr | hr
    · exact ⟨_, t0, _, List.mem_append_right _ (List.mem_map_of_mem hr), rfl⟩
    · simp only [laterTierMoves, List.mem_append, or_assoc] at hr
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
      all_goals exact tier _ (by simp [goalTiers]) r hr
  · exact self _ (by simp [goalTiers]) hg
  · exact self _ (by simp [goalTiers]) hg
  · exact self _ (by simp [goalTiers]) hg

/-- **A goal move of a group** (`goalGroups`) has the cases of one of `goalMovesAcross`. -/
theorem goalGroups_sub_across {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {t : Thunk (List (GoalMove Sig))}
    (ht : t ∈ goalGroups registry D ctx memo next) {g : GoalMove Sig} (hg : g ∈ t.get) :
    ∃ g' ∈ goalMovesAcross registry D ctx memo next, g'.run.get = g.run.get := by
  unfold goalGroups at ht
  rw [goalTiersFast_eq] at ht
  split at ht
  · obtain rfl := List.mem_singleton.mp ht
    exact ⟨g, mem_orderGoalMoves.mp hg, rfl⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact goalTiers_sub_across ht' (mem_orderGoalMoves.mp hg)

/-- **Every goal move is in a group** (`goalGroups`), with its cases. -/
theorem across_sub_goalGroups {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {g : GoalMove Sig}
    (hg : g ∈ goalMovesAcross registry D ctx memo next) :
    ∃ t ∈ goalGroups registry D ctx memo next, ∃ g' ∈ t.get, g'.run.get = g.run.get := by
  unfold goalGroups
  rw [goalTiersFast_eq]
  split
  · exact ⟨_, List.mem_singleton_self _, g, mem_orderGoalMoves.mpr hg, rfl⟩
  · obtain ⟨t, ht, g', hg', he⟩ := across_sub_goalTiers hg
    exact ⟨_, List.mem_map_of_mem ht, g', mem_orderGoalMoves.mpr hg', he⟩

/-- **The move the search picks is a move `acceptedMoves` offers.** -/
theorem mem_acceptedMoves_of_pickedMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : pickedMove? registry D ctx memo next = some m) :
    m ∈ acceptedMoves registry D ctx memo next := by
  cases hs : simplificationMove? registry D ctx memo next with
  | some m' =>
      simp only [pickedMove?, hs] at h
      simp only [acceptedMoves, rankedMoves, hs]
      split at h
      · cases h
        exact List.mem_filter.mpr ⟨List.mem_singleton_self _, by assumption⟩
      · cases h
  | none =>
      simp only [pickedMove?, hs] at h
      simp only [acceptedMoves, rankedMoves, hs]
      obtain ⟨t, ht, htm⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨g, hg, hgm⟩ := List.exists_of_findSome?_eq_some htm
      obtain ⟨hrun, hd⟩ := Option.filter_eq_some_iff.mp hgm
      obtain ⟨g', hg', he⟩ := goalGroups_sub_across ht hg
      refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨g', hg', ?_⟩, hd⟩
      rw [he]
      exact hrun

/-- **Where the search picks no move, `acceptedMoves` offers none.** -/
theorem acceptedMoves_eq_nil_of_pickedMove? {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : pickedMove? registry D ctx memo next = none) :
    acceptedMoves registry D ctx memo next = [] := by
  cases hs : simplificationMove? registry D ctx memo next with
  | some m' =>
      simp only [pickedMove?, hs] at h
      simp only [acceptedMoves, rankedMoves, hs]
      split at h
      · cases h
      · rename_i hd
        simp [hd]
  | none =>
      simp only [pickedMove?, hs] at h
      simp only [acceptedMoves, rankedMoves, hs]
      refine List.filter_eq_nil_iff.mpr fun m hm hd => ?_
      obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp hm
      obtain ⟨t, ht, g', hg', he⟩ := across_sub_goalGroups hg
      have hnone := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h t ht) g' hg'
      unfold GoalMove.taken at hnone
      rw [he, hgm] at hnone
      simp [hd] at hnone

/-! ## The step -/

/-- **A move of the search is a step of its model**: where the search takes the move `r`, it does
not close the leaf at once, and `r` is a move `acceptedMoves` offers: the one it picks
(`pickedMove?`). -/
theorem searchStep_eq_move {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : searchStep registry D next ctx memo = .move r cases) :
    searchCloses registry D next ctx = false ∧
      (r, cases) ∈ acceptedMoves registry D ctx memo next := by
  unfold searchStep at h
  unfold searchCloses
  by_cases hc : (leafCloses registry ctx || patternCloses D ctx) = true
  · simp only [hc, ite_true] at h
    cases h
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    cases hs : closingSuffix registry D next ctx with
    | some p =>
        rw [hs] at h
        cases h
    | none =>
        rw [hs] at h
        cases hm : pickedMove? registry D ctx memo next with
        | none =>
            rw [hm] at h
            cases h
        | some m =>
            rw [hm] at h
            obtain ⟨r', cases'⟩ := m
            cases h
            simp only [Bool.not_eq_true] at hc
            exact ⟨by simp [hc], mem_acceptedMoves_of_pickedMove? hm⟩

/-- **Where the search has no move, its model has none**: it does not close the leaf at once, and
`acceptedMoves` offers nothing. -/
theorem searchStep_eq_stuck {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {memo : Memo Sig}
    (h : searchStep registry D next ctx memo = .stuck) :
    searchCloses registry D next ctx = false ∧
      acceptedMoves registry D ctx memo next = [] := by
  unfold searchStep at h
  unfold searchCloses
  by_cases hc : (leafCloses registry ctx || patternCloses D ctx) = true
  · simp only [hc, ite_true] at h
    cases h
  · simp only [hc, Bool.false_eq_true, ite_false] at h
    cases hs : closingSuffix registry D next ctx with
    | some p =>
        rw [hs] at h
        cases h
    | none =>
        rw [hs] at h
        cases hm : pickedMove? registry D ctx memo next with
        | none =>
            simp only [Bool.not_eq_true] at hc
            exact ⟨by simp [hc], acceptedMoves_eq_nil_of_pickedMove? hm⟩
        | some m =>
            rw [hm] at h
            cases h

/-! ## The leaves the search fails with -/

/-- The leaf as `SearchReachable` records it: no flag that says why the search stopped there. -/
@[expose] def _root_.Tamalean.Core.Refutation.Search.OpenLeaf.reset (l : OpenLeaf Sig) : OpenLeaf Sig :=
  { l with fuelOut := false, unexplored := false }

/-- **The search has a move at the leaf, which costs fuel** (`Memo.freeStep`): where the search
stops when it has none left. -/
@[expose] def OutOfFuel (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Prop :=
  ∃ r cases, searchStep registry D l.next l.ctx l.memo = .move r cases ∧
    l.memo.freeStep l.ctx r = false

/-- **A leaf the search fails with, as its model sees it**: a leaf `SearchReachable` reaches from
`ctx₀` (without the flags), at which the search has no move, or a move that costs fuel; the flag
`fuelOut` says which. -/
@[expose] def DriverLeaf (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig) : Prop :=
  SearchReachable registry D ctx₀ l.reset ∧
    (searchStep registry D l.next l.ctx l.memo = .stuck ∧ l.fuelOut = false ∨
      OutOfFuel registry D l ∧ l.fuelOut = true)

/-- The leaves of a step's failure: each is a leaf of the `i`-th result, below the step and the
`k + i`-th case. -/
theorem combineBranches_error {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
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
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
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
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
      {subs : List (Thunk (FoundPlan Sig))},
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

variable {α : Type} {take : OpenLeaf Sig → Option α} {registry : GRuleRegistry Sig}
  {D : CriteriaData Sig} {budget : Option Nat} {fuel : Nat} {next : Supply} {ctx : Ctx Sig}
  {memo : Memo Sig}

/-- **A leaf the search closes at once** gives the plan that closes it. -/
theorem goUntilBudget_closes {p : Plan Sig}
    (hs : searchStep registry D next ctx memo = .closes p) :
    goUntilBudget registry D take budget fuel next ctx memo =
      .ok (.ok (Thunk.pure ⟨[], p⟩), budget) := by
  rw [goUntilBudget]
  split <;> simp_all

/-- **A leaf where the search has no move**: it stops there where `take` takes the leaf, and
else fails with it. -/
theorem goUntilBudget_stuck (hs : searchStep registry D next ctx memo = .stuck) :
    goUntilBudget registry D take budget fuel next ctx memo =
      (take { next, ctx, memo, fuelOut := false }).elim
        (.ok (.error [{ next, ctx, memo, fuelOut := false }], budget.map (· - 1)))
        fun a => .error ({ next, ctx, memo, fuelOut := false }, a) := by
  rw [goUntilBudget]
  split
  · simp_all
  · dsimp only
    cases take { next, ctx, memo, fuelOut := false } <;> rfl
  · simp_all

/-- **A leaf where the search's move costs fuel and none is left** is the failure's one leaf; the
search marks it as not explored where the budget is spent. -/
theorem goUntilBudget_outOfFuel {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hs : searchStep registry D next ctx memo = .move r cases)
    (hf : fuelAfter (memo.freeStep ctx r) fuel = none) :
    goUntilBudget registry D take budget fuel next ctx memo =
      .ok (.error [{ next, ctx, memo, fuelOut := true, unexplored := budget == some 0 }],
        budget.map (· - 1)) := by
  rw [goUntilBudget]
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
records (`Memo.step`), under the budget they share, give the step's result (`stepResult`), but
where they stop: the search then stops, with the step on the leaf's path. -/
theorem goUntilBudget_move {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {fuel' : Nat}
    (hs : searchStep registry D next ctx memo = .move r cases)
    (hf : fuelAfter (memo.freeStep ctx r) fuel = some fuel') :
    goUntilBudget registry D take budget fuel next ctx memo =
      ((goUntilCases registry D take
          (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
          fuel' (Memo.step registry D ctx memo r next) cases).mapError fun x =>
            ({ x.2.1 with path := ⟨next, ctx, r, x.1, cases.length⟩ :: x.2.1.path }, x.2.2)).bind
        fun res => .ok (stepResult registry D next ctx r cases res.1,
          if budget.isNone then none else res.2) := by
  rw [goUntilBudget]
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
      dsimp only
      split <;> (rename_i heq; rw [heq]; rfl)

/-- **The plan search's cases**: none. -/
theorem goGreedyCases_nil :
    goGreedyCases registry D budget fuel memo [] = ([], budget) := by
  unfold goGreedyCases
  rw [goUntilCases]

/-- **The plan search's cases**, in turn: the first with the budget given, the others with what it
left. -/
theorem goGreedyCases_cons {c : Supply × Ctx Sig} {cs : List (Supply × Ctx Sig)} :
    goGreedyCases registry D budget fuel memo (c :: cs) =
      let res := goGreedyBudget registry D budget (caseFuel budget fuel) c.1 c.2 memo
      let rest := goGreedyCases registry D res.2 fuel memo cs
      (res.1 :: rest.1, rest.2) := by
  simp only [goGreedyCases, goGreedyBudget]
  rw [goUntilCases]
  cases goUntilBudget registry D noStop budget (caseFuel budget fuel) c.1 c.2 memo with
  | error x => exact x.2.elim
  | ok res =>
      dsimp only
      cases goUntilCases registry D noStop res.2 fuel memo cs with
      | error x => exact x.2.2.elim
      | ok rest => rfl

/-- **A leaf the plan search closes at once** gives the plan that closes it. -/
theorem goGreedyBudget_closes {p : Plan Sig}
    (hs : searchStep registry D next ctx memo = .closes p) :
    goGreedyBudget registry D budget fuel next ctx memo =
      (.ok (Thunk.pure ⟨[], p⟩), budget) := by
  unfold goGreedyBudget
  rw [goUntilBudget_closes hs]

/-- **A leaf where the plan search has no move** is the failure's one leaf. -/
theorem goGreedyBudget_stuck (hs : searchStep registry D next ctx memo = .stuck) :
    goGreedyBudget registry D budget fuel next ctx memo =
      (.error [{ next, ctx, memo, fuelOut := false }], budget.map (· - 1)) := by
  unfold goGreedyBudget
  rw [goUntilBudget_stuck hs]
  rfl

/-- **A leaf where the plan search's move costs fuel and none is left** is the failure's one leaf;
the search marks it as not explored where the budget is spent. -/
theorem goGreedyBudget_outOfFuel {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hs : searchStep registry D next ctx memo = .move r cases)
    (hf : fuelAfter (memo.freeStep ctx r) fuel = none) :
    goGreedyBudget registry D budget fuel next ctx memo =
      (.error [{ next, ctx, memo, fuelOut := true, unexplored := budget == some 0 }],
        budget.map (· - 1)) := by
  unfold goGreedyBudget
  rw [goUntilBudget_outOfFuel hs hf]

/-- **A move the plan search takes**: its cases, with the fuel the move leaves and the bookkeeping
it records (`Memo.step`), under the budget they share, give the step's result
(`stepResult`). -/
theorem goGreedyBudget_move {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {fuel' : Nat}
    (hs : searchStep registry D next ctx memo = .move r cases)
    (hf : fuelAfter (memo.freeStep ctx r) fuel = some fuel') :
    goGreedyBudget registry D budget fuel next ctx memo =
      (stepResult registry D next ctx r cases
        (goGreedyCases registry D
          (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
          fuel' (Memo.step registry D ctx memo r next)
          cases).1,
        if budget.isNone then none else
          (goGreedyCases registry D
            (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
              else budget)
            fuel' (Memo.step registry D ctx memo r next)
            cases).2) := by
  unfold goGreedyBudget goGreedyCases
  rw [goUntilBudget_move hs hf]
  cases goUntilCases registry D noStop
      (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
      fuel' (Memo.step registry D ctx memo r next) cases with
  | error x => exact x.2.2.elim
  | ok res => rfl

end Steps

/-- A step's result is a plan where every case gives one, and there are as many as cases. -/
theorem stepResult_ok {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cs : List (Supply × Ctx Sig)}
    {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
    {p : Thunk (FoundPlan Sig)}
    (h : stepResult registry D next ctx r cs results = .ok p) :
    (∀ res ∈ results, ∃ p, res = .ok p) ∧ results.length = cs.length := by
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
theorem stepResult_error {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cs : List (Supply × Ctx Sig)}
    {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
    {ls : List (OpenLeaf Sig)}
    (h : stepResult registry D next ctx r cs results = .error ls) :
    combineBranches next ctx r cs.length 0 results = .error ls ∨
      ((∀ res ∈ results, ∃ p, res = .ok p) ∧ results.length ≠ cs.length) := by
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

/-! ## The cases of a step -/

/-- **The search explores every case of a step**: the cases give one result each. -/
theorem goGreedyCases_length (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (budget : Option Nat) (fuel : Nat) (memo : Memo Sig) :
    ∀ (cs : List (Supply × Ctx Sig)),
      (goGreedyCases registry D budget fuel memo cs).1.length = cs.length
  | [] => by simp [goGreedyCases_nil]
  | c :: cs => by
      rw [goGreedyCases_cons]
      simp only [List.length_cons]
      rw [goGreedyCases_length registry D _ fuel memo cs]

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
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig)
    (budget : Option Nat) (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig)
    (pre : List (PathStep Sig))
    (hreach : SearchReachable registry D ctx₀ (OpenLeaf.at next ctx memo pre))
    {ls : List (OpenLeaf Sig)}
    (h : (goGreedyBudget registry D budget fuel next ctx memo).1 = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ { l with path := pre ++ l.path } := by
  cases hs : searchStep registry D next ctx memo with
  | closes q => rw [goGreedyBudget_closes hs] at h; cases h
  | stuck =>
      rw [goGreedyBudget_stuck hs] at h
      cases h
      refine ⟨by simp, fun l hl => ?_⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨by simpa [OpenLeaf.reset] using hreach, .inl ⟨hs, rfl⟩⟩
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep ctx r) fuel with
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
          -- each case is a leaf of the model, below the step
          have hcase := goGreedyCases_leaves registry D ctx₀
            (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
              else budget) fuel' (Memo.step registry D ctx memo r next)
            cases
          have hchild : ∀ i c, cases[i]? = some c →
              SearchReachable registry D ctx₀ (OpenLeaf.at c.1 c.2
                (Memo.step registry D ctx memo r next)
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
          · exact absurd (goGreedyCases_length registry D _ fuel' _ cases) hlen
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **The leaves the cases of a step fail with**: the `i`-th result is the `i`-th case's, and its
leaves are as `goGreedyBudget_leaves` says, from that case. -/
theorem goGreedyCases_leaves (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (budget : Option Nat) (fuel : Nat) (memo : Memo Sig)
    (cs : List (Supply × Ctx Sig)) :
    ∀ (i : Nat) (res : Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))),
      (goGreedyCases registry D budget fuel memo cs).1[i]? = some res →
      ∃ c : Supply × Ctx Sig, cs[i]? = some c ∧ ∀ pre,
        SearchReachable registry D ctx₀ (OpenLeaf.at c.1 c.2 memo
          pre) →
        ∀ ls : List (OpenLeaf Sig), res = .error ls →
          ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ { l with path := pre ++ l.path } := by
  intro i res hi
  match cs with
  | [] => simp [goGreedyCases_nil] at hi
  | c :: cs =>
      rw [goGreedyCases_cons] at hi
      dsimp only at hi
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          refine ⟨c, rfl, fun pre hreach ls hls => ?_⟩
          exact goGreedyBudget_leaves registry D ctx₀ budget (caseFuel budget fuel) c.1 c.2
            _ pre hreach hls
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨c', hc', hp⟩ :=
            goGreedyCases_leaves registry D ctx₀ _ fuel memo cs j res hi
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
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig}
    {ls : List (OpenLeaf Sig)} (h : synthPlanE registry D fuel ctx₀ = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ l := by
  have hg : (goGreedyBudget registry D none fuel (Supply.ofCtx ctx₀) ctx₀ {}).1 = .error ls := by
    simp only [synthPlanE, goGreedyMin] at h
    cases hg : (goGreedyBudget registry D none fuel (Supply.ofCtx ctx₀) ctx₀ {}).1 <;>
      simp_all [Except.map]
  have := goGreedyBudget_leaves registry D ctx₀ none fuel (Supply.ofCtx ctx₀) ctx₀ {}
    [] SearchReachable.root hg
  simpa using this

/-! ## More fuel: the same answer, unless the fuel ran out -/

/-- **The search did not run out of fuel**: it found a plan, or at every leaf it fails with it has
no move. -/
def NoFuelStop (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) {β : Type} : Except (List (OpenLeaf Sig)) β → Prop
  | .ok _ => True
  | .error ls => ∀ l ∈ ls, searchStep registry D l.next l.ctx l.memo = .stuck

/-- A leaf of a result's failure is, with a step on its path, a leaf of the step's failure. -/
theorem combineBranches_error_mem {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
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
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cs : List (Supply × Ctx Sig)}
    {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
    (h : NoFuelStop registry D (stepResult registry D next ctx r cs results)) :
    ∀ res ∈ results, NoFuelStop registry D res := by
  intro res hres
  cases hs : stepResult registry D next ctx r cs results with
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
    (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) {fuel' : Nat}
    (hle : fuel ≤ fuel')
    (h : NoFuelStop registry D (goGreedyBudget registry D budget fuel next ctx memo).1) :
    goGreedyBudget registry D budget fuel' next ctx memo =
      goGreedyBudget registry D budget fuel next ctx memo := by
  cases hs : searchStep registry D next ctx memo with
  | closes q => rw [goGreedyBudget_closes hs, goGreedyBudget_closes hs]
  | stuck => rw [goGreedyBudget_stuck hs, goGreedyBudget_stuck hs]
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep ctx r) fuel with
      | none =>
          rw [goGreedyBudget_outOfFuel hs hf] at h
          have := h _ List.mem_cons_self
          simp only [hs] at this
          cases this
      | some f =>
          obtain ⟨f', hf', hff⟩ := fuelAfter_mono hf hle
          rw [goGreedyBudget_move hs hf] at h ⊢
          rw [goGreedyBudget_move hs hf']
          rw [goGreedyCases_fuel_le registry D _ f _ cases hff (NoFuelStop.of_stepResult h)]
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **Cases that did not run out of fuel give the same with more.** -/
theorem goGreedyCases_fuel_le (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (budget : Option Nat) (fuel : Nat) (memo : Memo Sig)
    (cs : List (Supply × Ctx Sig)) {fuel' : Nat} (hle : fuel ≤ fuel')
    (h : ∀ res ∈ (goGreedyCases registry D budget fuel memo cs).1,
      NoFuelStop registry D res) :
    goGreedyCases registry D budget fuel' memo cs =
      goGreedyCases registry D budget fuel memo cs := by
  match cs with
  | [] => simp [goGreedyCases_nil]
  | c :: cs =>
      rw [goGreedyCases_cons] at h ⊢
      rw [goGreedyCases_cons]
      dsimp only at h ⊢
      -- with more fuel the case gets more: the step's fuel, or none past the budget
      have hcase : caseFuel budget fuel ≤ caseFuel budget fuel' := by
        unfold caseFuel
        split <;> omega
      rw [goGreedyBudget_fuel_le registry D budget (caseFuel budget fuel) c.1 c.2
        memo hcase (h _ List.mem_cons_self)]
      rw [goGreedyCases_fuel_le registry D _ fuel memo cs hle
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
    {D : CriteriaData Sig} {fuel fuel' : Nat}
    {ctx₀ : Ctx Sig} (h : NoFuelStop registry D (synthPlanE registry D fuel ctx₀))
    (hle : fuel ≤ fuel') :
    synthPlanE registry D fuel' ctx₀ = synthPlanE registry D fuel ctx₀ := by
  simp only [synthPlanE, goGreedyMin] at h ⊢
  have h' : NoFuelStop registry D (goGreedyBudget registry D none fuel (Supply.ofCtx ctx₀) ctx₀ {}).1 := by
    cases hg : (goGreedyBudget registry D none fuel (Supply.ofCtx ctx₀) ctx₀ {}).1 <;>
      simp_all [Except.map, NoFuelStop]
  rw [goGreedyBudget_fuel_le registry D none fuel (Supply.ofCtx ctx₀) ctx₀ {} hle h']

/-- **A plan `certify`'s search finds with some fuel, it finds with more**: the same plan. -/
theorem synthPlanE_fuel_le {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {fuel fuel' : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} (h : synthPlanE registry D fuel ctx₀ = .ok p)
    (hle : fuel ≤ fuel') : synthPlanE registry D fuel' ctx₀ = .ok p := by
  rw [synthPlanE_more_fuel (by rw [h]; trivial) hle, h]

/-! ## The search that stops at a leaf

`certify` runs the search with a stop (`synthPlanUntil`), the plan search with one that never
fires (`synthPlanE`).  Where the search stops, it stops at the first leaf with no move that the
stop takes among the leaves the plan search fails with, in their order (`firstTaken`); where it
does not, it answers what the plan search answers (`goUntilBudget_eq`, `synthPlanUntil_eq`).  So
the statements about `synthPlanE` are about the search `certify` runs.  The stop is asked at a leaf
without its path, as the search records a leaf's path on the way back up (`combineBranches`). -/

/-- **The first leaf with no move that `take` takes**, among the leaves `ls` of a failure, asked
as the search asks it, without its path, with what `take` gives there.  A leaf where the fuel ran
out is passed over. -/
@[expose] def firstTaken {α : Type} (take : OpenLeaf Sig → Option α) (ls : List (OpenLeaf Sig)) :
    Option (OpenLeaf Sig × α) :=
  ls.findSome? fun l => if l.fuelOut then none else (take { l with path := [] }).map (l, ·)

/-- **The first leaf with no move that `take` takes among the results of a step's cases**, with
the index of its case, in the first case whose failure has one. -/
@[expose] def firstTakenCases {α : Type} (take : OpenLeaf Sig → Option α) :
    List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))) →
      Option (Nat × OpenLeaf Sig × α)
  | [] => none
  | .ok _ :: rs => (firstTakenCases take rs).map fun x => (x.1 + 1, x.2)
  | .error ls :: rs =>
      ((firstTaken take ls).map ((0, ·))).or
        ((firstTakenCases take rs).map fun x => (x.1 + 1, x.2))

/-- **What the search with the stop `take` answers** where the plan search answers `res`, with
what is left of the budget `b`: the first leaf `take` takes, else the same. -/
@[expose] def untilOf {α : Type} (take : OpenLeaf Sig → Option α) :
    Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat →
      Except (OpenLeaf Sig × α)
        (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat)
  | (.ok p, b) => .ok (.ok p, b)
  | (.error ls, b) =>
      match firstTaken take ls with
      | some s => .error s
      | none => .ok (.error ls, b)

section Until

variable {α : Type} {take : OpenLeaf Sig → Option α}

/-- A function into options, then a map: the map of the first value. -/
private theorem findSome?_map_option {β γ δ : Type} (f : β → Option γ) (h : γ → δ) :
    ∀ ls : List β, ls.findSome? (fun x => (f x).map h) = (ls.findSome? f).map h
  | [] => rfl
  | x :: xs => by
      simp only [List.findSome?_cons]
      cases f x <;> simp [findSome?_map_option f h xs]

/-- **The leaves of a step's failure, the step on their paths**: the first taken is the case's,
with the step on its path; the stop sees neither. -/
theorem firstTaken_map_path (s : PathStep Sig) (ls : List (OpenLeaf Sig)) :
    firstTaken take (ls.map fun l => { l with path := s :: l.path }) =
      (firstTaken take ls).map fun x => ({ x.1 with path := s :: x.1.path }, x.2) := by
  unfold firstTaken
  rw [List.findSome?_map, ← findSome?_map_option]
  congr 1
  funext l
  simp only [Function.comp_def]
  split
  · rfl
  · rw [Option.map_map]
    rfl

/-- The leaves of two failures, in turn. -/
theorem firstTaken_append (ls ls' : List (OpenLeaf Sig)) :
    firstTaken take (ls ++ ls') = (firstTaken take ls).or (firstTaken take ls') := by
  unfold firstTaken
  rw [List.findSome?_append]

/-- A leaf `firstTaken` gives is one `take` takes, without its path. -/
theorem take_of_firstTaken {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig} {a : α}
    (h : firstTaken take ls = some (l, a)) : take { l with path := [] } = some a := by
  unfold firstTaken at h
  obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
  split at hx
  · cases hx
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hx
    cases he
    exact hb

/-- **The first leaf with no move is the one taken**, where `take` takes it: the leaves before it
ran out of fuel. -/
theorem firstTaken_of_find? :
    ∀ {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig} {a : α},
      ls.find? (!·.fuelOut) = some l → take { l with path := [] } = some a →
        firstTaken take ls = some (l, a)
  | [], _, _, h, _ => by simp at h
  | x :: xs, l, a, h, ht => by
      rw [List.find?_cons] at h
      unfold firstTaken
      rw [List.findSome?_cons]
      cases hx : x.fuelOut with
      | true =>
          simp only [hx, Bool.not_true] at h
          simp only [ite_true]
          exact firstTaken_of_find? h ht
      | false =>
          simp only [hx, Bool.not_false, Option.some.injEq] at h
          subst h
          rw [hx] at ht
          simp [ht]

/-- Cases that give plans have no leaf to take. -/
theorem firstTakenCases_of_ok :
    ∀ {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))},
      (∀ res ∈ results, ∃ p, res = .ok p) → firstTakenCases take results = none
  | [], _ => rfl
  | res :: rest, h => by
      obtain ⟨p, rfl⟩ := h res List.mem_cons_self
      simp only [firstTakenCases]
      rw [firstTakenCases_of_ok fun res hres => h res (List.mem_cons_of_mem _ hres)]
      rfl

/-- **The first leaf of a step's failure that `take` takes** is the first in its cases, in turn,
with the step on its path. -/
theorem combineBranches_firstTaken {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {n : Nat} :
    ∀ {k : Nat} {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
      {ls : List (OpenLeaf Sig)},
      combineBranches next ctx r n k results = .error ls →
      firstTaken take ls = (firstTakenCases take results).map fun x =>
        ({ x.2.1 with path := ⟨next, ctx, r, k + x.1, n⟩ :: x.2.1.path }, x.2.2)
  | _, [], _, h => by simp [combineBranches] at h
  | k, res :: rest, ls, h => by
      have ih : ∀ {ls : List (OpenLeaf Sig)},
          combineBranches next ctx r n (k + 1) rest = .error ls →
          firstTaken take ls = (firstTakenCases take rest).map fun x =>
            ({ x.2.1 with path := ⟨next, ctx, r, k + 1 + x.1, n⟩ :: x.2.1.path }, x.2.2) :=
        fun h => combineBranches_firstTaken h
      cases res with
      | ok p =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps => simp [combineBranches, hr] at h
          | error ls'' =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              rw [ih hr]
              simp only [firstTakenCases, Option.map_map]
              congr 1
              funext x
              simp [Nat.add_assoc, Nat.add_comm 1]
      | error ls0 =>
          cases hr : combineBranches next ctx r n (k + 1) rest with
          | ok ps =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              rw [firstTaken_map_path]
              simp only [firstTakenCases, firstTakenCases_of_ok (combineBranches_ok hr).1]
              cases firstTaken take ls0 <;> simp
          | error ls'' =>
              simp only [combineBranches, hr, Except.error.injEq] at h
              subst h
              rw [firstTaken_append, firstTaken_map_path, ih hr]
              simp only [firstTakenCases]
              cases firstTaken take ls0 with
              | some s => simp
              | none =>
                  simp only [Option.map_none, Option.none_or, Option.map_map]
                  congr 1
                  funext x
                  simp [Nat.add_assoc, Nat.add_comm 1]

end Until

mutual
/-- **The search with the stop `take` answers what the plan search answers**, but where a leaf
with no move that `take` takes is among the leaves the plan search fails with: then it stops at
the first such leaf, with its path from this context (`untilOf`, `firstTaken`). -/
theorem goUntilBudget_eq {α : Type} (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel : Nat) (next : Supply)
    (ctx : Ctx Sig) (memo : Memo Sig) :
    goUntilBudget registry D take budget fuel next ctx memo =
      untilOf take (goGreedyBudget registry D budget fuel next ctx memo) := by
  cases hs : searchStep registry D next ctx memo with
  | closes q => rw [goUntilBudget_closes hs, goGreedyBudget_closes hs]; rfl
  | stuck =>
      rw [goUntilBudget_stuck hs, goGreedyBudget_stuck hs]
      simp only [untilOf, firstTaken, List.findSome?_cons, List.findSome?_nil, Bool.false_eq_true,
        ite_false]
      cases take { next, ctx, memo, fuelOut := false } <;> rfl
  | move r cases =>
      cases hf : fuelAfter (memo.freeStep ctx r) fuel with
      | none =>
          rw [goUntilBudget_outOfFuel hs hf, goGreedyBudget_outOfFuel hs hf]
          simp [untilOf, firstTaken]
      | some fuel' =>
          rw [goUntilBudget_move hs hf, goGreedyBudget_move hs hf,
            goUntilCases_eq registry D take _ fuel' _ cases]
          have hlen := goGreedyCases_length registry D
            (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
              else budget) fuel' (Memo.step registry D ctx memo r next) cases
          generalize goGreedyCases registry D
            (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
              else budget) fuel' (Memo.step registry D ctx memo r next) cases = gc at hlen ⊢
          cases hsr : stepResult registry D next ctx r cases gc.1 with
          | ok p =>
              rw [firstTakenCases_of_ok (stepResult_ok hsr).1]
              simp [Except.bind, Except.mapError, hsr, untilOf]
          | error ls =>
              rcases stepResult_error hsr with hc | ⟨-, hlen'⟩
              · simp only [untilOf, combineBranches_firstTaken (take := take) hc, Nat.zero_add]
                cases firstTakenCases take gc.1 <;> simp [Except.bind, Except.mapError, hsr]
              · exact absurd hlen hlen'
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt hf _ _ _ _

/-- **The search with the stop `take` through a step's cases** answers what the plan search
answers, but where a case's failure has a leaf with no move that `take` takes: then it stops at
the first such leaf, with the index of its case (`firstTakenCases`). -/
theorem goUntilCases_eq {α : Type} (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel : Nat) (memo : Memo Sig)
    (cs : List (Supply × Ctx Sig)) :
    goUntilCases registry D take budget fuel memo cs =
      match firstTakenCases take (goGreedyCases registry D budget fuel memo cs).1 with
      | some x => .error x
      | none => .ok (goGreedyCases registry D budget fuel memo cs) := by
  match cs with
  | [] => rw [goUntilCases, goGreedyCases_nil]; rfl
  | c :: cs =>
      rw [goUntilCases, goGreedyCases_cons,
        goUntilBudget_eq registry D take budget (caseFuel budget fuel) c.1 c.2 memo]
      generalize goGreedyBudget registry D budget (caseFuel budget fuel) c.1 c.2 memo = g
      obtain ⟨res, b⟩ := g
      cases res with
      | ok p =>
          simp only [untilOf, firstTakenCases]
          rw [goUntilCases_eq registry D take b fuel memo cs]
          cases firstTakenCases take (goGreedyCases registry D b fuel memo cs).1 <;> rfl
      | error ls =>
          simp only [untilOf, firstTakenCases]
          cases firstTaken take ls with
          | some s => rfl
          | none =>
              simp only [Option.map_none, Option.none_or]
              rw [goUntilCases_eq registry D take b fuel memo cs]
              cases firstTakenCases take (goGreedyCases registry D b fuel memo cs).1 <;> rfl
termination_by (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  all_goals first
    | exact caseFuel_lex budget fuel _ _
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The search `certify` runs answers what `synthPlanE` answers**, but where a leaf with no
move that `take` takes is among the leaves `synthPlanE` fails with: then it stops at the first
such leaf, with what `take` gives there. -/
theorem synthPlanUntil_eq {α : Type} (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (take : OpenLeaf Sig → Option α) (fuel : Nat) (ctx : Ctx Sig) :
    synthPlanUntil registry D take fuel ctx =
      match synthPlanE registry D fuel ctx with
      | .ok p => .ok (.ok p)
      | .error ls =>
          match firstTaken take ls with
          | some s => .error s
          | none => .ok (.error ls) := by
  unfold synthPlanUntil synthPlanE goGreedyMin
  rw [goUntilBudget_eq]
  obtain ⟨res, b⟩ := goGreedyBudget registry D none fuel (Supply.ofCtx ctx) ctx {}
  cases res with
  | ok p => rfl
  | error ls =>
      simp only [untilOf, Except.map]
      cases firstTaken take ls <;> rfl

section UntilCorollaries

variable {α : Type} {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
  {take : OpenLeaf Sig → Option α} {fuel : Nat} {ctx : Ctx Sig}

/-- **A plan the search `certify` runs finds is `synthPlanE`'s.** -/
theorem synthPlanE_of_until {p : Plan Sig}
    (h : synthPlanUntil registry D take fuel ctx = .ok (.ok p)) :
    synthPlanE registry D fuel ctx = .ok p := by
  rw [synthPlanUntil_eq] at h
  split at h
  · cases h; assumption
  · split at h <;> cases h

/-- **A plan `synthPlanE` finds is the answer of the search `certify` runs.** -/
theorem synthPlanUntil_of_plan {p : Plan Sig} (h : synthPlanE registry D fuel ctx = .ok p) :
    synthPlanUntil registry D take fuel ctx = .ok (.ok p) := by
  rw [synthPlanUntil_eq, h]

/-- **A leaf the search `certify` runs stops at is one `take` takes**, asked without its path. -/
theorem take_of_synthPlanUntil {l : OpenLeaf Sig} {a : α}
    (h : synthPlanUntil registry D take fuel ctx = .error (l, a)) :
    take { l with path := [] } = some a := by
  rw [synthPlanUntil_eq] at h
  split at h
  · cases h
  · split at h
    · rename_i s hs
      cases h
      exact take_of_firstTaken hs
    · cases h

/-- **The search `certify` runs stops at the first leaf `synthPlanE` stopped at for want of a
move**, where `take` takes it. -/
theorem synthPlanUntil_first {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig} {a : α}
    (h : synthPlanE registry D fuel ctx = .error ls) (hl : ls.find? (!·.fuelOut) = some l)
    (ht : take { l with path := [] } = some a) :
    synthPlanUntil registry D take fuel ctx = .error (l, a) := by
  rw [synthPlanUntil_eq, h]
  simp only [firstTaken_of_find? hl ht]

end UntilCorollaries

/-- **A stop that takes every leaf takes the first one with no move**: the first leaf that did not
run out of fuel. -/
theorem firstTaken_firstLeafStop (ls : List (OpenLeaf Sig)) :
    firstTaken firstLeafStop ls = (ls.find? (!·.fuelOut)).map ((·, ())) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      simp only [firstTaken, firstLeafStop, Option.map_some, List.findSome?_cons,
        List.find?_cons] at ih ⊢
      cases hx : x.fuelOut <;> simp [ih]

/-- **The search that builds no trace stops at the first leaf with no move**, among the
leaves the plan search fails with, and else answers what the plan search answers: its plan, so
that the stop loses none, or its leaves, every one of which ran out of fuel. -/
theorem synthPlanUntil_firstLeafStop (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (fuel : Nat) (ctx : Ctx Sig) :
    synthPlanUntil registry D firstLeafStop fuel ctx =
      match synthPlanE registry D fuel ctx with
      | .ok p => .ok (.ok p)
      | .error ls =>
          match ls.find? (!·.fuelOut) with
          | some l => .error (l, ())
          | none => .ok (.error ls) := by
  rw [synthPlanUntil_eq]
  cases synthPlanE registry D fuel ctx with
  | ok p => rfl
  | error ls =>
      simp only [firstTaken_firstLeafStop]
      cases ls.find? (!·.fuelOut) <;> rfl

end Tamalean.Core.Refutation.Search
