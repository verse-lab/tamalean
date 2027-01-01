module

public import Tamalean.Engine.Search.Reachable
public import Tamalean.Engine.Search.Step

/-!
# The search takes the steps of its model

The search is one driver (`goUntil`, in `Engine/Search/Step.lean`), which takes steps shaped like
Tamarin's and stops at the first leaf with no move that its stop takes; the plan search is the
driver with a stop that never fires (`goGreedy`, `synthPlanE`), and the statements here are about
it.  Where the stop fires nowhere, the driver answers what the plan search answers (`goUntil_eq`,
`synthPlanUntil_eq`), so they are about the search `certify` runs (`synthPlanUntil`, which carries
the leaf's index and answers what the search over today's state answers, `goUntil_indexed`) too,
and about the one a tactic that builds no trace runs on a lemma (`certify_all_traces`, and
`certify` where it asks for no attack), which stops at the first leaf with no move
(`synthPlanUntil_firstLeafStop`).

`certify`'s search (`synthPlanE`) is a total function: each step's move goes down in its fuel, and
else in its run of moves that cost none (`Memo.step_lt`); the moves inside a step cost none
(`step_allOpen`).  At each state it asks the step's callees, which answer the model's step
(`searchStep`) wherever the state has the invariant of its specification (`decideStep_toStep`);
every move a step takes is one the model takes (`Steps.Sound`, `step_sound`), recorded as the
model records it (`Memo.step`).  So:

* **the leaves it fails with are leaves of `SearchReachable`**, and it stopped at each because it
  has no move there, or because its move costs fuel and none was left, which the leaf's flag
  `fuelOut` says (`synthPlanE_leaves`); and a failure has a leaf.  No bound of the search makes it
  stop with a move left: past each bound it defers the move to a later tier (`goalTiers`), and it
  explores every case of a move (`goGreedyTreeCases_length`), past the leaf budget with no fuel.
  So a leaf at which the search has a move left is a leaf out of fuel.  With the two statements
  of `Completeness.lean` this says where `certify`'s search ends (`synthPlanE_never_stuck`,
  there);
* **with more fuel it gives the same answer, unless it ran out of fuel** (`synthPlanE_more_fuel`):
  a plan it finds it finds with more (`synthPlanE_fuel_le`), and so does a failure at leaves
  where it has no move.  Where it did run out, more fuel can change the leaves it fails with
  in either direction: below an attacker move by the rules or a chain its cases share a budget of
  open leaves (`rawLeafBound`), and past that budget the search explores a case with no fuel.  So
  an earlier case that leaves more open leaves with more fuel leaves a later case with less.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The move the search picks -/

/-- **The heuristic only reorders**: the goal moves in its order are the goal moves. -/
theorem mem_orderGoalMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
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
theorem mem_splitGoals {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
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
theorem acceptedGoal_mem_splitGoals {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} (hr : r ∈ splitAtomsMoves registry ctx) :
    acceptedGoal registry D next ctx r ∈ splitGoals registry D next ctx := by
  unfold splitGoals
  simp only [List.mem_append, List.mem_map]
  exact .inl ⟨r, hr, rfl⟩

/-- **A goal move**, of every goal tier (`goalMovesAcross`): one of the splits, one the search
accepts of a chase or a later tier's generator (`laterTierMoves`), the naming of a sorted group
term, the evaluation by variants, or the instance past `reuseChainBound`. -/
theorem mem_goalMovesAcross {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem mem_goalTiers {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem goalTiers_sub_across {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem across_sub_goalTiers {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem goalGroups_sub_across {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem across_sub_goalGroups {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem mem_acceptedMoves_of_pickedMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
    [RegistryCarrier registry]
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

/-- **The search closes a leaf at once exactly where it finds a contradiction there**
(`contradiction?`). -/
theorem searchCloses_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} :
    searchCloses registry D next ctx = (contradiction? registry D next ctx).isSome := by
  unfold searchCloses contradiction?
  split <;> simp_all

/-- **A move of the search is a step of its model**: where the search takes the move `r`, it does
not close the leaf at once, and `r` is a move `acceptedMoves` offers: the one it picks
(`pickedMove?`). -/
theorem searchStep_eq_move {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : searchStep registry D next ctx memo = .move r cases) :
    searchCloses registry D next ctx = false ∧
      (r, cases) ∈ acceptedMoves registry D ctx memo next := by
  unfold searchStep at h
  rw [searchCloses_eq]
  cases hc : contradiction? registry D next ctx with
  | some p =>
      rw [hc] at h
      cases h
  | none =>
      rw [hc] at h
      cases hm : pickedMove? registry D ctx memo next with
      | none =>
          rw [hm] at h
          cases h
      | some m =>
          rw [hm] at h
          obtain ⟨r', cases'⟩ := m
          cases h
          exact ⟨rfl, mem_acceptedMoves_of_pickedMove? hm⟩

/-- **Where the search has no move, its model has none**: it does not close the leaf at once, and
`acceptedMoves` offers nothing. -/
theorem searchStep_eq_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {memo : Memo Sig}
    (h : searchStep registry D next ctx memo = .stuck) :
    searchCloses registry D next ctx = false ∧
      acceptedMoves registry D ctx memo next = [] := by
  unfold searchStep at h
  rw [searchCloses_eq]
  cases hc : contradiction? registry D next ctx with
  | some p =>
      rw [hc] at h
      cases h
  | none =>
      rw [hc] at h
      cases hm : pickedMove? registry D ctx memo next with
      | none => exact ⟨rfl, acceptedMoves_eq_nil_of_pickedMove? hm⟩
      | some m =>
          rw [hm] at h
          cases h

/-! ## The search's step, as its model reads it -/

section StepModel

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **What the step finds at a state the contradiction test does not close is the model's step**
(`searchStep`), where the state has the invariant of its specification and the move of the
simplification tiers it is given is today's: each callee answers what today's function
answers. -/
theorem decideOpen_toStep {X : StateSpec registry D} {S : SearchState Sig X.T}
    {simp? : Option ((Reduction Sig × List (Supply × Ctx Sig)) ×
      List (TermMetaId × Sig.GTermPattern))} (h : X.Inv S)
    (hc : X.contradiction? S = none)
    (hs : simp?.map (·.1) = simplificationMove? registry D S.ctx S.memo S.next) :
    (decideOpen X S simp?).toStep = searchStep registry D S.next S.ctx S.memo := by
  rw [X.contradiction?_eq S h] at hc
  unfold decideOpen searchStep pickedMove?
  rw [X.rankedGoals_eq S h, hc, ← hs]
  dsimp only
  cases simp? with
  | some m =>
      obtain ⟨⟨r, cs⟩, rest⟩ := m
      dsimp only [Option.map_some]
      by_cases hd : r.dataChecked <;> simp [hd, Decision.toStep]
  | none =>
      dsimp only [Option.map_none]
      cases (goalGroups registry D S.ctx S.memo S.next).findSome?
        (fun t => t.get.findSome? GoalMove.taken) with
      | none => rfl
      | some m =>
          obtain ⟨r, cases⟩ := m
          rfl

end StepModel
end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section StepModel
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **The move of the simplification tiers at a state is today's**, where the state has the
invariant of its specification. -/
theorem StateSpec.simplification?_fst (X : StateSpec registry D) (S : SearchState Sig X.T)
    (h : X.Inv S) :
    (X.simplification? S).map (·.1) = simplificationMove? registry D S.ctx S.memo S.next := by
  rw [X.simplification?_eq S h]
  exact simplificationRound?_fst ..

end StepModel
end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section StepModel
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **What the step finds at a state is the model's step** (`searchStep`), where the state has the
invariant of its specification. -/
theorem decideStep_toStep {X : StateSpec registry D} {S : SearchState Sig X.T} (h : X.Inv S) :
    (decideStep X S).toStep = searchStep registry D S.next S.ctx S.memo := by
  unfold decideStep
  cases hc : X.contradiction? S with
  | some p =>
      have hc' := hc
      rw [X.contradiction?_eq S h] at hc'
      simp [searchStep, hc', Decision.toStep]
  | none => exact decideOpen_toStep h hc (X.simplification?_fst S h)

/-- **A move of the simplification tiers whose data pass the search's tests** is a move the search
may take (`acceptedMoves`): the only one. -/
theorem mem_acceptedMoves_of_simplification {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : simplificationMove? registry D ctx memo next = some m) (hd : m.1.dataChecked = true) :
    m ∈ acceptedMoves registry D ctx memo next := by
  simp only [acceptedMoves, rankedMoves, h]
  exact List.mem_filter.mpr ⟨List.mem_singleton_self _, hd⟩

/-- **A goal move of the splits, or a move of the later tiers the search accepts, is a goal move
of every tier** (`goalMovesAcross`). -/
theorem mem_goalMovesAcross_of_later {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {r : Reduction Sig} (hr : r ∈ laterTierMoves registry D ctx memo next) :
    ∃ g ∈ goalMovesAcross registry D ctx memo next,
      g.run.get = (acceptedGoal registry D next ctx r).run.get := by
  unfold goalMovesAcross
  rw [laterTierMovesFast_eq]
  simp only [List.mem_append, List.mem_map]
  rcases mem_keepFirst (seen := chaseMoves registry D ctx memo next) hr with hk | hk
  · exact ⟨_, .inr ⟨r, hk, rfl⟩, rfl⟩
  · exact ⟨_, .inl (.inl (.inl (.inl (.inr ⟨r, hk, rfl⟩)))), rfl⟩

/-- **The unification of a step's own equations is a move the search may take** where the
simplification tiers have none: a goal move of the splits or of the later tiers (`splitGoals`,
`variantEquationMoves`, `groupAtomMoves`) whose cases the checker gives with progress and whose
data pass the search's tests. -/
theorem mem_acceptedMoves_of_unifyMove {X : StateSpec registry D} {S : SearchState Sig X.T}
    {eqs : List (Constraint Sig)} {src : Bool} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hs : simplificationMove? registry D S.ctx S.memo S.next = none)
    (h : unifyMove? X S eqs src = some m) :
    m ∈ acceptedMoves registry D S.ctx S.memo S.next := by
  simp only [acceptedMoves, rankedMoves, hs]
  unfold unifyMove? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · obtain ⟨g, hg, hgm⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hrun, hd⟩ := Option.filter_eq_some_iff.mp hgm
      have hg' := mem_orderGoalMoves.mp hg
      refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ?_, hd⟩
      rcases List.mem_append.mp hg' with hg' | hg'
      · -- a goal move of the splits
        refine ⟨g, ?_, hrun⟩
        unfold goalMovesAcross
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (List.mem_filter.mp hg').1))))
      · -- a move of the later tiers, the search's acceptance of it
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg'
        have hr' : r ∈ laterTierMoves registry D S.ctx S.memo S.next := by
          rcases List.mem_append.mp (List.mem_filter.mp hr).1 with h | h
          · simp [laterTierMoves, h]
          · simp [laterTierMoves, completionMoves, h]
        obtain ⟨g', hg'', he⟩ := mem_goalMovesAcross_of_later hr'
        exact ⟨g', hg'', he.trans hrun⟩

/-- **A move of the search's model** at the state `S`: a move `acceptedMoves` offers, as
`SearchReachable.step` takes it, whether or not the search closes the state at once
(`searchCloses`): inside a step the search asks the leaf test and the forbidden patterns
(`closesInside`), not the closing suffix; or a substitution of a round
(`RoundMove`), as `SearchReachable.substitute` takes it. -/
@[expose] def ModelMove (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) {T : Type}
    (S : SearchState Sig T) (m : Reduction Sig × List (Supply × Ctx Sig)) : Prop :=
  m ∈ acceptedMoves registry D S.ctx S.memo S.next ∨ RoundMove registry S.next S.ctx m

end StepModel
end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section StepModel
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **A step's tree, as the search's model reads it**, at the state `S` where it stands: every
open case is a state with the invariant, whose decision model's step there
(`searchStep`); every closed case is one the model's step closes, by the same plan; and every
reduction is a move the model may take at a state with the invariant (`ModelMove`), with a tree
for each case, at the state of the case.  The search need not have asked the whole contradiction
test at the state of a reduction: inside a step it asks the leaf test and the forbidden patterns
only (`Red.applyInside`). -/
inductive Steps.Sound (X : StateSpec registry D) :
    SearchState Sig X.T → Steps Sig (Decision Sig × SearchState Sig X.T) → Prop
  | «open» {S : SearchState Sig X.T} {d : Decision Sig} :
      X.Inv S → d.toStep = searchStep registry D S.next S.ctx S.memo →
      Steps.Sound X S (.open (d, S))
  | closed {S : SearchState Sig X.T} {p : Plan Sig} :
      searchStep registry D S.next S.ctx S.memo = .closes p → Steps.Sound X S (.closed p)
  | reduce {S : SearchState Sig X.T} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
      {subs : List (Steps Sig (Decision Sig × SearchState Sig X.T))} :
      X.Inv S → ModelMove registry D S (r, cases) →
      subs.length = cases.length →
      (∀ (i : Nat) (c : Supply × Ctx Sig) (t : Steps Sig (Decision Sig × SearchState Sig X.T)),
        cases[i]? = some c → subs[i]? = some t →
        Steps.Sound X (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c) t) →
      Steps.Sound X S (.reduce S.next S.ctx r cases subs)

/-- An open case of a tree of the model: its state, with the invariant, and its decision, the
model's step there. -/
theorem Steps.Sound.open_inv {X : StateSpec registry D} {S : SearchState Sig X.T}
    {p : Decision Sig × SearchState Sig X.T} (h : (Steps.open p : Steps Sig _).Sound X S) :
    p.2 = S ∧ X.Inv S ∧ p.1.toStep = searchStep registry D S.next S.ctx S.memo := by
  cases h with
  | «open» hinv hd => exact ⟨rfl, hinv, hd⟩

/-- A closed case of a tree of the model: the model's step closes it, by the same plan. -/
theorem Steps.Sound.closed_inv {X : StateSpec registry D} {S : SearchState Sig X.T}
    {p : Plan Sig}
    (h : (Steps.closed p : Steps Sig (Decision Sig × SearchState Sig X.T)).Sound X S) :
    searchStep registry D S.next S.ctx S.memo = .closes p := by
  cases h with
  | closed hc => exact hc

/-- A reduction of a tree of the model: a move the model may take at the state (`ModelMove`),
with a tree of the model for each case. -/
theorem Steps.Sound.reduce_inv {X : StateSpec registry D} {S : SearchState Sig X.T}
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {subs : List (Steps Sig (Decision Sig × SearchState Sig X.T))}
    (h : (Steps.reduce next ctx r cases subs).Sound X S) :
    next = S.next ∧ ctx = S.ctx ∧ X.Inv S ∧ ModelMove registry D S (r, cases) ∧
      subs.length = cases.length ∧
      ∀ (i : Nat) (c : Supply × Ctx Sig) (t : Steps Sig (Decision Sig × SearchState Sig X.T)),
        cases[i]? = some c → subs[i]? = some t →
        Steps.Sound X (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c) t := by
  cases h with
  | reduce hinv hmove hlen hsub => exact ⟨rfl, rfl, hinv, hmove, hlen, hsub⟩

/-- **The move `r` with a callee at each case is a tree of the model**, where the model may take
it at the state, and the callee gives one at each case. -/
theorem Steps.Sound.of_move {X : StateSpec registry D} {S : SearchState Sig X.T}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {k : Red Sig X.T (Decision Sig)}
    (h : X.Inv S) (hmem : (r, cases) ∈ acceptedMoves registry D S.ctx S.memo S.next)
    (hk : ∀ c ∈ cases, X.Inv (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c) →
      (k (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c)).Sound X
        (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c)) :
    ((Red.apply X (r, cases) *> k) S).Sound X S := by
  rw [Red.apply_seqRight]
  refine .reduce h (.inl hmem) (by simp) fun i c t hc ht => ?_
  simp only [List.getElem?_map, hc, Option.map_some, Option.some.injEq] at ht
  subst ht
  exact hk c (List.mem_of_getElem? hc)
    (X.inv_update S r cases c h (.inl hmem) (List.mem_of_getElem? hc))

/-- **A substitution of a round with a callee at each case is a tree of the model**, where the
callee gives one at each case. -/
theorem Steps.Sound.of_round {X : StateSpec registry D} {S : SearchState Sig X.T}
    {m : Reduction Sig × List (Supply × Ctx Sig)} {k : Red Sig X.T (Decision Sig)}
    (h : X.Inv S) (hm : RoundMove registry S.next S.ctx m)
    (hk : ∀ S', X.Inv S' → (k S').Sound X S') :
    ((Red.apply X m *> k) S).Sound X S := by
  rw [Red.apply_seqRight]
  refine .reduce h (.inr hm) (by simp) fun i c t hc ht => ?_
  simp only [List.getElem?_map, hc, Option.map_some, Option.some.injEq] at ht
  subst ht
  exact hk _ (X.inv_update S m.1 m.2 c h (.inr hm) (List.mem_of_getElem? hc))

/-- **A move inside a step, then `k`, is a tree of the model** where the move, then `k`, is one, at
a state with the invariant: where the leaf test closes the state (`StateSpec.closesInside`, today's
`closesInside` there), the model's step closes it there, by the same plan, as the contradiction
test asks the same first (`contradiction?`). -/
theorem Steps.Sound.applyInside {X : StateSpec registry D} {S : SearchState Sig X.T}
    {m : Reduction Sig × List (Supply × Ctx Sig)} {k : Red Sig X.T (Decision Sig)}
    (hi : X.Inv S)
    (h : ((Red.apply X m *> k) S).Sound X S) : (Red.applyInside X m k S).Sound X S := by
  unfold Red.applyInside
  split
  · rename_i hc
    rw [X.closesInside_eq S hi] at hc
    have hc' : (leafCloses registry S.ctx || patternCloses D S.ctx) = true := hc
    exact .closed (by simp [searchStep, contradiction?, hc'])
  · exact h

/-- **A substitution of a round, then `k`, is a tree of the model** where the substitution, then
`k`, is one: where today's leaf test closes the state (`closesInside`), the model's step closes it
there. -/
theorem Steps.Sound.applyInRound {X : StateSpec registry D} {S : SearchState Sig X.T}
    {m : Reduction Sig × List (Supply × Ctx Sig)} {k : Red Sig X.T (Decision Sig)}
    (h : ((Red.apply X m *> k) S).Sound X S) : (Red.applyInRound X m k S).Sound X S := by
  unfold Red.applyInRound
  split
  · rename_i hc
    have hc' : (leafCloses registry S.ctx || patternCloses D S.ctx) = true := hc
    exact .closed (by simp [searchStep, contradiction?, hc'])
  · exact h

end StepModel
end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section StepModel
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **The rest of a round, then `k`, is a tree of the model** at a state with the invariant, where
`k` gives one at every state with it, whatever the step's own equations: each substitution it
takes is the substitution tier's move for an equation of its context (`RoundMove`). -/
theorem substRound_sound (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    {k : List (Constraint Sig) → Red Sig X.T (Decision Sig)}
    (hk : ∀ eqs S', X.Inv S' → (k eqs S').Sound X S') :
    ∀ (live : List TermMetaId) (eqs : List (Constraint Sig))
      (ds : List (TermMetaId × Sig.GTermPattern)) (S : SearchState Sig X.T), X.Inv S →
      (substRound X ctx₀ k live eqs ds S).Sound X S
  | _, eqs, [], S, h => hk eqs S h
  | live, eqs, (x, t) :: ds, S, h => by
      simp only [substRound]
      split
      · exact substRound_sound X ctx₀ hk live eqs ds S h
      split
      · exact hk eqs S h
      · exact substRound_sound X ctx₀ hk live eqs ds S h
      · rename_i m hm
        split
        · exact .applyInRound (.of_round h (roundMove?_move hm) fun S' h' =>
            substRound_sound X ctx₀ hk _ _ ds S' h')
        · exact hk eqs S h

/-- Where the simplification settles a state with the invariant, given today's move of the
simplification tiers there, its tree is one of the model. -/
theorem settleWith_sound {X : StateSpec registry D} {S : SearchState Sig X.T}
    {simp? : Option ((Reduction Sig × List (Supply × Ctx Sig)) ×
      List (TermMetaId × Sig.GTermPattern))} (h : X.Inv S)
    (hs : simp?.map (·.1) = simplificationMove? registry D S.ctx S.memo S.next) :
    (settleWith X S simp?).Sound X S := by
  unfold settleWith
  split
  · rename_i p hp
    have hp' := hp
    rw [X.contradiction?_eq S h] at hp'
    exact .closed (by simp [searchStep, hp'])
  · rename_i hc
    exact .open h (decideOpen_toStep h hc hs)

/-- **The simplification's tree is one of the model** at a state with the invariant: it takes moves
the model may take, the simplification tiers', the substitutions of a round and the unification
of the step's own equations, and where these end it closes a case where the model's step does,
and leaves it open with the model's step there. -/
theorem simplifyN_sound (X : StateSpec registry D) (paid : Bool) :
    ∀ (n : Nat) (eqs : List (Constraint Sig)) (src : Bool) (S : SearchState Sig X.T),
      X.Inv S → (simplifyN X paid n eqs src S).Sound X S
  | 0, _, _, S, h => settleWith_sound h (X.simplification?_fst S h)
  | n + 1, eqs, src, S, h => by
      have hs := X.simplification?_fst S h
      simp only [simplifyN]
      split
      · rename_i m rest hm
        rw [hm] at hs
        split
        · rename_i hf
          rw [Memo.freeStepFast_eq] at hf
          rw [simpMove_eq X S _ eqs m rest (Bool.and_eq_true _ _ ▸ hf).2]
          simp only [Bool.and_eq_true] at hf
          exact .applyInside h (.of_move h (mem_acceptedMoves_of_simplification hs.symm hf.1)
            fun c _ h' => by
              simp only [Red.atCase]
              exact substRound_sound X _ (fun eqs' S'' h'' => simplifyN_sound X paid n eqs' src
                S'' h'') _ _ _ _ h')
        · exact settleWith_sound h (by rw [← hs])
      · rename_i hm
        rw [hm] at hs
        split
        · rename_i m hu
          have hu' : unifyMove? X S eqs src = some m := by
            cases paid
            · simp at hu
            · simpa using hu
          exact .applyInside h (.of_move h (mem_acceptedMoves_of_unifyMove hs.symm hu')
            fun c _ h' => by
              simp only [Red.atCase]
              exact simplifyN_sound X paid n _ src _ h')
        · exact settleWith_sound h hs

/-- **A step's tree is one of the model**, at a state with the invariant whose decision is the
model's step: the step's move, which the model takes there, and the simplification of each
case. -/
theorem step_sound {X : StateSpec registry D} {S : SearchState Sig X.T} {d : Decision Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {t : Thunk (Steps Sig (Decision Sig × SearchState Sig X.T))}
    (h : X.Inv S) (hd : d.toStep = searchStep registry D S.next S.ctx S.memo)
    (hs : step X S d = .move r cases t) : t.get.Sound X S := by
  unfold step at hs
  split at hs
  · cases hs
  · cases hs
  all_goals
    injection hs with hr hc ht
    subst hr hc ht
    show (insertMove X S _ _ _).Sound X S
    unfold insertMove
    simp only [substRoundFast_eq]
    exact .of_move h (searchStep_eq_move hd.symm).2 fun c _ h' => by
      simp only [Red.atCase]
      exact substRound_sound X _ (fun eqs' S'' h'' => by
        simp only [simplify]; exact simplifyN_sound X _ _ eqs' _ S'' h'') _ _ _ _ h'

end StepModel

/-! ## The leaves the search fails with -/

/-- The leaf as `SearchReachable` records it: no flag that says why the search stopped there. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Search.OpenLeaf.reset (l : OpenLeaf Sig) : OpenLeaf Sig :=
  { l with fuelOut := false, unexplored := false }

/-- **The search has a move at the leaf, which costs fuel** (`Memo.freeStep`): where the search
stops when it has none left. -/
@[expose] def OutOfFuel (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Prop :=
  ∃ r cases, searchStep registry D l.next l.ctx l.memo = .move r cases ∧
    l.memo.freeStep l.ctx r = false

/-- **A leaf the search fails with, as its model sees it**: a leaf `SearchReachable` reaches from
`ctx₀` (without the flags), at which the search has no move, or a move that costs fuel; the flag
`fuelOut` says which. -/
@[expose] def DriverLeaf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
    [RegistryCarrier registry]
  {D : CriteriaData Sig} {X : StateSpec registry D} {budget : Option Nat} {fuel : Nat}
  {S : SearchState Sig X.T} {d : Decision Sig}

/-- **A state the step closes** gives the plan that closes it. -/
theorem goUntil_closed {p : Plan Sig} (hs : step X S d = .closed p) :
    goUntil X take budget fuel S d = .ok (.ok (Thunk.pure ⟨[], p, none⟩), budget) := by
  rw [goUntil]
  split <;> simp_all

/-- **A state where the step has no move**: the search stops there where `take` takes the leaf,
and else fails with it. -/
theorem goUntil_stuck (hs : step X S d = .stuck) :
    goUntil X take budget fuel S d =
      (take S.leaf).elim (.ok (.error [S.leaf], budget.map (· - 1)))
        fun a => .error (S.leaf, a) := by
  rw [goUntil]
  split
  · simp_all
  · dsimp only
    cases take S.leaf <;> rfl
  · simp_all

/-- **A state where the step's move costs fuel and none is left** is the failure's one leaf; the
search marks it as not explored where the budget is spent. -/
theorem goUntil_outOfFuel {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {t : Thunk (Steps Sig (Decision Sig × SearchState Sig X.T))}
    (hs : step X S d = .move r cases t)
    (hf : fuelAfter (S.memo.freeStep S.ctx r) fuel = none) :
    goUntil X take budget fuel S d =
      .ok (.error [{ S.leaf with fuelOut := true, unexplored := budget == some 0 }],
        budget.map (· - 1)) := by
  rw [goUntil]
  split
  · simp_all
  · simp_all
  · rename_i r' cases' t' hs'
    rw [hs] at hs'
    cases hs'
    split
    · rfl
    · simp_all

/-- **A move the step takes**: the search walks its tree with the fuel the move leaves. -/
theorem goUntil_move {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {t : Thunk (Steps Sig (Decision Sig × SearchState Sig X.T))} {fuel' : Nat}
    (hs : step X S d = .move r cases t)
    (hf : fuelAfter (S.memo.freeStep S.ctx r) fuel = some fuel') :
    goUntil X take budget fuel S d =
      goUntilTree X take budget fuel' (runFloor X S r) t.get
        (step_allOpen hs) := by
  rw [goUntil]
  split
  · simp_all
  · simp_all
  · rename_i r' cases' t' hs'
    rw [hs] at hs'
    cases hs'
    split
    · simp_all
    · rename_i f hf'
      rw [hf] at hf'
      cases hf'
      rfl

/-- **An open case of a step's tree** is the next step, with the decision found there. -/
theorem goUntilTree_open {k : Nat} {p : Decision Sig × SearchState Sig X.T}
    {ht : (Steps.open p : Steps Sig _).AllOpen fun p => k ≤ p.2.memo.freeRun} :
    goUntilTree X take budget fuel k (.open p) ht = goUntil X take budget fuel p.2 p.1 := by
  rw [goUntilTree]

/-- **A closed case of a step's tree** gives its plan. -/
theorem goUntilTree_closed {k : Nat} {p : Plan Sig}
    {ht : (Steps.closed p : Steps Sig (Decision Sig × SearchState Sig X.T)).AllOpen
      fun p => k ≤ p.2.memo.freeRun} :
    goUntilTree X take budget fuel k (.closed p) ht =
      .ok (.ok (Thunk.pure ⟨[], p, none⟩), budget) := by
  rw [goUntilTree]

/-- **A move of a step's tree**: its cases' trees, under the budget they share, give the move's
result (`stepResult`), but where they stop: the search then stops, with the move on the leaf's
path. -/
theorem goUntilTree_reduce {k : Nat} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)}
    {subs : List (Steps Sig (Decision Sig × SearchState Sig X.T))}
    {ht : (Steps.reduce next ctx r cases subs).AllOpen fun p => k ≤ p.2.memo.freeRun} :
    goUntilTree X take budget fuel k (.reduce next ctx r cases subs) ht =
      ((goUntilTreeCases X take
          (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
          fuel k subs ht.subs).mapError fun x =>
            ({ x.2.1 with path := ⟨next, ctx, r, x.1, cases.length⟩ :: x.2.1.path }, x.2.2)).bind
        fun res => .ok (stepResult registry D next ctx r cases res.1,
          if budget.isNone then none else res.2) := by
  rw [goUntilTree]
  dsimp only
  split <;> (rename_i heq; rw [heq]; rfl)

/-- **The plan search's cases**: none. -/
theorem goGreedyTreeCases_nil {k : Nat} {h} :
    goGreedyTreeCases X budget fuel k [] h = ([], budget) := by
  unfold goGreedyTreeCases
  rw [goUntilTreeCases]

/-- **The plan search's cases**, in turn: the first with the budget given, the others with what it
left. -/
theorem goGreedyTreeCases_cons {k : Nat} {t : Steps Sig (Decision Sig × SearchState Sig X.T)}
    {ts : List (Steps Sig (Decision Sig × SearchState Sig X.T))}
    {h : ∀ t' ∈ t :: ts, t'.AllOpen fun p => k ≤ p.2.memo.freeRun} :
    goGreedyTreeCases X budget fuel k (t :: ts) h =
      let res := goGreedyTree X budget (caseFuel budget fuel) k t (h t List.mem_cons_self)
      let rest := goGreedyTreeCases X res.2 fuel k ts
        (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
      (res.1 :: rest.1, rest.2) := by
  simp only [goGreedyTreeCases, goGreedyTree]
  rw [goUntilTreeCases_cons]
  cases goUntilTree X noStop budget (caseFuel budget fuel) k t (h t List.mem_cons_self) with
  | error x => exact x.2.elim
  | ok res =>
      dsimp only
      cases goUntilTreeCases X noStop res.2 fuel k ts
          (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) with
      | error x => exact x.2.2.elim
      | ok rest => rfl

/-- **A state the plan search's step closes** gives the plan that closes it. -/
theorem goGreedy_closed {p : Plan Sig} (hs : step X S d = .closed p) :
    goGreedy X budget fuel S d = (.ok (Thunk.pure ⟨[], p, none⟩), budget) := by
  unfold goGreedy
  rw [goUntil_closed hs]

/-- **A state where the plan search's step has no move** is the failure's one leaf. -/
theorem goGreedy_stuck (hs : step X S d = .stuck) :
    goGreedy X budget fuel S d = (.error [S.leaf], budget.map (· - 1)) := by
  unfold goGreedy
  rw [goUntil_stuck hs]
  rfl

/-- **A state where the plan search's move costs fuel and none is left** is the failure's one
leaf; the search marks it as not explored where the budget is spent. -/
theorem goGreedy_outOfFuel {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {t : Thunk (Steps Sig (Decision Sig × SearchState Sig X.T))}
    (hs : step X S d = .move r cases t)
    (hf : fuelAfter (S.memo.freeStep S.ctx r) fuel = none) :
    goGreedy X budget fuel S d =
      (.error [{ S.leaf with fuelOut := true, unexplored := budget == some 0 }],
        budget.map (· - 1)) := by
  unfold goGreedy
  rw [goUntil_outOfFuel hs hf]

/-- **A move the plan search's step takes**: the plan search walks its tree with the fuel the
move leaves. -/
theorem goGreedy_move {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {t : Thunk (Steps Sig (Decision Sig × SearchState Sig X.T))} {fuel' : Nat}
    (hs : step X S d = .move r cases t)
    (hf : fuelAfter (S.memo.freeStep S.ctx r) fuel = some fuel') :
    goGreedy X budget fuel S d =
      goGreedyTree X budget fuel' (runFloor X S r) t.get
        (step_allOpen hs) := by
  unfold goGreedy goGreedyTree
  rw [goUntil_move hs hf]

/-- **An open case of the plan search's tree** is the next step. -/
theorem goGreedyTree_open {k : Nat} {p : Decision Sig × SearchState Sig X.T}
    {ht : (Steps.open p : Steps Sig _).AllOpen fun p => k ≤ p.2.memo.freeRun} :
    goGreedyTree X budget fuel k (.open p) ht = goGreedy X budget fuel p.2 p.1 := by
  unfold goGreedyTree goGreedy
  rw [goUntilTree_open]

/-- **A closed case of the plan search's tree** gives its plan. -/
theorem goGreedyTree_closed {k : Nat} {p : Plan Sig}
    {ht : (Steps.closed p : Steps Sig (Decision Sig × SearchState Sig X.T)).AllOpen
      fun p => k ≤ p.2.memo.freeRun} :
    goGreedyTree X budget fuel k (.closed p) ht = (.ok (Thunk.pure ⟨[], p, none⟩), budget) := by
  unfold goGreedyTree
  rw [goUntilTree_closed]

/-- **A move of the plan search's tree**: its cases' trees, under the budget they share, give the
move's result (`stepResult`). -/
theorem goGreedyTree_reduce {k : Nat} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)}
    {subs : List (Steps Sig (Decision Sig × SearchState Sig X.T))}
    {ht : (Steps.reduce next ctx r cases subs).AllOpen fun p => k ≤ p.2.memo.freeRun} :
    goGreedyTree X budget fuel k (.reduce next ctx r cases subs) ht =
      (stepResult registry D next ctx r cases
        (goGreedyTreeCases X
          (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
          fuel k subs ht.subs).1,
        if budget.isNone then none else
          (goGreedyTreeCases X
            (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
              else budget)
            fuel k subs ht.subs).2) := by
  unfold goGreedyTree goGreedyTreeCases
  rw [goUntilTree_reduce]
  cases goUntilTreeCases X noStop
      (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
      fuel k subs ht.subs with
  | error x => exact x.2.2.elim
  | ok res => rfl

end Steps

/-- A step's result is a plan where every case gives one, and there are as many as cases. -/
theorem stepResult_ok {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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
theorem stepResult_error {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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

/-- A step's result is a failure with no leaf where every case gives a plan. -/
theorem stepResult_error_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cs : List (Supply × Ctx Sig)}
    {results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))}
    {ls : List (OpenLeaf Sig)}
    (h : stepResult registry D next ctx r cs results = .error ls)
    (hall : ∀ res ∈ results, ∃ p, res = .ok p) : ls = [] := by
  unfold stepResult at h
  split at h
  · rename_i ls' hc
    cases h
    refine List.eq_nil_iff_forall_not_mem.mpr fun l hl => ?_
    obtain ⟨i, ls'', l', hi, -, -⟩ := combineBranches_error hc l hl
    obtain ⟨p, hp⟩ := hall _ (List.mem_of_getElem? hi)
    cases hp
  · split at h
    · cases h
    · cases h
      rfl

/-! ## The cases of a step -/

/-- **The search explores every case of a move**: the cases' trees give one result each. -/
theorem goGreedyTreeCases_length {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (budget : Option Nat) (fuel k : Nat) :
    ∀ (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
      (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun),
      (goGreedyTreeCases X budget fuel k ts h).1.length = ts.length
  | [], _ => by simp [goGreedyTreeCases_nil]
  | t :: ts, h => by
      rw [goGreedyTreeCases_cons]
      simp only [List.length_cons]
      rw [goGreedyTreeCases_length X _ fuel k ts]

/-- **The decision a step leaves is the model's step there**: a decision that closes, has no move
or takes a move is the model's step that does. -/
theorem searchStep_of_step {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {X : StateSpec registry D} {S : SearchState Sig X.T} {d : Decision Sig}
    (hd : d.toStep = searchStep registry D S.next S.ctx S.memo) :
    (∀ p, step X S d = .closed p → searchStep registry D S.next S.ctx S.memo = .closes p) ∧
    (step X S d = .stuck → searchStep registry D S.next S.ctx S.memo = .stuck) ∧
    (∀ r cases t, step X S d = .move r cases t →
      searchStep registry D S.next S.ctx S.memo = .move r cases) := by
  rw [← hd]
  refine ⟨fun p h => ?_, fun h => ?_, fun r cases t h => ?_⟩ <;>
    (unfold step at h; split at h <;> (try cases h) <;> rfl)

/-! ## The leaves the search fails with are its model's -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The leaf at `next`, `ctx`, `memo` whose path is `pre`, with no flag set. -/
abbrev OpenLeaf.at (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) (pre : List (PathStep Sig)) :
    OpenLeaf Sig :=
  { next, ctx, memo, fuelOut := false, path := pre }

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The case of a move whose tree the search walks, at the index of a tree. -/
theorem case_of_sub {α β : Type} {cases : List α} {subs : List β}
    (hlen : subs.length = cases.length) {i : Nat} {t : β} (ht : subs[i]? = some t) :
    ∃ c, cases[i]? = some c := by
  have hi : i < cases.length := hlen ▸ (List.getElem?_eq_some_iff.mp ht).1
  exact ⟨cases[i], List.getElem?_eq_getElem hi⟩

mutual
/-- **The leaves the search fails with, from a state its model reaches**, with the invariant and
a decision that is the model's step there, are leaves its model reaches, each with the path from
that state appended to the state's, at which the search has no move or a move that costs fuel;
and the failure has one. -/
theorem goGreedy_leaves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (ctx₀ : Ctx Sig) (budget : Option Nat) (fuel : Nat)
    (S : SearchState Sig X.T) (d : Decision Sig) (pre : List (PathStep Sig))
    (hinv : X.Inv S) (hd : d.toStep = searchStep registry D S.next S.ctx S.memo)
    (hreach : SearchReachable registry D ctx₀ (OpenLeaf.at S.next S.ctx S.memo pre))
    {ls : List (OpenLeaf Sig)} (h : (goGreedy X budget fuel S d).1 = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ { l with path := pre ++ l.path } := by
  obtain ⟨-, hst, hmv⟩ := searchStep_of_step hd
  cases hs : step X S d with
  | closed q => rw [goGreedy_closed hs] at h; cases h
  | stuck =>
      rw [goGreedy_stuck hs] at h
      cases h
      refine ⟨by simp, fun l hl => ?_⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨by simpa [OpenLeaf.reset, SearchState.leaf] using hreach, .inl ⟨hst hs, rfl⟩⟩
  | move r cases t =>
      cases hf : fuelAfter (S.memo.freeStep S.ctx r) fuel with
      | none =>
          rw [goGreedy_outOfFuel hs hf] at h
          cases h
          refine ⟨by simp, fun l hl => ?_⟩
          rw [List.mem_singleton] at hl
          subst hl
          exact ⟨by simpa [OpenLeaf.reset, SearchState.leaf] using hreach,
            .inr ⟨⟨r, cases, hmv r cases t hs, (fuelAfter_eq_none hf).1⟩, rfl⟩⟩
      | some fuel' =>
          rw [goGreedy_move hs hf] at h
          exact goGreedyTree_leaves X ctx₀ budget fuel' _ S t.get _ pre
            (step_sound hinv hd hs) hreach h
termination_by (fuel, freeRunBound - S.memo.freeRun, 0, 0)
decreasing_by exact runFloor_lt hf _ _ _ _

/-- **The leaves the search fails with in a step's tree** standing at a state its model reaches,
as `goGreedy_leaves` says of each open case's. -/
theorem goGreedyTree_leaves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (ctx₀ : Ctx Sig) (budget : Option Nat) (fuel k : Nat)
    (S : SearchState Sig X.T) (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun) (pre : List (PathStep Sig))
    (hsound : t.Sound X S)
    (hreach : SearchReachable registry D ctx₀ (OpenLeaf.at S.next S.ctx S.memo pre))
    {ls : List (OpenLeaf Sig)} (h : (goGreedyTree X budget fuel k t ht).1 = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ { l with path := pre ++ l.path } := by
  match t with
  | .open p =>
      rw [goGreedyTree_open] at h
      have _hk := ht.open_inv
      obtain ⟨hS, hinv, hd⟩ := hsound.open_inv
      subst hS
      exact goGreedy_leaves X ctx₀ budget fuel p.2 p.1 pre hinv hd hreach h
  | .closed p =>
      rw [goGreedyTree_closed] at h
      cases h
  | .reduce next ctx r cases subs =>
      rw [goGreedyTree_reduce] at h
      dsimp only at h
      obtain ⟨rfl, rfl, hinv, hmove, hlen, hsub⟩ := hsound.reduce_inv
      -- each case is a leaf of the model, below the move
      have hcase := goGreedyTreeCases_leaves X ctx₀
        (if budget.isNone && rawMove registry D S.ctx S.next r then some rawLeafBound
          else budget) fuel k subs ht.subs
      have hchild : ∀ i c, cases[i]? = some c →
          SearchReachable registry D ctx₀ (OpenLeaf.at c.1 c.2
            (Memo.atCase registry D S.next S.ctx (Memo.step registry D S.ctx S.memo r S.next) r c)
            (pre ++ [⟨S.next, S.ctx, r, i, cases.length⟩])) :=
        fun i c hc => hmove.elim (fun hmem => SearchReachable.step hreach hmem hc)
          fun hr => SearchReachable.substitute hreach hr hc
      rcases stepResult_error h with hc | ⟨-, hlen'⟩
      · refine ⟨combineBranches_error_ne_nil hc fun res hres ls' hls' => ?_, fun l hl => ?_⟩
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hres
          obtain ⟨t', ht', hp⟩ := hcase i res hi
          obtain ⟨c, hc'⟩ := case_of_sub hlen ht'
          exact (hp _ _ (hsub i c t' hc' ht') (hchild i c hc') ls' hls').1
        · obtain ⟨i, ls', l', hi, hl', rfl⟩ := combineBranches_error hc l hl
          obtain ⟨t', ht', hp⟩ := hcase i _ hi
          obtain ⟨c, hc'⟩ := case_of_sub hlen ht'
          have := (hp _ _ (hsub i c t' hc' ht') (hchild i c hc') ls' rfl).2 l' hl'
          simpa using this
      · exact absurd ((goGreedyTreeCases_length X _ fuel k subs ht.subs).trans hlen) hlen'
termination_by (fuel, freeRunBound - k, 1, sizeOf t)
decreasing_by
  all_goals first
    | exact open_lex _ _ _ _ _hk
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [Steps.reduce.sizeOf_spec]; omega)))

/-- **The leaves the trees of a move's cases fail with**: the `i`-th result is the `i`-th tree's,
and its leaves are as `goGreedyTree_leaves` says, from the state where the tree stands. -/
theorem goGreedyTreeCases_leaves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (ctx₀ : Ctx Sig) (budget : Option Nat) (fuel k : Nat)
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    ∀ (i : Nat) (res : Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))),
      (goGreedyTreeCases X budget fuel k ts h).1[i]? = some res →
      ∃ t, ts[i]? = some t ∧ ∀ (S : SearchState Sig X.T) pre, t.Sound X S →
        SearchReachable registry D ctx₀ (OpenLeaf.at S.next S.ctx S.memo pre) →
        ∀ ls : List (OpenLeaf Sig), res = .error ls →
          ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ { l with path := pre ++ l.path } := by
  intro i res hi
  match ts with
  | [] => simp [goGreedyTreeCases_nil] at hi
  | t :: ts =>
      rw [goGreedyTreeCases_cons] at hi
      dsimp only at hi
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          refine ⟨t, rfl, fun S pre hsound hreach ls hls => ?_⟩
          exact goGreedyTree_leaves X ctx₀ budget (caseFuel budget fuel) k S t _ pre hsound
            hreach hls
      | j + 1 =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨t', ht', hp⟩ := goGreedyTreeCases_leaves X ctx₀ _ fuel k ts _ j res hi
          exact ⟨t', by simpa using ht', hp⟩
termination_by (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  all_goals first
    | exact caseFuel_lex_size _ _ _ _ _ (by simp only [List.cons.sizeOf_spec]; omega)
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
end

/-- **The search from a context's root state** with the invariant: its decision there is the
model's step (`decideStep_toStep`). -/
theorem start_decide {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) :
    X.Inv (X.start next ctx memo) ∧
      (decideStep X (X.start next ctx memo)).toStep = searchStep registry D next ctx memo :=
  ⟨X.inv_root next ctx memo, decideStep_toStep (X.inv_root next ctx memo)⟩

/-- **The leaves `certify`'s search fails with are its model's** (`SearchReachable`, without the
flags), and at each it has no move, or a move that costs fuel, where it found none left; and a
failure has a leaf. -/
theorem synthPlanE_leaves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig}
    {ls : List (OpenLeaf Sig)} (h : synthPlanE registry D fuel ctx₀ = .error ls) :
    ls ≠ [] ∧ ∀ l ∈ ls, DriverLeaf registry D ctx₀ l := by
  have hg : (goGreedyFrom (StateSpec.none registry D) none fuel (Supply.ofCtx ctx₀) ctx₀
      {}).1 = .error ls := by
    simp only [synthPlanE] at h
    cases hg : (goGreedyFrom (StateSpec.none registry D) none fuel (Supply.ofCtx ctx₀) ctx₀
      {}).1 <;> simp_all [Except.map]
  obtain ⟨hinv, hd⟩ := start_decide (StateSpec.none registry D) (Supply.ofCtx ctx₀) ctx₀ {}
  have := goGreedy_leaves (StateSpec.none registry D) ctx₀ none fuel _ _ [] hinv hd
    SearchReachable.root hg
  simpa using this

/-! ## More fuel: the same answer, unless the fuel ran out -/

/-- **The search did not run out of fuel**: it found a plan, or at every leaf it fails with it has
no move. -/
def NoFuelStop (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
theorem NoFuelStop.of_stepResult {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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
/-- **A search that did not run out of fuel gives the same with more**, from a state with the
invariant whose decision is the model's step: the same plan, or the same failure, and the same
budget left: its steps are the same, and it took every move it was asked for. -/
theorem goGreedy_fuel_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (budget : Option Nat) (fuel : Nat) (S : SearchState Sig X.T)
    (d : Decision Sig) {fuel' : Nat} (hle : fuel ≤ fuel') (hinv : X.Inv S)
    (hd : d.toStep = searchStep registry D S.next S.ctx S.memo)
    (h : NoFuelStop registry D (goGreedy X budget fuel S d).1) :
    goGreedy X budget fuel' S d = goGreedy X budget fuel S d := by
  obtain ⟨-, -, hmv⟩ := searchStep_of_step hd
  cases hs : step X S d with
  | closed q => rw [goGreedy_closed hs, goGreedy_closed hs]
  | stuck => rw [goGreedy_stuck hs, goGreedy_stuck hs]
  | move r cases t =>
      cases hf : fuelAfter (S.memo.freeStep S.ctx r) fuel with
      | none =>
          rw [goGreedy_outOfFuel hs hf] at h
          have := h _ List.mem_cons_self
          simp only [SearchState.leaf, hmv r cases t hs] at this
          cases this
      | some f =>
          obtain ⟨f', hf', hff⟩ := fuelAfter_mono hf hle
          rw [goGreedy_move hs hf] at h ⊢
          rw [goGreedy_move hs hf']
          exact goGreedyTree_fuel_le X budget f _ S t.get _ hff (step_sound hinv hd hs) h
termination_by (fuel, freeRunBound - S.memo.freeRun, 0, 0)
decreasing_by exact runFloor_lt hf _ _ _ _

/-- **A step's tree that did not run out of fuel gives the same with more.** -/
theorem goGreedyTree_fuel_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (budget : Option Nat) (fuel k : Nat) (S : SearchState Sig X.T)
    (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun) {fuel' : Nat} (hle : fuel ≤ fuel')
    (hsound : t.Sound X S)
    (h : NoFuelStop registry D (goGreedyTree X budget fuel k t ht).1) :
    goGreedyTree X budget fuel' k t ht = goGreedyTree X budget fuel k t ht := by
  match t with
  | .open p =>
      have _hk := ht.open_inv
      rw [goGreedyTree_open] at h ⊢
      rw [goGreedyTree_open]
      obtain ⟨hS, hinv, hd⟩ := hsound.open_inv
      subst hS
      exact goGreedy_fuel_le X budget fuel p.2 p.1 hle hinv hd h
  | .closed p => rw [goGreedyTree_closed, goGreedyTree_closed]
  | .reduce next ctx r cases subs =>
      rw [goGreedyTree_reduce] at h ⊢
      rw [goGreedyTree_reduce]
      dsimp only at h
      obtain ⟨-, -, -, -, hlen, hsub⟩ := hsound.reduce_inv
      rw [goGreedyTreeCases_fuel_le X _ fuel k subs ht.subs hle
        (fun t' ht' => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht'
          obtain ⟨c, hc⟩ := case_of_sub hlen hi
          exact ⟨_, hsub i c t' hc hi⟩)
        (NoFuelStop.of_stepResult h)]
termination_by (fuel, freeRunBound - k, 1, sizeOf t)
decreasing_by
  all_goals first
    | exact open_lex _ _ _ _ _hk
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [Steps.reduce.sizeOf_spec]; omega)))

/-- **The trees of a move's cases that did not run out of fuel give the same with more.** -/
theorem goGreedyTreeCases_fuel_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (budget : Option Nat) (fuel k : Nat)
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) {fuel' : Nat}
    (hle : fuel ≤ fuel') (hsound : ∀ t ∈ ts, ∃ S, t.Sound X S)
    (hno : ∀ res ∈ (goGreedyTreeCases X budget fuel k ts h).1, NoFuelStop registry D res) :
    goGreedyTreeCases X budget fuel' k ts h = goGreedyTreeCases X budget fuel k ts h := by
  match ts with
  | [] => simp [goGreedyTreeCases_nil]
  | t :: ts =>
      rw [goGreedyTreeCases_cons] at hno ⊢
      rw [goGreedyTreeCases_cons]
      dsimp only at hno ⊢
      -- with more fuel the case gets more: the move's fuel, or none past the budget
      have hcase : caseFuel budget fuel ≤ caseFuel budget fuel' := by
        unfold caseFuel
        split <;> omega
      obtain ⟨S, hS⟩ := hsound t List.mem_cons_self
      rw [goGreedyTree_fuel_le X budget (caseFuel budget fuel) k S t _ hcase hS
        (hno _ List.mem_cons_self)]
      rw [goGreedyTreeCases_fuel_le X _ fuel k ts _ hle
        (fun t' ht' => hsound t' (List.mem_cons_of_mem _ ht'))
        (fun res hres => hno res (List.mem_cons_of_mem _ hres))]
termination_by (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  all_goals first
    | exact caseFuel_lex_size _ _ _ _ _ (by simp only [List.cons.sizeOf_spec]; omega)
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
end

/-- **With more fuel, `certify`'s search gives the same answer, unless it ran out of fuel**: the
same plan, or the same failure where it has no move at every leaf it fails with (on a model and a
seed of the scope, each such leaf gives an attack: `synthPlanE_never_stuck`).  More fuel changes
only a search that stopped somewhere for want of it. -/
theorem synthPlanE_more_fuel {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel fuel' : Nat}
    {ctx₀ : Ctx Sig} (h : NoFuelStop registry D (synthPlanE registry D fuel ctx₀))
    (hle : fuel ≤ fuel') :
    synthPlanE registry D fuel' ctx₀ = synthPlanE registry D fuel ctx₀ := by
  simp only [synthPlanE, goGreedyFrom] at h ⊢
  obtain ⟨hinv, hd⟩ := start_decide (StateSpec.none registry D) (Supply.ofCtx ctx₀) ctx₀ {}
  have h' : NoFuelStop registry D (goGreedy (StateSpec.none registry D) none fuel
      ((StateSpec.none registry D).start (Supply.ofCtx ctx₀) ctx₀ {})
      (decideStep (StateSpec.none registry D)
        ((StateSpec.none registry D).start (Supply.ofCtx ctx₀) ctx₀ {}))).1 := by
    cases hg : (goGreedy (StateSpec.none registry D) none fuel
        ((StateSpec.none registry D).start (Supply.ofCtx ctx₀) ctx₀ {})
        (decideStep (StateSpec.none registry D)
          ((StateSpec.none registry D).start (Supply.ofCtx ctx₀) ctx₀ {}))).1 <;>
      simp_all [Except.map, NoFuelStop]
  rw [goGreedy_fuel_le (StateSpec.none registry D) none fuel _ _ hle hinv hd h']

/-- **A plan `certify`'s search finds with some fuel, it finds with more**: the same plan. -/
theorem synthPlanE_fuel_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel fuel' : Nat}
    {ctx₀ : Ctx Sig} {p : Plan Sig} (h : synthPlanE registry D fuel ctx₀ = .ok p)
    (hle : fuel ≤ fuel') : synthPlanE registry D fuel' ctx₀ = .ok p := by
  rw [synthPlanE_more_fuel (by rw [h]; trivial) hle, h]

/-! ## The search that stops at a leaf

`certify` runs the search with a stop (`synthPlanUntil`), the plan search with one that never
fires (`synthPlanE`).  Where the search stops, it stops at the first leaf with no move that the
stop takes among the leaves the plan search fails with, in their order (`firstTaken`); where it
does not, it answers what the plan search answers (`goUntil_eq`, `synthPlanUntil_eq`).  So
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
the first such leaf, with its path from this state (`untilOf`, `firstTaken`). -/
theorem goUntil_eq {α : Type} {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (take : OpenLeaf Sig → Option α) (budget : Option Nat)
    (fuel : Nat) (S : SearchState Sig X.T) (d : Decision Sig) :
    goUntil X take budget fuel S d = untilOf take (goGreedy X budget fuel S d) := by
  cases hs : step X S d with
  | closed q => rw [goUntil_closed hs, goGreedy_closed hs]; rfl
  | stuck =>
      rw [goUntil_stuck hs, goGreedy_stuck hs]
      simp only [untilOf, firstTaken, List.findSome?_cons, List.findSome?_nil, SearchState.leaf,
        Bool.false_eq_true, ite_false]
      cases take { next := S.next, ctx := S.ctx, memo := S.memo, fuelOut := false } <;> rfl
  | move r cases t =>
      cases hf : fuelAfter (S.memo.freeStep S.ctx r) fuel with
      | none =>
          rw [goUntil_outOfFuel hs hf, goGreedy_outOfFuel hs hf]
          simp [untilOf, firstTaken]
      | some fuel' =>
          rw [goUntil_move hs hf, goGreedy_move hs hf]
          exact goUntilTree_eq X take budget fuel' _ t.get _
termination_by (fuel, freeRunBound - S.memo.freeRun, 0, 0)
decreasing_by exact runFloor_lt hf _ _ _ _

/-- **The search with the stop `take` through a step's tree** answers what the plan search
answers, but where a leaf with no move that `take` takes is among those the plan search fails
with. -/
theorem goUntilTree_eq {α : Type} {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (take : OpenLeaf Sig → Option α) (budget : Option Nat)
    (fuel k : Nat) (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    goUntilTree X take budget fuel k t ht = untilOf take (goGreedyTree X budget fuel k t ht) := by
  match t with
  | .open p =>
      have _hk := ht.open_inv
      rw [goUntilTree_open, goGreedyTree_open]
      exact goUntil_eq X take budget fuel p.2 p.1
  | .closed p => rw [goUntilTree_closed, goGreedyTree_closed]; rfl
  | .reduce next ctx r cases subs =>
      rw [goUntilTree_reduce, goGreedyTree_reduce,
        goUntilTreeCases_eq X take _ fuel k subs ht.subs]
      have hlen := goGreedyTreeCases_length X
        (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
        fuel k subs ht.subs
      generalize goGreedyTreeCases X
        (if budget.isNone && rawMove registry D ctx next r then some rawLeafBound else budget)
        fuel k subs ht.subs = gc at hlen ⊢
      cases hsr : stepResult registry D next ctx r cases gc.1 with
      | ok p =>
          rw [firstTakenCases_of_ok (stepResult_ok hsr).1]
          simp [Except.bind, Except.mapError, hsr, untilOf]
      | error ls =>
          rcases stepResult_error hsr with hc | ⟨hall, -⟩
          · simp only [untilOf, combineBranches_firstTaken (take := take) hc, Nat.zero_add]
            cases firstTakenCases take gc.1 <;> simp [Except.bind, Except.mapError, hsr]
          · obtain rfl : ls = [] := stepResult_error_nil hsr hall
            rw [firstTakenCases_of_ok hall]
            simp [Except.bind, Except.mapError, hsr, untilOf, firstTaken]
termination_by (fuel, freeRunBound - k, 1, sizeOf t)
decreasing_by
  all_goals first
    | exact open_lex _ _ _ _ _hk
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [Steps.reduce.sizeOf_spec]; omega)))

/-- **The search with the stop `take` through the trees of a move's cases** answers what the plan
search answers, but where a case's failure has a leaf with no move that `take` takes: then it
stops at the first such leaf, with the index of its case (`firstTakenCases`). -/
theorem goUntilTreeCases_eq {α : Type} {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (X : StateSpec registry D) (take : OpenLeaf Sig → Option α) (budget : Option Nat)
    (fuel k : Nat) (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    goUntilTreeCases X take budget fuel k ts h =
      match firstTakenCases take (goGreedyTreeCases X budget fuel k ts h).1 with
      | some x => .error x
      | none => .ok (goGreedyTreeCases X budget fuel k ts h) := by
  match ts with
  | [] => rw [goUntilTreeCases, goGreedyTreeCases_nil]; rfl
  | t :: ts =>
      rw [goUntilTreeCases_cons, goGreedyTreeCases_cons,
        goUntilTree_eq X take budget (caseFuel budget fuel) k t _]
      generalize goGreedyTree X budget (caseFuel budget fuel) k t _ = g
      obtain ⟨res, b⟩ := g
      cases res with
      | ok p =>
          simp only [untilOf, firstTakenCases]
          rw [goUntilTreeCases_eq X take b fuel k ts _]
          cases firstTakenCases take (goGreedyTreeCases X b fuel k ts _).1 <;> rfl
      | error ls =>
          simp only [untilOf, firstTakenCases]
          cases firstTaken take ls with
          | some s => rfl
          | none =>
              simp only [Option.map_none, Option.none_or]
              rw [goUntilTreeCases_eq X take b fuel k ts _]
              cases firstTakenCases take (goGreedyTreeCases X b fuel k ts _).1 <;> rfl
termination_by (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  all_goals first
    | exact caseFuel_lex_size _ _ _ _ _ (by simp only [List.cons.sizeOf_spec]; omega)
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
end

/-! ## A state that refines today's: the same search

A specification whose fields answer what today's functions answer under its invariant
(`StateSpec`), and whose every update keeps the invariant, searches as today's search does: its
step's trees are today's, with its fields at their open cases, and the driver gives the same
answer, plan or leaves (`goUntil_erase`, `goUntil_start`).  The search `certify` runs carries the
leaf's index (`StateSpec.indexed`, `synthPlanUntil`), and so answers what the search over today's
state answers (`goUntil_indexed`). -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Refines
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **The state with the fields of `X` dropped**: a state of today's search. -/
@[expose] def StateSpec.toNone (X : StateSpec registry D) (S : SearchState Sig X.T) :
    SearchState Sig (StateSpec.none registry D).T :=
  ⟨S.next, S.ctx, S.memo, ()⟩

/-- **Two trees of a step are one**, but for the states at their open cases, related by `R`: the
same reductions, at the same contexts, with the same cases, and the same closed cases. -/
inductive Steps.Rel {σ τ : Type} (R : σ → τ → Prop) : Steps Sig σ → Steps Sig τ → Prop
  | «open» {s : σ} {t : τ} : R s t → Steps.Rel R (.open s) (.open t)
  | closed (p : Plan Sig) : Steps.Rel R (.closed p) (.closed p)
  | reduce {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
      {subs : List (Steps Sig σ)} {subs' : List (Steps Sig τ)} :
      subs.length = subs'.length →
      (∀ (i : Nat) (t : Steps Sig σ) (t' : Steps Sig τ), subs[i]? = some t →
        subs'[i]? = some t' → Steps.Rel R t t') →
      Steps.Rel R (.reduce next ctx r cases subs) (.reduce next ctx r cases subs')

/-- **Callees grafted at related open cases** give related trees. -/
theorem Steps.Rel.bind {σ τ σ' τ' : Type} {R : σ → τ → Prop} {Q : σ' → τ' → Prop}
    {t : Steps Sig σ} {t' : Steps Sig τ} (h : Steps.Rel R t t') {f : σ → Steps Sig σ'}
    {g : τ → Steps Sig τ'} (hf : ∀ s s', R s s' → Steps.Rel Q (f s) (g s')) :
    Steps.Rel Q (t.bind f) (t'.bind g) := by
  induction h with
  | «open» hr => exact hf _ _ hr
  | closed p => exact .closed p
  | reduce hlen _ ih =>
      rw [Steps.bind, Steps.bind, Steps.bindList_eq, Steps.bindList_eq]
      refine .reduce (by simp [hlen]) fun i u u' hu hu' => ?_
      simp only [List.getElem?_map] at hu hu'
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hu'
      exact ih i v v' hv hv'

end Refines
end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Refines
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **A state of `X` and today's state it refines**, with a value each: the same value, the same
state but for the fields, and the invariant. -/
@[expose] def Refines (X : StateSpec registry D) {α : Type} (p : α × SearchState Sig X.T)
    (q : α × SearchState Sig (StateSpec.none registry D).T) : Prop :=
  p.1 = q.1 ∧ q.2 = X.toNone p.2 ∧ X.Inv p.2

/-- **A callee of `X` and today's callee**, at a state with the invariant and today's state it
refines, give related trees. -/
@[expose] def RedRefines (X : StateSpec registry D) {α : Type} (k : Red Sig X.T α)
    (k' : Red Sig (StateSpec.none registry D).T α) : Prop :=
  ∀ S, X.Inv S → Steps.Rel (Refines X) (k S) (k' (X.toNone S))

end Refines
end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Refines
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **Every update keeps the invariant of `X`**, whatever the move and the bookkeeping. -/
@[expose] def StateSpec.KeepsInv (X : StateSpec registry D) : Prop :=
  ∀ (S : SearchState Sig X.T) (r : Reduction Sig) (memo : Memo Sig) (c : Supply × Ctx Sig)
    (memo' : Memo Sig), X.Inv S → X.Inv ⟨c.1, c.2, memo', X.update S r memo c⟩

end Refines
end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Refines
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

variable (X : StateSpec registry D) (hX : X.KeepsInv)
include hX

/-- **A move, then related callees.** -/
theorem RedRefines.apply {α : Type} {k : Red Sig X.T α}
    {k' : Red Sig (StateSpec.none registry D).T α}
    (hk : RedRefines X k k') (m : Reduction Sig × List (Supply × Ctx Sig)) :
    RedRefines X (Red.apply X m *> k) (Red.apply (StateSpec.none registry D) m *> k') := by
  intro S h
  rw [Red.apply_seqRight X m k S, Red.apply_seqRight (StateSpec.none registry D) m k' (X.toNone S)]
  refine .reduce (by simp) fun i t t' ht ht' => ?_
  simp only [List.getElem?_map] at ht ht'
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [hc] at ht'
  cases ht'
  exact hk _ (hX _ _ _ _ _ h)

/-- **A move inside a step, then related callees.** -/
theorem RedRefines.applyInside {α : Type} {k : Red Sig X.T α}
    {k' : Red Sig (StateSpec.none registry D).T α}
    (hk : RedRefines X k k') (m : Reduction Sig × List (Supply × Ctx Sig)) :
    RedRefines X (Red.applyInside X m k) (Red.applyInside (StateSpec.none registry D) m k') := by
  intro S h
  unfold Red.applyInside
  by_cases hc : closesInside registry D S = true
  · have hc₁ : X.closesInside S = true := (X.closesInside_eq S h).trans hc
    have hc₂ : (StateSpec.none registry D).closesInside (X.toNone S) = true := hc
    simp only [hc₁, hc₂, ↓reduceIte]
    exact .closed _
  · have hc₁ : ¬X.closesInside S = true := by rw [X.closesInside_eq S h]; exact hc
    have hc₂ : ¬(StateSpec.none registry D).closesInside (X.toNone S) = true := hc
    simp only [hc₁, hc₂, Bool.false_eq_true, ↓reduceIte]
    exact RedRefines.apply X hX hk m S h

/-- **A substitution of a round, then related callees.** -/
theorem RedRefines.applyInRound {α : Type} {k : Red Sig X.T α}
    {k' : Red Sig (StateSpec.none registry D).T α}
    (hk : RedRefines X k k') (m : Reduction Sig × List (Supply × Ctx Sig)) :
    RedRefines X (Red.applyInRound X m k) (Red.applyInRound (StateSpec.none registry D) m k') := by
  intro S h
  unfold Red.applyInRound
  by_cases hc : closesInside registry D S = true
  · have hc₂ : closesInside registry D
        ((X.toNone S) : SearchState Sig (StateSpec.none registry D).T) = true := hc
    simp only [hc, hc₂, ↓reduceIte]
    exact .closed _
  · have hc₂ : ¬closesInside registry D
        ((X.toNone S) : SearchState Sig (StateSpec.none registry D).T) = true := hc
    simp only [hc, hc₂, Bool.false_eq_true, ↓reduceIte]
    exact RedRefines.apply X hX hk m S h

/-- **The rest of a round, then related callees.** -/
theorem substRound_refines {α : Type} (ctx₀ : Ctx Sig)
    {k : List (Constraint Sig) → Red Sig X.T α}
    {k' : List (Constraint Sig) → Red Sig (StateSpec.none registry D).T α}
    (hk : ∀ eqs, RedRefines X (k eqs) (k' eqs)) :
    ∀ (live : List TermMetaId) (eqs : List (Constraint Sig))
      (ds : List (TermMetaId × Sig.GTermPattern)),
      RedRefines X (substRound X ctx₀ k live eqs ds)
        (substRound (StateSpec.none registry D) ctx₀ k' live eqs ds)
  | _, eqs, [] => hk eqs
  | live, eqs, (x, t) :: ds => by
      intro S h
      simp only [substRound]
      have e1 : (X.toNone S).next = S.next := rfl
      have e2 : (X.toNone S).ctx = S.ctx := rfl
      have e3 : (X.toNone S).memo = S.memo := rfl
      rw [e1, e2, e3]
      split
      · exact substRound_refines ctx₀ hk live eqs ds S h
      split
      · exact hk eqs S h
      · exact substRound_refines ctx₀ hk live eqs ds S h
      · split
        · exact RedRefines.applyInRound X hX (substRound_refines ctx₀ hk _ _ ds) _ S h
        · exact hk eqs S h

omit hX in
/-- **Where the simplification settles a state, the same.** -/
theorem settleWith_refines (S : SearchState Sig X.T) (h : X.Inv S)
    (simp? : Option ((Reduction Sig × List (Supply × Ctx Sig)) ×
      List (TermMetaId × Sig.GTermPattern))) :
    Steps.Rel (Refines X) (settleWith X S simp?)
      (settleWith (StateSpec.none registry D) (X.toNone S) simp?) := by
  unfold settleWith
  rw [X.contradiction?_eq S h]
  have hc : (StateSpec.none registry D).contradiction? (X.toNone S) =
      contradiction? registry D S.next S.ctx := rfl
  rw [hc]
  have hd : decideOpen X S simp? = decideOpen (StateSpec.none registry D) (X.toNone S) simp? := by
    unfold decideOpen
    rw [X.rankedGoals_eq S h]
    rfl
  split
  · exact .closed _
  · rw [hd]
    exact .open ⟨rfl, rfl, h⟩

/-- **The simplification of a case, the same.** -/
theorem simplifyN_refines (paid : Bool) :
    ∀ (n : Nat) (eqs : List (Constraint Sig)) (src : Bool),
      RedRefines X (simplifyN X paid n eqs src)
        (simplifyN (StateSpec.none registry D) paid n eqs src)
  | 0, _, _ => fun S h => by
      simp only [simplifyN, settle]
      rw [X.simplification?_eq S h]
      exact settleWith_refines X S h _
  | n + 1, eqs, src => fun S h => by
      simp only [simplifyN]
      rw [X.simplification?_eq S h]
      have hs : (StateSpec.none registry D).simplification? (X.toNone S) =
          simplificationRound? registry D S.ctx S.memo S.next := rfl
      rw [hs]
      have e2 : (X.toNone S).ctx = S.ctx := rfl
      have e3 : (X.toNone S).memo = S.memo := rfl
      split
      · rename_i m rest _
        rw [e2, e3]
        split
        · rename_i hf
          have hf' : S.memo.freeStep S.ctx m.1 = true := by
            rw [← Memo.freeStepFast_eq]; exact (Bool.and_eq_true _ _ ▸ hf).2
          rw [simpMove_eq X S _ eqs m rest hf',
            simpMove_eq (StateSpec.none registry D) (X.toNone S) _ eqs m rest hf']
          refine RedRefines.applyInside X hX (fun S' h' => ?_) m S h
          exact substRound_refines X hX S.ctx (fun eqs' => simplifyN_refines paid n eqs' src)
            _ _ _ S' h'
        · exact settleWith_refines X S h _
      · have hu : unifyMove? X S eqs src =
            unifyMove? (StateSpec.none registry D) (X.toNone S) eqs src := rfl
        rw [← hu]
        split
        · rename_i m _
          refine RedRefines.applyInside X hX (fun S' h' => ?_) m S h
          exact simplifyN_refines paid n _ src S' h'
        · exact settleWith_refines X S h _

/-- **The simplification of a case, with its bound, the same.** -/
theorem simplify_refines (paid : Bool) (eqs : List (Constraint Sig)) (src : Bool) :
    RedRefines X (simplify X paid eqs src) (simplify (StateSpec.none registry D) paid eqs src) :=
  fun S h => simplifyN_refines X hX paid _ eqs src S h

/-- **A step's tree, the same**, at a state with the invariant: the same move, and the trees of
its cases related. -/
theorem step_refines (S : SearchState Sig X.T) (h : X.Inv S) (d : Decision Sig) :
    match step X S d with
    | .closed p => step (StateSpec.none registry D) (X.toNone S) d = .closed p
    | .stuck => step (StateSpec.none registry D) (X.toNone S) d = .stuck
    | .move r cases t => ∃ t',
        step (StateSpec.none registry D) (X.toNone S) d = .move r cases t' ∧
        Steps.Rel (Refines X) t.get t'.get := by
  have hi : ∀ r cases rest, Steps.Rel (Refines X) (insertMove X S r cases rest)
      (insertMove (StateSpec.none registry D) (X.toNone S) r cases rest) := by
    intro r cases rest
    unfold insertMove
    simp only [substRoundFast_eq]
    refine RedRefines.apply X hX (fun S' h' => ?_) (r, cases) S h
    simp only [Red.atCase]
    exact substRound_refines X hX S.ctx (fun eqs => simplify_refines X hX _ eqs _) _ _ _ S' h'
  cases d with
  | closes p => rfl
  | stuck => rfl
  | simplification r cases rest => exact ⟨_, rfl, hi r cases rest⟩
  | goal r cases => exact ⟨_, rfl, hi r cases []⟩

end Refines

section RefinesDriver

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

mutual
/-- **The search over `X` answers what today's search answers**, from a state with the invariant
and today's state it refines. -/
theorem goUntil_erase (X : StateSpec registry D) (hX : X.KeepsInv) {α : Type}
    (take : OpenLeaf Sig → Option α) (budget : Option Nat)
    (fuel : Nat) (S : SearchState Sig X.T) (d : Decision Sig) (h : X.Inv S) :
    goUntil X take budget fuel S d =
      goUntil (StateSpec.none registry D) take budget fuel (X.toNone S) d := by
  have hs := step_refines X hX S h d
  cases hst : step X S d with
  | closed p =>
      rw [hst] at hs
      rw [goUntil_closed hst, goUntil_closed hs]
  | stuck =>
      rw [hst] at hs
      rw [goUntil_stuck hst, goUntil_stuck hs]
      rfl
  | move r cases t =>
      rw [hst] at hs
      obtain ⟨t', hs', hrel⟩ := hs
      have hf' : ((X.toNone S).memo.freeStep (X.toNone S).ctx r) = S.memo.freeStep S.ctx r := rfl
      cases hf : fuelAfter (S.memo.freeStep S.ctx r) fuel with
      | none =>
          rw [goUntil_outOfFuel hst hf, goUntil_outOfFuel hs' (hf'.symm ▸ hf)]
          rfl
      | some fuel' =>
          rw [goUntil_move hst hf, goUntil_move hs' (hf'.symm ▸ hf)]
          exact goUntilTree_erase X hX take budget fuel' _ t.get t'.get _ _ hrel
termination_by (fuel, freeRunBound - S.memo.freeRun, 0, 0)
decreasing_by exact runFloor_lt hf _ _ _ _

/-- **The search through related trees** answers the same. -/
theorem goUntilTree_erase (X : StateSpec registry D) (hX : X.KeepsInv) {α : Type}
    (take : OpenLeaf Sig → Option α) (budget : Option Nat)
    (fuel k : Nat) (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (t' : Steps Sig (Decision Sig × SearchState Sig (StateSpec.none registry D).T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun)
    (ht' : t'.AllOpen fun p => k ≤ p.2.memo.freeRun) (hr : Steps.Rel (Refines X) t t') :
    goUntilTree X take budget fuel k t ht =
      goUntilTree (StateSpec.none registry D) take budget fuel k t' ht' := by
  match t, t', hr with
  | .open p, .open q, .open hpq =>
      have _hk := ht.open_inv
      obtain ⟨h1, h2, h3⟩ := hpq
      rw [goUntilTree_open, goUntilTree_open, h1, h2]
      exact goUntil_erase X hX take budget fuel p.2 q.1 h3
  | .closed p, .closed _, .closed _ => rw [goUntilTree_closed, goUntilTree_closed]
  | .reduce next ctx r cases subs, .reduce _ _ _ _ subs', .reduce hlen hsub =>
      rw [goUntilTree_reduce, goUntilTree_reduce,
        goUntilTreeCases_erase X hX take _ fuel k subs subs' ht.subs ht'.subs hlen hsub]
termination_by (fuel, freeRunBound - k, 1, sizeOf t)
decreasing_by
  all_goals first
    | exact open_lex _ _ _ _ _hk
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [Steps.reduce.sizeOf_spec]; omega)))

/-- **The search through the trees of a move's cases, related one by one**, answers the same. -/
theorem goUntilTreeCases_erase (X : StateSpec registry D) (hX : X.KeepsInv) {α : Type}
    (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel k : Nat)
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (ts' : List (Steps Sig (Decision Sig × SearchState Sig (StateSpec.none registry D).T)))
    (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun)
    (h' : ∀ t ∈ ts', t.AllOpen fun p => k ≤ p.2.memo.freeRun)
    (hlen : ts.length = ts'.length)
    (hsub : ∀ (i : Nat) (t : Steps Sig (Decision Sig × SearchState Sig X.T))
      (t' : Steps Sig (Decision Sig × SearchState Sig (StateSpec.none registry D).T)),
      ts[i]? = some t → ts'[i]? = some t' → Steps.Rel (Refines X) t t') :
    goUntilTreeCases X take budget fuel k ts h =
      goUntilTreeCases (StateSpec.none registry D) take budget fuel k ts' h' := by
  match ts, ts' with
  | [], [] => rw [goUntilTreeCases, goUntilTreeCases]
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | t :: ts, t' :: ts' =>
      rw [goUntilTreeCases_cons, goUntilTreeCases_cons,
        goUntilTree_erase X hX take budget (caseFuel budget fuel) k t t' _
          (h' t' List.mem_cons_self) (hsub 0 t t' rfl rfl)]
      cases goUntilTree (StateSpec.none registry D) take budget (caseFuel budget fuel) k t' _ with
      | error x => rfl
      | ok res =>
          dsimp only
          rw [goUntilTreeCases_erase X hX take res.2 fuel k ts ts' _ _ (by simpa using hlen)
            (fun i u u' hu hu' => hsub (i + 1) u u' hu hu')]
termination_by (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  all_goals first
    | exact caseFuel_lex_size _ _ _ _ _ (by simp only [List.cons.sizeOf_spec]; omega)
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
end

/-- **The search over `X` from a root answers what today's search answers** from that root. -/
theorem goUntil_start (X : StateSpec registry D) (hX : X.KeepsInv) {α : Type}
    (take : OpenLeaf Sig → Option α) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) :
    goUntil X take budget fuel (X.start next ctx memo) (decideStep X (X.start next ctx memo)) =
      goUntil (StateSpec.none registry D) take budget fuel
        ((StateSpec.none registry D).start next ctx memo)
        (decideStep (StateSpec.none registry D)
          ((StateSpec.none registry D).start next ctx memo)) := by
  have h : X.Inv (X.start next ctx memo) := X.inv_root next ctx memo
  have hd : decideStep X (X.start next ctx memo) =
      decideStep (StateSpec.none registry D) ((StateSpec.none registry D).start next ctx memo) := by
    unfold decideStep decideOpen
    rw [X.contradiction?_eq _ h, X.simplification?_eq _ h, X.rankedGoals_eq _ h]
    rfl
  rw [hd]
  exact goUntil_erase X hX take budget fuel _ _ h

end RefinesDriver

/-- **The search with the leaf's index answers what today's search answers**, from a root. -/
theorem goUntil_indexed {α : Type} {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel : Nat)
    (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) :
    goUntil (StateSpec.indexed registry D) take budget fuel
        ((StateSpec.indexed registry D).start next ctx memo)
        (decideStep (StateSpec.indexed registry D)
          ((StateSpec.indexed registry D).start next ctx memo)) =
      goUntil (StateSpec.none registry D) take budget fuel
        ((StateSpec.none registry D).start next ctx memo)
        (decideStep (StateSpec.none registry D)
          ((StateSpec.none registry D).start next ctx memo)) :=
  goUntil_start _ (fun S r memo c memo' h => StateSpec.indexed_inv S r memo c memo' h)
    take budget fuel next ctx memo

/-- **The search `certify` runs answers what `synthPlanE` answers**, but where a leaf with no
move that `take` takes is among the leaves `synthPlanE` fails with: then it stops at the first
such leaf, with what `take` gives there. -/
theorem synthPlanUntil_eq {α : Type} (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (take : OpenLeaf Sig → Option α) (fuel : Nat) (ctx : Ctx Sig) :
    synthPlanUntil registry D take fuel ctx =
      match synthPlanE registry D fuel ctx with
      | .ok p => .ok (.ok p)
      | .error ls =>
          match firstTaken take ls with
          | some s => .error s
          | none => .ok (.error ls) := by
  simp only [synthPlanUntil, synthPlanE, goGreedyFrom]
  rw [goUntil_indexed, goUntil_eq]
  obtain ⟨res, b⟩ := goGreedy (StateSpec.none registry D) none fuel
    ((StateSpec.none registry D).start (Supply.ofCtx ctx) ctx {})
    (decideStep (StateSpec.none registry D)
      ((StateSpec.none registry D).start (Supply.ofCtx ctx) ctx {}))
  cases res with
  | ok p => rfl
  | error ls =>
      simp only [untilOf, Except.map]
      cases firstTaken take ls <;> rfl

section UntilCorollaries

variable {α : Type} {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}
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
theorem synthPlanUntil_firstLeafStop (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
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

end Tamalean.Metatheory.Refutation.Search
