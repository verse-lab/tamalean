import Tamalean.Engine.Search.Reachable
import Tamalean.Engine.Proof.Checker.LeafPlanChecker
import Tamalean.Core.Search.CaseSupply
import Tamalean.Core.Proof.Sources.SourceCasesSound

/-!
# Every move the search takes is checked, and so is every plan's

The contexts the checker reaches from a seed (`Reached`) are those that reductions the checker
accepts lead to.  This module shows that the leaves the search reaches are among them
(`SearchReachable.reached`): every move `acceptedMoves` offers is one the plan checker accepts
(`checkReductionFromG`), with the cases the search's pruning leaves
(`mem_acceptedMoves_pruned`), and so one the checker over the traces the criteria keep accepts
(`checkReductionFromR`) where the data has no graph source, which the search, like the plan
checker, reads first at `solveAction` and `solvePremise` (`checkReductionFromG_of_nil`).  The tiers
that ask the checker over every trace (`checkReductionFrom`) propose no `solveAction` and no
`solvePremise`, the reductions whose cases a source table or a graph source changes, so the
checkers agree there.  And the leaves of a plan the checker accepts are
reached where its data has no graph source, whose cases the plan checker's `solveAction` and
`solvePremise` would take first (`checkLeafPlanFrom_reached`), as are the cases of a step
tactic's reduction (`Reached.of_checkReductionR`), where their data apply no destructor
(`Reduction.dataConstructorOnly`), which the search's moves do
(`dataConstructorOnly_of_mem_acceptedMoves`), and have no public name with a prime
(`Reduction.dataUnprimed`), which the search's moves do at a context that has none
(`SearchNamesUnprimed`, proved in `Completeness.lean` from the scope).  Each is taken from a
supply that bounds its context: the search and the plan checker start from the root's ceilings,
and every case of a checked reduction is bounded by its supply (`checkReductionFromG_bounds`,
`CaseSupply.lean`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The two checkers agree but on `solveAction` -/

/-- **The checker over every trace and the checker over the traces the criteria keep accept a
reduction other than `solveAction` and `solvePremise` alike**: the second sends every other
reduction to the first, or, for those sound only on non-redundant traces, has an arm of its own
where the first accepts none.  (At `solveAction` the second reads the source table first, and at
both the plan checker's reduction, which the search's pruning reads, reads the data's graph
sources first, `checkReductionFromG`.) -/
theorem prunedCasesR_of_prunedCases {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    (hr : ∀ s A, r ≠ .solveAction s A) (hr' : ∀ t l, r ≠ .solvePremise t l)
    (h : prunedCases registry refs next ctx r = some cs) :
    prunedCasesR registry refs D next ctx r = some cs := by
  cases r <;> first
    | exact h
    | exact absurd rfl (hr _ _)
    | exact absurd rfl (hr' _ _)
    | simp [prunedCases, checkReductionFrom] at h

/-- The moves on the goal's equations are no `solveAction`: decompositions and rewritings. -/
theorem ne_solveAction_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : ∀ s A, r ≠ .solveAction s A := by
  intro s A hr
  subst hr
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h

/-- The moves on the goal's equations are no `solvePremise`: decompositions and rewritings. -/
theorem ne_solvePremise_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : ∀ t l, r ≠ .solvePremise t l := by
  intro t l hr
  subst hr
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h

/-- The moves that evaluate a term are no `solveAction`: the variants of a definition or of a
sorted term. -/
theorem ne_solveAction_of_mem_evaluationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ evaluationMoves registry ctx) : ∀ s A, r ≠ .solveAction s A := by
  intro s A hr
  subst hr
  unfold evaluationMoves at h
  dsimp only at h
  split at h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      simp at h
    · obtain ⟨_, -, h⟩ := List.mem_map.mp h
      cases h

/-- The moves that evaluate a term are no `solvePremise`: the variants of a definition or of a
sorted term. -/
theorem ne_solvePremise_of_mem_evaluationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ evaluationMoves registry ctx) : ∀ t l, r ≠ .solvePremise t l := by
  intro t l hr
  subst hr
  unfold evaluationMoves at h
  dsimp only at h
  split at h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      simp at h
    · obtain ⟨_, -, h⟩ := List.mem_map.mp h
      cases h

/-- What the search for a match of the guards returns is what the continuation returned at some
match. -/
theorem findGuardMatch_eq_some {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α} {a : α} :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      findGuardMatch obs modE same p gs σ ρ virt = some a → ∃ σ' ρ' virt', p σ' ρ' virt' = some a
  | [], σ, ρ, virt, h => ⟨σ, ρ, virt, by simpa [findGuardMatch] using h⟩
  | (G, i) :: gs, σ, ρ, virt, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, src, An⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ', -, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_eq_some gs _ _ _ hσ'
        · obtain ⟨An', -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ', -, h⟩ := List.exists_of_findSome?_eq_some h
          exact findGuardMatch_eq_some gs _ _ _ h

/-- The saturation move is no `solveAction`: an instance of a universal, or the logging of a
`KU` or the sending of an `In` a match needs. -/
theorem ne_solveAction_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    ∀ s A, r ≠ .solveAction s A := by
  intro s A hr
  subst hr
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, _, h⟩ := findGuardMatch_eq_some _ _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h

/-- The saturation step is no `solveAction`: one of the two calls of the saturation move. -/
theorem ne_solveAction_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    ∀ s A, r ≠ .solveAction s A := by
  unfold saturationStep? at h
  cases h₁ : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h₁] at h
      cases h
      exact ne_solveAction_of_saturationMove? h₁
  | none =>
      rw [h₁] at h
      exact ne_solveAction_of_saturationMove? h

/-- The saturation move is no `solvePremise`: an instance of a universal, or the logging of a
`KU` or the sending of an `In` a match needs. -/
theorem ne_solvePremise_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    ∀ t l, r ≠ .solvePremise t l := by
  intro t l hr
  subst hr
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, _, h⟩ := findGuardMatch_eq_some _ _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h

/-- The saturation step is no `solvePremise`: one of the two calls of the saturation move. -/
theorem ne_solvePremise_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    ∀ t l, r ≠ .solvePremise t l := by
  unfold saturationStep? at h
  cases h₁ : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h₁] at h
      cases h
      exact ne_solvePremise_of_saturationMove? h₁
  | none =>
      rw [h₁] at h
      exact ne_solvePremise_of_saturationMove? h

/-! ## The moves the search takes are checked -/

/-- A single case, pruned as the search prunes: none where the syntactic closer closes it. -/
theorem filter_singleton_pruned (registry : GRuleRegistry Sig) (c : Supply × Ctx Sig) :
    [c].filter (fun br => !prunedCase registry br.2) =
      if prunedCase registry c.2 then [] else [c] := by
  cases h : prunedCase registry c.2 <;> simp [h]

/-- **The substitution move is checked**, with its pruned case. -/
theorem substitutionMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · rename_i c hc
    split at hx
    · cases hx
    · cases hx
      simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom, hc,
        Option.map_some,
        filter_singleton_pruned]
  · cases hx

/-- **The rewriting move is checked**, with its pruned case. -/
theorem normalizationMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold normalizationMove? at h
  simp only at h
  split at h
  · cases h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · cases hp
  split at hp
  · rename_i c hc
    split at hp
    · cases hp
    · cases hp
      simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom, hc,
        Option.map_some,
        filter_singleton_pruned]
  · cases hp

/-- **The solution of an equation in a group is checked**, with its pruned case. -/
theorem groupSolveMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold groupSolveMove? at h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  split at hr
  · split at hr
    · rename_i c hc
      split at hr
      · cases hr
      · cases hr
        simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom, hc,
        Option.map_some,
          filter_singleton_pruned]
    · cases hr
  · cases hr

/-- **The evaluation move is checked**, with its pruned cases: the fold keeps a move the checker
accepts, with its cases, and the moves it folds over are no `solveAction`. -/
theorem evaluationMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)),
      (∀ r ∈ rs, (∀ s A, r ≠ .solveAction s A) ∧ ∀ t l, r ≠ .solvePremise t l) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → prunedCasesR registry refs D next ctx b.1 = some b.2) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry refs next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → prunedCasesR registry refs D next ctx b.1 = some b.2 := by
    intro rs
    induction rs with
    | nil => exact fun _ best hb => hb
    | cons r rs ih =>
        intro hrs best hb
        refine ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ fun b hb' => ?_
        have hr := hrs r List.mem_cons_self
        dsimp only at hb'
        split at hb'
        · rename_i cases hc
          split at hb'
          · split at hb'
            · cases hb'
              exact prunedCasesR_of_prunedCases hr.1 hr.2 hc
            · exact hb b hb'
          · cases hb'
            exact prunedCasesR_of_prunedCases hr.1 hr.2 hc
        · exact hb b hb'
  exact key _ (fun _ hr => ⟨ne_solveAction_of_mem_evaluationMoves hr,
    ne_solvePremise_of_mem_evaluationMoves hr⟩) none (fun _ h => by cases h) m h

/-- A move of a list that `filterMap` keeps with the search's acceptance (`prunedCasesR`, the
cases kept where they progress or where there are none) is checked, with those cases. -/
theorem mem_filterMap_accept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {next : Supply} {rs : List (Reduction Sig)} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rs.filterMap fun r =>
      match prunedCasesR registry refs D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp h
  split at hr
  · rename_i hc
    cases hr
    exact hc
  · split at hr
    · cases hr
      assumption
    · cases hr
  · cases hr

/-- The checker accepts every move of the last tier (`backstopMoves`) with the cases that `accept`
keeps, and an instance there with the cases that the saturation tier keeps. -/
theorem mem_backstopMoves_accept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next fun r =>
      match prunedCasesR registry refs D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold backstopMoves at h
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact prunedCasesR_of_prunedCases (ne_solveAction_of_saturationStep? hr)
      (ne_solvePremise_of_saturationStep? hr) hcs
  repeat' split at h
  all_goals exact mem_filterMap_accept h

/-- The moves the bounds deferred are checked, with the cases `accept` keeps. -/
theorem mem_deferredMoves_accept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next fun r =>
      match prunedCasesR registry refs D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold deferredMoves at h
  split at h
  · split at h
    · split at h
      · exact mem_backstopMoves_accept h
      · exact mem_filterMap_accept h
    · exact mem_filterMap_accept h
  · exact mem_filterMap_accept h

/-- An eager collision the search takes is checked, with the cases it keeps. -/
theorem collisionCases_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {next : Supply} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    (h : collisionCases registry refs D next ctx r rc = some cs) :
    prunedCasesR registry refs D next ctx r = some cs := by
  have key : ∀ (b : Bool) (o : Option (List (Supply × Ctx Sig))),
      (if !b then none else
        match o with
        | some [] => some []
        | some cases => if progresses ctx cases rc then some cases else none
        | none => none) = some cs → o = some cs := by
    intro b o h
    cases b
    · simp at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases o with _ | _ | ⟨c, cs'⟩
      · cases h
      · exact h
      · simp only at h
        split at h
        · exact h
        · cases h
  exact key _ _ h

/-- **Every move the search takes is checked**: each move `acceptedMoves` offers comes with the
cases the checker over the traces the criteria keep gives it, without those the syntactic closer
closes (`prunedCasesR`).  The tiers that take a move by a test of their own (a substitution, a
rewriting, a solution in a group) keep its one case unless the closer closes it, which is what
the pruning leaves; those that ask the checker over every trace propose no `solveAction`, on
which alone the two checkers differ. -/
theorem mem_acceptedMoves_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry refs D ctx memo next) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold acceptedMoves at h
  replace h := (List.mem_filter.mp h).1
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact substitutionMove?_pruned hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact normalizationMove?_pruned hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.mem_singleton.mp h]
    exact collisionCases_pruned hcs
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    split at hr
    · rename_i hp
      cases hr
      rw [List.mem_singleton.mp h]
      exact hp
    · split at hr
      · cases hr
        rwa [List.mem_singleton.mp h]
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hmem, hr⟩ := List.exists_of_findSome?_eq_some hms
    have hne := ne_solveAction_of_mem_equationMoves hmem
    have hne' := ne_solvePremise_of_mem_equationMoves hmem
    split at hr
    · rename_i hp
      cases hr
      rw [List.mem_singleton.mp h]
      exact prunedCasesR_of_prunedCases hne hne' hp
    · split at hr
      · cases hr
        rw [List.mem_singleton.mp h]
        exact prunedCasesR_of_prunedCases hne hne' (by assumption)
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact prunedCasesR_of_prunedCases (ne_solveAction_of_saturationStep? hr)
      (ne_solvePremise_of_saturationStep? hr) hcs
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact mem_filterMap_accept ((List.mem_filter.mp h).1)
    · exact mem_filterMap_accept ((List.mem_filter.mp h).1)
  split at h
  · split at h
    · rename_i m' hm'
      rw [List.mem_singleton.mp h]
      exact groupSolveMove?_pruned hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [List.mem_singleton.mp h]
        exact evaluationMove?_pruned hm'
      split at h
      · split at h
        · split at h
          · exact mem_deferredMoves_accept h
          · exact mem_filterMap_accept h
        · exact mem_filterMap_accept h
      · exact mem_filterMap_accept h
    · exact mem_filterMap_accept h
  · rcases List.mem_append.mp h with h | h
    · split at h <;> exact mem_filterMap_accept h
    · exact mem_filterMap_accept h

/-! ## The leaves of the search, of a plan, of a step tactic are reached -/

/-- **The data of every move the search takes apply no destructor**: `acceptedMoves` keeps no
other (`Reduction.dataConstructorOnly`, the first of its tests, `Reduction.dataChecked`). -/
theorem dataConstructorOnly_of_mem_acceptedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry refs D ctx memo next) : m.1.dataConstructorOnly = true :=
  (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1

/-- **Every application of the data of every move the search takes is at its symbol's arity**:
`acceptedMoves` keeps no other (`Reduction.dataWellFormed`, the second of its tests,
`Reduction.dataChecked`). -/
theorem dataWellFormed_of_mem_acceptedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry refs D ctx memo next) : m.1.dataWellFormed = true :=
  (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2

/-- **The search's supplies bound its leaves**: the root's are its ceilings, and every case of a
move the search takes is bounded by its supply (`checkReductionFromG_bounds`), the pruning only
dropping cases. -/
theorem SearchReachable.bounds {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) : l.next.Bounds l.ctx := by
  induction hl with
  | root => exact Supply.ofCtx_bounds _
  | step _ _ hhead hk ih =>
      have hm := mem_acceptedMoves_pruned (List.mem_of_head? hhead)
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact checkReductionFromG_bounds registry refs D ih hcs _
        (List.mem_filter.mp (List.mem_of_getElem? hk)).1

/-- **The search's moves supply no public name with a prime at the contexts the checker
reaches** from `ctx₀` (`Reduction.dataUnprimed`), as they apply no destructor
(`dataConstructorOnly_of_mem_acceptedMoves`): the search builds its data from the context, and
on a model and a seed of the scope no context the checker reaches has such a name
(`SearchNamesUnprimed.of_scope`, in `Completeness.lean`, from `SearchNames.lean`). -/
def SearchNamesUnprimed (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : Prop :=
  ∀ (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (m : Reduction Sig × List (Supply × Ctx Sig)), Reached registry refs D ctx₀ ctx →
      m ∈ acceptedMoves registry refs D ctx memo next → m.1.dataUnprimed = true

/-- **The leaves the search reaches are reached by the checker**, where its moves supply no name
with a prime at the contexts the checker reaches (`SearchNamesUnprimed`): every move the search
takes is one the plan checker accepts, with the cases the pruning keeps
(`mem_acceptedMoves_pruned`), from a supply that bounds the leaf (`SearchReachable.bounds`). -/
theorem SearchReachable.reached {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (hs : SearchNamesUnprimed registry refs D ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) :
    Reached registry refs D ctx₀ l.ctx := by
  induction hl with
  | root => exact .seed
  | step hl' _ hhead hk ih =>
      have hm := mem_acceptedMoves_pruned (List.mem_of_head? hhead)
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact .step ih (dataConstructorOnly_of_mem_acceptedMoves (List.mem_of_head? hhead))
        (hs _ _ _ _ ih (List.mem_of_head? hhead))
        (dataWellFormed_of_mem_acceptedMoves (List.mem_of_head? hhead)) hl'.bounds hcs
        (List.mem_filter.mp (List.mem_of_getElem? hk)).1

/-- **The cases of a step tactic's reduction are reached**, where its data apply no destructor,
have no name with a prime and have every application at its arity, and the data has no graph
source, which the step tactics do not read: it checks `checkReductionR`, the checker from the
context's ceilings, which bound it, which is the plan checker's where there is no graph source
(`checkReductionFromG_of_nil`). -/
theorem Reached.of_checkReductionR {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {r : Reduction Sig} {ctxs : List (Ctx Sig)} (hS : D.graphSources = [])
    (hctx : Reached registry refs D ctx₀ ctx)
    (hr : r.dataConstructorOnly = true) (hn : r.dataUnprimed = true)
    (hw : r.dataWellFormed = true)
    (h : checkReductionR registry refs D ctx r = some ctxs) :
    ∀ c ∈ ctxs, Reached registry refs D ctx₀ c := by
  intro c hc
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  rw [← checkReductionFromG_of_nil hS] at hcs
  exact .step hctx hr hn hw (Supply.ofCtx_bounds ctx) hcs hc'

/-! ## A table as graph sources -/

/-- **A table's graph sources solve no premise**: each is an action source
(`SourceEntry.toGraphSource`, whose premise is `none`), so none has a use at a premise. -/
theorem graphPremiseCases?_graphSources {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    (table : List (SourceEntry Sig)) (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    graphPremiseCases? registry (SourceEntry.graphSources table) next ctx t l = none := by
  unfold graphPremiseCases?
  split
  · rfl
  · split
    · refine List.findSome?_eq_none_iff.mpr fun g hg => ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
      simp [GraphSource.useAtPremise?, GraphSource.goalPremise?, SourceEntry.toGraphSource]
    · rfl

/-- The goals of a table of `GraphTable` have no node. -/
theorem GraphTable.goal_isNode {D : CriteriaData Sig} {table : List (SourceEntry Sig)}
    (hD : GraphTable D table) : ∀ e ∈ table, ∀ c ∈ e.goal, c.isNode = false :=
  fun e he c hc => by
    have := List.all_eq_true.mp (hD.goals e he) c hc
    cases c <;> simp_all [Constraint.isFormulaOrSort, Constraint.isNode]

/-- **A reduction the plan checker accepts, where the data's graph sources are a table's entries
and it has no table of its own** (`GraphTable`): a `solveAction` whose cases are the table's at
the action, which the table's entries give as graph sources (`graphActionCases?_graphSources`); or
a reduction the checker over the traces the criteria keep accepts with the same cases
(`checkReductionFromR`).  So every argument about the cases of the checker carries over to the
plan checker's with the arm for a table at the table's entries. -/
theorem GraphTable.cases {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {table : List (SourceEntry Sig)} (hD : GraphTable D table) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFromG registry refs D next ctx r = some cases) :
    (∃ s A, r = .solveAction s A ∧ tableSolveActionCases? registry table next ctx s A = some cases)
      ∨ checkReductionFromR registry refs D next ctx r = some cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG, hD.sources,
        graphActionCases?_graphSources hD.goal_isNode] at h
      cases ht : tableSolveActionCases? registry table next ctx s A with
      | some cs =>
          rw [ht] at h
          cases h
          exact .inl ⟨s, A, rfl, ht⟩
      | none =>
          rw [ht] at h
          exact .inr h
  | solvePremise t l =>
      right
      simpa only [checkReductionFromG, hD.sources, graphPremiseCases?_graphSources,
        Option.orElse] using h
  | _ => exact .inr h

/-- **The plan checker with a table's graph sources is the checker with the table**, where the
data has no table of its own (`GraphTable`): at `solveAction` the table's entries give, as graph
sources, the cases they give on the table path (`graphActionCases?_graphSources`), at
`solvePremise` they give none (`graphPremiseCases?_graphSources`), and no other reduction reads a
source or the table.  So every statement about the checker's cases, each conjunct's arm for a
table included, is one about the plan checker's at the table's entries. -/
theorem GraphTable.checkReductionFromG_eq {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {table : List (SourceEntry Sig)} (hD : GraphTable D table) (next : Supply) (ctx : Ctx Sig)
    (r : Reduction Sig) :
    checkReductionFromG registry refs D next ctx r =
      checkReductionFromR registry refs (D.withTable table) next ctx r := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG, checkReductionFromR, hD.sources, hD.noTable,
        graphActionCases?_graphSources hD.goal_isNode, CriteriaData.withTable]
      cases tableSolveActionCases? registry table next ctx s A <;> rfl
  | solvePremise t l =>
      simp only [checkReductionFromG, hD.sources, graphPremiseCases?_graphSources]
      rfl
  | _ => rfl

/-- **Data with no table and no graph source is the data of the empty table** (`GraphTable`). -/
theorem GraphTable.nil {D : CriteriaData Sig} (hT : D.table = []) (hS : D.graphSources = []) :
    GraphTable D [] :=
  ⟨hT, hS, fun _ h => nomatch h⟩

mutual
/-- **The leaves of a plan the checker accepts are reached**, from a context reached whose supply
bounds it, where the data of its reductions apply no destructor (`LeafPlan.dataConstructorOnly`),
have no name with a prime (`LeafPlan.dataUnprimed`) and have every application at its arity
(`LeafPlan.dataWellFormed`): each is a case of a reduction it accepts, case after case down the
plan, and every case is bounded by its supply (`checkReductionFromG_bounds`). -/
theorem checkLeafPlanFrom_reached {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig} :
    ∀ (p : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      p.dataConstructorOnly = true → p.dataUnprimed = true → p.dataWellFormed = true →
      next.Bounds ctx → checkLeafPlanFrom registry refs D next ctx p = some leaves →
      Reached registry refs D ctx₀ ctx → ∀ c ∈ leaves, Reached registry refs D ctx₀ c
  | .leaf .lean, _, _, _, _, _, _, _, h, hctx => by
      simp only [checkLeafPlanFrom, Option.some.injEq] at h
      subst h
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hctx
  | .leaf (.closer _), _, _, _, _, _, _, _, h, _ => by
      simp only [checkLeafPlanFrom] at h
      split at h
      · cases h
        intro _ hc
        cases hc
      · cases h
  | .reduce r ps, next, ctx, _, hd, hn, hw, hnext, h, hctx => by
      simp only [LeafPlan.dataConstructorOnly, Bool.and_eq_true] at hd
      simp only [LeafPlan.dataUnprimed, Bool.and_eq_true] at hn
      simp only [LeafPlan.dataWellFormed, Bool.and_eq_true] at hw
      simp only [checkLeafPlanFrom] at h
      split at h
      · cases h
      · rename_i cs hcs
        exact checkLeafPlanListFrom_reached cs ps _ hd.2 hn.2 hw.2 h fun c hc =>
          ⟨.step hctx hd.1 hn.1 hw.1 hnext hcs hc,
            checkReductionFromG_bounds registry refs D hnext hcs c hc⟩
/-- Companion of `checkLeafPlanFrom_reached`: each case, with its sub-plan. -/
theorem checkLeafPlanListFrom_reached {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      LeafPlan.dataConstructorOnlyList ps = true → LeafPlan.dataUnprimedList ps = true →
      LeafPlan.dataWellFormedList ps = true →
      checkLeafPlanListFrom registry refs D cs ps = some leaves →
      (∀ c ∈ cs, Reached registry refs D ctx₀ c.2 ∧ c.1.Bounds c.2) →
      ∀ c ∈ leaves, Reached registry refs D ctx₀ c
  | [], [], _, _, _, _, h, _ => by
      simp only [checkLeafPlanListFrom, Option.some.injEq] at h
      subst h
      intro _ hc
      cases hc
  | [], _ :: _, _, _, _, _, h, _ => by simp [checkLeafPlanListFrom] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [checkLeafPlanListFrom] at h
  | c :: cs, p :: ps, _, hd, hn, hw, h, hcs => by
      simp only [LeafPlan.dataConstructorOnlyList, Bool.and_eq_true] at hd
      simp only [LeafPlan.dataUnprimedList, Bool.and_eq_true] at hn
      simp only [LeafPlan.dataWellFormedList, Bool.and_eq_true] at hw
      simp only [checkLeafPlanListFrom] at h
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro d hd'
        have hc := hcs c List.mem_cons_self
        rcases List.mem_append.mp hd' with hd' | hd'
        · exact checkLeafPlanFrom_reached p c.1 c.2 l₁ hd.1 hn.1 hw.1 hc.2 h₁ hc.1 d hd'
        · exact checkLeafPlanListFrom_reached cs ps l₂ hd.2 hn.2 hw.2 h₂
            (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) d hd'
      · cases h
end

/-- **The leaves of a plan the checker accepts at the seed are reached** (`checkLeafPlan`, from
the seed's ceilings, which bound it), where the data of its reductions apply no destructor, have
no name with a prime and have every application at its arity. -/
theorem checkLeafPlan_reached {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {p : LeafPlan Sig} {leaves : List (Ctx Sig)}
    (hd : p.dataConstructorOnly = true) (hn : p.dataUnprimed = true)
    (hw : p.dataWellFormed = true)
    (h : checkLeafPlan registry refs D ctx₀ p = some leaves) :
    ∀ c ∈ leaves, Reached registry refs D ctx₀ c :=
  checkLeafPlanFrom_reached p _ ctx₀ leaves hd hn hw (Supply.ofCtx_bounds ctx₀) h .seed

end Tamalean.Core.Refutation.Search
