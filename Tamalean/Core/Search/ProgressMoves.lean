import Tamalean.Core.Search.ReachedSound

/-!
# Moves the search has at a leaf that is not solved

The statement of progress (`SearchReachable.move_of_unsolved`, in `Completeness.lean`) needs, for
each way a leaf fails the solved check, that `acceptedMoves` offers a move there.

* **The search proposes only moves whose data apply no destructor**
  (`acceptedMoves_eq_rankedMoves`): `acceptedMoves` keeps the moves of `rankedMoves` whose data
  apply none (`Reduction.dataConstructorOnly`), and only an instance and a rewriting supply data
  of their own, whose generators skip such data already (`saturationMove?`,
  `normalizationMove?`).  So the filter drops nothing.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-- No constraint of an expansion is a node. -/
theorem isNode_of_mem_readCtx {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
    c.isNode = false := by
  simp only [readCtx, Ctx.expand] at hc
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
    | conclusionAt _ _ | irreducible _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself: it has no node. -/
theorem readCtx_readCtx (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_of_mem_readCtx hc

end Tamalean.Core.Refutation.SolvedForm

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The search proposes only moves whose data apply no destructor -/

/-- The moves of a `filterMap` whose function returns a move of a list or none are of the
list. -/
theorem mem_of_mem_filterMap_self {α : Type} {f : α → Option α} {l : List α} {a : α}
    (hf : ∀ x b, f x = some b → b = x) (h : a ∈ l.filterMap f) : a ∈ l := by
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp h
  rw [hf x a hfx]
  exact hx

/-- A Boolean whose negation is not true is true. -/
theorem eq_true_of_not_not {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

theorem dc_of_mem_decomposeTermEqMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ decomposeTermEqMoves ctx) : r.dataConstructorOnly = true := by
  unfold decomposeTermEqMoves at h
  obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · exact dc_of_mem_decomposeTermEqMoves h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals (cases h; try rfl)

theorem dc_of_mem_evaluationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ evaluationMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold evaluationMoves at h
  dsimp only at h
  split at h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
      cases h; rfl
    · obtain ⟨_, -, h⟩ := List.mem_map.mp h
      cases h; rfl

theorem dc_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next = some r) :
    r.dataConstructorOnly = true := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, _, h⟩ := findGuardMatch_eq_some _ _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (cases h
       exact eq_true_of_not_not (by assumption))
    | cases h

theorem dc_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {slot : TimeMetaId} :
    (premiseMove refs ctx F slot).dataConstructorOnly = true := by
  unfold premiseMove
  split
  · rfl
  · split <;> rfl

theorem dc_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded) :
    r.dataConstructorOnly = true := by
  unfold producerMoves at h
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
  exact dc_premiseMove

theorem dc_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded) :
    r.dataConstructorOnly = true := by
  unfold lastResortMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl

theorem dc_of_rawAttackerMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {F : GFactPattern Sig} {slot : TimeMetaId} {r : Reduction Sig}
    (h : rawAttackerMove? registry refs D ctx F slot = some r) : r.dataConstructorOnly = true := by
  unfold rawAttackerMove? at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact dc_premiseMove
  · cases h

theorem dc_of_tableKuLog? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} {slot : TimeMetaId} {r : Reduction Sig}
    (h : tableKuLog? registry D next ctx t slot = some (some r)) :
    r.dataConstructorOnly = true := by
  unfold tableKuLog? at h
  dsimp only at h
  repeat' split at h
  all_goals (cases h; try rfl)

/-- An entry `dedupFirstAux` keeps is one of its list. -/
theorem mem_of_mem_dedupFirstAux {α β : Type} [BEq α] {x : α × β} :
    ∀ {seen : List α} {l : List (α × β)}, x ∈ dedupFirstAux seen l → x ∈ l
  | _, [], h => h
  | seen, (a, b) :: rest, h => by
      unfold dedupFirstAux at h
      split at h
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)

/-- An entry `dedupFirst` keeps is one of its list. -/
theorem mem_of_mem_dedupFirst {α β : Type} [BEq α] {x : α × β} {l : List (α × β)}
    (h : x ∈ dedupFirst l) : x ∈ l :=
  mem_of_mem_dedupFirstAux h

/-- What an `if` with no move in its first branch gives is its second branch's. -/
theorem eq_some_of_ite_none {α : Type} {c : Prop} [Decidable c] {x : Option α} {a : α}
    (h : (if c then none else x) = some a) : x = some a := by
  split at h
  · cases h
  · exact h

theorem dc_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded) :
    r.dataConstructorOnly = true := by
  unfold rawAttackerMoves at h
  obtain ⟨⟨F, s⟩, -, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  have h := eq_some_of_ite_none (eq_some_of_ite_none h)
  cases hr : rawAttackerMove? registry refs D ctx F s with
  | none =>
      rw [hr] at h
      cases F <;> simp only at h <;> cases h
  | some r' =>
      rw [hr] at h
      have hr' := dc_of_rawAttackerMove? hr
      cases F with
      | KU t =>
          simp only at h
          cases ht : tableKuLog? registry D next ctx t s with
          | none =>
              rw [ht] at h
              cases h
              exact hr'
          | some o =>
              rw [ht] at h
              cases o with
              | none => cases h
              | some r'' =>
                  cases h
                  exact dc_of_tableKuLog? ht
      | _ =>
          simp only at h
          cases h
          exact hr'

theorem dc_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ chainMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold chainMoves at h
  obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : r.dataConstructorOnly = true := by
  unfold formulaMoves at h
  obtain ⟨φ, -, h⟩ := List.mem_filterMap.mp h
  rw [Option.join_eq_some_iff] at h
  unfold formulaMove? at h
  dsimp only at h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {memo : Memo Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx memo kdF tab) : r.dataConstructorOnly = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have key : ∀ A s, originMove? settled (readCtx ctx) memo A s (.solveAction s A) kdF tab =
      some r → r.dataConstructorOnly = true := by
    intro A s hA
    unfold originMove? at hA
    dsimp only at hA
    repeat' split at hA
    all_goals (cases hA; try rfl)
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨A, s⟩, -, h⟩ := List.mem_filterMap.mp h
    exact key A s h
  · obtain ⟨⟨A, s⟩, -, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · cases h
    · exact key A s h

theorem mem_of_kuDiscipline {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {moves : List (Reduction Sig)} {r : Reduction Sig}
    (h : r ∈ (kuDiscipline registry ctx moves).1 ∨ r ∈ (kuDiscipline registry ctx moves).2.1 ∨
      r ∈ (kuDiscipline registry ctx moves).2.2) : r ∈ moves := by
  unfold kuDiscipline at h
  dsimp only at h
  split at h
  · rcases h with h | h | h
    · exact h
    · cases h
    · cases h
  · simp only [List.partition_eq_filter_filter, List.mem_filter] at h
    rcases h with h | h | h
    · exact h.1.1
    · exact h.1.1.1
    · exact h.1.1.1

theorem dc_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : r.dataConstructorOnly = true := by
  unfold rewriteFactMoves at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : r.dataConstructorOnly = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  have hko : ∀ r, r ∈ origins ∨ r ∈ freshKU ∨ r ∈ kuOrigins → r.dataConstructorOnly = true := by
    intro r hr
    have := mem_of_kuDiscipline (registry := registry) (ctx := ctx)
      (moves := actionOriginMoves (kuSettled registry D ctx) ctx memo (kdForbidden D)
        fun t s => (tableSolveActionCases? registry D.table next ctx s (.KU t)).isSome)
      (r := r) (by rw [hkd]; exact hr)
    exact dc_of_mem_actionOriginMoves this
  have hmain : ∀ r, ((r ∈ origins ∨ r ∈ freshKU) ∨ r ∈ rewriteFactMoves ctx
      registry.theory.constructorStructural
      (if registry.theory.constructorStructural then mergeRenaming registry ctx else [])
      (memo.explained ctx)) ∨ r ∈ producerMoves registry refs D ctx memo next →
      r.dataConstructorOnly = true := by
    intro r hr
    rcases hr with ((hr | hr) | hr) | hr
    · exact hko r (.inl hr)
    · exact hko r (.inr (.inl hr))
    · exact dc_of_mem_rewriteFactMoves hr
    · exact dc_of_mem_producerMoves hr
  dsimp only at h
  simp only [List.partition_eq_filter_filter, List.mem_append, List.mem_filter] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · rcases h with h | h
    · unfold falsumMoves at h
      split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
    · exact dc_of_mem_chainMoves h
  · exact dc_of_mem_formulaMoves h.1
  · exact hmain r h.1.1
  · exact hko r (.inr (.inr h))
  · exact hmain r h.1.1
  · exact dc_of_mem_formulaMoves h.1

theorem dc_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {substituted : Bool} {r : Reduction Sig}
    (h : r ∈ collisionMoves registry ctx next substituted) : r.dataConstructorOnly = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
        rfl
      · rw [List.mem_singleton.mp h]
        rfl
    · split at h
      · rw [List.mem_singleton.mp h]
        rfl
      · cases h
  · unfold chainUniqueMoves at h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · unfold consumerCollideMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨⟨_, r'⟩, hm, rfl⟩ := List.mem_map.mp h
      have hm := mem_of_mem_dedupFirst hm
      obtain ⟨_, -, h⟩ := List.mem_filterMap.mp hm
      obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      unfold nodeEqMove? at h
      repeat' split at h
      all_goals (cases h; try rfl)
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals (cases h; try rfl)

theorem dc_of_mem_mergeMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig} (h : r ∈ mergeMoves registry D ctx v) :
    r.dataConstructorOnly = true := by
  unfold mergeMoves at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h <;> split at h <;>
    first | cases h | (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)

theorem dc_of_mem_mergeLogMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ mergeLogMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold mergeLogMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals (cases h; try rfl)

theorem dc_of_mem_kdBeforeKuMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ kdBeforeKuMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold kdBeforeKuMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  split at h
  · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals (cases h; try rfl)
  · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals (cases h; try rfl)

theorem dc_of_mem_orderLogMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ orderLogMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold orderLogMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_mem_eagerSplitMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ eagerSplitMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold eagerSplitMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h <;> obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h <;>
    (repeat' split at h) <;> (cases h; try rfl)

theorem dc_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataConstructorOnly = true := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact dc_of_mem_mergeMoves h
  · exact dc_of_mem_mergeLogMoves h
  · exact dc_of_mem_kdBeforeKuMoves h
  · exact dc_of_mem_orderLogMoves h
  · exact dc_of_mem_eagerSplitMoves h

theorem dc_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl

theorem dc_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl

theorem dc_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataConstructorOnly = true := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals (cases h; try rfl)
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h <;>
      (rw [List.mem_singleton.mp (List.mem_ite_nil_right.mp h).2]; rfl)

theorem dc_of_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry refs ctx memo) :
    r.dataConstructorOnly = true := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals (cases h; try rfl)
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals (cases h; try rfl)
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals (cases h; try rfl)
  · unfold producerAtMoves at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals (cases h; try rfl)

theorem dc_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataConstructorOnly = true := by
  unfold substitutionMove? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataConstructorOnly = true := by
  unfold normalizationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  rename_i hn
  have hdc : (Reduction.normalize p (normPat registry.theory p)).dataConstructorOnly = true := by
    revert hn
    cases (Reduction.normalize p (normPat registry.theory p)).dataConstructorOnly <;> simp
  repeat' split at h
  all_goals (cases h; try exact hdc)

theorem dc_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataConstructorOnly = true := by
  unfold groupSolveMove? at h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem dc_of_evaluationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) : m.1.dataConstructorOnly = true := by
  unfold evaluationMove? at h
  -- the fold keeps a move of the list, or its start
  have key : ∀ (l : List (Reduction Sig)) (init : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ m, init = some m → m.1.dataConstructorOnly = true) →
      (∀ r ∈ l, r.dataConstructorOnly = true) →
      ∀ m, l.foldl (fun best r =>
        match prunedCases registry refs next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) init = some m → m.1.dataConstructorOnly = true := by
    intro l
    induction l with
    | nil => intro init hi _ m hm; exact hi m hm
    | cons r l ih =>
        intro init hi hl m hm
        rw [List.foldl_cons] at hm
        refine ih _ ?_ (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')) m hm
        intro m' hm'
        have hr := hl r List.mem_cons_self
        split at hm'
        · split at hm'
          · split at hm'
            · cases hm'; exact hr
            · exact hi m' hm'
          · cases hm'; exact hr
        · exact hi m' hm'
  exact key _ none (fun _ h => by cases h) (fun _ hr => dc_of_mem_evaluationMoves hr) m h

/-- A move of a list that `filterMap` keeps with an acceptance that keeps the move is of the
list. -/
theorem mem_of_mem_filterMap_accept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {next : Supply} {rs : List (Reduction Sig)} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rs.filterMap fun r =>
      match prunedCasesR registry refs D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none) : m.1 ∈ rs := by
  obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
  repeat' split at h
  all_goals (cases h; try exact hr)

/-- **Every move the search ranks supplies no data that applies a destructor**: the instances
and rewritings its generators propose skip such data, and no other generator proposes one. -/
theorem dc_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.dataConstructorOnly = true := by
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dc_of_substitutionMove? hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dc_of_normalizationMove? hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dc_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    repeat' split at hr'
    all_goals (cases hr'; try (rw [List.mem_singleton.mp h]; exact dc_of_mem_eagerMoves hr))
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    repeat' split at hr'
    all_goals (cases hr'; try (rw [List.mem_singleton.mp h]; exact dc_of_mem_equationMoves hr))
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dc_of_saturationMove? hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact dc_of_mem_chaseMoves (mem_of_mem_filterMap_accept (List.mem_filter.mp h).1)
    · exact dc_of_mem_chaseMoves (mem_of_mem_filterMap_accept (List.mem_filter.mp h).1)
  split at h
  · split at h
    · rename_i m' hm'
      rw [List.mem_singleton.mp h]
      exact dc_of_groupSolveMove? hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [List.mem_singleton.mp h]
        exact dc_of_evaluationMove? hm'
      split at h
      · split at h
        · split at h
          · unfold deferredMoves at h
            repeat' split at h
            · exact dc_of_mem_rawAttackerMoves (mem_of_mem_filterMap_accept h)
            · exact dc_of_mem_lastResortMoves (mem_of_mem_filterMap_accept h)
            · exact dc_of_mem_producerMoves
                (List.mem_filter.mp (mem_of_mem_filterMap_accept h)).1
          · exact dc_of_mem_rawAttackerMoves (mem_of_mem_filterMap_accept h)
        · exact dc_of_mem_completionMoves (mem_of_mem_filterMap_accept h)
      · exact dc_of_mem_lastResortMoves (mem_of_mem_filterMap_accept h)
    · exact dc_of_mem_variantEquationMoves (mem_of_mem_filterMap_accept h)
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact dc_of_mem_splitEqMoves (mem_of_mem_filterMap_accept h)
      · exact dc_of_mem_splitAtomsMoves (mem_of_mem_filterMap_accept h)
    · exact dc_of_mem_chaseMoves (mem_of_mem_filterMap_accept h)

/-- **The search accepts every move it ranks** (`dc_of_mem_rankedMoves`): the filter of
`acceptedMoves` on the data of a move drops none. -/
theorem acceptedMoves_eq_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} :
    acceptedMoves registry refs D ctx memo next = rankedMoves registry refs D ctx memo next :=
  List.filter_eq_self.mpr fun _ hm => dc_of_mem_rankedMoves hm

/-- The leaf test reads `openContra` on the context's expansion. -/
theorem leafCloses_of_openContra {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : openContra registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  unfold leafCloses
  simp [h]

/-! ## The tiers of `rankedMoves` -/

/-- **The search accepts the move `r`** at `ctx`, whose expansion is `rc` and supply `next`: the
checker's cases, without those the syntactic closer closes, with progress, or none left.  The
acceptance `rankedMoves` applies to the eager moves and to every tier from the chases on. -/
def acceptR (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx rc : Ctx Sig) (r : Reduction Sig) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match prunedCasesR registry refs D next ctx r with
  | some [] => some (r, [])
  | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
  | none => none

/-- The search accepts a move whose pruned cases are none, or progress. -/
theorem acceptR_isSome {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx rc : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hc : prunedCasesR registry refs D next ctx r = some cases)
    (hp : cases = [] ∨ progresses ctx cases rc = true) :
    (acceptR registry refs D next ctx rc r).isSome = true := by
  unfold acceptR
  rw [hc]
  rcases hp with rfl | hp
  · rfl
  · cases cases with
    | nil => rfl
    | cons c cs => simp [hp]

/-- **Where the search ranks no move, no tier offers one**: no collision is taken, and neither
an eager move, a chase nor a move of the completion the search accepts. -/
theorem rankedMoves_eq_nil {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : rankedMoves registry refs D ctx memo next = []) :
    (∀ r ∈ collisionMoves registry ctx next D.eagerSubstitution,
      collisionCases registry refs D next ctx r (readCtx ctx) = none) ∧
    (∀ r ∈ eagerMoves registry D ctx, acceptR registry refs D next ctx (readCtx ctx) r = none) ∧
    (chaseMoves registry refs D ctx memo next).filterMap
      (acceptR registry refs D next ctx (readCtx ctx)) = [] ∧
    (completionMoves registry refs ctx memo).filterMap
      (acceptR registry refs D next ctx (readCtx ctx)) = [] := by
  unfold rankedMoves at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr
    cases h
  rename_i hcoll
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · have := List.findSome?_eq_none_iff.mp hcoll r hr
    cases hc : collisionCases registry refs D next ctx r (readCtx ctx) with
    | none => rfl
    | some cs => rw [hc] at this; cases this
  · split at h
    · rename_i ms hms
      obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hms
      repeat' split at hr'
      all_goals (cases hr'; try cases h)
    rename_i heager
    have := List.findSome?_eq_none_iff.mp heager r hr
    unfold acceptR
    cases hc : prunedCasesR registry refs D next ctx r with
    | none => rfl
    | some cs =>
        simp only [hc] at this
        cases cs with
        | nil => cases this
        | cons c cs' =>
            simp only at this ⊢
            split at this
            · cases this
            · rename_i hp
              simp [hp]
  split at h
  · rename_i ms hms
    obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hms
    repeat' split at hr'
    all_goals (cases hr'; try cases h)
  split at h
  · rename_i ms hms
    obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hms
    repeat' split at hr'
    all_goals (cases hr'; try cases h)
  split at h
  · rename_i ms hms
    obtain ⟨r', -, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    cases h
  split at h
  · rename_i hw
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
    exact absurd (List.append_eq_nil_iff.mp h).1 hw
  split at h
  · rename_i hnil
    refine ⟨(List.append_eq_nil_iff.mp hnil).2, ?_⟩
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      split at h
      · split at h
        · assumption
        · assumption
      · exact absurd h (by assumption)
    · exact absurd h (by assumption)
  · exact absurd h (by assumption)

/-- **An eager move the search accepts is a move**: where no earlier tier offers one, the eager
tier offers the first it accepts. -/
theorem rankedMoves_ne_nil_of_eager {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} (hr : r ∈ eagerMoves registry D ctx)
    (ha : (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true) :
    rankedMoves registry refs D ctx memo next ≠ [] := fun h => by
  rw [(rankedMoves_eq_nil h).2.1 r hr] at ha
  cases ha

/-- **A chase the search accepts is a move**. -/
theorem rankedMoves_ne_nil_of_chase {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hr : r ∈ chaseMoves registry refs D ctx memo next)
    (ha : (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true) :
    rankedMoves registry refs D ctx memo next ≠ [] := fun h => by
  have := List.filterMap_eq_nil_iff.mp (rankedMoves_eq_nil h).2.2.1 r hr
  rw [this] at ha
  cases ha

/-- **A move of the completion the search accepts is a move**. -/
theorem rankedMoves_ne_nil_of_completion {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hr : r ∈ completionMoves registry refs ctx memo)
    (ha : (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true) :
    rankedMoves registry refs D ctx memo next ≠ [] := fun h => by
  have := List.filterMap_eq_nil_iff.mp (rankedMoves_eq_nil h).2.2.2 r hr
  rw [this] at ha
  cases ha

/-! ## The classes of the slots -/

/-- A slot has an entry in a table of classes. -/
def HasEntry (cls : List (Nat × Nat)) (x : Nat) : Prop := ∃ q ∈ cls, q.1 = x

/-- **A table of classes is well formed**: the class each entry names has an entry, and its first
entry names it. -/
def ClassTable (cls : List (Nat × Nat)) : Prop :=
  ∀ p ∈ cls, HasEntry cls p.2 ∧ classRep cls p.2 = p.2

/-- A slot without an entry is its own class. -/
theorem classRep_of_not_entry {cls : List (Nat × Nat)} {x : Nat} (h : ¬ HasEntry cls x) :
    classRep cls x = x := by
  unfold classRep
  cases hf : cls.find? (·.1 == x) with
  | none => rfl
  | some q => exact absurd ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩ h

/-- The class of a slot with an entry is named by an entry. -/
theorem classRep_mem {cls : List (Nat × Nat)} {x : Nat} (h : HasEntry cls x) :
    ∃ p ∈ cls, p.1 = x ∧ p.2 = classRep cls x := by
  unfold classRep
  cases hf : cls.find? (·.1 == x) with
  | none =>
      obtain ⟨q, hq, rfl⟩ := h
      exact absurd (List.find?_eq_none.mp hf q hq) (by simp)
  | some q => exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

/-- The class of every slot, in a well-formed table, is its own class, with an entry, or is a
slot without an entry. -/
theorem classRep_classRep {cls : List (Nat × Nat)} (hw : ClassTable cls) (x : Nat) :
    (HasEntry cls (classRep cls x) ∧ classRep cls (classRep cls x) = classRep cls x) ∨
      (¬ HasEntry cls x ∧ classRep cls x = x) := by
  by_cases hx : HasEntry cls x
  · obtain ⟨p, hp, -, hpx⟩ := classRep_mem hx
    rw [← hpx]
    exact .inl (hw p hp)
  · exact .inr ⟨hx, classRep_of_not_entry hx⟩

/-- Entering a slot with its class keeps the classes. -/
theorem classRep_enter {cls : List (Nat × Nat)} {x r : Nat} (hr : r = classRep cls x) (y : Nat) :
    classRep (if cls.any (·.1 == x) then cls else (x, r) :: cls) y = classRep cls y := by
  split
  · rfl
  · rename_i hx
    have hne : ¬ HasEntry cls x := fun ⟨q, hq, hqx⟩ =>
      hx (List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr hqx⟩)
    by_cases hy : x = y
    · subst hy
      rw [hr, classRep_of_not_entry hne]
      simp [classRep]
    · simp [classRep, hy]

/-- Entering a slot with its class keeps a table well formed, and gives the class an entry. -/
theorem classTable_enter {cls : List (Nat × Nat)} (hw : ClassTable cls) {x r : Nat}
    (hr : r = classRep cls x) :
    ClassTable (if cls.any (·.1 == x) then cls else (x, r) :: cls) ∧
      HasEntry (if cls.any (·.1 == x) then cls else (x, r) :: cls) r := by
  have hrep := classRep_enter (cls := cls) hr
  split
  · rename_i hs
    obtain ⟨q, hq, hqs⟩ := List.any_eq_true.mp hs
    obtain ⟨p, hp, -, hps⟩ := classRep_mem ⟨q, hq, beq_iff_eq.mp hqs⟩
    rw [hr, ← hps]
    exact ⟨hw, (hw p hp).1⟩
  · rename_i hs
    have hne : ¬ HasEntry cls x := fun ⟨q, hq, hqs⟩ =>
      hs (List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr hqs⟩)
    rw [ite_eq_right hs] at hrep
    rw [hr, classRep_of_not_entry hne] at hrep ⊢
    refine ⟨fun p hp => ?_, ⟨(x, x), List.mem_cons_self, rfl⟩⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨(x, x), List.mem_cons_self, rfl⟩, by rw [hrep]; exact classRep_of_not_entry hne⟩
    · obtain ⟨⟨q, hq, hq1⟩, hr'⟩ := hw p hp
      exact ⟨⟨q, List.mem_cons_of_mem _ hq, hq1⟩, by rw [hrep]; exact hr'⟩

/-- The class of a slot in a table whose entries are renamed, the slots kept. -/
theorem classRep_map {cls : List (Nat × Nat)} {g : Nat × Nat → Nat × Nat}
    (hg : ∀ p, (g p).1 = p.1) (y : Nat) :
    classRep (cls.map g) y = ((cls.find? (·.1 == y)).map fun p => (g p).2).getD y := by
  unfold classRep
  rw [List.find?_map]
  have : ((fun x : Nat × Nat => x.1 == y) ∘ g) = (·.1 == y) := by
    funext p
    simp [Function.comp, hg]
  rw [this, Option.map_map]
  rfl

/-- In a well-formed table the class of a class is itself. -/
theorem classRep_idem {cls : List (Nat × Nat)} (hw : ClassTable cls) (x : Nat) :
    classRep cls (classRep cls x) = classRep cls x := by
  rcases classRep_classRep hw x with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · rw [h, h]

/-- **What a merge maps**: the table with both slots entered with their classes, well formed,
with the classes of the table, and an entry for each of the two classes. -/
theorem mergeClass_entered {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    let c1 := if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls
    let c2 := if c1.any (·.1 == t) then c1 else (t, classRep cls t) :: c1
    ClassTable c2 ∧ (∀ y, classRep c2 y = classRep cls y) ∧
      HasEntry c2 (classRep cls s) ∧ HasEntry c2 (classRep cls t) := by
  intro c1 c2
  obtain ⟨hw1, hs1⟩ := classTable_enter hw (x := s) rfl
  have hrep1 := classRep_enter (cls := cls) (x := s) rfl
  have hrt : classRep cls t = classRep c1 t := (hrep1 t).symm
  obtain ⟨hw2, ht2⟩ := classTable_enter hw1 (x := t) hrt
  have hrep2 := classRep_enter (cls := c1) (x := t) hrt
  refine ⟨hw2, fun y => (hrep2 y).trans (hrep1 y), ?_, ht2⟩
  obtain ⟨q, hq, hq1⟩ := hs1
  refine ⟨q, ?_, hq1⟩
  show q ∈ (if c1.any (·.1 == t) then c1 else (t, classRep cls t) :: c1)
  split
  · exact hq
  · exact List.mem_cons_of_mem _ hq

/-- The renaming of a merge: the greater of the two classes to the lesser. -/
def renameClass (a b r : Nat) : Nat := if r = max a b then min a b else r

/-- **The classes after a merge**: the class of every slot is its class before, renamed where
the two classes differ. -/
theorem classRep_mergeClass {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t y : Nat) :
    classRep (mergeClass cls s t) y =
      if classRep cls s = classRep cls t then classRep cls y
      else renameClass (classRep cls s) (classRep cls t) (classRep cls y) := by
  obtain ⟨-, hrep, hs2, ht2⟩ := mergeClass_entered hw s t
  unfold mergeClass
  dsimp only
  split
  · rename_i heq
    rw [ite_eq_left (beq_iff_eq.mp heq)]
  · rename_i hne
    rw [ite_eq_right (fun h => hne (beq_iff_eq.mpr h))]
    generalize hc2 : (if (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls).any
      (·.1 == t) then (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls)
      else (t, classRep cls t) :: (if cls.any (·.1 == s) then cls else
        (s, classRep cls s) :: cls)) = c2 at hrep hs2 ht2
    rw [← hrep y, classRep_map fun p => by split <;> rfl]
    cases hf : c2.find? (·.1 == y) with
    | some q =>
        have hq : classRep c2 y = q.2 := by simp [classRep, hf]
        rw [hq]
        simp only [Option.map_some, Option.getD_some, renameClass]
        split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> simp [h]
    | none =>
        have hq : classRep c2 y = y := by simp [classRep, hf]
        rw [hq]
        simp only [Option.map_none, Option.getD_none, renameClass]
        have hy : ¬ HasEntry c2 y := fun ⟨q, hq, hq1⟩ =>
          absurd (List.find?_eq_none.mp hf q hq) (by simp [hq1])
        have hmax : y ≠ max (classRep cls s) (classRep cls t) := by
          intro h
          rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
          · rw [Nat.max_eq_right hle] at h
            exact hy (h ▸ ht2)
          · rw [Nat.max_eq_left hle] at h
            exact hy (h ▸ hs2)
        simp [hmax]

/-- A merge keeps a table well formed. -/
theorem classTable_mergeClass {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    ClassTable (mergeClass cls s t) := by
  obtain ⟨hw2, hrep, hs2, ht2⟩ := mergeClass_entered hw s t
  have hrep' := classRep_mergeClass hw s t
  intro p hp
  have hentry : ∀ z, HasEntry (mergeClass cls s t) z ↔
      (if classRep cls s = classRep cls t then HasEntry cls z
        else HasEntry (if (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls).any
          (·.1 == t) then (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls)
          else (t, classRep cls t) :: (if cls.any (·.1 == s) then cls else
            (s, classRep cls s) :: cls)) z) := by
    intro z
    unfold mergeClass HasEntry
    dsimp only
    split
    · rename_i heq
      rw [ite_eq_left (beq_iff_eq.mp heq)]
    · rename_i hne
      rw [ite_eq_right (fun h => hne (beq_iff_eq.mpr h))]
      constructor
      · rintro ⟨q, hq, hq1⟩
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ⟨q', hq', by obtain ⟨x, r⟩ := q'; dsimp only at hq1 ⊢; split at hq1 <;> exact hq1⟩
      · rintro ⟨q, hq, hq1⟩
        refine ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        obtain ⟨x, r⟩ := q
        dsimp only at hq1 ⊢
        split <;> exact hq1
  by_cases heq : classRep cls s = classRep cls t
  · have hm : mergeClass cls s t = cls := by
      unfold mergeClass
      simp [heq]
    rw [hm] at hp ⊢
    exact hw p hp
  · -- an entry of the merged table renames an entry of the entered table
    unfold mergeClass at hp
    dsimp only at hp
    rw [ite_eq_right (fun h => heq (beq_iff_eq.mp h))] at hp
    obtain ⟨⟨x, r⟩, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨q', hq', hq1⟩, hrr⟩ := hw2 _ hq
    have hrcls : classRep cls r = r := (hrep r).symm.trans hrr
    -- the class an entry names is renamed, and the renamed class has an entry and is its own
    have hmin : HasEntry (if (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls).any
          (·.1 == t) then (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls)
          else (t, classRep cls t) :: (if cls.any (·.1 == s) then cls else
            (s, classRep cls s) :: cls)) (min (classRep cls s) (classRep cls t)) := by
      rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
      · rw [Nat.min_eq_left hle]; exact hs2
      · rw [Nat.min_eq_right hle]; exact ht2
    have hmin' : classRep cls (min (classRep cls s) (classRep cls t)) =
        min (classRep cls s) (classRep cls t) := by
      rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
      · rw [Nat.min_eq_left hle]; exact classRep_idem hw s
      · rw [Nat.min_eq_right hle]; exact classRep_idem hw t
    have hminmax :
        min (classRep cls s) (classRep cls t) ≠ max (classRep cls s) (classRep cls t) := by
      omega
    dsimp only
    split
    · refine ⟨(hentry _).mpr (by rw [ite_eq_right heq]; exact hmin), ?_⟩
      rw [hrep', ite_eq_right heq, hmin', renameClass, ite_eq_right hminmax]
    · rename_i hr
      have hr' : r ≠ max (classRep cls s) (classRep cls t) := fun h => hr (beq_iff_eq.mpr h)
      refine ⟨(hentry _).mpr (by rw [ite_eq_right heq]; exact ⟨q', hq', hq1⟩), ?_⟩
      rw [hrep', ite_eq_right heq, hrcls, renameClass, ite_eq_right hr']

/-- A merge puts its two slots in one class. -/
theorem classRep_mergeClass_self {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    classRep (mergeClass cls s t) s = classRep (mergeClass cls s t) t := by
  rw [classRep_mergeClass hw, classRep_mergeClass hw]
  split
  · assumption
  · rename_i hne
    simp only [renameClass]
    rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
    · rw [Nat.max_eq_right hle, Nat.min_eq_left hle, ite_eq_right hne, ite_eq_left rfl]
    · rw [Nat.max_eq_left hle, Nat.min_eq_right hle, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]

/-- **An equality of two slots puts them in one class.** -/
theorem classRep_eq_of_tEq {ctx : Ctx Sig} {s t : TimeMetaId}
    (h : Constraint.formula (.atom true (.tEq s t)) ∈ ctx) :
    classRep (slotClasses ctx) s.val = classRep (slotClasses ctx) t.val := by
  unfold slotClasses
  have key : ∀ (l : Ctx Sig) (cls : List (Nat × Nat)), ClassTable cls → ∀ x y : Nat,
      (classRep cls x = classRep cls y ∨
        ∃ a b : TimeMetaId,
          Constraint.formula (.atom true (.tEq a b)) ∈ l ∧ a.val = x ∧ b.val = y) →
      classRep (l.foldl (fun cls c => match c with
        | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
        | _ => cls) cls) x =
      classRep (l.foldl (fun cls c => match c with
        | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
        | _ => cls) cls) y := by
    intro l
    induction l with
    | nil =>
        rintro cls - x y (hxy | ⟨a, b, hab, -⟩)
        · exact hxy
        · cases hab
    | cons c l ih =>
        intro cls hw x y hxy
        rw [List.foldl_cons]
        split
        · rename_i a b
          have hw' := classTable_mergeClass hw a.val b.val
          refine ih _ hw' x y ?_
          have hm := classRep_mergeClass hw a.val b.val
          rcases hxy with hxy | ⟨a', b', hab', rfl, rfl⟩
          · left
            rw [hm, hm, hxy]
          · rcases List.mem_cons.mp hab' with hc | hab'
            · cases hc
              exact .inl (classRep_mergeClass_self hw _ _)
            · exact .inr ⟨a', b', hab', rfl, rfl⟩
        · refine ih _ hw x y ?_
          rcases hxy with hxy | ⟨a', b', hab', rfl, rfl⟩
          · exact .inl hxy
          · rcases List.mem_cons.mp hab' with hc | hab'
            · subst hc
              rename_i hno
              exact absurd rfl (hno a' b')
            · exact .inr ⟨a', b', hab', rfl, rfl⟩
  exact key ctx [] (fun _ h => nomatch h) _ _ (.inr ⟨s, t, h, rfl, rfl⟩)

/-- The rounds of the ordering's reachability only add slots. -/
theorem mem_reachN {lts eqs les : List (TimeMetaId × TimeMetaId)} {x : TimeMetaId} :
    ∀ (n : Nat) (st : List TimeMetaId × List TimeMetaId), x ∈ st.2 →
      x ∈ (reachN lts eqs les n st).2
  | 0, _, h => h
  | n + 1, st, h => by
      unfold reachN
      dsimp only
      split
      · exact h
      · exact mem_reachN n _ (List.mem_append_left _ h)

/-- **An ordering of two slots orders them** (`before`). -/
theorem before_of_tLt {ctx : Ctx Sig} {j i : TimeMetaId}
    (h : Constraint.formula (.atom true (.tLt j i)) ∈ ctx) : before ctx j i = true := by
  have hl : (j, i) ∈ ltEdges ctx := List.mem_filterMap.mpr ⟨_, h, rfl⟩
  unfold before
  dsimp only
  generalize hn : (ltEdges ctx).length + (eqEdges ctx).length +
    (leEdges (ltEdges ctx) (adjEdges ctx)).length + 1 = n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold reachN
  dsimp only
  have hi : i ∈ (reachStep (ltEdges ctx) (eqEdges ctx) (leEdges (ltEdges ctx) (adjEdges ctx))
      [j] []).2 := by
    unfold reachStep
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp⟩)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_filterMap.mpr ⟨(j, i), hl, by simp⟩)))
  split
  · rename_i hlen
    have := hlen.2
    rw [List.length_eq_zero_iff.mp this] at hi
    cases hi
  · exact List.contains_iff_mem.mpr (mem_reachN m _ hi)

/-- A formula of a context is in its expansion. -/
theorem formula_mem_readCtx {ctx : Ctx Sig} {φ : NNFFormula Sig}
    (h : Constraint.formula φ ∈ ctx) : Constraint.formula φ ∈ readCtx ctx := by
  simp only [readCtx, Ctx.expand]
  split
  · exact List.mem_flatMap.mpr ⟨_, h, by simp [Constraint.expandOne]⟩
  · exact h

/-- A case that adds one constraint, not a node, that the expansion of the context lacks,
progresses. -/
theorem progresses_single {ctx rc : Ctx Sig} {next : Supply} {k : Constraint Sig}
    (hk : k.isNode = false) (hn : k ∉ rc) : progresses ctx [next.case [k] ctx] rc = true := by
  simp [progresses, Supply.case, hk, hn]

/-- A filter of cases each of which progresses is empty, or progresses. -/
theorem progresses_filter {ctx rc : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : ∀ c ∈ cases, progresses ctx [c] rc = true) (p : Supply × Ctx Sig → Bool) :
    cases.filter p = [] ∨ progresses ctx (cases.filter p) rc = true := by
  cases hf : cases.filter p with
  | nil => exact .inl rfl
  | cons c cs =>
      right
      have hc : c ∈ cases := List.mem_of_mem_filter (hf ▸ List.mem_cons_self)
      have := h c hc
      simp only [progresses, List.any_cons, List.any_nil, Bool.or_false] at this ⊢
      rw [this, Bool.true_or]

/-! ## A negated ordering left undecided -/

/-- A negated ordering of a context's expansion is the context's: the expansion adds a node's
record, whose formulas are actions, and the orderings of edges and chains. -/
theorem notBefore_mem_of_mem_readCtx {ctx : Ctx Sig} {i j : TimeMetaId}
    (h : Constraint.formula (.atom false (.tLt i j)) ∈ readCtx ctx) :
    Constraint.formula (.atom false (.tLt i j)) ∈ ctx := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, hr⟩ | ⟨s, k, t, l, -, he⟩
  · exact h
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      reduceCtorEq, false_or] at hr
    rcases hr with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · cases he

/-- **A negated ordering the leaf leaves undecided has a move**: its split, which the completion
moves propose (`notBeforeMoves`) and whose cases each add an equality or an ordering the leaf
lacks: the leaf's classes keep the two slots apart, and its orderings neither way. -/
theorem acceptedMoves_ne_nil_of_notBefore {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {i j : TimeMetaId}
    (hφ' : Constraint.formula (.atom false (.tLt i j)) ∈ readCtx ctx)
    (hcls : classRep (slotClasses (readCtx ctx)) i.val ≠ classRep (slotClasses (readCtx ctx)) j.val)
    (hji : before (readCtx ctx) j i = false) (hij : before (readCtx ctx) i j = false) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  have hφ := notBefore_mem_of_mem_readCtx hφ'
  rw [acceptedMoves_eq_rankedMoves]
  refine rankedMoves_ne_nil_of_completion (r := .splitNotBefore i j) ?_ ?_
  · -- the completion moves propose the split
    have hmem : Reduction.splitNotBefore i j ∈ notBeforeMoves ctx := by
      unfold notBeforeMoves
      dsimp only
      split
      · rename_i hnil
        have hm : (i, j) ∈ ([] : List (TimeMetaId × TimeMetaId)) := by
          rw [← hnil]
          exact List.mem_filterMap.mpr ⟨_, hφ', rfl⟩
        cases hm
      · refine List.mem_filterMap.mpr ⟨(i, j),
          List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hφ', rfl⟩), ?_⟩
        simp [hji, hij, hcls]
    unfold completionMoves
    simp only [List.mem_append]
    exact .inl (.inl (.inr hmem))
  · -- each case adds what the leaf lacks
    have hc : checkReductionFromR registry refs D next ctx (.splitNotBefore i j) =
        some [next.case [Constraint.eqIdx i j] ctx, next.case [Constraint.ltIdx j i] ctx] := by
      simp [checkReductionFromR, checkReductionFrom, checkSplitNotBeforeReduction, hφ]
    refine acceptR_isSome (cases := ([next.case [Constraint.eqIdx i j] ctx,
      next.case [Constraint.ltIdx j i] ctx]).filter fun br => !prunedCase registry br.2)
      (by simp only [prunedCasesR, hc, Option.map_some]) ?_
    refine progresses_filter (fun c hc => ?_) _
    rcases List.mem_cons.mp hc with rfl | hc
    · refine progresses_single (by unfold Constraint.eqIdx; split <;> rfl) fun hin => hcls ?_
      unfold Constraint.eqIdx at hin
      split at hin
      · exact classRep_eq_of_tEq hin
      · exact (classRep_eq_of_tEq hin).symm
    · rw [List.mem_singleton.mp hc]
      refine progresses_single rfl fun hin => ?_
      rw [before_of_tLt hin] at hji
      cases hji

/-! ## An action at a slot without a step -/

/-- A node of a context records its rule at its slot in the expansion. -/
theorem ruleAt_mem_readCtx_of_node {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ ctx) : Constraint.ruleAt n.rule s ∈ readCtx ctx := by
  simp only [readCtx, Ctx.expand]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨_, h, rfl⟩)]
  exact List.mem_flatMap.mpr ⟨_, h, by simp [Constraint.expandOne, Node.record]⟩

/-- **The search proposes the origin of an action at a slot without a rule**: `solveAction`,
among the chases (`actionOriginMoves`, `kuDiscipline`), for an action other than a `KU` and a
`K`. -/
theorem solveAction_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hku : ∀ t, A ≠ .KU t) (hk : ∀ t, A ≠ .K t)
    (hnr : ∀ R, Constraint.ruleAt R s ∉ readCtx ctx) :
    Reduction.solveAction s A ∈ chaseMoves registry refs D ctx memo next := by
  have hnoRule : hasRuleAt (readCtx (readCtx ctx)) s = false := by
    rw [SolvedForm.readCtx_readCtx]
    cases h : hasRuleAt (readCtx ctx) s
    · rfl
    · obtain ⟨c, hc, hcs⟩ := List.any_eq_true.mp h
      split at hcs
      · rename_i R u
        rw [of_decide_eq_true hcs] at hc
        exact absurd hc (hnr R)
      · cases hcs
  have horigin : ∀ settled (kdF : Sig.GTermPattern → Bool) tab,
      originMove? settled (readCtx ctx) memo A s (.solveAction s A) kdF tab =
        some (.solveAction s A) := by
    intro settled kdF tab
    unfold originMove?
    rw [ite_eq_right (by rw [hnoRule]; decide)]
    cases A with
    | KU t => exact absurd rfl (hku t)
    | _ => rfl
  -- among the origins
  have hmoves : ∀ settled (kdF : Sig.GTermPattern → Bool) tab,
      Reduction.solveAction s A ∈ actionOriginMoves settled ctx memo kdF tab := by
    intro settled kdF tab
    unfold actionOriginMoves
    dsimp only
    have hobs' : (A, s) ∈ observedList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, hobs, rfl⟩
    by_cases hn : (A, s) ∈ dedupFirst (observedList (readCtx ctx))
    · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨(A, s), hn, horigin _ _ _⟩)
    · refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(A, s), hobs', ?_⟩)
      simp only [List.contains_iff_mem, hn, ↓reduceIte]
      exact horigin _ _ _
  have hdisc : ∀ moves, Reduction.solveAction s A ∈ moves →
      Reduction.solveAction s A ∈ (kuDiscipline registry ctx moves).1 := by
    intro moves hm
    have hko : kuOriginOf (Reduction.solveAction s A) = none := by
      cases A with
      | KU t => exact absurd rfl (hku t)
      | _ => rfl
    unfold kuDiscipline
    dsimp only
    split
    · exact hm
    · simp only [List.partition_eq_filter_filter, List.mem_filter, hko, Option.isNone_none,
        and_true]
      exact hm
  unfold chaseMoves
  generalize hkd : kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  have hor : Reduction.solveAction s A ∈ origins := by
    have := hdisc (actionOriginMoves (kuSettled registry D ctx) ctx memo (kdForbidden D)
      fun t s => (tableSolveActionCases? registry D.table next ctx s (.KU t)).isSome)
      (hmoves _ _ _)
    rw [hkd] at this
    exact this
  dsimp only
  simp only [List.partition_eq_filter_filter, List.mem_append, List.mem_filter]
  have hns : notSent memo (.solveAction s A) = true := by
    cases A with
    | K t => exact absurd rfl (hk t)
    | _ => rfl
  cases hd : memo.derivedTarget ctx (.solveAction s A)
  · left; left; left; right
    exact ⟨⟨by simp [hor], hns⟩, by simp [hd]⟩
  · left; right
    exact ⟨⟨by simp [hor], hns⟩, rfl⟩

/-- **The origin of an action at a slot without a node is accepted**, without a source table:
every case adds a node at that slot, which the context lacks. -/
theorem acceptR_solveAction {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hnr : ∀ R, Constraint.ruleAt R s ∉ readCtx ctx)
    (htable : D.table = []) :
    (acceptR registry refs D next ctx (readCtx ctx) (.solveAction s A)).isSome = true := by
  have hnodes : nodesAt ctx s = [] := by
    cases h : nodesAt ctx s with
    | nil => rfl
    | cons n ns =>
        obtain ⟨c, hc, hcn⟩ := List.mem_filterMap.mp (h ▸ List.mem_cons_self : n ∈ nodesAt ctx s)
        split at hcn
        · rename_i u m
          split at hcn
          · rename_i hu
            cases hcn
            exact absurd (ruleAt_mem_readCtx_of_node (hu ▸ hc)) (hnr _)
          · cases hcn
        · cases hcn
  have hc : checkReductionFromR registry refs D next ctx (.solveAction s A) =
      some (actionOriginBranches registry next ctx A s) := by
    simp only [checkReductionFromR, tableSolveActionCases?, htable, Option.orElse_none,
      checkSolveActionReduction]
    have hobs' : Constraint.observed A s ∈ ctx.expand := hobs
    rw [ite_eq_left (List.contains_iff_mem.mpr hobs'), hnodes]
    rfl
  refine acceptR_isSome (cases := (actionOriginBranches registry next ctx A s).filter
    fun br => !prunedCase registry br.2) (by simp only [prunedCasesR, hc, Option.map_some]) ?_
  refine progresses_filter (fun c hc => ?_) _
  unfold actionOriginBranches at hc
  obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨ap, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · cases hc
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel,
    List.take_left', List.any_cons, List.any_nil, Bool.or_false]
  simp only [withExploit, unifiedRuleBody, matchedRuleBody, List.cons_append, List.any_cons,
    Constraint.isNode, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
  left
  intro hin
  have : Node.ofSubst lr (u.1.toSubstOffset (max (metaCeil A.metas) next.term)) ∈
      nodesAt ctx s := List.mem_filterMap.mpr ⟨_, hin, by simp⟩
  rw [hnodes] at this
  cases this

/-- **An action observed at a slot without a step, other than a `KU` and a `K`, has a move**,
without a source table: its origin. -/
theorem acceptedMoves_ne_nil_of_actionWithoutStep {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hku : ∀ t, A ≠ .KU t) (hk : ∀ t, A ≠ .K t)
    (hnr : ∀ R, Constraint.ruleAt R s ∉ readCtx ctx) (htable : D.table = []) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact rankedMoves_ne_nil_of_chase (solveAction_mem_chaseMoves hobs hku hk hnr)
    (acceptR_solveAction hobs hnr htable)

end Tamalean.Core.Refutation.Search
