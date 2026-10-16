import Tamalean.Core.Search.ReachedSound
import Tamalean.Engine.Search.SolvedCheck

/-!
# Moves at a leaf whose attacker facts are open

The statement of progress (`SearchReachable.move_of_unsolved`, `Completeness.lean`) needs, for
each way a leaf fails the solved check, that `acceptedMoves` offers a move there.  This module
gives that for the failures of the check's condition on attacker facts that a chain answers.

**The search's tiers.**  `acceptedMoves` keeps the moves of `rankedMoves` whose data apply no
destructor, and every generator proposes only such moves (the saturation and the rewriting of a
term test it, the others supply no data of their own): so the two are one list
(`acceptedMoves_eq_rankedMoves`).  `rankedMoves` returns the first tier that offers a move, each
tier before the chases offering one alone; so where it offers none, no tier offers one, and a move
that a tier proposes and the search accepts (`acceptR`: the checker's cases, pruned, with
progress, or none left) is a move (`acceptedMoves_ne_nil_of_chase`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace AttackerMoves

/-- Splits a hypothesis `h : (match … with …) = some r` down to its cases, and closes each:
`none = some r` is absurd, and `some r' = some r` names a reduction other than an instance and a
rewriting, which supplies no data. -/
macro "dco_cases " h:ident : tactic =>
  `(tactic| (repeat' (first
    | (cases $h:ident; done)
    | (cases $h:ident; ((repeat' split) <;> rfl))
    | (obtain ⟨-, $h:ident⟩ := $h:ident)
    | (simp only [Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at $h:ident)
    | ((try dsimp only at $h:ident); split at $h:ident))))

/-! ## The data of the moves the generators propose -/

/-- A reduction other than an instance and a rewriting supplies no data of its own. -/
theorem dco_of_ne {r : Reduction Sig} (hi : ∀ φ σ ρ, r ≠ .instantiate φ σ ρ)
    (hn : ∀ p q, r ≠ .normalize p q) : r.dataConstructorOnly = true := by
  cases r <;> first | rfl | exact absurd rfl (hi _ _ _) | exact absurd rfl (hn _ _)

/-- A move of a `filterMap` whose function yields only moves that supply no data. -/
theorem dco_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataConstructorOnly = true)
    (h : r ∈ l.filterMap f) : r.dataConstructorOnly = true := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

theorem dco_of_mem_mergeMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig} (h : r ∈ mergeMoves registry D ctx v) :
    r.dataConstructorOnly = true := by
  unfold mergeMoves at h
  simp only [List.mem_append] at h
  rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
    (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)

theorem dco_of_mem_mergeLogMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ mergeLogMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold mergeLogMoves at h
  split at h
  · cases h
  · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_eagerSplitMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ eagerSplitMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold eagerSplitMoves at h
  split at h
  · cases h
  · rcases List.mem_append.mp h with h | h <;>
      exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_kdBeforeKuMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
  · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_orderLogMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {v : Resolved Sig} {r : Reduction Sig}
    (h : r ∈ orderLogMoves registry D ctx v) : r.dataConstructorOnly = true := by
  unfold orderLogMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataConstructorOnly = true := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact dco_of_mem_mergeMoves h
  · exact dco_of_mem_mergeLogMoves h
  · exact dco_of_mem_kdBeforeKuMoves h
  · exact dco_of_mem_orderLogMoves h
  · exact dco_of_mem_eagerSplitMoves h

/-- What `dedupFirst` keeps is in the list. -/
theorem mem_of_mem_dedupFirstAux {α β : Type} [BEq α] {x : α × β} :
    ∀ {seen : List α} {l : List (α × β)}, x ∈ dedupFirstAux seen l → x ∈ l
  | _, [], h => by simp [dedupFirstAux] at h
  | seen, (a, b) :: rest, h => by
      unfold dedupFirstAux at h
      split at h
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)

theorem mem_of_mem_dedupFirst {α β : Type} [BEq α] {x : α × β} {l : List (α × β)}
    (h : x ∈ dedupFirst l) : x ∈ l :=
  mem_of_mem_dedupFirstAux h

theorem dco_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {substituted : Bool} {r : Reduction Sig}
    (h : r ∈ collisionMoves registry ctx next substituted) : r.dataConstructorOnly = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h)
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
      · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · unfold chainUniqueMoves at h
    exact dco_of_mem_filterMap (fun _ _ h => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl) h
  · unfold consumerCollideMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, -, hx⟩ := List.mem_filterMap.mp (mem_of_mem_dedupFirst hx)
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at hx
      obtain ⟨-, ⟨_, _⟩, -, rfl⟩ := hx
      rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by unfold nodeEqMove? at h; dco_cases h) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

/-- The saturation move supplies no destructor: an instance's bindings that apply one are
skipped. -/
theorem dco_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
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
    | (cases h; done)
    | (cases h; rfl)
    | (cases h
       simp only [Reduction.dataConstructorOnly]
       simp only [Bool.not_eq_true, Bool.not_eq_false'] at *
       assumption)

theorem dco_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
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
  dco_cases h

theorem dco_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataConstructorOnly = true := by
  unfold normalizationMove? at h
  simp only at h
  split at h
  · cases h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · cases hp
  · rename_i hn
    split at hp
    · split at hp
      · cases hp
      · cases hp
        by_contra hc
        simp only [Bool.not_eq_true] at hc
        simp [hc] at hn
    · cases hp

theorem dco_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataConstructorOnly = true := by
  unfold groupSolveMove? at h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  dco_cases h

theorem dco_of_evaluationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) : m.1.dataConstructorOnly = true := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataConstructorOnly = true) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.dataConstructorOnly = true) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry refs next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.dataConstructorOnly = true := by
    intro rs
    induction rs with
    | nil => exact fun _ best hb => hb
    | cons r rs ih =>
        intro hrs best hb
        refine ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ fun b hb' => ?_
        have hr := hrs r List.mem_cons_self
        dsimp only at hb'
        split at hb'
        · split at hb'
          · split at hb'
            · cases hb'; exact hr
            · exact hb b hb'
          · cases hb'; exact hr
        · exact hb b hb'
  refine key _ (fun r hr => ?_) none (fun _ h => by cases h) m h
  unfold evaluationMoves at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact dco_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl

theorem dco_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataConstructorOnly = true := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · split at h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h <;>
      (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h; rw [List.mem_singleton.mp h]; rfl)

theorem dco_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dco_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dco_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx) : r.dataConstructorOnly = true := by
  unfold chainMoves at h
  exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : r.dataConstructorOnly = true := by
  unfold formulaMoves at h
  refine dco_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem dco_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {memo : Memo Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx memo kdF tab) : r.dataConstructorOnly = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled (readCtx ctx) memo A s (.solveAction s A) kdF tab =
      some r → r.dataConstructorOnly = true := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact dco_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact dco_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

/-- What `kuDiscipline` places in its three classes is among the moves it is given. -/
theorem mem_of_mem_kuDiscipline {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {moves : List (Reduction Sig)} {r : Reduction Sig}
    (h : r ∈ (kuDiscipline registry ctx moves).1 ∨ r ∈ (kuDiscipline registry ctx moves).2.1 ∨
      r ∈ (kuDiscipline registry ctx moves).2.2) : r ∈ moves := by
  unfold kuDiscipline at h
  dsimp only at h
  split at h
  · simpa using h
  · simp only [List.partition_eq_filter_filter, List.mem_filter] at h
    rcases h with h | h | h <;> first | exact h.1.1 | exact h.1.1.1

theorem dco_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : r.dataConstructorOnly = true := by
  unfold rewriteFactMoves at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} :
    (premiseMove refs ctx F s).dataConstructorOnly = true := by
  unfold premiseMove
  split
  · rfl
  · split <;> rfl

theorem dco_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded) :
    r.dataConstructorOnly = true := by
  unfold producerMoves at h
  dsimp only at h
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
  exact dco_premiseMove

/-- What a partition puts in either part is in the list. -/
theorem mem_of_partition {α : Type} {p : α → Bool} {l a b : List α} {x : α}
    (h : l.partition p = (a, b)) (hx : x ∈ a ∨ x ∈ b) : x ∈ l := by
  rw [List.partition_eq_filter_filter, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases hx with hx | hx <;> exact (List.mem_filter.mp hx).1

theorem dco_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : r.dataConstructorOnly = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.dataConstructorOnly = true :=
    fun _ hx => dco_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins → x.dataConstructorOnly = true :=
    fun _ hx => dco_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.dataConstructorOnly = true := by
    intro x hx
    have hx := (List.mem_filter.mp (mem_of_partition hdg hx)).1
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact dco_of_mem_rewriteFactMoves hx
    · exact dco_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact dco_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dco_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded) :
    r.dataConstructorOnly = true := by
  unfold lastResortMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dco_of_mem_completionMoves {registry : GRuleRegistry Sig}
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
    · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dco_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded) :
    r.dataConstructorOnly = true := by
  unfold rawAttackerMoves at h
  refine dco_of_mem_filterMap (fun ⟨F, s⟩ r h => ?_) h
  have hraw : ∀ F s r, rawAttackerMove? registry refs D ctx F s = some r →
      r.dataConstructorOnly = true := by
    intro F s r h
    unfold rawAttackerMove? at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact dco_premiseMove
    · cases h
  have hlog : ∀ t s r, tableKuLog? registry D next ctx t s = some (some r) →
      r.dataConstructorOnly = true := by
    intro t s r h
    unfold tableKuLog? at h
    dco_cases h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry refs D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases ht : tableKuLog? registry D next ctx t s with
          | none => rw [ht] at h; cases h; exact hraw _ _ _ hr
          | some o =>
              rw [ht] at h
              cases o with
              | none => cases h
              | some r'' => cases h; exact hlog _ _ _ ht
      | _ => cases h; exact hraw _ _ _ hr

theorem dco_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next accept) :
    m.1.dataConstructorOnly = true := by
  unfold deferredMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataConstructorOnly = true) →
      m ∈ rs.filterMap accept → m.1.dataConstructorOnly = true := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · split at h
    · exact key _ (fun _ hr => dco_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => dco_of_mem_lastResortMoves hr) h
  · exact key _ (fun _ hr => dco_of_mem_producerMoves (List.mem_filter.mp hr).1) h

/-- **The search accepts the move `r`** at `ctx`, whose expansion is `rc` and supply `next`: the
checker's cases over the traces the criteria keep, without those the syntactic closer closes, with
progress, or none left.  The acceptance `rankedMoves` applies from the chases on. -/
def acceptR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx rc : Ctx Sig) (r : Reduction Sig) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match prunedCasesR registry refs D next ctx r with
  | some [] => some (r, [])
  | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
  | none => none

/-- What the acceptance keeps is the move it was given. -/
theorem fst_of_acceptR {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx rc : Ctx Sig} {r : Reduction Sig} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : acceptR registry refs D next ctx rc r = some m) : m.1 = r := by
  unfold acceptR at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- A move of a list the acceptance keeps is of the list. -/
theorem mem_of_mem_filterMap_acceptR {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx rc : Ctx Sig} {rs : List (Reduction Sig)} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rs.filterMap (acceptR registry refs D next ctx rc)) : m.1 ∈ rs := by
  obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp h
  rw [fst_of_acceptR hm]
  exact hr

/-- **Every move `rankedMoves` offers supplies no destructor**: each generator proposes only such
moves. -/
theorem dco_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.dataConstructorOnly = true := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataConstructorOnly = true) →
      m ∈ rs.filterMap (acceptR registry refs D next ctx (readCtx ctx)) →
      m.1.dataConstructorOnly = true :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_acceptR hm)
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dco_of_substitutionMove? hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dco_of_normalizationMove? hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dco_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact dco_of_mem_eagerMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact dco_of_mem_eagerMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact dco_of_mem_equationMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact dco_of_mem_equationMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dco_of_saturationMove? hr
  have hchase := hacc (chaseMoves registry refs D ctx memo next)
    fun _ hr => dco_of_mem_chaseMoves hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact hchase (List.mem_filter.mp h).1
    · exact hchase (List.mem_filter.mp h).1
  split at h
  · split at h
    · rename_i m' hm'
      rw [List.mem_singleton.mp h]
      exact dco_of_groupSolveMove? hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [List.mem_singleton.mp h]
        exact dco_of_evaluationMove? hm'
      split at h
      · split at h
        · split at h
          · exact dco_of_mem_deferredMoves (fun _ _ h => fst_of_acceptR h) h
          · exact hacc _ (fun _ hr => dco_of_mem_rawAttackerMoves hr) h
        · exact hacc _ (fun _ hr => dco_of_mem_completionMoves hr) h
      · exact hacc _ (fun _ hr => dco_of_mem_lastResortMoves hr) h
    · exact hacc _ (fun _ hr => dco_of_mem_variantEquationMoves hr) h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact hacc _ (fun _ hr => dco_of_mem_splitEqMoves hr) h
      · exact hacc _ (fun _ hr => dco_of_mem_splitAtomsMoves hr) h
    · exact hchase h

/-- **The search's moves are `rankedMoves`'**: `acceptedMoves` keeps every one of them. -/
theorem acceptedMoves_eq_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} :
    acceptedMoves registry refs D ctx memo next = rankedMoves registry refs D ctx memo next :=
  List.filter_eq_self.mpr fun _ h => dco_of_mem_rankedMoves h

/-! ## The tiers of `rankedMoves` -/

/-- **Where `rankedMoves` offers no move, no tier from the chases on accepts one**: every tier
before them offers its move alone where it has one, and so does every later tier where it accepts
one. -/
theorem tiers_eq_nil {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry refs D ctx memo next = []) :
    (chaseMoves registry refs D ctx memo next).filterMap
        (acceptR registry refs D next ctx (readCtx ctx)) = [] ∧
      (completionMoves registry refs ctx memo).filterMap
        (acceptR registry refs D next ctx (readCtx ctx)) = [] ∧
      (rawAttackerMoves registry refs D ctx memo next).filterMap
        (acceptR registry refs D next ctx (readCtx ctx)) = [] ∧
      deferredMoves registry refs D ctx memo next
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
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    split at hr
    · cases hr; cases h
    · split at hr
      · cases hr; cases h
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    split at hr
    · cases hr; cases h
    · split at hr
      · cases hr; cases h
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr
    cases h
  split at h
  · rename_i hw
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
    exact absurd (List.append_eq_nil_iff.mp h).1 hw
  split at h
  · rename_i hnil
    have hall := (List.append_eq_nil_iff.mp hnil).2
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      split at h
      · split at h
        · rename_i hc
          split at h
          · rename_i hraw
            exact ⟨hall, hc, hraw, h⟩
          · rename_i hne; exact absurd h hne
        · rename_i hne; exact absurd h hne
      · rename_i hne; exact absurd h hne
    · rename_i hne; exact absurd h hne
  · rename_i hne; exact absurd h hne

/-- A move of a list that the acceptance keeps makes the kept list not empty. -/
theorem filterMap_ne_nil {α β : Type} {f : α → Option β} {l : List α} {a : α} {b : β}
    (ha : a ∈ l) (hb : f a = some b) : l.filterMap f ≠ [] := fun h =>
  absurd (List.filterMap_eq_nil_iff.mp h a ha) (by rw [hb]; simp)

/-- **A chase the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_chase {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ chaseMoves registry refs D ctx memo next)
    (ha : acceptR registry refs D next ctx (readCtx ctx) r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).1

/-- **A move for a leaf that is not yet a trace that the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_completion {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ completionMoves registry refs ctx memo)
    (ha : acceptR registry refs D next ctx (readCtx ctx) r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).2.1

/-- **A move on an attacker fact no source abstracts that the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_raw {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ rawAttackerMoves registry refs D ctx memo next)
    (ha : acceptR registry refs D next ctx (readCtx ctx) r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).2.2.1

/-- **A deferred chase the search accepts is a move**: one of `producerMoves` past the chase
bound, of `lastResortMoves` past the last-resort bound, or of `rawAttackerMoves`, all with
`bounded := false`. -/
theorem acceptedMoves_ne_nil_of_deferred {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : (r ∈ producerMoves registry refs D ctx memo next (bounded := false) ∧
        notSent memo r = true) ∨
      r ∈ lastResortMoves registry refs D ctx memo next (bounded := false) ∨
      r ∈ rawAttackerMoves registry refs D ctx memo next (bounded := false))
    (ha : acceptR registry refs D next ctx (readCtx ctx) r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hd := (tiers_eq_nil h).2.2.2
  unfold deferredMoves at hd
  split at hd
  · rename_i hp
    split at hd
    · rename_i hl
      rcases hr with ⟨hr, hs⟩ | hr | hr
      · exact filterMap_ne_nil (List.mem_filter.mpr ⟨hr, hs⟩) ha hp
      · exact filterMap_ne_nil hr ha hl
      · exact filterMap_ne_nil hr ha hd
    · rename_i hne; exact hne hd
  · rename_i hne; exact hne hd

/-! ## Progress of a case -/

/-- A case whose added constraints include one that is no node and that the expansion lacks
progresses. -/
theorem progresses_of_mem {ctx rc : Ctx Sig} {next : Supply} {k : Constraint Sig}
    {new : Ctx Sig} (hk : k ∈ new) (hkn : k.isNode = false) (hn : k ∉ rc) :
    progresses ctx [next.case new ctx] rc = true := by
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
    List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k, hk, by simp [hkn, hn]⟩

/-- A case that adds, in front of the context, a constraint that is no node and that the
expansion lacks, progresses. -/
theorem progresses_cons {ctx rc : Ctx Sig} {next : Supply} {k : Constraint Sig}
    {rest : Ctx Sig} (hk : k.isNode = false) (hn : k ∉ rc) :
    progresses ctx [next.case (k :: rest) ctx] rc = true :=
  progresses_of_mem List.mem_cons_self hk hn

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

/-- **The search accepts a move whose cases each progress**: those its pruning keeps are none, or
progress. -/
theorem acceptR_isSome {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)}
    (hc : checkReductionFromR registry refs D next ctx r = some cases)
    (hp : ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true) :
    ∃ m, acceptR registry refs D next ctx (readCtx ctx) r = some m := by
  unfold acceptR prunedCasesR
  rw [hc, Option.map_some]
  rcases progresses_filter hp (fun br => !prunedCase registry br.2) with h | h
  · rw [h]; exact ⟨_, rfl⟩
  · generalize cases.filter (fun br => !prunedCase registry br.2) = cs at h ⊢
    cases cs with
    | nil => exact ⟨_, rfl⟩
    | cons c cs => exact ⟨(r, c :: cs), by simp [h]⟩

/-! ## The failure of the condition on attacker facts -/

open SolvedForm in
theorem firstOf_eq_some' {α : Type} :
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a → ∃ t ∈ ts, t () = some a
  | [], _, h => by simp [firstOf] at h
  | t :: ts, a, h => by
      simp only [firstOf] at h
      split at h
      · rename_i b hb
        cases h
        exact ⟨t, List.mem_cons_self, hb⟩
      · obtain ⟨t', ht', h'⟩ := firstOf_eq_some' h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

theorem orElse_eq_some' {α : Type} {o : Option α} {f : Unit → Option α} {a : α}
    (h : o.orElse f = some a) : o = some a ∨ f () = some a := by
  cases o with
  | none => exact .inr h
  | some b => exact .inl h

open SolvedForm in
/-- **A failure of the condition on attacker facts is the condition's own**: every other
condition of the check fails with a failure of another kind. -/
theorem explainedFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : AttackerFailure Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.goal (.attacker f))) :
    explainedFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) (cert.withNodes ctx) = some (.goal (.attacker f)) := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some' h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [equationFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [classFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
    cases c with
    | formula φ =>
        cases φ with
        | atom b a => cases b <;> cases a <;> simp only at hcv <;> (try split at hcv) <;> cases hcv
        | _ => cases hcv
    | _ => cases hcv
  · simp only [instanceFailure] at htv
    rcases orElse_eq_some' htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · exact htv
  · simp only [formulaFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some' htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · unfold pairingFailure at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · unfold orderFailure at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

open SolvedForm in
/-- **An attacker fact the check reports at an open leaf is the condition's failure** on the
leaf's expansion, with the certificate its path replays into. -/
theorem explainedFailure_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {f : AttackerFailure Sig}
    (h : leafFailure registry refs D lemmas l = .ok (some (.goal (.attacker f)))) :
    ∃ cert : Certificate Sig, explainedFailure registry D
      (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx))
      (readCtx l.ctx) (cert.withNodes l.ctx) = some (.goal (.attacker f)) := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact ⟨cert, explainedFailure_of_firstFailure h⟩

open SolvedForm in
/-- **An open chain the check reports is a chain of the expansion that has not settled.** -/
theorem chain_of_explainedFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : explainedFailure registry D v ctx cert = some (.goal (.attacker (.openChainAt s k t l)))) :
    Constraint.chain s k t l ∈ ctx ∧ chainSettled v ctx s k t l = false := by
  unfold explainedFailure at h
  dsimp only at h
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h
  cases hfe
  rcases orElse_eq_some' hf with h1 | h2
  · obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | chain s' k' t' l' =>
        dsimp only at hcv
        split at hcv
        · cases hcv
        · rename_i hns
          cases hcv
          exact ⟨hc, by simpa using hns⟩
    | factInState F s' =>
        cases F <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a <;> (try simp only at hcv) <;> (repeat' split at hcv) <;>
              first | (cases hcv; done) | contradiction
        | _ => cases hcv
    | _ => cases hcv
  · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
    obtain ⟨⟨F, i⟩, -, h4⟩ := List.exists_of_findSome?_eq_some h3
    cases F <;> simp only at h4 <;> (repeat' split at h4) <;> cases h4

/-! ## Edges and chains in the expansion -/

/-- No constraint of a node's record is an edge or a chain. -/
theorem not_edge_chain_mem_record {n : Node Sig} {p : TimeMetaId} {c : Constraint Sig}
    (hc : c ∈ n.record p) :
    (∀ s k t l, c ≠ .edge s k t l) ∧ (∀ s k t l, c ≠ .chain s k t l) := by
  simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with rfl | ⟨F, -, hF⟩ | ⟨F, -, rfl⟩
  · exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  · cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil, or_false] at hF <;>
      rcases hF with rfl | rfl <;>
      exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  · exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩

/-- An edge is in the expansion exactly where it is in the context. -/
theorem edge_mem_readCtx {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} :
    Constraint.edge s k t l ∈ readCtx ctx ↔ Constraint.edge s k t l ∈ ctx := by
  refine ⟨fun h => ?_, fun h => Ctx.mem_expand_of_mem h rfl⟩
  have h' : Constraint.edge s k t l ∈ ctx.expand := h
  rcases Ctx.mem_expand h' with h1 | ⟨p, n, -, h1⟩ | ⟨_, _, _, _, _, h1⟩
  · exact h1
  · exact absurd rfl ((not_edge_chain_mem_record h1).1 s k t l)
  · simp [Constraint.ltIdx] at h1

/-- A chain is in the expansion exactly where it is in the context. -/
theorem chain_mem_readCtx {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} :
    Constraint.chain s k t l ∈ readCtx ctx ↔ Constraint.chain s k t l ∈ ctx := by
  refine ⟨fun h => ?_, fun h => Ctx.mem_expand_of_mem h rfl⟩
  have h' : Constraint.chain s k t l ∈ ctx.expand := h
  rcases Ctx.mem_expand h' with h1 | ⟨p, n, -, h1⟩ | ⟨_, _, _, _, _, h1⟩
  · exact h1
  · exact absurd rfl ((not_edge_chain_mem_record h1).2 s k t l)
  · simp [Constraint.ltIdx] at h1

/-- A chain the expansion has not unfolded is not unfolded in the context: its edges and chains
are the context's. -/
theorem chainUnfolded_of_readCtx {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat} (h : chainUnfolded (readCtx ctx) s k t l = false) :
    chainUnfolded ctx s k t l = false := by
  cases hc : chainUnfolded ctx s k t l
  · rfl
  · exfalso
    have : chainUnfolded (readCtx ctx) s k t l = true := by
      unfold chainUnfolded at hc ⊢
      simp only [Bool.or_eq_true, List.any_eq_true] at hc ⊢
      rcases hc with hc | ⟨c, hc, hcm⟩
      · exact .inl (List.contains_iff_mem.mpr (edge_mem_readCtx.mpr (List.contains_iff_mem.mp hc)))
      · right
        cases c with
        | edge s' k' d l' =>
            refine ⟨_, edge_mem_readCtx.mpr hc, ?_⟩
            simp only [Bool.and_eq_true] at hcm ⊢
            exact ⟨hcm.1,
              List.contains_iff_mem.mpr (chain_mem_readCtx.mpr (List.contains_iff_mem.mp hcm.2))⟩
        | _ => simp at hcm
    rw [h] at this
    cases this

/-! ## An open chain -/

/-- **The `Out` premise of the receiving step a chain starts at**, while no edge solves it: the
search solves it before the chain's next step (`chainMoves`). -/
def chainOut? (ctx : Ctx Sig) (s : TimeMetaId) : Option (GFactPattern Sig) :=
  ((nodesAt ctx s).head?).bind fun n =>
    if n.rule = AttackerRules.irecv Sig then
      match n.premise? 0 with
      | some P => if openPosition? ctx P s == some 0 then some P else none
      | none => none
    else none

/-- **The chain's two positions carry `KD`**, as the first nodes at its slots have them: what the
checker asks of the chain's next step (`checkChainStepAtReduction`). -/
def ChainAtKD (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) : Prop :=
  ∃ a u, ((nodesAt ctx s).head?).bind (·.conclusion? k) = some (.KD a) ∧
    ((nodesAt ctx t).head?).bind (·.premise? l) = some (.KD u)

/-- **The search withholds the next step of the chain** from conclusion `k` of `#s` to premise `l`
of `#t`: its receiving step's `Out` premise is solved, and the search reads the chain as waiting
at a message variable (`chainWaitsAt?`), or the chains toward its end took `chainDepthBound`
steps of deconstruction rules that are no destructor rules (`chainDepth`), or the checker refuses
the step, the first nodes at its slots not carrying `KD` at its positions (`ChainAtKD`). -/
def ChainWithheld (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) : Prop :=
  chainOut? ctx s = none ∧
    ((chainWaitsAt? registry ctx s k).isSome = true ∨ chainDepthBound ≤ chainDepth registry ctx t l ∨
      ¬ ChainAtKD ctx s k t l)

/-- A chain not unfolded is among the open chains. -/
theorem mem_openChains {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (hc : Constraint.chain s k t l ∈ ctx) (hu : chainUnfolded ctx s k t l = false) :
    (s, k, t, l) ∈ openChains ctx := by
  unfold openChains
  exact List.mem_filterMap.mpr ⟨_, hc, by simp [hu]⟩

/-- The chain goals are chases. -/
theorem mem_chaseMoves_of_mem_chainMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} (h : r ∈ chainMoves registry ctx) :
    r ∈ chaseMoves registry refs D ctx memo next := by
  unfold chaseMoves
  generalize kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize List.partition _ (formulaMoves ctx memo) = fe
  obtain ⟨late, early⟩ := fe
  dsimp only
  generalize List.partition (memo.derivedTarget ctx) _ = dg
  obtain ⟨d, g⟩ := dg
  dsimp only
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl h))))

/-- **An open chain whose receiving step's `Out` premise is open has its solution proposed**. -/
theorem solvePremise_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} (hopen : (s, k, t, l) ∈ openChains ctx)
    (hout : (chainOut? ctx s).isSome = true) : Reduction.solvePremise s 0 ∈ chainMoves registry ctx := by
  unfold chainMoves
  refine List.mem_filterMap.mpr ⟨(s, k, t, l), hopen, ?_⟩
  change (if (chainOut? ctx s).isSome then some (Reduction.solvePremise s 0)
    else if (chainWaitsAt? registry ctx s k).isSome || chainDepthBound ≤ chainDepth registry ctx t l
    then none else some (.chainStep s k t l)) = _
  simp [hout]

/-- **An open chain the search does not read as waiting, below the depth bound, has its next
step proposed**, once its receiving step's `Out` premise is solved. -/
theorem chainStep_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} (hopen : (s, k, t, l) ∈ openChains ctx)
    (hout : chainOut? ctx s = none) (hw : (chainWaitsAt? registry ctx s k).isSome = false)
    (hd : ¬ chainDepthBound ≤ chainDepth registry ctx t l) :
    Reduction.chainStep s k t l ∈ chainMoves registry ctx := by
  unfold chainMoves
  refine List.mem_filterMap.mpr ⟨(s, k, t, l), hopen, ?_⟩
  change (if (chainOut? ctx s).isSome then some (Reduction.solvePremise s 0)
    else if (chainWaitsAt? registry ctx s k).isSome || chainDepthBound ≤ chainDepth registry ctx t l
    then none else some (.chainStep s k t l)) = _
  simp [hout, hw, hd]

/-- No edge ends at an open position. -/
theorem edge_not_mem_of_openPosition {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {l : Nat} (h : openPosition? ctx F s = some l) (p : TimeMetaId) (k : Nat) :
    Constraint.edge p k s l ∉ ctx := by
  intro he
  unfold openPosition? at h
  obtain ⟨⟨t', l', P'⟩, hx, hl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hx
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp hl
  obtain ⟨⟨rfl, -⟩, hn⟩ := hp
  subst hl
  have hm : (classRep (slotClasses ctx) t'.val, l') ∈ edgeTargets ctx (slotClasses ctx) :=
    List.mem_filterMap.mpr ⟨_, he, rfl⟩
  rw [List.contains_iff_mem.mpr hm] at hn
  cases hn

/-- **The solution of an open `Out` premise of a chain's receiving step is accepted**: every case
adds an edge into it, which the context lacks. -/
theorem accept_solvePremise_out {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {P : GFactPattern Sig} (hP : chainOut? ctx s = some P) :
    ∃ m, acceptR registry refs D next ctx (readCtx ctx) (.solvePremise s 0) = some m := by
  unfold chainOut? at hP
  obtain ⟨n, hn, hP⟩ := Option.bind_eq_some_iff.mp hP
  split at hP
  · rename_i hirecv
    cases hpr : n.premise? 0 with
    | none => rw [hpr] at hP; cases hP
    | some P' =>
      rw [hpr] at hP
      dsimp only at hP
      split at hP
      · rename_i hpos
        have hout : ∃ o, n.premise? 0 = some (GFactPattern.Out o) :=
          ⟨_, by unfold Node.premise?; rw [hirecv]; rfl⟩
        obtain ⟨o, ho⟩ := hout
        refine acceptR_isSome (cases := solvePremiseBranches registry next ctx (.Out o) s 0) ?_ ?_
        · show checkSolvePremiseReduction registry next ctx s 0 = _
          simp [checkSolvePremiseReduction, hn, ho, DeconstructionFirst.kdArg?]
        · intro c hc
          unfold solvePremiseBranches at hc
          obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
          obtain ⟨⟨fp, k'⟩, -, hc⟩ := List.mem_filterMap.mp hc
          dsimp only at hc
          split at hc
          · cases hc
          · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
            refine progresses_cons rfl fun he => ?_
            exact edge_not_mem_of_openPosition (beq_iff_eq.mp hpos) _ _ (edge_mem_readCtx.mp he)
      · cases hP
  · cases hP

/-- **The next step of an open chain is accepted where its positions carry `KD`**: its end adds the
edge from its start to its end, which the context lacks, and every step of a deconstruction rule
adds the edge into the step and the chain from it, which the context does not both have. -/
theorem accept_chainStep {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (hc : Constraint.chain s k t l ∈ ctx) (hunf : chainUnfolded ctx s k t l = false)
    (hkd : ChainAtKD ctx s k t l) :
    ∃ m, acceptR registry refs D next ctx (readCtx ctx) (.chainStep s k t l) = some m := by
  obtain ⟨a, u, ha, hu⟩ := hkd
  unfold chainUnfolded at hunf
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hunf
  obtain ⟨hnoend, hnolink⟩ := hunf
  refine acceptR_isSome (cases := chainStepAtBranches registry next ctx s k t l a u) ?_ ?_
  · show checkChainStepAtReduction registry next ctx s k t l = _
    unfold checkChainStepAtReduction
    simp only [show ctx.contains (Constraint.chain s k t l) = true from
      List.contains_iff_mem.mpr hc, ↓reduceIte, ha, hu]
  · intro c hc'
    unfold chainStepAtBranches at hc'
    dsimp only at hc'
    rcases List.mem_append.mp hc' with h1 | h2
    · split at h1
      · rw [List.mem_singleton.mp h1]
        exact progresses_cons rfl fun he => by
          have h1 := List.contains_iff_mem.mpr (edge_mem_readCtx.mp he)
          rw [h1] at hnoend
          cases hnoend
      · cases h1
    · obtain ⟨lr, -, h2⟩ := List.mem_flatMap.mp h2
      split at h2
      · obtain ⟨⟨P, kd⟩, -, h2⟩ := List.mem_filterMap.mp h2
        dsimp only at h2
        split at h2
        · split at h2
          · cases h2
          · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp h2
            by_cases he : Constraint.edge s k ⟨next.slot⟩ kd ∈ ctx
            · refine progresses_of_mem (k := .chain ⟨next.slot⟩ 0 t l) (by simp) rfl fun hch => ?_
              have := hnolink _ he
              simp at this
              exact this (chain_mem_readCtx.mp hch)
            · exact progresses_cons rfl fun he' => he (edge_mem_readCtx.mp he')
        · cases h2
      · cases h2

/-- **An open chain has a move, unless the search withholds its next step**
(`ChainWithheld`): the solution of its receiving step's `Out` premise, or its next step, among
the chases (`chainMoves`), which the search accepts. -/
theorem acceptedMoves_ne_nil_of_openChainAt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {i : Nat}
    (hf : SolvedForm.leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.openChainAt s k t i)))))
    (hw : ¬ ChainWithheld registry l.ctx s k t i) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨cert, he⟩ := explainedFailure_of_leafFailure hf
  obtain ⟨hc, hns⟩ := chain_of_explainedFailure he
  have hraw := chain_mem_readCtx.mp hc
  have hunf : chainUnfolded l.ctx s k t i = false := by
    apply chainUnfolded_of_readCtx
    unfold SolvedForm.chainSettled at hns
    exact (Bool.or_eq_false_iff.mp hns).1
  have hopen := mem_openChains hraw hunf
  cases hout : chainOut? l.ctx s with
  | some P =>
      obtain ⟨m, hm⟩ := accept_solvePremise_out (registry := registry) (refs := refs) (D := D)
        (next := l.next) hout
      exact acceptedMoves_ne_nil_of_chase
        (mem_chaseMoves_of_mem_chainMoves (solvePremise_mem_chainMoves hopen (by simp [hout]))) hm
  | none =>
      simp only [ChainWithheld, hout, true_and, not_or, not_not] at hw
      obtain ⟨hwait, hdepth, hkd⟩ := hw
      obtain ⟨m, hm⟩ := accept_chainStep (registry := registry) (refs := refs) (D := D)
        (next := l.next) hraw hunf hkd
      exact acceptedMoves_ne_nil_of_chase (mem_chaseMoves_of_mem_chainMoves
        (chainStep_mem_chainMoves hopen hout (by simpa using hwait) hdepth)) hm

end AttackerMoves

end Tamalean.Core.Refutation.Search
