import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.Invariant.BindersOccur

/-!
# The opening of an existential whose opening may not progress

The solved check reports a formula of the leaf that the leaf has not opened (`openedIn`).  For a
conjunction, a disjunction, and an existential of a time point over atoms one of which is at the
bound slot (`opensWithProgress`), the search reads the formula as the check does and has its
opening (`FormulaMoves.acceptedMoves_ne_nil_of_unopened`).  This module proves the same for the
other existentials: an existential of a message, and an existential of a time point over another
body.  The search reads such a formula as opened where its path opened it (`Memo.opened`), and
the checker opens it by a substitution it asks to be capture-free.  Three facts close the gap.

* **The search does not rewrite the context in the scope** (`SearchReachable.noRewrite`).  The
  search substitutes a definition only under eager substitution, solves an equation in a group
  only over a carrier with a group, and rewrites a term into its normal form only after one of
  those (`Memo.rewritten`).  Every other generator proposes none of the three
  (`rewritesCtx_of_mem_rankedMoves`).  So every case of a move the search takes is the context
  with constraints in front (`AddsBinders`).
* **What the path opened stays opened** (`SearchReachable.opened`).  The opening of an
  existential adds its instance, and the context only grows.  So an existential that the path's
  bookkeeping records as opened has an instance in the leaf (`OpenedWitness`).
* **The binders occur in their bodies** (`Reached.bindersOccur`), on a seed and a source table
  whose binders occur.  A binder of the formula is then below the supply, so the checker's
  substitution is capture-free (`captureFree_of_lt`).  The bound variable occurs in the body, so
  the instance mentions the supply's next name, which the leaf lacks
  (`mem_termMetas_subst_of_free`, `mem_timeMetas_subst_of_free`), and the opening progresses.
  An instance the path added mentions the name the path opened it at, so the check reads the
  formula as opened there (`openedIn_of_witness`).

So a formula the leaf has not opened, whose opening may not progress, has its opening among the
search's moves (`acceptedMoves_ne_nil_of_unopened_msg`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-! ## The moves that rewrite the context -/

namespace OpeningMoves

open FormulaMoves (mem_of_mem_dedupFirstAux searchAccept searchAccept_fst)
open AttackerMoves (mem_of_mem_dedupFirst mem_of_mem_kuDiscipline mem_of_partition
  mem_of_mem_filterMap_searchAccept)

/-- Splits a hypothesis `h : (match … with …) = some r` down to its cases, and closes each:
`none = some r` is absurd, and `some r' = some r` names a reduction that does not rewrite the
context. -/
macro "nrw_cases " h:ident : tactic =>
  `(tactic| (repeat' (first
    | (cases $h:ident; done)
    | (cases $h:ident; ((repeat' split) <;> rfl))
    | (obtain ⟨-, $h:ident⟩ := $h:ident)
    | (simp only [Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at $h:ident)
    | ((try dsimp only at $h:ident); split at $h:ident))))

/-- A move of a `filterMap` whose function yields only moves that do not rewrite the context. -/
theorem nrw_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.rewritesCtx = false)
    (h : r ∈ l.filterMap f) : r.rewritesCtx = false := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

/-- No definition is substituted without eager substitution. -/
theorem substitutionMove?_eq_none {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    (h : D.eagerSubstitution = false) {ctx : Ctx Sig} {next : Supply} :
    substitutionMove? registry D ctx next = none := by
  simp [substitutionMove?, h]

/-- No term is rewritten into its normal form unless the last step rewrote the context. -/
theorem normalizationMove?_eq_none {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} (h : memo.rewritten = false) {next : Supply} :
    normalizationMove? registry ctx memo next = none := by
  simp [normalizationMove?, h]

/-- No equation is solved in a group over a carrier without one. -/
theorem groupSolveMove?_eq_none {registry : GRuleRegistry Sig}
    (h : registry.theory.groups = []) {ctx : Ctx Sig} {next : Supply} :
    groupSolveMove? registry ctx next = none := by
  simp [groupSolveMove?, groupEquationMoves, h]

/-- No variants without a table of variants. -/
theorem variantEquationMoves_eq_nil {registry : GRuleRegistry Sig}
    (h : registry.theory.variants = []) {ctx : Ctx Sig} {memo : Memo Sig} :
    variantEquationMoves registry ctx memo = [] := by
  simp [variantEquationMoves, h]

/-- No evaluation without a table of variants. -/
theorem evaluationMove?_eq_none {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    (h : registry.theory.variants = []) {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {next : Supply} :
    evaluationMove? registry refs ctx next = none := by
  simp [evaluationMove?, evaluationMoves, h]

theorem nrw_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.rewritesCtx = false := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
      · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · unfold chainUniqueMoves at h
    exact nrw_of_mem_filterMap (fun _ _ h => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl) h
  · unfold consumerCollideMoves at h
    split at h
    · cases h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨F, s⟩, -, hx⟩ := List.mem_filterMap.mp (mem_of_mem_dedupFirstAux hx)
      dsimp only at hx
      obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.mp hx
      obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem nrw_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.rewritesCtx = false := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)
  · unfold mergeLogMoves at h
    split at h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals rfl) h
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact nrw_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold orderLogMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    exact nrw_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · rcases List.mem_append.mp h with h | h <;> exact nrw_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals rfl) h

theorem nrw_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.rewritesCtx = false := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact nrw_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact nrw_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h

theorem nrw_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.rewritesCtx = false := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, _, h⟩ := findGuardMatch_eq_some _ _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals (try cases h)
  all_goals rfl

theorem nrw_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) : r.rewritesCtx = false := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact nrw_of_saturationMove? h1
  | none =>
      rw [h1] at h
      exact nrw_of_saturationMove? h

theorem nrw_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) : r.rewritesCtx = false := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem nrw_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.rewritesCtx = false := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem nrw_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.rewritesCtx = false := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem nrw_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) : r.rewritesCtx = false := by
  unfold chainMoves at h
  exact nrw_of_mem_filterMap (fun _ _ h => by nrw_cases h) h

theorem nrw_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : r.rewritesCtx = false := by
  unfold formulaMoves at h
  refine nrw_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  nrw_cases ho

theorem nrw_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.rewritesCtx = false := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled (readCtx ctx) A s (.solveAction s A) kdF tab =
      some r → r.rewritesCtx = false := by
    intro A s r h
    unfold originMove? at h
    nrw_cases h
  rcases List.mem_append.mp h with h | h
  · exact nrw_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact nrw_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem nrw_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : r.rewritesCtx = false := by
  unfold rewriteFactMoves at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  · exact nrw_of_mem_filterMap (fun _ _ h => by nrw_cases h) h

theorem nrw_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} :
    (premiseMove refs ctx F s).rewritesCtx = false := by
  unfold premiseMove
  split
  · rfl
  · split <;> rfl

theorem nrw_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded backstops) :
    r.rewritesCtx = false := by
  unfold producerMoves at h
  dsimp only at h
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
  exact nrw_premiseMove

theorem nrw_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : r.rewritesCtx = false := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.rewritesCtx = false :=
    fun _ hx => nrw_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins → x.rewritesCtx = false :=
    fun _ hx => nrw_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.rewritesCtx = false := by
    intro x hx
    have hx := (List.mem_filter.mp (mem_of_partition hdg hx)).1
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact nrw_of_mem_rewriteFactMoves hx
    · exact nrw_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact nrw_of_mem_falsumMoves h
  · exact nrw_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem nrw_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded backstops) :
    r.rewritesCtx = false := by
  unfold lastResortMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem nrw_of_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry refs ctx memo) :
    r.rewritesCtx = false := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by nrw_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by nrw_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by nrw_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact nrw_of_mem_filterMap (fun _ _ h => by nrw_cases h) h

theorem nrw_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops) :
    r.rewritesCtx = false := by
  unfold rawAttackerMoves at h
  refine nrw_of_mem_filterMap (fun ⟨F, s⟩ r h => ?_) h
  have hraw : ∀ F s r, rawAttackerMove? registry refs D ctx F s = some r →
      r.rewritesCtx = false := by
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
        · cases h; exact nrw_premiseMove
    · cases h
  have hlog : ∀ t s r, tableKuLog? registry D next ctx t s = some (some r) →
      r.rewritesCtx = false := by
    intro t s r h
    unfold tableKuLog? at h
    nrw_cases h
  have hsplit : ∀ t r, kuSplit? registry D ctx memo t = some r → r.rewritesCtx = false := by
    intro t r h
    unfold kuSplit? at h
    dsimp only at h
    repeat' split at h
    all_goals (try cases h)
    all_goals rfl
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
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact hsplit _ _ hk
          | none =>
              rw [hk] at h
              dsimp only at h
              cases ht : tableKuLog? registry D next ctx t s with
              | none => rw [ht] at h; cases h; exact hraw _ _ _ hr
              | some o =>
                  rw [ht] at h
                  cases o with
                  | none => cases h
                  | some r'' => cases h; exact hlog _ _ _ ht
      | _ => cases h; exact hraw _ _ _ hr

theorem nrw_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next accept) :
    m.1.rewritesCtx = false := by
  unfold backstopMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.rewritesCtx = false) →
      m ∈ rs.filterMap accept → m.1.rewritesCtx = false := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact nrw_of_saturationStep? hr
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · refine key _ (fun _ hr => ?_) h
              rcases AttackerMoves.mem_explainMoves hr with
                ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
              · rfl
              · exact nrw_premiseMove
              · rfl
              · rfl
            · refine key _ (fun _ hr => ?_) h
              obtain ⟨_, _, rfl⟩ := AttackerMoves.mem_actionMoves hr
              rfl
          · refine key _ (fun _ hr => ?_) h
            rcases AttackerMoves.mem_supplyMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · rfl
            · exact nrw_premiseMove
        · exact key _ (fun _ hr => nrw_of_mem_rawAttackerMoves hr) h
      · exact key _ (fun _ hr => nrw_of_mem_lastResortMoves hr) h
    · exact key _ (fun _ hr => nrw_of_mem_producerMoves (List.mem_filter.mp hr).1) h
  · exact key _ (fun _ hr => nrw_of_mem_chainMoves hr) h

theorem nrw_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next accept) :
    m.1.rewritesCtx = false := by
  unfold deferredMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.rewritesCtx = false) →
      m ∈ rs.filterMap accept → m.1.rewritesCtx = false := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · split at h
    · split at h
      · exact nrw_of_mem_backstopMoves ha h
      · exact key _ (fun _ hr => nrw_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => nrw_of_mem_lastResortMoves hr) h
  · exact key _ (fun _ hr => nrw_of_mem_producerMoves (List.mem_filter.mp hr).1) h

/-- **No move `rankedMoves` offers rewrites the context**, without eager substitution, over a
carrier without a group or a table of variants, after a step that did not rewrite it: the three
tiers that rewrite it offer nothing there, and every other generator proposes no such move. -/
theorem rewritesCtx_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = false)
    (hg : registry.theory.groups = []) (hv : registry.theory.variants = [])
    (hm : memo.rewritten = false) {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.rewritesCtx = false := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.rewritesCtx = false) →
      m ∈ rs.filterMap (searchAccept registry refs D next ctx) →
      m.1.rewritesCtx = false :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_searchAccept hm)
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [substitutionMove?_eq_none he] at hm'
    cases hm'
  split at h
  · rename_i m' hm'
    rw [normalizationMove?_eq_none hm] at hm'
    cases hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact nrw_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact nrw_of_mem_eagerMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact nrw_of_mem_eagerMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact nrw_of_mem_equationMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact nrw_of_mem_equationMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact nrw_of_saturationStep? hr
  have hchase := hacc (chaseMoves registry refs D ctx memo next)
    fun _ hr => nrw_of_mem_chaseMoves hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact hchase (List.mem_filter.mp h).1
    · exact hchase (List.mem_filter.mp h).1
  split at h
  · split at h
    · rename_i m' hm'
      rw [groupSolveMove?_eq_none hg] at hm'
      cases hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [evaluationMove?_eq_none hv] at hm'
        cases hm'
      split at h
      · split at h
        · split at h
          · exact nrw_of_mem_deferredMoves (fun _ _ h => searchAccept_fst h) h
          · exact hacc _ (fun _ hr => nrw_of_mem_rawAttackerMoves hr) h
        · exact hacc _ (fun _ hr => nrw_of_mem_completionMoves hr) h
      · exact hacc _ (fun _ hr => nrw_of_mem_lastResortMoves hr) h
    · exact hacc _ (fun _ hr => by rw [variantEquationMoves_eq_nil hv] at hr; cases hr) h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact hacc _ (fun _ hr => nrw_of_mem_splitEqMoves hr) h
      · exact hacc _ (fun _ hr => nrw_of_mem_splitAtomsMoves hr) h
    · exact hchase h

end OpeningMoves

/-! ## The step's bookkeeping -/

/-- **The step records whether its move rewrote the context.** -/
theorem Memo.step_rewritten (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (next : Supply) :
    (Memo.step registry refs ctx memo r next).rewritten = r.rewritesCtx := by
  cases r <;> (unfold Memo.step Memo.update; dsimp only; repeat' split) <;> rfl

/-- The opening of a formula records it as opened. -/
theorem Memo.opening_opened (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) (φ : NNFFormula Sig) (r : Reduction Sig) (b : Bool) :
    (memo.opening registry next ctx φ r b).opened = φ :: memo.opened := by
  unfold Memo.opening
  dsimp only
  split <;> rfl

/-- **The formulas a step records as opened**: those the path had opened, and the formula its
move opens, where the move does not rewrite the context. -/
theorem Memo.mem_opened_step {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} {next : Supply} (hr : r.rewritesCtx = false) {φ : NNFFormula Sig}
    (h : φ ∈ (Memo.step registry refs ctx memo r next).opened) :
    φ ∈ memo.opened ∨ r = .decomposeFormula φ ∨ r = .openExistsAction φ ∨
      r = .openExistsFormula φ ∨ r = .openExistsMsg φ := by
  have hopened : (Memo.step registry refs ctx memo r next).opened =
      (memo.updateBase registry next ctx r).opened := by
    cases r <;> (unfold Memo.step Memo.update; dsimp only; repeat' split) <;> rfl
  rw [hopened] at h
  have hcons : ∀ ψ, φ ∈ ψ :: memo.opened → φ ∈ memo.opened ∨ φ = ψ := fun ψ h =>
    (List.mem_cons.mp h).elim .inr .inl
  cases r with
  | decomposeFormula ψ =>
      rw [Memo.updateBase, Memo.opening_opened] at h
      rcases hcons ψ h with h | rfl
      · exact .inl h
      · exact .inr (.inl rfl)
  | openExistsAction ψ =>
      rw [Memo.updateBase, Memo.opening_opened] at h
      rcases hcons ψ h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inl rfl))
  | openExistsFormula ψ =>
      rw [Memo.updateBase, Memo.opening_opened] at h
      rcases hcons ψ h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inr (.inl rfl)))
  | openExistsMsg ψ =>
      rw [Memo.updateBase, Memo.opening_opened] at h
      rcases hcons ψ h with h | rfl
      · exact .inl h
      · exact .inr (.inr (.inr (.inr rfl)))
  | substitute _ _ | solveFor _ _ _ _ | normalize _ _ => cases hr
  | solvePremise t l =>
      simp only [Memo.updateBase] at h
      split at h <;> exact .inl h
  | _ => exact .inl h

/-! ## What the path opened stays opened -/

/-- **An instance of the existential `φ` is in `X`**: for `∃x. ψ`, the body with `x` renamed to
some metavariable, with its sort conditions, by a capture-free substitution; for `∃#i. ψ`, the
body's atoms, or the body with `#i` renamed to some slot by a capture-free renaming (as
`checkOpenExistsMsg` and `checkOpenExistsFormula` add them).  Nothing is an instance of `⊥`. -/
def OpenedWitness (X : Ctx Sig) : NNFFormula Sig → Prop
  | .ff => False
  | .exM s x body => ∃ k : TermMetaId,
      Constraint.formula (body.subst (openMsgSubst x k) id) ∈ X ∧
        (∀ c ∈ (sortConditions s k : Ctx Sig), c ∈ X) ∧ body.captureFree (openMsgSubst x k) id
  | .exT bound body =>
      match conjSignedAtoms body with
      | some atoms => ∃ p : TimeMetaId,
          ∀ sa ∈ atoms, Constraint.formula (.atom sa.1 (sa.2.renameSlot bound p)) ∈ X
      | none => ∃ p : TimeMetaId, Constraint.formula (body.subst (fun y => .metaVar y)
          fun j => if j = bound then p else j) ∈ X ∧
            body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j)
  | _ => True

/-- An instance stays one in a context with more constraints. -/
theorem OpenedWitness.mono {X Y : Ctx Sig} (hXY : ∀ c ∈ X, c ∈ Y) :
    ∀ {φ : NNFFormula Sig}, OpenedWitness X φ → OpenedWitness Y φ
  | .exM s x body, ⟨k, hk, hs, hcf⟩ => ⟨k, hXY _ hk, fun c hc => hXY c (hs c hc), hcf⟩
  | .exT bound body, h => by
      cases ha : conjSignedAtoms body with
      | some atoms =>
          simp only [OpenedWitness, ha] at h ⊢
          obtain ⟨p, hp⟩ := h
          exact ⟨p, fun sa hsa => hXY _ (hp sa hsa)⟩
      | none =>
          simp only [OpenedWitness, ha] at h ⊢
          obtain ⟨p, hp, hcf⟩ := h
          exact ⟨p, hXY _ hp, hcf⟩
  | .ff, h => h
  | .tt, h | .atom _ _, h | .and _ _, h | .or _ _, h | .allM _ _ _, h | .allT _ _, h => h

/-- **The expansion of a context is part of the expansion of the context with constraints in
front.** -/
theorem mem_readCtx_append {X ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
    c ∈ readCtx (X ++ ctx) := by
  by_cases hn : ctx.any Constraint.isNode = true
  · have hn' : (X ++ ctx).any Constraint.isNode = true := by simp [List.any_append, hn]
    simp only [readCtx] at hc ⊢
    rw [Ctx.expand_eq_flatMap hn] at hc
    rw [Ctx.expand_eq_flatMap hn', List.flatMap_append]
    exact List.mem_append_right _ hc
  · have he : ctx.expand = ctx := by unfold Ctx.expand; simp [hn]
    simp only [readCtx] at hc ⊢
    rw [he] at hc
    have hcn : c.isNode = false := by
      cases h : c.isNode
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨c, hc, h⟩) hn
    exact Ctx.mem_expand_of_mem (List.mem_append_right _ hc) hcn

/-- A constraint the case puts in front of the context, other than a node, is in the case's
expansion. -/
theorem mem_readCtx_front {X ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ X)
    (hn : c.isNode = false) : c ∈ readCtx (X ++ ctx) :=
  Ctx.mem_expand_of_mem (List.mem_append_left _ hc) hn

/-- The sort conditions of an opened variable are no nodes. -/
theorem isNode_of_mem_sortConditions {s : VarSort} {k : TermMetaId} {c : Constraint Sig}
    (hc : c ∈ (sortConditions s k : Ctx Sig)) : c.isNode = false := by
  unfold sortConditions at hc
  split at hc <;> simp only [List.mem_singleton, List.not_mem_nil] at hc
  all_goals (subst hc; rfl)

/-- **The opening of an existential adds an instance of it** (`OpenedWitness`), in every case
of the checker's reduction. -/
theorem openedWitness_of_case {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {φ : NNFFormula Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {c : Supply × Ctx Sig} (hr : r = .openExistsMsg φ ∨ r = .openExistsFormula φ)
    (h : checkReductionFromR registry refs D next ctx r = some cases) (hc : c ∈ cases) :
    OpenedWitness (readCtx c.2) φ := by
  rcases hr with rfl | rfl
  · have h' : checkOpenExistsMsg next ctx φ = some cases := by
      simpa [checkReductionFromR, checkReductionFrom] using h
    unfold checkOpenExistsMsg at h'
    split at h'
    · split at h'
      · rename_i s x body
        dsimp only at h'
        split at h'
        · rename_i hcf
          cases h'
          rw [List.mem_singleton.mp hc]
          exact ⟨⟨next.term⟩, mem_readCtx_front List.mem_cons_self rfl, fun d hd =>
            mem_readCtx_front (List.mem_cons_of_mem _ hd) (isNode_of_mem_sortConditions hd), hcf⟩
        · cases h'
      · cases h'
    · cases h'
  · have h' : checkOpenExistsFormula next ctx φ = some cases := by
      simpa [checkReductionFromR, checkReductionFrom] using h
    unfold checkOpenExistsFormula at h'
    split at h'
    · split at h'
      · rename_i bound body _
        cases ha : conjSignedAtoms body with
        | some atoms =>
            rw [ha] at h'
            cases h'
            rw [List.mem_singleton.mp hc]
            simp only [OpenedWitness, ha]
            exact ⟨⟨next.slot⟩, fun sa hsa =>
              mem_readCtx_front (List.mem_map_of_mem hsa) rfl⟩
        | none =>
            rw [ha] at h'
            unfold openExistsGeneral at h'
            dsimp only at h'
            split at h'
            · rename_i hcf
              cases h'
              rw [List.mem_singleton.mp hc]
              simp only [OpenedWitness, ha]
              exact ⟨⟨next.slot⟩, mem_readCtx_front List.mem_cons_self rfl, hcf⟩
            · cases h'
      · cases h'
    · cases h'

/-- A formula the checker decomposes is a conjunction or a disjunction, whose opening
progresses. -/
theorem opensWithProgress_of_decompose {next : Supply} {ctx : Ctx Sig} {φ : NNFFormula Sig}
    {cases : List (Supply × Ctx Sig)} (h : checkDecomposeFormula next ctx φ = some cases) :
    opensWithProgress φ = true := by
  unfold checkDecomposeFormula at h
  split at h
  · split at h <;> first | rfl | cases h
  · cases h

/-- A formula the checker opens as an action at a new slot is `∃#i. A@#i`, whose opening
progresses. -/
theorem opensWithProgress_of_openExistsAction {next : Supply} {ctx : Ctx Sig}
    {φ : NNFFormula Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkOpenExistsAction next ctx φ = some cases) : opensWithProgress φ = true := by
  unfold checkOpenExistsAction at h
  split at h
  · split at h
    · rename_i bound A bodySlot
      split at h
      · rename_i hb
        subst hb
        simp [opensWithProgress, conjSignedAtoms, NNFFormula.timeMetas, NNFFormula.toTrace,
          FormulaAtom.toTrace, TraceFormula.timeMetas]
      · cases h
    · cases h
  · cases h

/-- **What a search path opened is opened at its leaf, and the path rewrote nothing**, without
eager substitution, over a carrier without a group or a table of variants, where every context
the checker reaches has its binders occurring and the source table's leaves have.  The search
takes no move that rewrites the context (`rewritesCtx_of_mem_rankedMoves`), so every case of its
moves is the context with constraints in front (`checkReductionFromR_adds`), and an instance
stays; the opening of an existential adds one (`openedWitness_of_case`); and a conjunction, a
disjunction and `∃#i. A@#i`, the other formulas a step records as opened, open with progress. -/
theorem SearchReachable.opened {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (he : D.eagerSubstitution = false) (hg : registry.theory.groups = [])
    (hv : registry.theory.variants = []) (ht : TableBinders D.table)
    (hb : ∀ ctx, Reached registry refs D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) :
    l.memo.rewritten = false ∧ ∀ φ ∈ l.memo.opened, opensWithProgress φ = false →
      OpenedWitness (readCtx l.ctx) φ := by
  induction hl with
  | root => exact ⟨rfl, fun _ h => nomatch h⟩
  | @step l r cases k c hl' _ hhead hk ih =>
      obtain ⟨hrw, hop⟩ := ih
      have hm := List.mem_of_head? hhead
      have hnrw : r.rewritesCtx = false :=
        OpeningMoves.rewritesCtx_of_mem_rankedMoves he hg hv hrw (m := (r, cases))
          (by rw [← AttackerMoves.acceptedMoves_eq_rankedMoves]; exact hm)
      have hpr := mem_acceptedMoves_pruned hm
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
      have hc : c ∈ cs := (List.mem_filter.mp (List.mem_of_getElem? hk)).1
      obtain ⟨X, hX, -⟩ :=
        checkReductionFromR_adds registry hv refs D ht (hb _ (hl'.reached hsn hso))
        hnrw hcs c hc
      refine ⟨?_, fun φ hφ hp => ?_⟩
      · show (Memo.step registry refs l.ctx l.memo r l.next).rewritten = false
        rw [Memo.step_rewritten]; exact hnrw
      dsimp only
      rcases Memo.mem_opened_step hnrw hφ with hφ | rfl | rfl | rfl | rfl
      · rw [hX]
        exact (hop φ hφ hp).mono fun _ h => mem_readCtx_append h
      · have h' : checkDecomposeFormula l.next l.ctx φ = some cs := by
          simpa [checkReductionFromR, checkReductionFrom] using hcs
        rw [opensWithProgress_of_decompose h'] at hp; cases hp
      · have h' : checkOpenExistsAction l.next l.ctx φ = some cs := by
          simpa [checkReductionFromR, checkReductionFrom] using hcs
        rw [opensWithProgress_of_openExistsAction h'] at hp; cases hp
      · exact openedWitness_of_case (.inr rfl) hcs hc
      · exact openedWitness_of_case (.inl rfl) hcs hc

/-! ## Binders below the supply: a capture-free opening that progresses -/

/-- A free metavariable of a formula is one of its metavariables. -/
theorem mem_termMetas_of_mem_free : ∀ (φ : NNFFormula Sig) {x : TermMetaId},
    x ∈ φ.freeTermMetas → x ∈ φ.termMetas
  | .tt, _, h | .ff, _, h => by simp [NNFFormula.freeTermMetas] at h
  | .atom b a, _, h => by
      cases b <;> simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.freeTermMetas] using h
  | .and l r, _, h | .or l r, _, h => by
      simp only [NNFFormula.freeTermMetas, List.mem_append] at h
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append]
      exact h.imp (mem_termMetas_of_mem_free l) (mem_termMetas_of_mem_free r)
  | .allM _ _ b, _, h | .exM _ _ b, _, h => by
      simp only [NNFFormula.freeTermMetas, List.mem_filter] at h
      exact mem_termMetas_of_mem_free b h.1
  | .allT _ b, _, h | .exT _ b, _, h => mem_termMetas_of_mem_free b h

/-- A free slot of a formula is one of its slots. -/
theorem mem_timeMetas_of_mem_free : ∀ (φ : NNFFormula Sig) {i : TimeMetaId},
    i ∈ φ.freeTimeMetas → i ∈ φ.timeMetas
  | .tt, _, h | .ff, _, h => by simp [NNFFormula.freeTimeMetas] at h
  | .atom b a, _, h => by
      cases b <;> simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.freeTimeMetas] using h
  | .and l r, _, h | .or l r, _, h => by
      simp only [NNFFormula.freeTimeMetas, List.mem_append] at h
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        List.mem_append]
      exact h.imp (mem_timeMetas_of_mem_free l) (mem_timeMetas_of_mem_free r)
  | .allM _ _ b, _, h | .exM _ _ b, _, h => mem_timeMetas_of_mem_free b h
  | .allT _ b, _, h | .exT _ b, _, h => by
      simp only [NNFFormula.freeTimeMetas, List.mem_filter] at h
      exact mem_timeMetas_of_mem_free b h.1

/-- **A substitution that brings in no binder of a formula is capture-free**, where the binders
occur in their bodies: a binder of the formula is one of its metavariables or slots, below `k`
and `p`, and the substitution maps each variable to itself or to names from `k` on, each slot
to itself or to a slot from `p` on. -/
theorem captureFree_of_lt : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {k p : Nat}, φ.bindersOccur = true →
    (∀ z ∈ φ.termMetas, z.val < k) → (∀ i ∈ φ.timeMetas, i.val < p) →
    (∀ y, ∀ z ∈ (σ y).metas, z = y ∨ k ≤ z.val) → (∀ j, ρ j = j ∨ p ≤ (ρ j).val) →
    φ.captureFree σ ρ = true
  | .tt, _, _, _, _, _, _, _, _, _ | .ff, _, _, _, _, _, _, _, _, _
  | .atom _ _, _, _, _, _, _, _, _, _, _ => rfl
  | .and l r, σ, ρ, k, p, hb, hk, hp, hσ, hρ | .or l r, σ, ρ, k, p, hb, hk, hp, hσ, hρ => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hb
      have hk' : ∀ z, z ∈ l.termMetas ∨ z ∈ r.termMetas → z.val < k := fun z hz =>
        hk z (by simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]
          using hz)
      have hp' : ∀ i, i ∈ l.timeMetas ∨ i ∈ r.timeMetas → i.val < p := fun i hi =>
        hp i (by simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas]
          using hi)
      simp only [NNFFormula.captureFree, Bool.and_eq_true]
      exact ⟨captureFree_of_lt l hb.1 (fun z hz => hk' z (.inl hz)) (fun i hi => hp' i (.inl hi))
          hσ hρ,
        captureFree_of_lt r hb.2 (fun z hz => hk' z (.inr hz)) (fun i hi => hp' i (.inr hi))
          hσ hρ⟩
  | .allM s z b, σ, ρ, k, p, hb, hk, hp, hσ, hρ | .exM s z b, σ, ρ, k, p, hb, hk, hp, hσ, hρ => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      have hz : z.val < k := hk z (mem_termMetas_of_mem_free b hb.1)
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨fun y _ => ?_, captureFree_of_lt b hb.2 hk hp (fun y m hm => ?_) hρ⟩
      · by_cases hyz : y = z
        · exact .inl hyz
        · right
          cases hmem : (σ y).metas.contains z
          · rfl
          · rcases hσ y z (List.contains_iff_mem.mp hmem) with h | h
            · exact absurd h.symm hyz
            · exact absurd hz (Nat.not_lt.mpr h)
      · simp only [shadowT] at hm
        split at hm
        · rename_i hyz
          simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
          exact .inl (hm.trans hyz.symm)
        · exact hσ y m hm
  | .allT i b, σ, ρ, k, p, hb, hk, hp, hσ, hρ | .exT i b, σ, ρ, k, p, hb, hk, hp, hσ, hρ => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      have hi : i.val < p := hp i (mem_timeMetas_of_mem_free b hb.1)
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
      refine ⟨fun j _ => ?_, captureFree_of_lt b hb.2 hk hp hσ (fun j => ?_)⟩
      · by_cases hji : j = i
        · exact .inl hji
        · right
          intro hρj
          rcases hρ j with h | h
          · exact hji (h.symm.trans hρj)
          · rw [hρj] at h
            exact absurd hi (Nat.not_lt.mpr h)
      · simp only [shadowI]
        split
        · rename_i hji; exact .inl hji.symm
        · exact hρ j

/-- A metavariable a substitution puts for a free variable of a pattern is one of the
instance's. -/
theorem GActionPattern.mem_metas_subst_of_mem (σ : TermMetaId → Sig.GTermPattern)
    {x m : TermMetaId} (hm : m ∈ (σ x).metas) (A : GActionPattern Sig) (hx : x ∈ A.metas) :
    m ∈ (A.subst σ).metas := by
  cases A with
  | Fresh t | K t | KU t => exact GTermPattern.mem_metas_subst_of_mem σ hm t hx
  | ProtoAction s args =>
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, GTermPattern.mem_metas_subst_of_mem σ hm a hxa⟩

/-- **A metavariable a substitution puts for a free variable of a formula is one of the
instance's.** -/
theorem mem_termMetas_subst_of_free : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {x m : TermMetaId}, x ∈ φ.freeTermMetas →
    m ∈ (σ x).metas → m ∈ (φ.subst σ ρ).termMetas
  | .tt, _, _, _, _, h, _ | .ff, _, _, _, _, h, _ => by simp [NNFFormula.freeTermMetas] at h
  | .atom b a, σ, ρ, x, m, hx, hm => by
      have key : m ∈ (a.subst σ ρ).toTrace.termMetas := by
        cases a with
        | action A i =>
            simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace,
              TraceFormula.termMetas] at hx
            simpa [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas] using
              GActionPattern.mem_metas_subst_of_mem σ hm A hx
        | mEq l r =>
            simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas,
              List.mem_append] at hx
            simp only [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas,
              List.mem_append]
            exact hx.imp (GTermPattern.mem_metas_subst_of_mem σ hm l)
              (GTermPattern.mem_metas_subst_of_mem σ hm r)
        | tLt _ _ | tEq _ _ =>
            simp [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] at hx
      cases b <;> simpa [NNFFormula.subst, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using key
  | .and l r, σ, ρ, x, m, hx, hm | .or l r, σ, ρ, x, m, hx, hm => by
      simp only [NNFFormula.freeTermMetas, List.mem_append] at hx
      simp only [NNFFormula.subst, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas, List.mem_append]
      exact hx.imp (fun h => mem_termMetas_subst_of_free l h hm)
        (fun h => mem_termMetas_subst_of_free r h hm)
  | .allM s y b, σ, ρ, x, m, hx, hm | .exM s y b, σ, ρ, x, m, hx, hm => by
      simp only [NNFFormula.freeTermMetas, List.mem_filter, decide_eq_true_eq] at hx
      have hm' : m ∈ (shadowT σ y x).metas := by simp only [shadowT, hx.2, ↓reduceIte]; exact hm
      exact mem_termMetas_subst_of_free b hx.1 hm'
  | .allT i b, σ, ρ, x, m, hx, hm | .exT i b, σ, ρ, x, m, hx, hm =>
      mem_termMetas_subst_of_free b hx hm

/-- **The slot a substitution puts for a free slot of a formula is one of the instance's.** -/
theorem mem_timeMetas_subst_of_free : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {i : TimeMetaId}, i ∈ φ.freeTimeMetas →
    ρ i ∈ (φ.subst σ ρ).timeMetas
  | .tt, _, _, _, h | .ff, _, _, _, h => by simp [NNFFormula.freeTimeMetas] at h
  | .atom b a, σ, ρ, i, hi => by
      have key : ρ i ∈ (a.subst σ ρ).toTrace.timeMetas := by
        cases a <;> simp only [NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
            TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
          simp only [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.timeMetas,
            List.mem_cons, List.not_mem_nil, or_false]
        all_goals first
          | (subst hi; simp)
          | (rcases hi with rfl | rfl <;> simp)
      cases b <;> simpa [NNFFormula.subst, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] using key
  | .and l r, σ, ρ, i, hi | .or l r, σ, ρ, i, hi => by
      simp only [NNFFormula.freeTimeMetas, List.mem_append] at hi
      simp only [NNFFormula.subst, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas, List.mem_append]
      exact hi.imp (fun h => mem_timeMetas_subst_of_free l h)
        (fun h => mem_timeMetas_subst_of_free r h)
  | .allM s y b, σ, ρ, i, hi | .exM s y b, σ, ρ, i, hi => mem_timeMetas_subst_of_free b hi
  | .allT j b, σ, ρ, i, hi | .exT j b, σ, ρ, i, hi => by
      simp only [NNFFormula.freeTimeMetas, List.mem_filter, decide_eq_true_eq] at hi
      have h := mem_timeMetas_subst_of_free b (σ := σ) (ρ := shadowI ρ j) hi.1
      simp only [shadowI, hi.2, ↓reduceIte] at h
      exact h

/-- **A time existential whose bound slot occurs in a body of atoms opens with progress**: one
of the atoms mentions the bound slot. -/
theorem any_timeMetas_of_conjSignedAtoms : ∀ (body : NNFFormula Sig)
    {atoms : List (Bool × FormulaAtom Sig)} {i : TimeMetaId},
    conjSignedAtoms body = some atoms → i ∈ body.freeTimeMetas →
    (atoms.any fun sa => (NNFFormula.atom sa.1 sa.2).timeMetas.contains i) = true
  | .atom b a, atoms, i, h, hi => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      refine List.any_eq_true.mpr ⟨(b, a), List.mem_singleton_self _, ?_⟩
      refine List.contains_iff_mem.mpr ?_
      cases b <;> simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.freeTimeMetas] using hi
  | .and l r, atoms, i, h, hi => by
      simp only [conjSignedAtoms] at h
      cases hl : conjSignedAtoms l <;> cases hr : conjSignedAtoms r <;> rw [hl, hr] at h <;>
        try cases h
      rename_i ls rs
      simp only [NNFFormula.freeTimeMetas, List.mem_append] at hi
      simp only [List.any_append, Bool.or_eq_true]
      exact hi.imp (any_timeMetas_of_conjSignedAtoms l hl) (any_timeMetas_of_conjSignedAtoms r hr)
  | .tt, _, _, h, _ | .ff, _, _, h, _ | .or _ _, _, _, h, _ | .allM _ _ _, _, _, h, _
  | .exM _ _ _, _, _, h, _ | .allT _ _, _, _, h, _ | .exT _ _, _, _, h, _ => by
      simp [conjSignedAtoms] at h

/-- **An existential with an instance in the context is opened as the check reads it**, where
its binders occur and its opening may not progress: the instance mentions the name it was
opened at, a metavariable below the context's ceiling or a slot of the context. -/
theorem openedIn_of_witness {X : Ctx Sig} {φ : NNFFormula Sig} (hb : φ.bindersOccur = true)
    (hp : opensWithProgress φ = false) (hw : OpenedWitness X φ) :
    openedIn X (X.flatMap Constraint.timeMetas).eraseDups φ = true := by
  cases φ with
  | ff => exact hw.elim
  | and _ _ | or _ _ => simp [opensWithProgress] at hp
  | tt | atom _ _ | allM _ _ _ | allT _ _ => rfl
  | exM s x body =>
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      obtain ⟨k, hk, hs, hcf⟩ := hw
      have hkm : k ∈ (body.subst (openMsgSubst x k) id).termMetas :=
        mem_termMetas_subst_of_free body hb.1 (by simp [openMsgSubst])
      have hlt : k.val < ctxTermCeil X := le_ctxTermCeil_of_mem hk hkm
      simp only [openedIn, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.contains_iff_mem, List.all_eq_true]
      exact ⟨k.val, hlt, ⟨hk, hs⟩, hcf⟩
  | exT bound body =>
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      cases ha : conjSignedAtoms body with
      | some atoms =>
          simp only [opensWithProgress, ha] at hp
          rw [any_timeMetas_of_conjSignedAtoms body ha hb.1] at hp
          cases hp
      | none =>
          simp only [OpenedWitness, ha] at hw
          obtain ⟨p, hpm, hcf⟩ := hw
          have hpt : p ∈ (body.subst (fun y => .metaVar y)
              (fun j => if j = bound then p else j)).timeMetas := by
            have := mem_timeMetas_subst_of_free body (σ := fun y => .metaVar y)
              (ρ := fun j => if j = bound then p else j) hb.1
            simpa using this
          simp only [openedIn, ha, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true]
          exact ⟨p, List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, hpm, hpt⟩), hpm, hcf⟩

/-! ## The opening is a move -/

/-- **A formula of the leaf that the leaf has not opened, whose opening may not progress, has a
move**: its opening, an existential of a message or of a time point over another body.

* The path has not opened it: what the path opened has an instance at the leaf
  (`SearchReachable.opened`), which the check reads as opened (`openedIn_of_witness`).  So the
  search proposes the opening (`formulaMove?`), among the chases.
* The checker accepts it: the formula's binders occur in their bodies (`Reached.bindersOccur`),
  so they are below the supply, and the substitution is capture-free (`captureFree_of_lt`).
* Its case progresses: the bound variable occurs in the body, so the instance mentions the
  supply's next name, which the leaf lacks.

The scope gives the conditions: no eager substitution, a carrier without a group or a table of
variants, and binders that occur in the contexts the checker reaches. -/
theorem acceptedMoves_ne_nil_of_not_openedIn_msg {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (he : D.eagerSubstitution = false) (hg : registry.theory.groups = [])
    (hv : registry.theory.variants = []) (ht : TableBinders D.table)
    (hb : ∀ ctx, Reached registry refs D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    (hl : SearchReachable registry refs D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ =
      false)
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  have hbounds : l.next.Bounds l.ctx := hl.bounds
  have hin : Constraint.formula φ ∈ l.ctx := by
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨s, t, rfl⟩
    · exact h
    · simp [openedIn] at hop
  have hφb : φ.bindersOccur = true := hb _ (hl.reached hsn hso) _ hin
  -- the path has not opened it: what it opened, the leaf has
  have hnot : l.memo.opened.contains φ = false := by
    cases hc : l.memo.opened.contains φ
    · rfl
    · exfalso
      have hw := (hl.opened he hg hv ht hb hsn hso).2 φ (List.contains_iff_mem.mp hc) hp
      rw [openedIn_of_witness hφb hp hw] at hop
      cases hop
  have hnot' : φ ∉ l.memo.opened := by simpa using hnot
  -- the opening, the chase it is, and that the search accepts it
  suffices ∃ r, formulaMove? (readCtx l.ctx) l.memo φ = some (some r) ∧
      (∀ s A, r ≠ .solveAction s A) ∧ r.dataConstructorOnly = true ∧
      (FormulaMoves.searchAccept registry refs D l.next l.ctx r).isSome = true by
    obtain ⟨r, hr, -, hd, ha⟩ := this
    exact FormulaMoves.acceptedMoves_ne_nil_of_chase
      (FormulaMoves.mem_chaseMoves_of_mem_formulaMoves (FormulaMoves.mem_formulaMoves hmem hr))
      hd ha
  have hlt : ∀ z ∈ φ.termMetas, z.val < l.next.term := fun z hz =>
    hbounds.term_lt hin hz
  have hslt : ∀ i ∈ φ.timeMetas, i.val < l.next.slot := fun i hi =>
    hbounds.slot_lt hin hi
  cases φ with
  | ff => exact absurd rfl hff
  | and _ _ | or _ _ => simp [opensWithProgress] at hp
  | tt | atom _ _ | allM _ _ _ | allT _ _ => simp [openedIn] at hop
  | exM s x body =>
      have hbody := hφb
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hbody
      have hcf : body.captureFree (openMsgSubst x ⟨l.next.term⟩) id = true :=
        captureFree_of_lt body (k := l.next.term) (p := l.next.slot) hbody.2 hlt hslt
          (fun y z hz => by
            simp only [openMsgSubst] at hz
            split at hz <;> simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz <;>
              subst hz
            · exact .inr (Nat.le_refl _)
            · exact .inl rfl)
          (fun j => .inl rfl)
      refine ⟨.openExistsMsg (.exM s x body), by simp [formulaMove?, hnot'], fun _ _ => nofun, rfl,
        ?_⟩
      have hc : checkReductionFrom registry refs l.next l.ctx (.openExistsMsg (.exM s x body)) =
          some [l.next.case (.formula (body.subst (openMsgSubst x ⟨l.next.term⟩) id) ::
            sortConditions s ⟨l.next.term⟩) l.ctx] := by
        simp [checkReductionFrom, checkOpenExistsMsg, hin, hcf]
      refine FormulaMoves.searchAccept_of_progress (r := .openExistsMsg (.exM s x body))
        (fun _ _ => nofun) hc fun c hc' => ?_
      rw [List.mem_singleton.mp hc']
      refine FormulaMoves.progresses_case List.mem_cons_self rfl fun hm => ?_
      have hk : (⟨l.next.term⟩ : TermMetaId) ∈
          (body.subst (openMsgSubst x ⟨l.next.term⟩) id).termMetas :=
        mem_termMetas_subst_of_free body hbody.1 (by simp [openMsgSubst])
      exact Nat.lt_irrefl _ (hbounds.term_lt_expand hm hk)
  | exT bound body =>
      have hbody := hφb
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hbody
      have ha : conjSignedAtoms body = none := by
        cases ha : conjSignedAtoms body with
        | none => rfl
        | some atoms =>
            simp only [opensWithProgress, ha] at hp
            rw [any_timeMetas_of_conjSignedAtoms body ha hbody.1] at hp
            cases hp
      have hcf : body.captureFree (fun y => .metaVar y)
          (fun j => if j = bound then ⟨l.next.slot⟩ else j) = true :=
        captureFree_of_lt body (k := l.next.term) (p := l.next.slot) hbody.2 hlt hslt
          (fun y z hz => by simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz
                            exact .inl hz)
          (fun j => by
            split
            · exact .inr (Nat.le_refl _)
            · exact .inl rfl)
      refine ⟨.openExistsFormula (.exT bound body), ?_, fun _ _ => nofun, rfl, ?_⟩
      · cases body
        case atom b a => simp [conjSignedAtoms] at ha
        all_goals simp [formulaMove?, hnot']
      · have hc : checkReductionFrom registry refs l.next l.ctx
            (.openExistsFormula (.exT bound body)) =
            some [l.next.case [.formula (body.subst (fun y => .metaVar y)
              (fun j => if j = bound then ⟨l.next.slot⟩ else j))] l.ctx] := by
          simp [checkReductionFrom, checkOpenExistsFormula, hin, ha, openExistsGeneral, hcf]
        refine FormulaMoves.searchAccept_of_progress (r := .openExistsFormula (.exT bound body))
          (fun _ _ => nofun) hc fun c hc' => ?_
        rw [List.mem_singleton.mp hc']
        refine FormulaMoves.progresses_case (List.mem_singleton_self _) rfl
          (FormulaMoves.not_mem_readCtx_of_slot hbounds ?_)
        have := mem_timeMetas_subst_of_free body (σ := fun y => .metaVar y)
          (ρ := fun j => if j = bound then ⟨l.next.slot⟩ else j) hbody.1
        simpa [Constraint.timeMetas] using this


/-- **A formula not opened, whose opening may not progress, has a move**: the check reports it at
a formula of the leaf that the leaf has not opened (`FormulaMoves.formulaFailure_unopened`),
whose opening is a move (`acceptedMoves_ne_nil_of_not_openedIn_msg`). -/
theorem acceptedMoves_ne_nil_of_unopened_msg {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (he : D.eagerSubstitution = false) (hg : registry.theory.groups = [])
    (hv : registry.theory.variants = []) (ht : TableBinders D.table)
    (hb : ∀ ctx, Reached registry refs D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    (hl : SearchReachable registry refs D ctx₀ l)
    (hf : leafFailure registry refs D lemmas l = .ok (some (.goal (.formula (.unopened φ)))))
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨hmem, hop⟩ :=
    FormulaMoves.formulaFailure_unopened (leafFailure_eq_formula hf)
  exact acceptedMoves_ne_nil_of_not_openedIn_msg he hg hv ht hb hsn hso hl hmem hop hff hp

/-- **A leaf with a formula it has not opened has a move**, the formula's opening: the instance
of `⊥` (`FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum`), the opening of a formula whose
opening progresses (`FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn`), or the opening of
another existential (`acceptedMoves_ne_nil_of_not_openedIn_msg`).  Every formula of the leaf
counts, a seeded lemma too, whatever condition of the check the leaf fails first. -/
theorem acceptedMoves_ne_nil_of_not_openedIn_any {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (he : D.eagerSubstitution = false) (hg : registry.theory.groups = [])
    (hv : registry.theory.variants = []) (ht : TableBinders D.table)
    (hb : ∀ ctx, Reached registry refs D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry refs D ctx₀) (hso : SearchNamesOnly registry refs D ctx₀)
    (hl : SearchReachable registry refs D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ =
      false) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  by_cases hff : φ = .ff
  · subst hff
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨_, _, h⟩
    · exact FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum h
    · cases h
  · cases hp : opensWithProgress φ
    · exact acceptedMoves_ne_nil_of_not_openedIn_msg he hg hv ht hb hsn hso hl hmem hop hff hp
    · exact FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn hl.bounds hmem hop hp

end Tamalean.Core.Refutation.Search
