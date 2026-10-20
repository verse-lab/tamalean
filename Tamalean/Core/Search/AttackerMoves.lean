import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.GoalReader

/-!
# Moves at a leaf whose goals are open: chains, chases of facts

The statement of progress (`SearchReachable.move_of_unsolved`, `Completeness.lean`) needs, for
each way a leaf fails the solved check, that `acceptedMoves` offers a move there.  This module
gives that for the failures that a chain or a chase of a fact answers, where the search does not
withhold the move, and names what withholds it.

**The search's tiers.**  `acceptedMoves` keeps the moves of `rankedMoves` whose data apply no
destructor, and every generator proposes only such moves (the saturation and the rewriting of a
term test it, the others supply no data of their own): so the two are one list
(`acceptedMoves_eq_rankedMoves`).  `rankedMoves` returns the first tier that offers a move, each
tier before the chases offering one alone; so where it offers none, no tier offers one
(`tiers_eq_nil`), and a move that a tier proposes and the search accepts
(`FormulaMoves.searchAccept`: the checker's cases, pruned, with progress, or none left) is a move
(`acceptedMoves_ne_nil_of_chase`, and lemmas for the last-resort chases, the moves for a leaf that
is not yet a trace, the raw attacker moves, the deferred chases, and the last tier, which takes the
moves that the loop backstops deferred: `acceptedMoves_ne_nil_of_backstop`,
`…_of_backstopInstance`).  `FormulaMoves.lean` proves that the tiers before the chases propose
such data, and proves the acceptance.

**A case progresses** when it adds a constraint at a slot from the supply on, which a supply that
bounds the context is above (`progresses_of_fresh`): the chase of a fact by the rules adds the
producing step's order before the query, a case of a source a fact or a step at a new slot, where
it adds more than equations (`SourcesAddSlots`), and the solution of an open position its
provider's edge or a chain from a new step (`accept_producer`, `accept_producerAt`,
`accept_solvePremise`).

**An open chain** (`acceptedMoves_ne_nil_of_openChainAt`) the search does not read as waiting:
the solution of its receiving step's `Out` premise, or its next step, which the last tier takes
past `chainDepthBound`.  The checker accepts the step where the first nodes at the chain's slots
carry `KD` at its positions (`ChainAtKD`), which every chain of an open leaf has (from the
invariant's `ChainsAtKD`).  The search reads a chain as waiting as the check reads it as settled
(`chainWaitsAt?_eq_none`, in `ProgressMoves.lean`).

**An occurrence no step supplies** (`acceptedMoves_ne_nil_of_unsupplied`): the search's last tier
proposes a move for every goal of the reader that no step supplies an occurrence
(`supplyMoves`), whatever the path's bookkeeping says: the solution of the occurrence's premise
position, for a fact the search solves by position, or else the chase of the occurrence.  The
earlier tiers take the moves for the goals that the bookkeeping does not defer.  A premise
position belongs to the first node at its slot, at a leaf that the leaf test leaves open, because
one rule is recorded at a slot (`headPosition_of_leafCloses`).  The chases progress where every
source case adds a fact or a step (`SourcesAddSlots`); the sources of the scope have this
property.

**A `KD` nothing explains** (`acceptedMoves_ne_nil_of_unexplainedKD`): the move is its chase by
its source refinement, or, where none engages, the solution of its open position by a chain,
whatever its schema.  The search withholds the move where the `KD` is in a state at no open
position of a node, where a recorded conclusion settles it as the search reads it, where the path
chased it, or where the search does not track it (`KDWithheld`).

**A `KU` nothing explains** (`acceptedMoves_ne_nil_of_unexplained`): the chase of the `KU`, or of
the `In` it is needed for, that the leaf places in a state, by its source refinement or its
rules, its last-resort schema, or the rules where no refinement engages; or the origin of the
`KU`, or of the `K`, it logs at a slot without a rule (`kuFact`, `solveAction`), where every rule
that logs a `KU` concludes it.  Past `rawChaseBound`, the last tier takes the chase by the rules.
The search withholds the moves where the model has a source table, and where the search reads the
`KU` as trivial or concluded (`KUWithheld`, `FactWithheld`, `KUOriginWithheld`,
`KOriginWithheld`).  The fact a logged `KU` comes from is taken where the leaf lacks it, as the
check reads the leaf, not where the path took it once.  Nothing else is reported unexplained but
a `KD` (`unexplained_KU_or_KD`), and the leaf places every `KU` the check reports in one of those
ways (`KUPlaced`, proved in `Completeness.lean`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace AttackerMoves

open FormulaMoves (dco_of_mem_filterMap mem_of_mem_dedupFirstAux dco_of_substitutionMove?
  dco_of_normalizationMove? dco_of_mem_collisionMoves dco_of_mem_eagerMoves
  dco_of_mem_equationMoves dco_of_saturationStep? searchAccept searchAccept_fst progresses_case
  progresses_filter)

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

/-! ## The data of the moves the generators propose

Those of the tiers before the chases are proved in `FormulaMoves.lean`. -/

/-- What `dedupFirst` keeps is in the list. -/
theorem mem_of_mem_dedupFirst {α β : Type} [BEq α] {x : α × β} {l : List (α × β)}
    (h : x ∈ dedupFirst l) : x ∈ l :=
  mem_of_mem_dedupFirstAux h

theorem dco_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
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
  · exact dco_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h <;>
      (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h; rw [List.mem_singleton.mp h]; rfl)

theorem dco_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataConstructorOnly = true := by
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

theorem dco_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataConstructorOnly = true := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem dco_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataConstructorOnly = true := by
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
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataConstructorOnly = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled (readCtx ctx) A s (.solveAction s A) kdF tab =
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
    (h : r ∈ (kuDiscipline registry ctx moves).1 ∨
      r ∈ (kuDiscipline registry ctx moves).2.1 ∨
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
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded backstops) :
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
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.dataConstructorOnly = true :=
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
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact dco_of_mem_falsumMoves h
  · exact dco_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dco_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded backstops) :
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

/-- The split before a `KU` is chased supplies no data of its own: it splits a term of the
context on its variants where it stands (`variants t t`). -/
theorem dco_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) :
    r.dataConstructorOnly = true := by
  unfold kuSplit? at h
  dsimp only at h
  repeat' split at h
  all_goals (try cases h)
  all_goals rfl

/-- **No `KU` is split before its chase over a carrier without a table of variants**
(`kuSplit?`): the split reads the table. -/
theorem kuSplit?_eq_none {registry : GRuleRegistry Sig} (hv : registry.theory.variants = [])
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {t : Sig.GTermPattern} :
    kuSplit? registry D ctx memo t = none := by
  unfold kuSplit?
  simp [hv]

theorem dco_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops) :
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
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact dco_of_kuSplit? hk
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

/-- **A move for an occurrence that no step supplies** (`supplyMoves`) is the solution of a premise
position, or the chase of an occurrence (`premiseMove`). -/
theorem mem_supplyMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves registry refs ctx) :
    (∃ s l, r = .solvePremise s l) ∨ ∃ F s, r = premiseMove refs ctx F s := by
  unfold supplyMoves at h
  obtain ⟨g, -, hg⟩ := List.mem_filterMap.mp h
  cases g with
  | unsupplied F s pos =>
      cases pos with
      | some l =>
          simp only [supplyMove, Option.some.injEq] at hg
          by_cases hp : positional refs F = true
          · simp only [hp, ↓reduceIte] at hg; exact .inl ⟨s, l, hg.symm⟩
          · simp only [hp] at hg; exact .inr ⟨F, s, hg.symm⟩
      | none =>
          simp only [supplyMove] at hg
          split at hg
          · cases hg
          · cases hg; exact .inr ⟨F, s, rfl⟩
  | _ => simp [supplyMove] at hg

/-- **A move for an observed action that the steps do not account for** (`actionMoves`) is its
origin at its slot. -/
theorem mem_actionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ actionMoves registry ctx) : ∃ s A, r = .solveAction s A := by
  unfold actionMoves at h
  obtain ⟨g, -, hg⟩ := List.mem_filterMap.mp h
  cases g with
  | foreignAction A s =>
      dsimp only at hg
      split at hg
      · cases hg; exact ⟨s, A, rfl⟩
      · cases hg
  | _ => cases hg

theorem dco_of_mem_supplyMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves registry refs ctx) : r.dataConstructorOnly = true := by
  rcases mem_supplyMoves h with ⟨s, l, rfl⟩ | ⟨F, s, rfl⟩
  · rfl
  · exact dco_premiseMove

theorem dco_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next accept) :
    m.1.dataConstructorOnly = true := by
  unfold backstopMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataConstructorOnly = true) →
      m ∈ rs.filterMap accept → m.1.dataConstructorOnly = true := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dco_of_saturationStep? hr
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · refine key _ (fun _ hr => ?_) h
            obtain ⟨_, _, rfl⟩ := mem_actionMoves hr
            rfl
          · exact key _ (fun _ hr => dco_of_mem_supplyMoves hr) h
        · exact key _ (fun _ hr => dco_of_mem_rawAttackerMoves hr) h
      · exact key _ (fun _ hr => dco_of_mem_lastResortMoves hr) h
    · exact key _ (fun _ hr => dco_of_mem_producerMoves (List.mem_filter.mp hr).1) h
  · exact key _ (fun _ hr => dco_of_mem_chainMoves hr) h

theorem dco_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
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
    · split at h
      · exact dco_of_mem_backstopMoves ha h
      · exact key _ (fun _ hr => dco_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => dco_of_mem_lastResortMoves hr) h
  · exact key _ (fun _ hr => dco_of_mem_producerMoves (List.mem_filter.mp hr).1) h

/-- A move of a list the acceptance keeps is of the list. -/
theorem mem_of_mem_filterMap_searchAccept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {rs : List (Reduction Sig)} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rs.filterMap (searchAccept registry refs D next ctx)) : m.1 ∈ rs := by
  obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp h
  rw [searchAccept_fst hm]
  exact hr

/-- **Every move `rankedMoves` offers supplies no destructor**: each generator proposes only such
moves. -/
theorem dco_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.dataConstructorOnly = true := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataConstructorOnly = true) →
      m ∈ rs.filterMap (searchAccept registry refs D next ctx) →
      m.1.dataConstructorOnly = true :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_searchAccept hm)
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
    exact dco_of_saturationStep? hr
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
          · exact dco_of_mem_deferredMoves (fun _ _ h => searchAccept_fst h) h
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
        (searchAccept registry refs D next ctx) = [] ∧
      (lastResortMoves registry refs D ctx memo next).filterMap
        (searchAccept registry refs D next ctx) = [] ∧
      (completionMoves registry refs ctx memo).filterMap
        (searchAccept registry refs D next ctx) = [] ∧
      (rawAttackerMoves registry refs D ctx memo next).filterMap
        (searchAccept registry refs D next ctx) = [] ∧
      deferredMoves registry refs D ctx memo next
        (searchAccept registry refs D next ctx) = [] := by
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
      · rename_i hlr
        split at h
        · rename_i hc
          split at h
          · rename_i hraw
            exact ⟨hall, hlr, hc, hraw, h⟩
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
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).1

/-- **A move for a leaf that is not yet a trace that the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_completion {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ completionMoves registry refs ctx memo)
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).2.2.1

/-- **A chase of a last-resort schema that the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_lastResort {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ lastResortMoves registry refs D ctx memo next)
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).2.1

/-- **A move on an attacker fact no source abstracts that the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_raw {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ rawAttackerMoves registry refs D ctx memo next)
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).2.2.2.1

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
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hd := (tiers_eq_nil h).2.2.2.2
  unfold deferredMoves at hd
  split at hd
  · rename_i hp
    split at hd
    · rename_i hl
      split at hd
      · rename_i hraw
        rcases hr with ⟨hr, hs⟩ | hr | hr
        · exact filterMap_ne_nil (List.mem_filter.mpr ⟨hr, hs⟩) ha hp
        · exact filterMap_ne_nil hr ha hl
        · exact filterMap_ne_nil hr ha hraw
      · rename_i hne; exact hne hd
    · rename_i hne; exact hne hd
  · rename_i hne; exact hne hd

/-- **Where `rankedMoves` offers no move, the last tier offers none**: the search consults the last
tier (`backstopMoves`) where it accepts no deferred chase. -/
theorem backstopMoves_eq_nil {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : rankedMoves registry refs D ctx memo next = []) :
    backstopMoves registry refs D ctx memo next (searchAccept registry refs D next ctx) = [] := by
  have hd := (tiers_eq_nil h).2.2.2.2
  unfold deferredMoves at hd
  split at hd
  · split at hd
    · split at hd
      · exact hd
      · rename_i hne; exact absurd hd hne
    · rename_i hne; exact absurd hd hne
  · rename_i hne; exact absurd hd hne

/-- **An instance past `reuseChainBound` is a move**: where no earlier tier offers a move, the last
tier takes the instance alone, and the checker accepts it. -/
theorem acceptedMoves_ne_nil_of_backstopInstance {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hs : saturationStep? registry ctx memo next (chainBound := false) = some r) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hb := backstopMoves_eq_nil h
  unfold backstopMoves at hb
  split at hb
  · cases hb
  · rename_i hnone
    have hc := FormulaMoves.checkReductionFrom_isSome_of_saturationStep? (refs := refs) hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
    simp [hs, prunedCases, hcs] at hnone

/-- **A move that a loop backstop deferred and that the search accepts is a move.**  The move is one
of these, all with `backstops := false`:
* the next step of a chain past `chainDepthBound` (`chainMoves`);
* the chase of a protocol state fact past `protoChaseBound` (`producerMoves`, `lastResortMoves`);
* the chase of a `KU` by the rules past `rawChaseBound` (`rawAttackerMoves`). -/
theorem acceptedMoves_ne_nil_of_backstop {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ chainMoves registry ctx (backstops := false) ∨
      (r ∈ producerMoves registry refs D ctx memo next (bounded := false) (backstops := false) ∧
        notSent memo r = true) ∨
      r ∈ lastResortMoves registry refs D ctx memo next (bounded := false) (backstops := false) ∨
      r ∈ rawAttackerMoves registry refs D ctx memo next (bounded := false) (backstops := false))
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hb := backstopMoves_eq_nil h
  unfold backstopMoves at hb
  split at hb
  · cases hb
  · split at hb
    · rename_i hc
      split at hb
      · rename_i hp
        split at hb
        · rename_i hl
          split at hb
          · rename_i hraw
            rcases hr with hr | ⟨hr, hs⟩ | hr | hr
            · exact filterMap_ne_nil hr ha hc
            · exact filterMap_ne_nil (List.mem_filter.mpr ⟨hr, hs⟩) ha hp
            · exact filterMap_ne_nil hr ha hl
            · exact filterMap_ne_nil hr ha hraw
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-- **A move for an occurrence that no step supplies, which the search accepts, is a move**: the
search's last tier proposes one for every goal of the reader that no step supplies an occurrence
(`supplyMoves`), after every other move. -/
theorem acceptedMoves_ne_nil_of_supplyMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hr : r ∈ supplyMoves registry refs ctx)
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hb := backstopMoves_eq_nil h
  unfold backstopMoves at hb
  split at hb
  · cases hb
  · split at hb
    · split at hb
      · split at hb
        · split at hb
          · split at hb
            · rename_i hsup; exact filterMap_ne_nil hr ha hsup
            · rename_i hne; exact hne hb
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-- **The origin of an observed action that the steps do not account for, which the search
accepts, is a move**: the search's last tier proposes it for every such goal of the reader
(`actionMoves`), after every other move. -/
theorem acceptedMoves_ne_nil_of_actionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hr : r ∈ actionMoves registry ctx)
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hb := backstopMoves_eq_nil h
  unfold backstopMoves at hb
  split at hb
  · cases hb
  · split at hb
    · split at hb
      · split at hb
        · split at hb
          · split at hb
            · exact filterMap_ne_nil hr ha hb
            · rename_i hne; exact hne hb
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-! ## Progress of a case -/

/-- A case that adds, in front of the context, a constraint that is no node and that the
expansion lacks, progresses. -/
theorem progresses_cons {ctx rc : Ctx Sig} {next : Supply} {k : Constraint Sig}
    {rest : Ctx Sig} (hk : k.isNode = false) (hn : k ∉ rc) :
    progresses ctx [next.case (k :: rest) ctx] rc = true :=
  progresses_case List.mem_cons_self hk hn

/-- **The search accepts a move whose cases each progress**: those its pruning keeps are none, or
progress. -/
theorem accept_of_progress {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)}
    (hc : checkReductionFromR registry refs D next ctx r = some cases)
    (hp : ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true) :
    ∃ m, searchAccept registry refs D next ctx r = some m := by
  unfold searchAccept prunedCasesR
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
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a →
      ∃ t ∈ ts, t () = some a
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
  · simp only [classFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · rw [layoutFailure_eq] at htv
    obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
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
  · simp only [supplyFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · exact htv
  · simp only [formulaFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some' htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [pairingFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure_eq, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · rw [orderFailure_eq] at htv'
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
  rw [explainedFailure_eq] at h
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
checker asks of the chain's next step (`checkChainStepAtReduction`).  Every chain of an open leaf
the search reaches has them (`chainAtKD_of_leafCloses`, in `Completeness.lean`, from the
invariant's `ChainsAtKD`). -/
def ChainAtKD (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) : Prop :=
  ∃ a u, ((nodesAt ctx s).head?).bind (·.conclusion? k) = some (.KD a) ∧
    ((nodesAt ctx t).head?).bind (·.premise? l) = some (.KD u)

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
  exact .inl (.inl (.inl (.inl (.inl (.inr h)))))

/-- **An open chain whose receiving step's `Out` premise is open has its solution proposed**. -/
theorem solvePremise_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} (hopen : (s, k, t, l) ∈ openChains ctx)
    (hout : (chainOut? ctx s).isSome = true) :
    Reduction.solvePremise s 0 ∈ chainMoves registry ctx := by
  unfold chainMoves
  refine List.mem_filterMap.mpr ⟨(s, k, t, l), hopen, ?_⟩
  change (if (chainOut? ctx s).isSome then some (Reduction.solvePremise s 0)
    else if (chainWaitsAt? registry ctx s k).isSome ||
        (true && decide (chainDepthBound ≤ chainDepth registry ctx t l))
    then none else some (.chainStep s k t l)) = _
  simp [hout]

/-- **The search proposes the next step of an open chain that it does not read as waiting**, once
an edge solves the chain's receiving step's `Out` premise: below the depth bound, and in the last
tier (`backstops := false`) past it too. -/
theorem chainStep_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {backstops : Bool} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (hopen : (s, k, t, l) ∈ openChains ctx)
    (hout : chainOut? ctx s = none) (hw : (chainWaitsAt? registry ctx s k).isSome = false)
    (hd : backstops = true → ¬ chainDepthBound ≤ chainDepth registry ctx t l) :
    Reduction.chainStep s k t l ∈ chainMoves registry ctx backstops := by
  unfold chainMoves
  refine List.mem_filterMap.mpr ⟨(s, k, t, l), hopen, ?_⟩
  change (if (chainOut? ctx s).isSome then some (Reduction.solvePremise s 0)
    else if (chainWaitsAt? registry ctx s k).isSome ||
        (backstops && decide (chainDepthBound ≤ chainDepth registry ctx t l))
    then none else some (.chainStep s k t l)) = _
  cases backstops
  · simp [hout, hw]
  · simp [hout, hw, hd rfl]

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
    ∃ m, searchAccept registry refs D next ctx (.solvePremise s 0) = some m := by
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
        refine accept_of_progress
          (cases := solvePremiseBranches registry next ctx (.Out o) s 0) ?_ ?_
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
    ∃ m, searchAccept registry refs D next ctx (.chainStep s k t l) = some m := by
  obtain ⟨a, u, ha, hu⟩ := hkd
  unfold chainUnfolded at hunf
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hunf
  obtain ⟨hnoend, hnolink⟩ := hunf
  refine accept_of_progress (cases := chainStepAtBranches registry next ctx s k t l a u) ?_ ?_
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
            · refine progresses_case (k := .chain ⟨next.slot⟩ 0 t l) (by simp) rfl
                fun hch => ?_
              have := hnolink _ he
              simp at this
              exact this (chain_mem_readCtx.mp hch)
            · exact progresses_cons rfl fun he' => he (edge_mem_readCtx.mp he')
        · cases h2
      · cases h2

/-- **An open chain the search does not read as waiting has a move**, where the first nodes at its
slots carry `KD` at its positions (`ChainAtKD`): the solution of its receiving step's `Out`
premise, or its next step, among the chases (`chainMoves`), and the last tier takes the next step
past `chainDepthBound` (`backstopMoves`).  The search accepts the move.  (The check reads a chain
as settled where the search reads it as waiting, `chainWaitsAt?`: `chainWaitsAt?_eq_none`.) -/
theorem acceptedMoves_ne_nil_of_openChainAt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {i : Nat}
    (hf : SolvedForm.leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.openChainAt s k t i)))))
    (hwait : chainWaitsAt? registry l.ctx s k = none) (hkd : ChainAtKD l.ctx s k t i) :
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
      obtain ⟨m, hm⟩ := accept_chainStep (registry := registry) (refs := refs) (D := D)
        (next := l.next) hraw hunf hkd
      by_cases hdepth : chainDepthBound ≤ chainDepth registry l.ctx t i
      · -- past `chainDepthBound`: the last tier
        exact acceptedMoves_ne_nil_of_backstop
          (.inl (chainStep_mem_chainMoves (backstops := false) hopen hout (by simp [hwait])
            (fun h => nomatch h))) hm
      · exact acceptedMoves_ne_nil_of_chase (mem_chaseMoves_of_mem_chainMoves
          (chainStep_mem_chainMoves hopen hout (by simp [hwait]) (fun _ => hdepth))) hm

/-! ## The expansion of an expansion -/

theorem isNode_eq_false_of_mem_readCtx {ctx : Ctx Sig} {c : Constraint Sig}
    (hc : c ∈ readCtx ctx) : c.isNode = false := by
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
    | conclusionAt _ _ | irreducible _ | irreducibleAC _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself. -/
theorem readCtx_idem (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_eq_false_of_mem_readCtx hc

/-- A constraint of the record of a node of the context is one of its expansion. -/
theorem mem_readCtx_of_record {ctx : Ctx Sig} {t : TimeMetaId} {n : Node Sig} {c : Constraint Sig}
    (hn : Constraint.node t n ∈ ctx) (hc : c ∈ n.record t) : c ∈ readCtx ctx := by
  simp only [readCtx, Ctx.expand]
  simp only [show ctx.any Constraint.isNode = true from List.any_eq_true.mpr ⟨_, hn, rfl⟩,
    ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨_, hn, hc⟩

/-! ## A case at a new slot progresses -/

/-- **A case that adds a constraint at a slot from the supply on progresses**: a supply that
bounds the context is above every slot of the context and of its expansion. -/
theorem progresses_of_fresh {next : Supply} {ctx : Ctx Sig} (hb : next.Bounds ctx)
    {new : Ctx Sig} {k : Constraint Sig} (hk : k ∈ new) {d : TimeMetaId}
    (hd : d ∈ k.timeMetas) (hle : next.slot ≤ d.val) :
    progresses ctx [next.case new ctx] (readCtx ctx) = true := by
  have h1 : k ∉ ctx := fun h => absurd (hb.slot_lt h hd) (by omega)
  have h2 : k ∉ readCtx ctx := fun h => absurd (hb.slot_lt_expand h hd) (by omega)
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
    List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k, hk, by cases k.isNode <;> simp [h1, h2]⟩

theorem ltIdx_timeMetas (s t : TimeMetaId) :
    s ∈ (Constraint.ltIdx s t : Constraint Sig).timeMetas := by
  simp [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

/-! ## The chase of a fact is accepted -/

/-- **Every case the sources give the chase of `F` adds a fact or a step at a new slot**: an
ingredient, a recorded conclusion, or the step that builds the fact, so that it progresses.  A
case that adds equations alone, which the context may have already, need not.  Every case of the
sources of the scope adds a fact or a step, because the case records a derivation and the attacker
steps of the derivation (`sourcesAddSlots_of_scope`, in `Completeness.lean`). -/
def SourcesAddSlots (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) (F : GFactPattern Sig) : Prop :=
  ∀ refined, (registry.resolveSources refs F).refined = some refined →
    ∀ cases, refined.alternatives next ctx.sourceView = some cases →
      ∀ c ∈ cases, c.ingredientFacts ≠ [] ∨ c.concluded ≠ [] ∨ c.built.isSome = true

/-- **The cases of the chase of `F` progress**: those by the rules each add the step's order before
the query at a new slot, and those of the sources a fact or a step at a new slot. -/
theorem producerCases_progress {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {next : Supply} {ctx : Ctx Sig}
    {F : GFactPattern Sig} {slot : TimeMetaId} (hb : next.Bounds ctx)
    (hsrc : SourcesAddSlots registry refs next ctx F) :
    ∀ c ∈ producerCases registry refs next ctx F slot,
      progresses ctx [c] (readCtx ctx) = true := by
  have hrules : ∀ c ∈ producerBranches registry refs next ctx F slot,
      progresses ctx [c] (readCtx ctx) = true := by
    intro c hc
    unfold producerBranches at hc
    obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨fp, -, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    · cases hc
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact progresses_of_fresh hb List.mem_cons_self (ltIdx_timeMetas _ _) (Nat.le_refl _)
  intro c hc
  unfold producerCases at hc
  split at hc
  · rename_i refined hr
    split at hc
    · rename_i cases hcs
      unfold refinedSourceBranches at hc
      obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hc
      rcases hsrc refined hr cases hcs sc hsc with hi | hcn | hbt
      · obtain ⟨G, gs, hG⟩ := List.exists_cons_of_ne_nil hi
        refine progresses_of_fresh hb (k := .factInState G ⟨next.slot⟩) ?_
          (d := ⟨next.slot⟩)
          (by simp [Constraint.timeMetas]) (Nat.le_refl _)
        simp [FactSourceCase.added, hG, FactSourceCase.materializeFrom]
      · obtain ⟨G, gs, hG⟩ := List.exists_cons_of_ne_nil hcn
        refine progresses_of_fresh hb
          (k := .conclusionAt G ⟨next.slot + sc.ingredientFacts.length⟩) ?_
          (d := ⟨next.slot + sc.ingredientFacts.length⟩) (by simp [Constraint.timeMetas])
          (by simp)
        simp [FactSourceCase.added, hG, FactSourceCase.materializeConcluded]
      · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hbt
        refine progresses_of_fresh hb (k := .node ⟨next.slot + sc.ingredientFacts.length +
            sc.concluded.length⟩ n) ?_ (d := ⟨next.slot + sc.ingredientFacts.length +
            sc.concluded.length⟩) (by simp [Constraint.timeMetas]) (by simp; omega)
        simp [FactSourceCase.added, hn, FactSourceCase.materializeBuilt, nodeBody]
    · exact hrules c hc
  · exact hrules c hc

/-- **The chase of a fact the expansion places in a state is accepted**, where its sources'
cases add a fact or a step. -/
theorem accept_producer {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {F : GFactPattern Sig}
    {s : TimeMetaId} (hb : next.Bounds ctx) (hsrc : SourcesAddSlots registry refs next ctx F)
    (hF : Constraint.factInState F s ∈ readCtx ctx) :
    ∃ m, searchAccept registry refs D next ctx (.producer F) = some m := by
  cases hslot : consumedSlot? F ctx.expand with
  | none =>
      exfalso
      unfold consumedSlot? at hslot
      rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at hslot
      have := hslot _ hF
      simp at this
  | some slot =>
      refine accept_of_progress (cases := producerCases registry refs next ctx F slot) ?_
        (producerCases_progress hb hsrc)
      show checkProducerReduction registry refs next ctx F = _
      simp [checkProducerReduction, hslot]

/-- **The chase of an occurrence the expansion places in a state is accepted**, where its
sources' cases add a fact or a step. -/
theorem accept_producerAt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} (hb : next.Bounds ctx)
    (hsrc : SourcesAddSlots registry refs next ctx F)
    (hF : Constraint.factInState F s ∈ readCtx ctx) :
    ∃ m, searchAccept registry refs D next ctx (.producerAt F s) = some m := by
  refine accept_of_progress (cases := producerCases registry refs next ctx F s) ?_
    (producerCases_progress hb hsrc)
  show checkProducerAtReduction registry refs next ctx F s = _
  have h : ctx.expand.contains (Constraint.factInState F s) = true := List.contains_iff_mem.mpr hF
  unfold checkProducerAtReduction
  rw [h]; rfl

/-- **Every open position is one of the first node at its slot**: the position `solvePremise`
reads, where the search proposes it.  A slot with two nodes whose first lacks a premise position
of another fails it. -/
def PositionsAtHead (ctx : Ctx Sig) : Prop :=
  ∀ F s l, openPosition? ctx F s = some l →
    ∃ n, (nodesAt ctx s).head? = some n ∧ (n.premise? l).isSome = true

/-- **The solution of an open position is accepted**, where it is one of the first node at its
slot: every case adds a step or a chain at a new slot. -/
theorem accept_solvePremise {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {l : Nat} (hb : next.Bounds ctx)
    (hhead : ∃ n, (nodesAt ctx s).head? = some n ∧ (n.premise? l).isSome = true) :
    ∃ m, searchAccept registry refs D next ctx (.solvePremise s l) = some m := by
  obtain ⟨n, hn, hp⟩ := hhead
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hp
  by_cases hkd : (RegistryEvidence.ofChecks registry).kdFromOutputs = true ∧
      (DeconstructionFirst.kdArg? P).isSome = true
  · refine accept_of_progress (cases := [kdPremiseBranch next ctx s l]) ?_ ?_
    · show checkSolvePremiseReduction registry next ctx s l = _
      simp [checkSolvePremiseReduction, hn, hP, hkd.1, hkd.2]
    · intro c hc
      rw [List.mem_singleton.mp hc]
      exact progresses_of_fresh hb (k := .chain ⟨next.slot⟩ 0 s l) (by simp)
        (d := ⟨next.slot⟩) (by simp [Constraint.timeMetas]) (Nat.le_refl _)
  · refine accept_of_progress (cases := solvePremiseBranches registry next ctx P s l) ?_ ?_
    · show checkSolvePremiseReduction registry next ctx s l = _
      have : ((RegistryEvidence.ofChecks registry).kdFromOutputs &&
          (DeconstructionFirst.kdArg? P).isSome) = false := by
        simpa [Bool.and_eq_true] using hkd
      simp [checkSolvePremiseReduction, hn, hP, this]
    · intro c hc
      unfold solvePremiseBranches at hc
      obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨⟨fp, k'⟩, -, hc⟩ := List.mem_filterMap.mp hc
      dsimp only at hc
      split at hc
      · cases hc
      · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
        exact progresses_of_fresh hb List.mem_cons_self (d := ⟨next.slot⟩)
          (by simp [Constraint.timeMetas]) (Nat.le_refl _)

/-- **At a leaf the leaf test leaves open, one rule is recorded at each slot**: two rules at one
slot close the leaf (`checkCloser`). -/
theorem ruleAt_unique_of_leafCloses {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : leafCloses registry ctx = false) {R R' : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (hR : Constraint.ruleAt R s ∈ readCtx ctx) (hR' : Constraint.ruleAt R' s ∈ readCtx ctx) :
    R' = R := by
  unfold leafCloses at h
  simp only [Bool.or_eq_false_iff] at h
  have hc := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  simp only [checkCloserF, Bool.or_eq_false_iff] at hc
  have h3 := hc.1.1.1.1.2
  rw [List.any_eq_false] at h3
  have := h3 _ hR
  simp only [List.any_eq_true, not_exists, not_and] at this
  by_contra hne
  exact this _ hR' (by simp [hne])

/-- **At a leaf the leaf test leaves open, every premise position of a node is one of the first
node at its slot**: the nodes at one slot are of one rule. -/
theorem headPosition_of_leafCloses {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : leafCloses registry ctx = false) {s : TimeMetaId} {l : Nat} {P : GFactPattern Sig}
    (hmem : (s, l, P) ∈ nodePremisePositions ctx) :
    ∃ n, (nodesAt ctx s).head? = some n ∧ (n.premise? l).isSome = true := by
  unfold nodePremisePositions at hmem
  obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp hmem
  cases c with
  | node u n' =>
      obtain ⟨⟨P'', l''⟩, hz, he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨hu, hl'', -⟩ := he
      subst hu hl''
      have hlt : l'' < n'.premises.length := by
        have := List.mk_mem_zipIdx_iff_getElem?.mp hz
        exact (List.getElem?_eq_some_iff.mp this).1
      cases hn : nodesAt ctx u with
      | nil =>
          have : n' ∈ nodesAt ctx u := List.mem_filterMap.mpr ⟨_, hc, by simp⟩
          rw [hn] at this
          cases this
      | cons n0 ns =>
          refine ⟨n0, rfl, ?_⟩
          have h0 : n0 ∈ nodesAt ctx u := hn ▸ List.mem_cons_self
          obtain ⟨c0, hc0, hcv⟩ := List.mem_filterMap.mp h0
          cases c0 with
          | node u0 m =>
              simp only at hcv
              split at hcv
              · rename_i hu0
                cases hcv
                subst hu0
                have hr0 : Constraint.ruleAt n0.rule u0 ∈ readCtx ctx :=
                  mem_readCtx_of_record hc0 (by simp [Node.record])
                have hr' : Constraint.ruleAt n'.rule u0 ∈ readCtx ctx :=
                  mem_readCtx_of_record hc (by simp [Node.record])
                have hrule := ruleAt_unique_of_leafCloses h hr' hr0
                unfold Node.premise?
                rw [hrule]
                simp only [Node.premises, List.length_map] at hlt
                simp [List.getElem?_eq_getElem hlt]
              · cases hcv
          | _ => cases hcv
  | _ => simp at hmem

/-- **At a leaf the leaf test leaves open, every open position is one of the first node at its
slot** (`headPosition_of_leafCloses`). -/
theorem positionsAtHead_of_leafCloses {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : leafCloses registry ctx = false) : PositionsAtHead ctx := by
  intro F s l hl
  unfold openPosition? at hl
  obtain ⟨⟨t', l', P'⟩, hx, hl'⟩ := Option.map_eq_some_iff.mp hl
  have hp := List.find?_some hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hmem := List.mem_of_find?_eq_some hx
  rw [hp.1.1] at hmem
  simp only at hl'
  subst hl'
  exact headPosition_of_leafCloses h hmem

/-- A fact the search tracks is one the expansion places in a state. -/
theorem mem_factInState_of_openPremises {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {F : GFactPattern Sig} {s : TimeMetaId} (h : (F, s) ∈ openPremises registry ctx) :
    Constraint.factInState F s ∈ readCtx ctx := by
  unfold openPremises at h
  dsimp only at h
  have key : (F, s) ∈ dedupFirst (if (solvedOccurrences ctx).isEmpty then
      factInStateList (readCtx ctx)
      else (factInStateList (readCtx ctx)).filter (!(solvedOccurrences ctx).contains ·)) := by
    split at h
    · exact h
    · exact (List.mem_filter.mp h).1
  have h2 := mem_of_mem_dedupFirst key
  have h3 : (F, s) ∈ factInStateList (readCtx ctx) := by
    split at h2
    · exact h2
    · exact (List.mem_filter.mp h2).1
  obtain ⟨c, hc, hcv⟩ := List.mem_filterMap.mp h3
  cases c <;> simp at hcv
  obtain ⟨rfl, rfl⟩ := hcv
  exact hc

/-- **The search's move for a tracked occurrence is accepted**, where its open positions are
the first nodes' and its sources' cases add a fact or a step. -/
theorem accept_premiseMove {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} (hb : next.Bounds ctx)
    (hpos : PositionsAtHead ctx) (hsrc : SourcesAddSlots registry refs next ctx F)
    (hF : Constraint.factInState F s ∈ readCtx ctx) :
    ∃ m, searchAccept registry refs D next ctx (premiseMove refs ctx F s) = some m := by
  unfold premiseMove
  split
  · rename_i l hl
    split at hl
    · exact accept_solvePremise hb (hpos F s l hl)
    · cases hl
  · split
    · exact accept_producer hb hsrc hF
    · exact accept_producerAt hb hsrc hF
open SolvedForm in
/-- **A failure of the condition on supplies is the condition's own**. -/
theorem supplyFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : PremiseFailure Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.goal (.premise f))) :
    supplyFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
      ctx = some (.goal (.premise f)) := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some' h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [equationFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [classFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · rw [layoutFailure_eq] at htv
    obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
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
  · exact htv
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [explainedFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [formulaFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some' htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [pairingFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure_eq, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · rw [orderFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

/-- The search reads the occurrences no step supplies off the context as the check does. -/
theorem unsuppliedOccurrences_readCtx (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    unsuppliedOccurrences registry (readCtx ctx) ctx = unsuppliedOccurrences registry ctx ctx := by
  unfold unsuppliedOccurrences
  rw [readCtx_idem]

open SolvedForm in
/-- **An occurrence the check reports unsupplied is the first the search reads so.** -/
theorem head_unsupplied_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (h : leafFailure registry refs D lemmas l = .ok (some (.goal (.premise (.unsupplied F s))))) :
    ∃ pos, (unsuppliedOccurrences registry l.ctx l.ctx).head? = some (F, s, pos) := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      have h' := supplyFailure_of_firstFailure h
      rw [supplyFailure_eq] at h'
      obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h'
      cases hfe
      rcases orElse_eq_some' hf with h1 | h2
      · obtain ⟨⟨F', s', pos⟩, hx, he⟩ := Option.map_eq_some_iff.mp h1
        cases he
        refine ⟨pos, ?_⟩
        rw [← unsuppliedOccurrences_readCtx]
        exact hx
      · dsimp only at h2
        obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
        split at h3 <;> cases h3
/-- A premise position of a node of the context is a fact the expansion places in a state, where
it is no fresh name. -/
theorem factInState_of_mem_nodePremisePositions {ctx : Ctx Sig} {t : TimeMetaId} {l : Nat}
    {P : GFactPattern Sig} (h : (t, l, P) ∈ nodePremisePositions ctx) (hP : ∀ u, P ≠ .Fr u) :
    Constraint.factInState P t ∈ readCtx ctx := by
  unfold nodePremisePositions at h
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  cases c with
  | node t' n =>
      obtain ⟨⟨P', l'⟩, hz, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine mem_readCtx_of_record hc ?_
      simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap]
      refine .inr (.inl ⟨P', List.fst_mem_of_mem_zipIdx hz, ?_⟩)
      cases P' with
      | Fr u => exact absurd rfl (hP u)
      | _ => simp [Node.recordPremise]
  | _ => simp at h

/-- **An occurrence no step supplies is of a fact a step concludes** (a protocol fact or an
output) **that the expansion places in a state**, and its position, where it has one, is a premise
position of a node at its slot with the fact. -/
theorem of_mem_unsuppliedOccurrences {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {F : GFactPattern Sig} {s : TimeMetaId} {pos : Option Nat}
    (h : (F, s, pos) ∈ unsuppliedOccurrences registry ctx ctx) :
    stepConcluded F = true ∧ Constraint.factInState F s ∈ readCtx ctx ∧
      ∀ l, pos = some l → (s, l, F) ∈ nodePremisePositions ctx := by
  have hocc : ∀ (x : GFactPattern Sig × TimeMetaId) (p : _ → Bool),
      x ∈ ((factInStateList (readCtx ctx)).filter fun x => stepConcluded x.1 && p x).eraseDups →
      stepConcluded x.1 = true ∧ Constraint.factInState x.1 x.2 ∈ readCtx ctx := by
    intro x p hx
    obtain ⟨hx, hp⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hx)
    refine ⟨(Bool.and_eq_true _ _ ▸ hp).1, ?_⟩
    obtain ⟨c, hc, hcv⟩ := List.mem_filterMap.mp hx
    cases c <;> simp at hcv
    rw [← hcv]
    exact hc
  -- an occurrence by counting has no position
  have hcount : ∀ (L : List (GFactPattern Sig × TimeMetaId)),
      (∀ x ∈ L, stepConcluded x.1 = true ∧ Constraint.factInState x.1 x.2 ∈ readCtx ctx) →
      (F, s, pos) ∈ L.map (fun x => match x with | (F, s) => (F, s, (none : Option Nat))) →
      stepConcluded F = true ∧ Constraint.factInState F s ∈ readCtx ctx ∧
        ∀ l, pos = some l → (s, l, F) ∈ nodePremisePositions ctx := by
    intro L hL hx
    obtain ⟨⟨F', s'⟩, hmem, he⟩ := List.mem_map.mp hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have h' := hL (F', s') hmem
    exact ⟨h'.1, h'.2, fun _ h => nomatch h⟩
  have hedge : ∀ (cls : List (Nat × Nat)) (tg : List (Nat × Nat)),
      (F, s, pos) ∈ (((nodePremisePositions ctx).filter fun x =>
          (match x.2.2 with
            | GFactPattern.ProtoFact _ _ => true
            | _ => false) && x.2.2.isLinear).filterMap fun x =>
        if tg.contains (classRep cls x.1.val, x.2.1) then none
        else some (x.2.2, x.1, some x.2.1)) →
      stepConcluded F = true ∧ Constraint.factInState F s ∈ readCtx ctx ∧
        ∀ l, pos = some l → (s, l, F) ∈ nodePremisePositions ctx := by
    intro cls tg hx
    obtain ⟨⟨t, l, P⟩, hp, hx⟩ := List.mem_filterMap.mp hx
    split at hx
    · cases hx
    · cases hx
      obtain ⟨hp, hpp⟩ := List.mem_filter.mp hp
      dsimp only at hpp ⊢
      refine ⟨?_, ?_, fun l' hl' => by cases hl'; exact hp⟩
      · cases P with
        | ProtoFact f as => rfl
        | _ => simp at hpp
      · cases P with
        | ProtoFact f as => exact factInState_of_mem_nodePremisePositions hp fun _ h => nomatch h
        | _ => simp at hpp
  unfold unsuppliedOccurrences at h
  simp only [List.partition_eq_filter_filter] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · simp only [List.nil_append] at h
      refine hcount _ (fun x hx => ?_) h
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx <;>
        (repeat (replace hx := List.mem_of_mem_filter hx)) <;> exact hocc _ _ hx
  · dsimp only at h
    split at h
    · exact hedge _ _ h
    · simp only [List.mem_append] at h
      rcases h with h | h
      · exact hedge _ _ h
      · refine hcount _ (fun x hx => ?_) h
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx <;>
          (repeat (replace hx := List.mem_of_mem_filter hx)) <;> exact hocc _ _ hx
/-! ## The gates of a fact a step concludes -/

theorem hasRefinement_readCtx {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {F : GFactPattern Sig}
    {next : Supply} : hasRefinement registry refs (readCtx ctx) F next =
      hasRefinement registry refs ctx F next := by
  unfold hasRefinement
  rw [readCtx_idem]

/-! ## The tiers that chase a fact -/

/-- **The search proposes the chase of a tracked fact its gate lets through.** -/
theorem premiseMove_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {F : GFactPattern Sig} {s : TimeMetaId}
    (hF : (F, s) ∈ openPremises registry ctx)
    (hg : premiseGate registry refs D (readCtx ctx) memo F next bounded = .chase)
    (hFr : ∀ u, F ≠ .Fr u) :
    premiseMove refs ctx F s ∈ producerMoves registry refs D ctx memo next bounded := by
  unfold producerMoves
  simp only [List.partition_eq_filter_filter]
  refine List.mem_map.mpr ⟨(F, s), ?_, rfl⟩
  have hall : (F, s) ∈ (openPremises registry ctx).filter fun x =>
      premiseGate registry refs D (readCtx ctx) memo x.1 next bounded matches .chase :=
    List.mem_filter.mpr ⟨hF, by simp [hg]⟩
  have hrest : (F, s) ∈ List.filter (not ∘ fun x =>
      match x.1 with
      | GFactPattern.Fr _ => true
      | _ => false) ((openPremises registry ctx).filter fun x =>
        premiseGate registry refs D (readCtx ctx) memo x.1 next bounded matches .chase) :=
    List.mem_filter.mpr ⟨hall, by simp only [Function.comp_apply]; rfl⟩
  split
  · exact List.mem_append_left _ hrest
  · refine List.mem_append_left _ ?_
    cases F with
    | ProtoFact f as => exact List.mem_append_left _ (List.mem_filter.mpr ⟨hrest, rfl⟩)
    | _ => exact List.mem_append_right _ (List.mem_filter.mpr ⟨hrest, rfl⟩)

/-- **A chase of `producerMoves` the bookkeeping does not exclude is a chase.** -/
theorem mem_chaseMoves_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next) (hs : notSent memo r = true) :
    r ∈ chaseMoves registry refs D ctx memo next := by
  unfold chaseMoves
  generalize kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize List.partition _ (formulaMoves ctx memo) = fe
  obtain ⟨late, early⟩ := fe
  dsimp only
  simp only [List.partition_eq_filter_filter, List.mem_append]
  have hm : r ∈ List.filter (notSent memo) (origins ++ freshKU ++ rewriteFactMoves ctx
      registry.theory.constructorStructural
      (if registry.theory.constructorStructural = true then mergeRenaming registry ctx else [])
      (memo.explained ctx) ++ producerMoves registry refs D ctx memo next) :=
    List.mem_filter.mpr ⟨List.mem_append_right _ h, hs⟩
  cases hd : memo.derivedTarget ctx r
  · exact .inl (.inl (.inl (.inr (List.mem_filter.mpr ⟨hm, by simp [hd]⟩))))
  · exact .inl (.inr (List.mem_filter.mpr ⟨hm, hd⟩))

/-- **The search proposes the chase of a tracked last-resort fact its gate lets through.** -/
theorem producer_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {F : GFactPattern Sig} {s : TimeMetaId}
    (hF : (F, s) ∈ openPremises registry ctx) (hl : chasedLast refs F = true)
    (hb : bounded = true → memo.lastResortChases < lastResortBound)
    (hg : lastResortGate registry refs D (readCtx ctx) memo (lastResortWorth registry (readCtx ctx))
      F next bounded = .chase) :
    Reduction.producer F ∈ lastResortMoves registry refs D ctx memo next bounded := by
  unfold lastResortMoves
  dsimp only
  have hnb : (bounded && decide (lastResortBound ≤ memo.lastResortChases)) = false := by
    cases bounded
    · rfl
    · simpa using hb rfl
  rw [hnb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact List.mem_map.mpr ⟨(F, s), List.mem_filter.mpr ⟨hF, by simp [hl, hg]⟩, rfl⟩

/-! ## An occurrence no step supplies -/

/-- The search's move for a tracked fact other than an `In` is not one a sending step solved. -/
theorem notSent_premiseMove {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {memo : Memo Sig} {ctx : Ctx Sig}
    {F : GFactPattern Sig} {s : TimeMetaId} (hIn : ∀ u, F ≠ .In u) :
    notSent memo (premiseMove refs ctx F s) = true := by
  unfold premiseMove
  split
  · rfl
  · split
    · cases F with
      | In u => exact absurd rfl (hIn u)
      | _ => rfl
    · rfl

/-- **No protocol fact and no output has a last-resort schema**: no schema of `refs` whose pattern
is a protocol fact or an output is marked to be chased last (`SourceRefinement.lastResort`).  The
check counts the occurrences of such a fact one by one.  The search chases them one by one too
(`producerAtMoves`), but not through a last-resort schema.  The last-resort schemas of the
frontend have a `KU` pattern (`compoundKUSchemas`).  The test is decided once per model, and the
scope asks it (`ModelScope.lastResort`). -/
def noStepFactLastResortB {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Bool :=
  refs.all fun r => !r.lastResort || !stepConcluded r.pattern

/-- **The schema of a protocol fact or an output is not a last resort**, where no such fact has a
last-resort schema: the schema that resolves the fact matches it, so the schema's pattern is a
protocol fact or an output too. -/
theorem chasedLast_of_stepConcluded {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} (h : noStepFactLastResortB refs = true)
    {F : GFactPattern Sig} (hF : stepConcluded F = true) : chasedLast refs F = false := by
  unfold chasedLast
  split
  · rename_i r hr
    have hm := List.find?_some hr
    have hr' := List.all_eq_true.mp h r (List.mem_of_find?_eq_some hr)
    cases hl : r.lastResort
    · rfl
    · exfalso
      simp only [hl, Bool.not_true, Bool.false_or, Bool.not_eq_eq_eq_not] at hr'
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hm
      revert hr' hσ hF
      cases r.pattern <;> cases F <;> simp [matchFactPat, stepConcluded]
  · rfl

/-- **An occurrence no step supplies has a move, unless a step of the leaf supplies it modulo the
theory** (`suppliedModulo`): the search's last tier proposes the move for every other goal of the
reader that no step supplies an occurrence (`supplyMoves`), whatever the path's bookkeeping says,
and the search accepts it, with progress.  The assumptions:
* the supply bounds the leaf;
* the leaf test leaves the leaf open, so that a premise position belongs to the first node at its
  slot (`headPosition_of_leafCloses`);
* every case of the source refinement of the fact adds a fact or a step (`SourcesAddSlots`).

The move is the solution of the occurrence's premise position, for a fact the search solves by
position (`positional`), or else the chase of the occurrence (`premiseMove`).  Where an earlier
tier takes a move, the search has one all the more. -/
theorem acceptedMoves_ne_nil_of_unsupplied {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (hb : l.next.Bounds l.ctx) (hcl : leafCloses registry l.ctx = false)
    (hf : SolvedForm.leafFailure registry refs D lemmas l =
      .ok (some (.goal (.premise (.unsupplied F s)))))
    (hsrc : SourcesAddSlots registry refs l.next l.ctx F)
    (hmod : suppliedModulo registry l.ctx F s = false) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨pos, hhead⟩ := head_unsupplied_of_leafFailure hf
  have hmem := List.mem_of_head? hhead
  obtain ⟨-, hF, hposOf⟩ := of_mem_unsuppliedOccurrences hmem
  have hpos := positionsAtHead_of_leafCloses hcl
  -- the reader's goal, whose move the last tier proposes
  have hg : SolvedForm.Goal.unsupplied F s pos ∈ SolvedForm.unsuppliedGoals registry l.ctx l.ctx :=
    List.mem_map.mpr ⟨(F, s, pos), hmem, rfl⟩
  have hchase : premiseMove refs l.ctx F s ∈ supplyMoves registry refs l.ctx →
      acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := fun hr => by
    obtain ⟨m, hm⟩ := accept_premiseMove (D := D) hb hpos hsrc hF
    exact acceptedMoves_ne_nil_of_supplyMoves hr hm
  cases pos with
  | some k =>
      by_cases hp : positional refs F = true
      · have hr : Reduction.solvePremise s k ∈ supplyMoves registry refs l.ctx :=
          List.mem_filterMap.mpr ⟨_, hg, by simp only [supplyMove, hp, ↓reduceIte]⟩
        obtain ⟨m, hm⟩ := accept_solvePremise (D := D) hb
          (headPosition_of_leafCloses hcl (hposOf k rfl))
        exact acceptedMoves_ne_nil_of_supplyMoves hr hm
      · exact hchase (List.mem_filterMap.mpr ⟨_, hg, by
          simp only [supplyMove, hp, Bool.false_eq_true, ↓reduceIte]⟩)
  | none => exact hchase (List.mem_filterMap.mpr ⟨_, hg, by simp [supplyMove, hmod]⟩)

/-! ## A `KD` nothing explains -/

/-- **The gate of a `KD` the path has not chased**, under a structural carrier, where no recorded
conclusion settles it: the raw attacker moves where no refinement engages, a last resort, or a
chase. -/
theorem premiseGate_KD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {next : Supply} {bounded : Bool}
    (hk : kdConcludedIn registry (readCtx ctx) t = false)
    (hc : memo.chased.contains (.KD t) = false)
    (hb : bounded = true → memo.chased.countP
      (fun G => factSkeleton G == factSkeleton (GFactPattern.KD t)) < chaseBound) :
    premiseGate registry refs D ctx memo (.KD t) next bounded =
      if !hasRefinement registry refs ctx (.KD t) next then .noSource
      else if chasedLast refs (.KD t) then .lastResort else .chase := by
  rw [← hasRefinement_readCtx (ctx := ctx)]
  unfold premiseGate Memo.chaseGate
  cases bounded <;> simp_all [isAttackerFact]

/-- **The gate of a last-resort `KD`**, under a structural carrier, that the path has not chased,
below the bounds, where a refinement engages. -/
theorem lastResortGate_KD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {next : Supply} {bounded : Bool}
    (hc : memo.chased.contains (.KD t) = false)
    (hb : bounded = true → memo.chased.countP
      (fun G => factSkeleton G == factSkeleton (GFactPattern.KD t)) < chaseBound ∧
      memo.lastResortChases < lastResortBound)
    (hr : hasRefinement registry refs ctx (.KD t) next = true) :
    lastResortGate registry refs D ctx memo (lastResortWorth registry ctx) (.KD t) next bounded =
      .chase := by
  rw [← hasRefinement_readCtx] at hr
  unfold lastResortGate Memo.chaseGate lastResortWorth
  cases bounded
  · simp_all
  · have := hb rfl; simp_all [Nat.not_le.mpr this.2]

/-- **The raw move for a `KD` no recorded conclusion settles** is the solution of its open
position. -/
theorem rawAttackerMove?_KD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (hk : kdConcludedIn registry (readCtx ctx) t = false) :
    rawAttackerMove? registry refs D ctx (.KD t) s =
      (openPosition? ctx (.KD t) s).map (.solvePremise s ·) := by
  unfold rawAttackerMove?
  dsimp only
  split
  · rename_i hcon
    exfalso
    revert hcon
    intro hcon
    obtain ⟨c, hc, hcv⟩ := List.any_eq_true.mp hcon
    cases c with
    | conclusionAt G p =>
        cases G with
        | KD u =>
            simp only [Bool.true_and] at hcv
            have : kdConcludedIn registry (readCtx ctx) t = true := by
              unfold kdConcludedIn
              dsimp only
              split
              · rename_i hemp
                rw [List.isEmpty_iff, List.filterMap_eq_nil_iff] at hemp
                exact absurd (hemp _ hc) (by simp)
              · exact List.any_eq_true.mpr ⟨u, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, hcv⟩
            rw [hk] at this
            cases this
        | KU u => simp at hcv
        | _ => cases hcv
    | _ => cases hcv
  · rfl

/-- **The search proposes the raw move of a tracked fact its gate leaves to the rules.** -/
theorem mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded : Bool} {t : Sig.GTermPattern} {s : TimeMetaId}
    {r : Reduction Sig} (hF : (GFactPattern.KD t, s) ∈ openPremises registry ctx)
    (hg : premiseGate registry refs D ctx memo (.KD t) next bounded = .noSource)
    (hr : rawAttackerMove? registry refs D ctx (.KD t) s = some r) :
    r ∈ rawAttackerMoves registry refs D ctx memo next bounded := by
  unfold rawAttackerMoves
  refine List.mem_filterMap.mpr ⟨_, hF, ?_⟩
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hg, Bool.not_true, hr]

/-- **The search withholds a chase of the `KD t` that nothing explains**, at the leaf `l`, in one
of four cases:

* a recorded conclusion settles the `KD` as the search reads it (`kdConcludedIn`, after the
  definitions);
* the path chased the `KD` already;
* the search does not track the `KD` (`openPremises`);
* no source refinement engages for the `KD`, and no occurrence tracked by the search is at an
  open position of a node.  Such an occurrence is a `KD` in a state, and the search solves a `KD`
  only at a premise of a node, by a chain (`rawAttackerMove?`).

The schema of the `KD` does not matter: where no refinement engages, the gate of an attacker fact
is the gate of the raw moves, also for a last-resort schema (`premiseGate_KD`).  The slot of the
failure does not matter either: the search chases the occurrence that it tracks.  The sources of
the scope make the chase progress (`SourcesAddSlots`, `sourcesAddSlots_of_scope`). -/
def KDWithheld (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (l : OpenLeaf Sig) (t : Sig.GTermPattern) : Prop :=
  kdConcludedIn registry (readCtx l.ctx) t = true ∨
    l.memo.chased.contains (.KD t) = true ∨
    (¬ ∃ s', (GFactPattern.KD t, s') ∈ openPremises registry l.ctx) ∨
    (hasRefinement registry refs l.ctx (.KD t) l.next = false ∧
      ∀ s', (GFactPattern.KD t, s') ∈ openPremises registry l.ctx →
        openPosition? l.ctx (.KD t) s' = none)

/-- **A `KD` that nothing explains has a move, unless the search withholds its chase**
(`KDWithheld`).  The assumptions: the supply bounds the leaf, the leaf test leaves the leaf open,
and every case of the source refinement of the `KD` adds a fact or a step (`SourcesAddSlots`).
Where a refinement engages, the move is the chase by the refinement (`producerMoves`, or
`lastResortMoves` for a last-resort schema).  Where none engages, the move is the solution of the
open position by a chain (`rawAttackerMoves`).  Past the bounds, the search defers the move.  The
search accepts each, with progress. -/
theorem acceptedMoves_ne_nil_of_unexplainedKD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {t : Sig.GTermPattern} (hb : l.next.Bounds l.ctx)
    (hcl : leafCloses registry l.ctx = false)
    (hsrc : SourcesAddSlots registry refs l.next l.ctx (.KD t))
    (hw : ¬ KDWithheld registry refs l t) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  simp only [KDWithheld, not_or, not_and, not_forall, not_not, Bool.not_eq_true,
    exists_prop] at hw
  obtain ⟨hk, hc, ⟨s', hs'⟩, hraw⟩ := hw
  have hpos := positionsAtHead_of_leafCloses hcl
  have hF' := mem_factInState_of_openPremises hs'
  have hk' : kdConcludedIn registry (readCtx (readCtx l.ctx)) t = false := by
    rw [readCtx_idem]; exact hk
  have hIn : ∀ u, GFactPattern.KD t ≠ .In u := fun _ h => nomatch h
  have hFr : ∀ u, GFactPattern.KD t ≠ .Fr u := fun _ h => nomatch h
  cases hr : hasRefinement registry refs l.ctx (.KD t) l.next
  · -- no refinement engages: the solution of its open position, by a chain
    obtain ⟨s'', hs'', hopen⟩ := hraw hr
    obtain ⟨k, hkpos⟩ := Option.ne_none_iff_exists'.mp hopen
    have hmove : rawAttackerMove? registry refs D l.ctx (.KD t) s'' =
        some (.solvePremise s'' k) := by
      rw [rawAttackerMove?_KD hk, hkpos]; rfl
    obtain ⟨m, hm⟩ := accept_solvePremise (D := D) hb (hpos _ _ _ hkpos)
    by_cases hcount : l.memo.chased.countP
        (fun G => factSkeleton G == factSkeleton (GFactPattern.KD t)) < chaseBound
    · have hg : premiseGate registry refs D l.ctx l.memo (.KD t) l.next true = .noSource := by
        rw [premiseGate_KD hk hc (fun _ => hcount), hr]; rfl
      exact acceptedMoves_ne_nil_of_raw (mem_rawAttackerMoves hs'' hg hmove) hm
    · have hg : premiseGate registry refs D l.ctx l.memo (.KD t) l.next false = .noSource := by
        rw [premiseGate_KD (bounded := false) hk hc (fun h => nomatch h), hr]; rfl
      exact acceptedMoves_ne_nil_of_deferred (.inr (.inr (mem_rawAttackerMoves hs'' hg hmove))) hm
  · have hr' : hasRefinement registry refs (readCtx l.ctx) (.KD t) l.next = true := by
      rw [hasRefinement_readCtx]; exact hr
    cases hl : chasedLast refs (.KD t)
    · obtain ⟨m, hm⟩ := accept_premiseMove (D := D) hb hpos hsrc hF'
      have hnot := notSent_premiseMove (memo := l.memo) (refs := refs) (ctx := l.ctx) (s := s') hIn
      by_cases hcount : l.memo.chased.countP
          (fun G => factSkeleton G == factSkeleton (GFactPattern.KD t)) < chaseBound
      · have hg : premiseGate registry refs D (readCtx l.ctx) l.memo (.KD t) l.next true =
            .chase := by
          rw [premiseGate_KD hk' hc (fun _ => hcount), hr', hl]; rfl
        exact acceptedMoves_ne_nil_of_chase (mem_chaseMoves_of_mem_producerMoves
          (premiseMove_mem_producerMoves hs' hg hFr) hnot) hm
      · have hg : premiseGate registry refs D (readCtx l.ctx) l.memo (.KD t) l.next false =
            .chase := by
          rw [premiseGate_KD (bounded := false) hk' hc (fun h => nomatch h), hr', hl]; rfl
        exact acceptedMoves_ne_nil_of_deferred
          (.inl ⟨premiseMove_mem_producerMoves hs' hg hFr, hnot⟩) hm
    · obtain ⟨m, hm⟩ := accept_producer (D := D) hb hsrc hF'
      by_cases hbound : l.memo.chased.countP
          (fun G => factSkeleton G == factSkeleton (GFactPattern.KD t)) < chaseBound ∧
          l.memo.lastResortChases < lastResortBound
      · have hg := lastResortGate_KD (refs := refs) (D := D) (ctx := readCtx l.ctx)
          (memo := l.memo) (next := l.next) (bounded := true) hc (fun _ => hbound) hr'
        exact acceptedMoves_ne_nil_of_lastResort
          (producer_mem_lastResortMoves hs' hl (fun _ => hbound.2) hg) hm
      · have hg := lastResortGate_KD (refs := refs) (D := D) (ctx := readCtx l.ctx)
          (memo := l.memo) (next := l.next) (bounded := false) hc (fun h => nomatch h) hr'
        exact acceptedMoves_ne_nil_of_deferred
          (.inr (.inl (producer_mem_lastResortMoves hs' hl (fun h => nomatch h) hg))) hm

/-! ## A `KU` nothing explains -/

theorem splitsKU_readCtx {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {p : Sig.GTermPattern} : splitsKU registry D (readCtx ctx) p = splitsKU registry D ctx p := by
  unfold splitsKU
  rw [readCtx_idem]

/-- **The gate of a `KU` or an `In` the path has not chased**, under a structural carrier, where
the criteria do not split it: the raw attacker moves where no refinement engages for a `KU`, a
last resort, or a chase. -/
theorem premiseGate_KU_In {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {F : GFactPattern Sig} {next : Supply} {bounded backstops : Bool}
    (hF : (∃ u, F = .KU u ∧ splitsKU registry D ctx u = false) ∨ ∃ u, F = .In u)
    (hc : memo.chased.contains F = false)
    (hb : bounded = true → memo.chased.countP (fun G => factSkeleton G == factSkeleton F) <
      chaseBound) :
    premiseGate registry refs D ctx memo F next bounded backstops =
      if isAttackerFact F && !hasRefinement registry refs ctx F next then .noSource
      else if chasedLast refs F then .lastResort else .chase := by
  rw [← hasRefinement_readCtx (ctx := ctx)]
  unfold premiseGate Memo.chaseGate
  rcases hF with ⟨u, rfl, hs⟩ | ⟨u, rfl⟩
  · rw [← splitsKU_readCtx] at hs
    cases bounded <;> simp_all [isAttackerFact]
  · cases bounded <;> simp_all [isAttackerFact]

/-- **The gate of a last-resort `KU` or `In`** that the path has not chased, below the bounds,
worth chasing, where a refinement engages. -/
theorem lastResortGate_KU_In {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {F : GFactPattern Sig} {next : Supply} {bounded : Bool}
    (hF : (∃ u, F = .KU u ∧ splitsKU registry D ctx u = false) ∨ ∃ u, F = .In u)
    (hc : memo.chased.contains F = false)
    (hb : bounded = true → memo.chased.countP (fun G => factSkeleton G == factSkeleton F) <
      chaseBound ∧ memo.lastResortChases < lastResortBound)
    (hworth : lastResortWorth registry ctx F = true)
    (hr : hasRefinement registry refs ctx F next = true) :
    lastResortGate registry refs D ctx memo (lastResortWorth registry ctx) F next bounded =
      .chase := by
  rw [← hasRefinement_readCtx] at hr
  unfold lastResortGate Memo.chaseGate
  rcases hF with ⟨u, rfl, hs⟩ | ⟨u, rfl⟩
  · rw [← splitsKU_readCtx] at hs
    cases bounded
    · simp_all
    · have := hb rfl; simp_all [Nat.not_le.mpr this.2]
  · cases bounded
    · simp_all
    · have := hb rfl; simp_all [Nat.not_le.mpr this.2]

/-- The raw move for a `KU` is the search's move for the occurrence. -/
theorem eq_premiseMove_of_rawAttackerMove?_KU {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {u : Sig.GTermPattern} {s : TimeMetaId} {r : Reduction Sig}
    (h : rawAttackerMove? registry refs D ctx (.KU u) s = some r) :
    r = premiseMove refs ctx (.KU u) s := by
  unfold rawAttackerMove? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- **The search proposes the raw move of a tracked `KU` that its gate leaves to the rules**,
without a source table and over a carrier without a table of variants: below `rawChaseBound`, and
in the last tier (`backstops := false`) past it too.  Over such a carrier no split comes before
the chase (`kuSplit?_eq_none`). -/
theorem mem_rawAttackerMoves_KU {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {u : Sig.GTermPattern}
    {s : TimeMetaId} {r : Reduction Sig} (hv : registry.theory.variants = [])
    (hF : (GFactPattern.KU u, s) ∈ openPremises registry ctx)
    (hbound : backstops = true → memo.rawChases < rawChaseBound) (htab : D.table = [])
    (hg : premiseGate registry refs D ctx memo (.KU u) next bounded backstops = .noSource)
    (hr : rawAttackerMove? registry refs D ctx (.KU u) s = some r) :
    r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops := by
  unfold rawAttackerMoves
  refine List.mem_filterMap.mpr ⟨_, hF, ?_⟩
  have hnb : (backstops && decide (rawChaseBound ≤ memo.rawChases)) = false := by
    cases backstops
    · rfl
    · have := hbound rfl; simp; omega
  simp only [hnb, Bool.false_eq_true, ↓reduceIte, hg, Bool.not_true, hr, kuSplit?_eq_none hv]
  simp [tableKuLog?, htab]

/-- **The search withholds the chase of the fact `F`** (a `KU` or an `In`) at the leaf `l`: the
path chased it already; the search does not track it (`openPremises`); the criteria split the
`KU` (its arguments' `KU` are logged instead, `eagerSplitMoves`); a sending step that `inLog`
added already sent the `In` (`notSent`); its schema is a last resort that no refinement engages
for or that leaves it as trivial; no refinement engages for the `KU`, the model has no source
table (so the rules chase the `KU`, and past `rawChaseBound` the last tier takes that chase), and
the search reads the `KU` as trivial or concluded at every occurrence it tracks (`rawAttackerMove?`:
a message variable nothing constrains, a public name, an application the criteria split, a term a
recorded conclusion has).  The chase makes progress where every case of the sources adds a fact
or a step (`SourcesAddSlots`), which the sources of the scope do (`sourcesAddSlots_of_scope`): the
statements that read this take that as a hypothesis. -/
def FactWithheld (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) (F : GFactPattern Sig) : Prop :=
  l.memo.chased.contains F = true ∨
    (¬ ∃ s', (F, s') ∈ openPremises registry l.ctx) ∨
    (∃ u, F = .KU u ∧ splitsKU registry D l.ctx u = true) ∨
    (∃ u, F = .In u ∧ l.memo.inLogged.any (·.1 == u) = true) ∨
    (chasedLast refs F = true ∧ (hasRefinement registry refs l.ctx F l.next = false ∨
      lastResortWorth registry (readCtx l.ctx) F = false)) ∨
    (∃ u, F = .KU u ∧ hasRefinement registry refs l.ctx F l.next = false ∧
      (D.table ≠ [] ∨
        ∀ s', (F, s') ∈ openPremises registry l.ctx →
          rawAttackerMove? registry refs D l.ctx F s' = none))

/-- **A `KU` or an `In` the search does not withhold the chase of has a move** (`FactWithheld`),
from a supply that bounds the leaf: its chase by its source refinement or its rules
(`producerMoves`), by its last-resort schema (`lastResortMoves`), or, for a `KU` no refinement
engages for, by the rules (`rawAttackerMoves`).  Past `chaseBound` and `lastResortBound` the
tier of the deferred chases takes the chase (`deferredMoves`), and past `rawChaseBound` the last
tier takes it (`backstopMoves`).  The search accepts each move with progress, where every case
of the sources of `F` adds a fact or a step (`SourcesAddSlots`).  The carrier has no
table of variants, as in the scope, so no split of the `KU` comes before its chase by the rules
(`kuSplit?`). -/
theorem acceptedMoves_ne_nil_of_fact {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {F : GFactPattern Sig} (hv : registry.theory.variants = [])
    (hFk : (∃ u, F = .KU u) ∨ ∃ u, F = .In u)
    (hb : l.next.Bounds l.ctx) (hsrc : SourcesAddSlots registry refs l.next l.ctx F)
    (hcl : leafCloses registry l.ctx = false) (hw : ¬ FactWithheld registry refs D l F) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  simp only [FactWithheld, not_or, not_and, not_forall, not_not, Bool.not_eq_true,
    not_exists, exists_prop] at hw
  obtain ⟨hc, ⟨s', hs'⟩, hsplit, hsent, hlast, hraw⟩ := hw
  have hpos := positionsAtHead_of_leafCloses hcl
  have hF' := mem_factInState_of_openPremises hs'
  have hFr : ∀ u, F ≠ .Fr u := by
    intro u h; subst h; rcases hFk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  -- the gate's reading of `F`
  have hgF : ∀ X : Ctx Sig, readCtx X = readCtx l.ctx →
      (∃ u, F = .KU u ∧ splitsKU registry D X u = false) ∨ ∃ u, F = .In u := by
    intro X hX
    rcases hFk with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine .inl ⟨u, rfl, ?_⟩
      rw [← splitsKU_readCtx, hX, splitsKU_readCtx]
      exact hsplit u rfl
    · exact .inr ⟨u, rfl⟩
  have hnot : notSent l.memo (premiseMove refs l.ctx F s') = true := by
    unfold premiseMove
    split
    · rfl
    · split
      · rcases hFk with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · rfl
        · simpa [notSent] using hsent u rfl
      · rfl
  cases hl : chasedLast refs F
  · cases hr : (isAttackerFact F && !hasRefinement registry refs l.ctx F l.next)
    · -- chased by its refinement, or as a fact that is no attacker's
      obtain ⟨m, hm⟩ := accept_premiseMove (D := D) hb hpos hsrc hF'
      have hr' : (isAttackerFact F && !hasRefinement registry refs (readCtx l.ctx) F l.next) =
          false := by rw [hasRefinement_readCtx]; exact hr
      by_cases hcount : l.memo.chased.countP (fun G => factSkeleton G == factSkeleton F) <
          chaseBound
      · have hg : premiseGate registry refs D (readCtx l.ctx) l.memo F l.next true = .chase := by
          rw [premiseGate_KU_In (hgF _ (readCtx_idem _)) hc (fun _ => hcount), hr', hl]; rfl
        exact acceptedMoves_ne_nil_of_chase (mem_chaseMoves_of_mem_producerMoves
          (premiseMove_mem_producerMoves hs' hg hFr) hnot) hm
      · have hg : premiseGate registry refs D (readCtx l.ctx) l.memo F l.next false = .chase := by
          rw [premiseGate_KU_In (bounded := false) (hgF _ (readCtx_idem _)) hc
            (fun h => nomatch h), hr', hl]; rfl
        exact acceptedMoves_ne_nil_of_deferred
          (.inl ⟨premiseMove_mem_producerMoves hs' hg hFr, hnot⟩) hm
    · -- a `KU` no refinement engages for: by the rules
      have hku : ∃ u, F = .KU u := by
        rcases hFk with h | ⟨u, rfl⟩
        · exact h
        · simp [isAttackerFact] at hr
      have hnr : hasRefinement registry refs l.ctx F l.next = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr; exact hr.2
      obtain ⟨u, rfl⟩ := hku
      obtain ⟨htab, s'', hs'', hmv⟩ := hraw u rfl hnr
      obtain ⟨r, hrv⟩ := Option.ne_none_iff_exists'.mp hmv
      have hF'' := mem_factInState_of_openPremises hs''
      obtain ⟨m, hm⟩ := accept_premiseMove (D := D) hb hpos hsrc hF''
      rw [← eq_premiseMove_of_rawAttackerMove?_KU hrv] at hm
      by_cases hraws : l.memo.rawChases < rawChaseBound
      · by_cases hcount : l.memo.chased.countP
            (fun G => factSkeleton G == factSkeleton (GFactPattern.KU u)) < chaseBound
        · have hg : premiseGate registry refs D l.ctx l.memo (.KU u) l.next true = .noSource := by
            rw [premiseGate_KU_In (.inl ⟨u, rfl, hsplit u rfl⟩) hc (fun _ => hcount), hr]; rfl
          exact acceptedMoves_ne_nil_of_raw
            (mem_rawAttackerMoves_KU hv hs'' (fun _ => hraws) htab hg hrv) hm
        · have hg : premiseGate registry refs D l.ctx l.memo (.KU u) l.next false = .noSource := by
            rw [premiseGate_KU_In (bounded := false) (.inl ⟨u, rfl, hsplit u rfl⟩) hc
              (fun h => nomatch h), hr]; rfl
          exact acceptedMoves_ne_nil_of_deferred
            (.inr (.inr (mem_rawAttackerMoves_KU hv hs'' (fun _ => hraws) htab hg hrv))) hm
      · -- past `rawChaseBound`: the last tier
        have hg : premiseGate registry refs D l.ctx l.memo (.KU u) l.next false false =
            .noSource := by
          rw [premiseGate_KU_In (bounded := false) (backstops := false)
            (.inl ⟨u, rfl, hsplit u rfl⟩) hc (fun h => nomatch h), hr]; rfl
        exact acceptedMoves_ne_nil_of_backstop
          (.inr (.inr (.inr (mem_rawAttackerMoves_KU hv hs'' (fun h => nomatch h) htab hg
            hrv)))) hm
  · -- a last-resort schema
    obtain ⟨hr0, hworth0⟩ := hlast hl
    have hworth : lastResortWorth registry (readCtx l.ctx) F = true := by simpa using hworth0
    have hr' : hasRefinement registry refs (readCtx l.ctx) F l.next = true := by
      rw [hasRefinement_readCtx]; simpa using hr0
    obtain ⟨m, hm⟩ := accept_producer (D := D) hb hsrc hF'
    by_cases hbound : l.memo.chased.countP (fun G => factSkeleton G == factSkeleton F) <
        chaseBound ∧ l.memo.lastResortChases < lastResortBound
    · have hg := lastResortGate_KU_In (refs := refs) (D := D) (ctx := readCtx l.ctx)
        (memo := l.memo) (next := l.next) (bounded := true) (hgF _ (readCtx_idem _)) hc
        (fun _ => hbound) hworth hr'
      exact acceptedMoves_ne_nil_of_lastResort
        (producer_mem_lastResortMoves hs' hl (fun _ => hbound.2) hg) hm
    · have hg := lastResortGate_KU_In (refs := refs) (D := D) (ctx := readCtx l.ctx)
        (memo := l.memo) (next := l.next) (bounded := false) (hgF _ (readCtx_idem _)) hc
        (fun h => nomatch h) hworth hr'
      exact acceptedMoves_ne_nil_of_deferred
        (.inr (.inl (producer_mem_lastResortMoves hs' hl (fun h => nomatch h) hg))) hm

open SolvedForm in
/-- **What the check reports unexplained is a `KU` or a `KD`**: the condition on attacker facts
reads those alone, an `In` and a logged `K` by the `KU` of their message. -/
theorem unexplained_KU_or_KD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (h : leafFailure registry refs D lemmas l = .ok (some (.goal (.attacker (.unexplained F s))))) :
    (∃ t, F = .KU t) ∨ ∃ t, F = .KD t := by
  obtain ⟨cert, he⟩ := explainedFailure_of_leafFailure h
  rw [explainedFailure_eq] at he
  dsimp only at he
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
  cases hfe
  rcases orElse_eq_some' hf with h1 | h2
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | factInState G s' =>
        cases G <;> simp only at hcv <;> (repeat' split at hcv) <;>
          first
            | (cases hcv; exact .inl ⟨_, rfl⟩)
            | (cases hcv; exact .inr ⟨_, rfl⟩)
            | cases hcv
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a <;> (try simp only at hcv) <;> (repeat' split at hcv) <;>
              first | (cases hcv; exact .inl ⟨_, rfl⟩) | (cases hcv; done) | contradiction
        | _ => cases hcv
    | chain _ _ _ _ =>
        dsimp only at hcv
        split at hcv <;> cases hcv
    | _ => cases hcv
  · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
    obtain ⟨⟨G, i⟩, -, h4⟩ := List.exists_of_findSome?_eq_some h3
    cases G <;> simp only at h4 <;> (repeat' split at h4) <;>
      first | (cases h4; exact .inl ⟨_, rfl⟩) | (cases h4; exact .inr ⟨_, rfl⟩) | cases h4

/-! ## The origin of a logged `KU` at a slot without a step -/

/-- A slot at which the expansion records no rule has no node. -/
theorem node_not_mem_of_hasRuleAt {ctx : Ctx Sig} {s : TimeMetaId}
    (h : hasRuleAt (readCtx ctx) s = false) (n : Node Sig) : Constraint.node s n ∉ ctx := by
  intro hn
  have hr : Constraint.ruleAt n.rule s ∈ readCtx ctx :=
    mem_readCtx_of_record hn (by simp [Node.record])
  have : hasRuleAt (readCtx ctx) s = true :=
    List.any_eq_true.mpr ⟨_, hr, by simp⟩
  rw [h] at this
  cases this

theorem nodesAt_eq_nil_of_hasRuleAt {ctx : Ctx Sig} {s : TimeMetaId}
    (h : hasRuleAt (readCtx ctx) s = false) : nodesAt ctx s = [] := by
  cases hn : nodesAt ctx s with
  | nil => rfl
  | cons n ns =>
      exfalso
      have hm : n ∈ nodesAt ctx s := hn ▸ List.mem_cons_self
      unfold nodesAt at hm
      obtain ⟨c, hc, hcv⟩ := List.mem_filterMap.mp hm
      cases c with
      | node u m =>
          simp only at hcv
          split at hcv
          · rename_i hu
            cases hcv
            exact node_not_mem_of_hasRuleAt h _ (hu ▸ hc)
          · cases hcv
      | _ => cases hcv

/-- A case that adds a node the context lacks progresses. -/
theorem progresses_of_mem_node {ctx rc : Ctx Sig} {next : Supply} {k : Constraint Sig}
    {new : Ctx Sig} (hk : k ∈ new) (hkn : k.isNode = true) (hn : k ∉ ctx) :
    progresses ctx [next.case new ctx] rc = true := by
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
    List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k, hk, by simp [hkn, hn]⟩

/-- **The checker takes the cases of the rules for the origin of an action at a slot without a
node**. -/
theorem checkSolveActionReduction_of_hasRuleAt {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hr : hasRuleAt (readCtx ctx) s = false) :
    checkSolveActionReduction registry next ctx s A =
      some (actionOriginBranches registry next ctx A s) := by
  unfold checkSolveActionReduction
  rw [show ctx.expand.contains (Constraint.observed A s) = true from
    List.contains_iff_mem.mpr hobs, nodesAt_eq_nil_of_hasRuleAt hr]
  rfl

/-- **Every case of the rules for the origin of an action at a slot without a node progresses**:
the case adds a node at the slot, and the context contains no node there. -/
theorem actionOriginBranches_progress {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (hr : hasRuleAt (readCtx ctx) s = false) :
    ∀ c ∈ actionOriginBranches registry next ctx A s, progresses ctx [c] (readCtx ctx) = true := by
  intro c hc
  unfold actionOriginBranches at hc
  obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨ap, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · cases hc
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine progresses_of_mem_node (k := .node s (Node.ofSubst lr (u.1.toSubstOffset
      (max (metaCeil A.metas) next.term)))) ?_ rfl (node_not_mem_of_hasRuleAt hr _)
    simp [withExploit, unifiedRuleBody, matchedRuleBody]

/-- **The origin of an action at a slot without a node is accepted**, without a source table:
every case adds a node at the slot, which the context lacks. -/
theorem accept_solveAction {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hr : hasRuleAt (readCtx ctx) s = false)
    (htab : D.table = []) :
    ∃ m, searchAccept registry refs D next ctx (.solveAction s A) = some m := by
  refine accept_of_progress (cases := actionOriginBranches registry next ctx A s) ?_
    (actionOriginBranches_progress hr)
  show ((tableSolveActionCases? registry D.table next ctx s A).orElse fun _ =>
    checkSolveActionReduction registry next ctx s A) = _
  rw [htab]
  simp only [tableSolveActionCases?, Option.orElse_none]
  exact checkSolveActionReduction_of_hasRuleAt hobs hr

/-- **The fact a logged `KU` comes from is accepted**: its case places the `KU` in a state at a new
slot, where every rule logging `KU` concludes it. -/
theorem accept_kuFact {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} {s : TimeMetaId} (hb : next.Bounds ctx)
    (hobs : Constraint.observed (.KU t) s ∈ readCtx ctx) (hk : registry.kuConcludedB = true) :
    ∃ m, searchAccept registry refs D next ctx (.kuFact t s) = some m := by
  refine accept_of_progress (cases := [next.case [Constraint.factInState (.KU t) ⟨next.slot⟩,
    Constraint.ltIdx s ⟨next.slot⟩,
    Constraint.adjacent s ⟨next.slot⟩ ⟨next.slot + 1⟩] ctx]) ?_ ?_
  · show checkKuFactReduction registry next ctx t s = _
    unfold checkKuFactReduction
    rw [show (RegistryEvidence.ofChecks registry).kuConcluded = true from hk,
      show ctx.expand.contains (Constraint.observed (.KU t) s) = true from
        List.contains_iff_mem.mpr hobs]
    rfl
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact progresses_of_fresh hb (k := .factInState (.KU t) ⟨next.slot⟩) List.mem_cons_self
      (d := ⟨next.slot⟩) (by simp [Constraint.timeMetas]) (Nat.le_refl _)

/-- **The origins of the observations of the expansion are proposed**, newest first. -/
theorem mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool} {ctx : Ctx Sig}
    {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool}
    {A : GActionPattern Sig} {s : TimeMetaId} {r : Reduction Sig}
    (hobs : Constraint.observed A s ∈ readCtx ctx)
    (h : originMove? settled (readCtx ctx) A s (.solveAction s A) kdF tab = some r) :
    r ∈ actionOriginMoves settled ctx kdF tab := by
  unfold actionOriginMoves
  dsimp only
  have hobs' : (A, s) ∈ observedList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, hobs, rfl⟩
  by_cases hn : (A, s) ∈ dedupFirst (observedList (readCtx ctx))
  · exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨(A, s), hn, h⟩)
  · refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(A, s), hobs', ?_⟩)
    simp only [List.contains_iff_mem, hn, ↓reduceIte]
    exact h

/-- A member of a list is in its filter or in the filter by the negation. -/
theorem mem_filter_or {α : Type} {p : α → Bool} {l : List α} {x : α} (h : x ∈ l) :
    x ∈ l.filter p ∨ x ∈ l.filter (not ∘ p) := by
  cases hp : p x
  · exact .inr (List.mem_filter.mpr ⟨h, by simp [hp]⟩)
  · exact .inl (List.mem_filter.mpr ⟨h, hp⟩)

/-- **An origin `kuDiscipline` keeps is a chase**: one on `KU` of a term the search does not read
as trivial, and, among the goal's own, one the bookkeeping does not exclude. -/
theorem mem_chaseMoves_of_origin {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves (kuSettled registry D ctx) ctx (kdForbidden D)
      (fun t s => (tableSolveActionCases? registry D.table next ctx s (.KU t)).isSome))
    (hkeep : ∀ p, kuOriginOf r = some p →
      !unconstrainedMeta (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1)
          (freshMetasR (ctxDefs registry.theory (readCtx ctx))
            ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx)) p &&
        !publicName (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = true)
    (hs : notSent memo r = true) :
    r ∈ chaseMoves registry refs D ctx memo next := by
  unfold chaseMoves
  generalize hkd : kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  have hin : r ∈ origins ∨ r ∈ freshKU ∨ r ∈ kuOrigins := by
    unfold kuDiscipline at hkd
    dsimp only at hkd
    split at hkd
    · cases hkd
      exact .inl h
    · simp only [List.partition_eq_filter_filter, Prod.mk.injEq] at hkd
      obtain ⟨rfl, rfl, rfl⟩ := hkd
      have hk : r ∈ (actionOriginMoves (kuSettled registry D ctx) ctx (kdForbidden D)
          (fun t s => (tableSolveActionCases? registry D.table next ctx s (.KU t)).isSome)).filter
          (fun r => match kuOriginOf r with
            | some p => !unconstrainedMeta (ctxDefs registry.theory (readCtx ctx))
                  ((ctxDefs registry.theory (readCtx ctx)).length + 1)
                  (freshMetasR (ctxDefs registry.theory (readCtx ctx))
                    ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx)) p &&
                !publicName (ctxDefs registry.theory (readCtx ctx))
                  ((ctxDefs registry.theory (readCtx ctx)).length + 1) p
            | none => true) := by
        refine List.mem_filter.mpr ⟨h, ?_⟩
        cases hp : kuOriginOf r with
        | none => rfl
        | some p => exact hkeep p hp
      cases ho : kuOriginOf r with
      | none => exact .inl (List.mem_filter.mpr ⟨hk, by simp [ho]⟩)
      | some p =>
          exact .inr (mem_filter_or (List.mem_filter.mpr ⟨hk, by simp [ho]⟩))
  generalize List.partition _ (formulaMoves ctx memo) = fe
  obtain ⟨late, early⟩ := fe
  dsimp only
  simp only [List.partition_eq_filter_filter, List.mem_append]
  rcases hin with hin | hin | hin
  · have hm : r ∈ List.filter (notSent memo) (origins ++ freshKU ++ rewriteFactMoves ctx
        registry.theory.constructorStructural
        (if registry.theory.constructorStructural = true then mergeRenaming registry ctx else [])
        (memo.explained ctx) ++ producerMoves registry refs D ctx memo next) :=
      List.mem_filter.mpr ⟨by simp [hin], hs⟩
    cases hd : memo.derivedTarget ctx r
    · exact .inl (.inl (.inl (.inr (List.mem_filter.mpr ⟨hm, by simp [hd]⟩))))
    · exact .inl (.inr (List.mem_filter.mpr ⟨hm, hd⟩))
  · have hm : r ∈ List.filter (notSent memo) (origins ++ freshKU ++ rewriteFactMoves ctx
        registry.theory.constructorStructural
        (if registry.theory.constructorStructural = true then mergeRenaming registry ctx else [])
        (memo.explained ctx) ++ producerMoves registry refs D ctx memo next) :=
      List.mem_filter.mpr ⟨by simp [hin], hs⟩
    cases hd : memo.derivedTarget ctx r
    · exact .inl (.inl (.inl (.inr (List.mem_filter.mpr ⟨hm, by simp [hd]⟩))))
    · exact .inl (.inr (List.mem_filter.mpr ⟨hm, hd⟩))
  · exact .inl (.inl (.inr hin))

/-- **The search withholds the origin of the `KU t` logged at `#s`**, a slot at which the
expansion records no rule, at the leaf `l`: a source table, whose entries the origin takes; the
criteria settle the `KU` otherwise (its split, or an older logging it is merged into:
`kuSettled`); the search reads it as trivial (a message variable nothing constrains, a public
name: `kuDiscipline`); or, where the criteria do not forbid deconstructing it, the `KU` is in a
state after the slot already, as the fact it comes from (`kuFact`) adds it, whose chase the search
withholds (`FactWithheld`). -/
def KUOriginWithheld (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) (t : Sig.GTermPattern) (s : TimeMetaId) : Prop :=
  D.table ≠ [] ∨ kuSettled registry D l.ctx t s = true ∨
    (unconstrainedMeta (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)
        (freshMetasR (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (readCtx l.ctx)) t = true ∨
      publicName (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) t = true) ∨
    (kdForbidden D t = false ∧
      (∃ p, Constraint.factInState (.KU t) p ∈ readCtx l.ctx ∧
        Constraint.ltIdx s p ∈ readCtx l.ctx) ∧ FactWithheld registry refs D l (.KU t))

/-- **The search withholds the origin of the `K t` logged at `#s`**, a slot at which the expansion
records no rule: a source table, or a sending step `inLog` added there (`notSent`). -/
def KOriginWithheld (D : CriteriaData Sig) (l : OpenLeaf Sig) (s : TimeMetaId) : Prop :=
  D.table ≠ [] ∨ l.memo.inLogSlots.contains s = true

/-- **A `KU` logged at a slot without a rule has a move, unless the search withholds its origin**
(`KUOriginWithheld`), from a supply that bounds the leaf, where every rule that logs a `KU`
concludes it: the fact it comes from (`kuFact`), its origin by the rules where the criteria forbid
deconstructing it (`solveAction`), or, where the `KU` is in a state after the slot already, its
chase (over a carrier without a table of variants: `acceptedMoves_ne_nil_of_fact`). -/
theorem acceptedMoves_ne_nil_of_kuOrigin {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {t : Sig.GTermPattern} {s : TimeMetaId} (hv : registry.theory.variants = [])
    (hb : l.next.Bounds l.ctx) (hsrc : SourcesAddSlots registry refs l.next l.ctx (.KU t))
    (hcl : leafCloses registry l.ctx = false) (hkc : registry.kuConcludedB = true)
    (hobs : Constraint.observed (.KU t) s ∈ readCtx l.ctx)
    (hrule : hasRuleAt (readCtx l.ctx) s = false)
    (hw : ¬ KUOriginWithheld registry refs D l t s) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  simp only [KUOriginWithheld, not_or, not_and, not_not, Bool.not_eq_true, ne_eq] at hw
  obtain ⟨htab, hset, ⟨hunc, hpub⟩, hrest⟩ := hw
  have htab' : D.table = [] := by simpa using htab
  have hkeep : ∀ r, kuOriginOf r = some t → ∀ p, kuOriginOf r = some p →
      (!unconstrainedMeta (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)
          (freshMetasR (ctxDefs registry.theory (readCtx l.ctx))
            ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (readCtx l.ctx)) p &&
        !publicName (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p) = true := by
    intro r ht p hp
    rw [ht] at hp
    cases hp
    simp [hunc, hpub]
  have htabf : ∀ u j, (tableSolveActionCases? registry D.table l.next l.ctx j
      (.KU u)).isSome = false := by
    intro u j; rw [htab']; rfl
  -- what `originMove?` gives the logged `KU`
  have hrule' : hasRuleAt (readCtx (readCtx l.ctx)) s = false := by rw [readCtx_idem]; exact hrule
  cases hkd : kdForbidden D t
  · have hreach := hrest hkd
    by_cases hre : ∃ p, Constraint.factInState (.KU t) p ∈ readCtx l.ctx ∧
        Constraint.ltIdx s p ∈ readCtx l.ctx
    · exact acceptedMoves_ne_nil_of_fact hv (.inl ⟨t, rfl⟩) hb hsrc hcl (hreach hre)
    · have horig : originMove? (kuSettled registry D l.ctx) (readCtx l.ctx) (.KU t) s
          (.solveAction s (.KU t)) (kdForbidden D) (fun u j =>
            (tableSolveActionCases? registry D.table l.next l.ctx j (.KU u)).isSome) =
          some (.kuFact t s) := by
        unfold originMove?
        simp only [hrule', Bool.false_eq_true, ↓reduceIte, hset, hkd, htabf, Bool.or_false]
        split
        · rename_i hc
          exfalso
          obtain ⟨c, hmem, hcv⟩ := List.any_eq_true.mp hc
          cases c with
          | factInState G p =>
              cases G with
              | KU u =>
                  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcv
                  obtain ⟨rfl, hlt⟩ := hcv
                  rw [readCtx_idem] at hmem hlt
                  exact hre ⟨p, hmem, hlt⟩
              | _ => cases hcv
          | _ => cases hcv
        · rfl
      obtain ⟨m, hm⟩ := accept_kuFact (refs := refs) (D := D) hb hobs hkc
      exact acceptedMoves_ne_nil_of_chase
        (mem_chaseMoves_of_origin (mem_actionOriginMoves hobs horig)
          (hkeep _ rfl) rfl) hm
  · have horig : originMove? (kuSettled registry D l.ctx) (readCtx l.ctx) (.KU t) s
        (.solveAction s (.KU t)) (kdForbidden D) (fun u j =>
          (tableSolveActionCases? registry D.table l.next l.ctx j (.KU u)).isSome) =
        some (.solveAction s (.KU t)) := by
      unfold originMove?
      simp only [hrule', Bool.false_eq_true, ↓reduceIte, hset, hkd, Bool.true_or]
    obtain ⟨m, hm⟩ := accept_solveAction (refs := refs) (next := l.next) hobs hrule htab'
    exact acceptedMoves_ne_nil_of_chase
      (mem_chaseMoves_of_origin (mem_actionOriginMoves hobs horig) (hkeep _ rfl) rfl) hm

/-- **A `K` logged at a slot without a rule has a move, unless the search withholds its origin**
(`KOriginWithheld`): its origin by the rules, the sending step (`solveAction`). -/
theorem acceptedMoves_ne_nil_of_kOrigin {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (hobs : Constraint.observed (.K t) s ∈ readCtx l.ctx)
    (hrule : hasRuleAt (readCtx l.ctx) s = false)
    (hw : ¬ KOriginWithheld D l s) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  simp only [KOriginWithheld, not_or, Bool.not_eq_true, ne_eq, not_not] at hw
  obtain ⟨htab, hsent⟩ := hw
  have hrule' : hasRuleAt (readCtx (readCtx l.ctx)) s = false := by rw [readCtx_idem]; exact hrule
  have horig : originMove? (kuSettled registry D l.ctx) (readCtx l.ctx) (.K t) s
      (.solveAction s (.K t)) (kdForbidden D) (fun u j =>
        (tableSolveActionCases? registry D.table l.next l.ctx j (.KU u)).isSome) =
      some (.solveAction s (.K t)) := by
    unfold originMove?
    simp only [hrule', Bool.false_eq_true, ↓reduceIte]
  obtain ⟨m, hm⟩ := accept_solveAction (refs := refs) (next := l.next) hobs hrule htab
  exact acceptedMoves_ne_nil_of_chase
    (mem_chaseMoves_of_origin (mem_actionOriginMoves hobs horig) (fun _ h => nomatch h)
      (by simp only [notSent, hsent, Bool.not_false])) hm

/-- **The leaf places the `KU t` it needs at `#s`**: in a state there, or as the message of an `In`
in a state there; or it logs the `KU t`, or the `K t`, at `#s`, where the expansion records no
rule.  Every `KU` the check reports unexplained is placed so (`kuPlaced_of_leafFailure`, in
`Completeness.lean`). -/
def KUPlaced (l : OpenLeaf Sig) (t : Sig.GTermPattern) (s : TimeMetaId) : Prop :=
  Constraint.factInState (.KU t) s ∈ readCtx l.ctx ∨
    Constraint.factInState (.In t) s ∈ readCtx l.ctx ∨
    (Constraint.observed (.KU t) s ∈ readCtx l.ctx ∧ hasRuleAt (readCtx l.ctx) s = false) ∨
    (Constraint.observed (.K t) s ∈ readCtx l.ctx ∧ hasRuleAt (readCtx l.ctx) s = false)

/-- **The search withholds every move for the `KU t` the leaf needs at `#s`**, which the leaf
places there (`KUPlaced`): the chase of the `KU t` the leaf places in a state at `#s`, if it does,
and of the `In t` it places there (`FactWithheld`), and the origin of the `KU t`, or of the
`K t`, it logs at `#s` where the expansion records no rule there (`KUOriginWithheld`,
`KOriginWithheld`). -/
def KUWithheld (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) (t : Sig.GTermPattern) (s : TimeMetaId) : Prop :=
  KUPlaced l t s ∧
    (Constraint.factInState (.KU t) s ∈ readCtx l.ctx →
      FactWithheld registry refs D l (.KU t)) ∧
    (Constraint.factInState (.In t) s ∈ readCtx l.ctx →
      FactWithheld registry refs D l (.In t)) ∧
    (Constraint.observed (.KU t) s ∈ readCtx l.ctx → hasRuleAt (readCtx l.ctx) s = false →
      KUOriginWithheld registry refs D l t s) ∧
    (Constraint.observed (.K t) s ∈ readCtx l.ctx → hasRuleAt (readCtx l.ctx) s = false →
      KOriginWithheld D l s)

/-- **A `KU` the leaf places has a move, unless the search withholds every move for it**
(`KUWithheld`), where every rule that logs a `KU` concludes it and every case of the sources adds
a fact or a step: the chase of the `KU`, or of the `In` it is needed for, that the leaf places in
a state (`acceptedMoves_ne_nil_of_fact`), or the origin of the `KU` or the `K` it logs at a slot
without a rule (`acceptedMoves_ne_nil_of_kuOrigin`, `acceptedMoves_ne_nil_of_kOrigin`), over a
carrier without a table of variants, as in the scope. -/
theorem acceptedMoves_ne_nil_of_unexplained {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {t : Sig.GTermPattern} {s : TimeMetaId} (hv : registry.theory.variants = [])
    (hb : l.next.Bounds l.ctx) (hsrc : ∀ F, SourcesAddSlots registry refs l.next l.ctx F)
    (hcl : leafCloses registry l.ctx = false) (hkc : registry.kuConcludedB = true)
    (hp : KUPlaced l t s) (hw : ¬ KUWithheld registry refs D l t s) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  simp only [KUWithheld, hp, true_and, not_and_or, Classical.not_imp] at hw
  rcases hw with ⟨-, h⟩ | ⟨-, h⟩ | ⟨ho, hr, h⟩ | ⟨ho, hr, h⟩
  · exact acceptedMoves_ne_nil_of_fact hv (.inl ⟨t, rfl⟩) hb (hsrc _) hcl h
  · exact acceptedMoves_ne_nil_of_fact hv (.inr ⟨t, rfl⟩) hb (hsrc _) hcl h
  · exact acceptedMoves_ne_nil_of_kuOrigin hv hb (hsrc _) hcl hkc ho hr h
  · exact acceptedMoves_ne_nil_of_kOrigin ho hr h

end AttackerMoves

end Tamalean.Core.Refutation.Search
