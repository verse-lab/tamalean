module

public import Tamalean.Core.Search.ReachedSound
public import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.GoalReader
import Tamalean.Core.Proof.Checker.KdChainsSound
import Tamalean.Core.Normalized.NodeNormalSound
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Checker.RefutationCheckerSound

/-!
# Moves at a leaf whose goals are open: chains, chases of facts

The statement of progress (`SearchReachable.move_of_unsolved`, `Completeness.lean`) needs, for
each way a leaf fails the solved check, that `acceptedMoves` offers a move there.  This module
gives that for the failures that a chain or a chase of a fact answers, where the search does not
withhold the move, and names what withholds it.

**The search's tiers.**  `acceptedMoves` keeps the moves of `rankedMoves` whose data apply no
destructor and have every application at its symbol's arity (`Reduction.dataChecked`), and every
generator proposes only such moves (the saturation tests them, the others supply no data of
their own): so the two are one list
(`acceptedMoves_eq_rankedMoves`).  `rankedMoves` returns the first tier that offers a move, each
tier before the chases offering one alone; so where it offers none, no tier offers one
(`tiers_eq_nil`), and a move that a tier proposes and the search accepts
(`FormulaMoves.searchAccept`: the checker's cases, pruned, with progress, or none left) is a move
(`acceptedMoves_ne_nil_of_chase`, and lemmas for the moves for a leaf that is not yet a trace, the raw attacker moves, the deferred chases, and the last tier, which takes the
moves that the loop backstops deferred: `acceptedMoves_ne_nil_of_backstop`,
`…_of_backstopInstance`).  `FormulaMoves.lean` proves that the tiers before the chases propose
such data, and proves the acceptance.

**A case progresses** when it adds a constraint at a slot from the supply on, which a supply that
bounds the context is above (`progresses_of_fresh`): the solution of an open position adds its
provider's edge or a chain from a new step (`accept_solvePremise`).

**An open chain** (`acceptedMoves_ne_nil_of_openChainAt`) the search does not read as waiting:
the solution of its receiving step's `Out` premise, or its next step, which the last tier takes
past `chainDepthBound`.  The checker accepts the step where the first nodes at the chain's slots
carry `KD` at its positions (`ChainAtKD`), which every chain of an open leaf has (from the
invariant's `ChainsAtKD`).  The search reads a chain as waiting where the check reads its start
as a message variable (`chainWaitsAt?_eq_none`, in `ProgressMoves.lean`), which, where the
criteria order deconstruction before construction, the check reports as a `KD` of a message
variable, not as an open chain.

**A premise position no step supplies** (`acceptedMoves_ne_nil_of_unsuppliedAt`): the search's
last tier proposes a move for every such goal of the reader (`supplyMoves`), whatever the path's
bookkeeping says: the solution of the premise position.  The earlier tiers take the moves for the
goals that the bookkeeping does not defer.  A premise position belongs to the first node at its
slot, at a leaf that the leaf test leaves open, because one rule is recorded at a slot
(`headPosition_of_leafCloses`).

**A `KU` or a `KD` nothing explains** (`acceptedMoves_ne_nil_of_explainMoves`): the search's last
tier proposes a move for every goal of the reader that nothing explains (`explainMoves`), whatever
the bookkeeping, the criteria or the search's readings say: the origin of the logging of a `KU`
premise, and the solution at its premise position of the `KU`, of the `In` it is needed for, or of
the `KD`, that a node of the leaf has as a premise (`positionMoves`); and, at a slot without a rule,
the origin of a logged `KU` or `K` (`solveAction`).  Nothing else is reported unexplained but a `KU`
or a `KD` (`unexplained_KU_or_KD`).  `ProgressMoves.lean` proves the moves
(`acceptedMoves_ne_nil_of_unexplained`, `…_of_unexplainedKD`), and `Completeness.lean` that the leaf
places every such fact in one of those ways (`KUPlaced`, `kuPlaced_of_leafFailure`,
`kdPlaced_of_leafFailure`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace AttackerMoves

open FormulaMoves (dck_of_mem_filterMap mem_of_mem_dedupFirstAux dck_of_substitutionMove?
  dck_of_groupSolveMove? dck_of_mem_collisionMoves
  dck_of_mem_eagerMoves dck_of_mem_equationMoves dck_of_saturationStep? searchAccept
  searchAccept_fst progresses_case progresses_filter)

/-- Splits a hypothesis `h : (match … with …) = some r` down to its cases, and closes each:
`none = some r` is absurd, and `some r' = some r` names a reduction other than an instance, which
supplies no data. -/
macro "dco_cases " h:ident : tactic =>
  `(tactic| (repeat' (first
    | (cases $h:ident; done)
    | (cases $h:ident; ((repeat' split) <;> rfl))
    | (obtain ⟨-, $h:ident⟩ := $h:ident)
    | (simp only [Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at $h:ident)
    | ((try dsimp only at $h:ident); split at $h:ident))))

/-! ## The data of the moves the generators propose

Those of the tiers before the chases are proved in `FormulaMoves.lean`. -/

theorem dck_of_nameTermMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : nameTermMove? registry ctx next = some m) :
    m.1.dataChecked = true := by
  unfold nameTermMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hd := (List.mem_filter.mp hr).2
  cases r <;> simp only at h <;> try cases h
  all_goals
    split at h
    · split at h
      · cases h
      · cases h
        exact hd
    · cases h

theorem dck_of_evaluationMove? {registry : GRuleRegistry Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry ctx next = some m) : m.1.dataChecked = true := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataChecked = true) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.dataChecked = true) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.dataChecked = true := by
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
    · exact dck_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl

theorem dck_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataChecked = true := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · exact dck_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> rcases List.mem_append.mp h with h | h <;>
      (obtain ⟨hc, h⟩ := List.mem_ite_nil_right.mp h
       rw [List.mem_singleton.mp h]
       simp only [Bool.and_eq_true] at hc
       exact hc.2)

theorem dck_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataChecked = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dck_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataChecked = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dck_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataChecked = true := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem dck_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataChecked = true := by
  unfold chainMoves at h
  exact dck_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dck_of_mem_formulaMoves {T : GTheory Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ formulaMoves T ctx memo) : r.dataChecked = true := by
  unfold formulaMoves at h
  refine dck_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem dck_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataChecked = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled ctx A s (.solveAction s A) kdF tab =
      some r → r.dataChecked = true := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact dck_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact dck_of_mem_filterMap (fun _ _ h => by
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

theorem dck_premiseMove {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : premiseMove ctx F s = some r) : r.dataChecked = true := by
  unfold premiseMove at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem dck_of_mem_producerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) :
    r.dataChecked = true := by
  unfold producerMoves at h
  dsimp only at h
  obtain ⟨_, -, hr⟩ := List.mem_filterMap.mp h
  exact dck_premiseMove hr

/-- What a partition puts in either part is in the list. -/
theorem mem_of_partition {α : Type} {p : α → Bool} {l a b : List α} {x : α}
    (h : l.partition p = (a, b)) (hx : x ∈ a ∨ x ∈ b) : x ∈ l := by
  rw [List.partition_eq_filter_filter, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases hx with hx | hx <;> exact (List.mem_filter.mp hx).1

theorem dck_of_mem_chaseMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry D ctx memo next) : r.dataChecked = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves registry.theory ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.dataChecked = true :=
    fun _ hx => dck_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.dataChecked = true :=
    fun _ hx => dck_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.dataChecked = true := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact dck_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact dck_of_mem_falsumMoves h
  · exact dck_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dck_of_mem_completionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry ctx memo) :
    r.dataChecked = true := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dck_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dck_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dck_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact dck_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · obtain ⟨_, _, _, _, rfl⟩ := mem_groupAtomMoves h
    rfl

/-- The split before a `KU` is chased splits a term on its variants where it stands
(`variants t t`), a term it tests (`Reduction.dataChecked`). -/
theorem dck_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) :
    r.dataChecked = true := by
  unfold kuSplit? at h
  dsimp only at h
  repeat' split at h
  all_goals (try cases h)
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true'] at hc
  simpa using hc.2

/-- **No `KU` is split before its chase over a carrier without a table of variants**
(`kuSplit?`): the split reads the table. -/
theorem kuSplit?_eq_none {registry : GRuleRegistry Sig} (hv : registry.theory.variants = [])
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {t : Sig.GTermPattern} :
    kuSplit? registry D ctx memo t = none := by
  unfold kuSplit?
  simp [hv]

/-- **The move for a logged `KU` that no source solves is its origin** (`rawLoggedKUMove?`). -/
theorem eq_of_rawLoggedKUMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} {s : TimeMetaId} {r : Reduction Sig}
    (h : rawLoggedKUMove? registry D ctx t s = some r) : r = .solveAction s (.KU t) := by
  unfold rawLoggedKUMove? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- **A move of `rawAttackerMoves` for a logged `KU`** has a property that every origin and every
split on variants of a logged `KU` has. -/
theorem of_mem_rawLogged {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {P : Reduction Sig → Prop} (hsa : ∀ s A, P (.solveAction s A))
    (hks : ∀ t s r, (t, s) ∈ loggedKUGoals ctx (readCtx ctx) →
      kuSplit? registry D ctx memo t = some r → P r) {c : Prop} [Decidable c]
    {r : Reduction Sig}
    (h : r ∈ (if c then [] else (loggedKUGoals ctx (readCtx ctx)).filterMap fun (t, s) =>
      (rawLoggedKUMove? registry D ctx t s).map fun r =>
        (kuSplit? registry D ctx memo t).getD r)) : P r := by
  split at h
  · cases h
  · obtain ⟨⟨t, s⟩, hts, h⟩ := List.mem_filterMap.mp h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    cases hk : kuSplit? registry D ctx memo t with
    | some r₀ => rw [Option.getD_some]; exact hks _ _ _ hts hk
    | none => rw [Option.getD_none, eq_of_rawLoggedKUMove? hr']; exact hsa _ _

theorem dck_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {bounded backstops : Bool}
    {r : Reduction Sig} (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    r.dataChecked = true := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact of_mem_rawLogged (fun _ _ => rfl) (fun _ _ _ _ hk => dck_of_kuSplit? hk) h
  refine dck_of_mem_filterMap (fun ⟨F, s⟩ r h => ?_) h
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r →
      r.dataChecked = true := by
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
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact dck_of_kuSplit? hk
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact hraw _ _ _ hr
      | _ => cases h; exact hraw _ _ _ hr

/-- **A move for a premise position that no edge ends at** (`supplyMoves`) is the solution of a
premise position. -/
theorem mem_supplyMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves ctx) : ∃ s l, r = .solvePremise s l := by
  unfold supplyMoves at h
  obtain ⟨g, -, hg⟩ := List.mem_filterMap.mp h
  cases g with
  | unsupplied F s l =>
      simp only [Option.some.injEq] at hg
      exact ⟨s, l, hg.symm⟩
  | _ => simp at hg

/-- **A move for an observed action that the steps do not account for** (`actionMoves`) is its
origin at its slot. -/
theorem mem_actionMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ actionMoves registry D ctx) : ∃ s A, r = .solveAction s A := by
  unfold actionMoves at h
  obtain ⟨g, -, hg⟩ := List.mem_filterMap.mp h
  cases g with
  | foreignAction A s =>
      dsimp only at hg
      split at hg
      · cases hg; exact ⟨s, A, rfl⟩
      · cases hg
  | _ => cases hg

/-- **A move of `positionMoves`** is the solution of a premise position of a node at its slot with
the fact. -/
theorem mem_positionMoves {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : r ∈ positionMoves ctx F s) :
    ∃ l, (s, l, F) ∈ nodePremisePositions ctx ∧ r = .solvePremise s l := by
  unfold positionMoves at h
  obtain ⟨⟨t, l, P⟩, hm, hr⟩ := List.mem_filterMap.mp h
  dsimp only at hr
  by_cases hc : (t == s && P == F) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨l, hm, hr.symm⟩
  · simp only [Bool.not_eq_true] at hc
    simp [hc] at hr

/-- **The solution of a premise position of a node is a move of `positionMoves`.** -/
theorem mem_positionMoves_of_mem {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} {l : Nat}
    (h : (s, l, F) ∈ nodePremisePositions ctx) : .solvePremise s l ∈ positionMoves ctx F s := by
  unfold positionMoves
  exact List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- **A move for a `KU` that nothing explains** (`explainKUMoves`) is the origin of an action: of
the logging of the `KU`, or of a logged `KU` or `K`; or the solution of a premise position at its
slot. -/
theorem mem_explainKUMoves {registry : GRuleRegistry Sig} {ctx rc : Ctx Sig}
    {t : Sig.GTermPattern} {s : TimeMetaId} {r : Reduction Sig}
    (h : r ∈ explainKUMoves registry ctx rc t s) :
    (∃ s' A, r = .solveAction s' A) ∨ ∃ l, r = .solvePremise s l := by
  unfold explainKUMoves at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · rcases List.mem_append.mp h with h | h
      · split at h
        · exact .inl ⟨_, _, List.mem_singleton.mp h⟩
        · cases h
      · obtain ⟨l, -, rfl⟩ := mem_positionMoves h
        exact .inr ⟨l, rfl⟩
    · cases h
  · split at h
    · obtain ⟨l, -, rfl⟩ := mem_positionMoves h
      exact .inr ⟨l, rfl⟩
    · cases h
  · split at h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · split at h
        · exact .inl ⟨_, _, List.mem_singleton.mp h⟩
        · cases h
      · split at h
        · exact .inl ⟨_, _, List.mem_singleton.mp h⟩
        · cases h

/-- **A move for a `KD` that nothing explains** (`explainKDMoves`) is the solution of a premise
position of the step at its slot. -/
theorem mem_explainKDMoves {ctx : Ctx Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    {need : SolvedForm.Need} {r : Reduction Sig} (h : r ∈ explainKDMoves ctx t s need) :
    ∃ l, r = .solvePremise s l := by
  have hkp : ∀ x ∈ kdPositionMoves ctx t s ++ positionMoves ctx (.KD t) s,
      ∃ l, x = .solvePremise s l := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold kdPositionMoves at hx
      split at hx
      · exact ⟨_, List.mem_singleton.mp hx⟩
      · cases hx
    · obtain ⟨l, -, rfl⟩ := mem_positionMoves hx
      exact ⟨l, rfl⟩
  have hc : r ∈ (if ctx.hasPremise (.KD t) s then
      kdPositionMoves ctx t s ++ positionMoves ctx (.KD t) s else []) →
      ∃ l, r = .solvePremise s l := fun h => by
    split at h
    · exact hkp r h
    · cases h
  unfold explainKDMoves at h
  dsimp only at h
  split at h
  · rcases List.mem_cons.mp h with h | h
    · exact ⟨_, h⟩
    · exact hc h
  · exact hc h

/-- **A move for an attacker fact that nothing explains** (`explainMoves`) is the solution of a
premise position, or the origin of an action. -/
theorem mem_explainMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ explainMoves registry D ctx) :
    (∃ s l, r = .solvePremise s l) ∨ ∃ s A, r = .solveAction s A := by
  unfold explainMoves at h
  dsimp only at h
  obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp h
  split at hg
  · rcases mem_explainKUMoves hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, _, rfl⟩
  · obtain ⟨l, rfl⟩ := mem_explainKDMoves hg
    exact .inl ⟨_, _, rfl⟩
  · cases hg

theorem dck_of_mem_explainMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ explainMoves registry D ctx) : r.dataChecked = true := by
  rcases mem_explainMoves h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- **A move that records where a message variable comes from** (`provenanceMoves`) is the
solution of a premise position of a node. -/
theorem mem_provenanceMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ provenanceMoves registry D ctx) :
    ∃ s l P, (s, l, P) ∈ nodePremisePositions ctx ∧ r = .solvePremise s l := by
  unfold provenanceMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨s, l, P⟩, hp, hr⟩ := List.mem_filterMap.mp h
  obtain ⟨-, hrr⟩ := Option.ite_none_right_eq_some.mp hr
  cases hrr
  exact ⟨s, l, P, hp, rfl⟩

theorem dck_of_mem_provenanceMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ provenanceMoves registry D ctx) :
    r.dataChecked = true := by
  obtain ⟨_, _, _, -, rfl⟩ := mem_provenanceMoves h
  rfl

theorem dck_of_mem_supplyMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves ctx) : r.dataChecked = true := by
  obtain ⟨s, l, rfl⟩ := mem_supplyMoves h
  rfl

theorem dck_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry D ctx memo next accept) :
    m.1.dataChecked = true := by
  unfold backstopMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataChecked = true) →
      m ∈ rs.filterMap accept → m.1.dataChecked = true := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dck_of_saturationStep? hr
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · exact key _ (fun _ hr => dck_of_mem_provenanceMoves hr) h
            · exact key _ (fun _ hr => dck_of_mem_explainMoves hr) h
          · refine key _ (fun _ hr => ?_) h
            obtain ⟨_, _, rfl⟩ := mem_actionMoves hr
            rfl
        · exact key _ (fun _ hr => dck_of_mem_supplyMoves hr) h
      · exact key _ (fun _ hr => dck_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => dck_of_mem_producerMoves hr) h
  · exact key _ (fun _ hr => dck_of_mem_chainMoves hr) h

theorem dck_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry D ctx memo next accept) :
    m.1.dataChecked = true := by
  unfold deferredMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataChecked = true) →
      m ∈ rs.filterMap accept → m.1.dataChecked = true := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · split at h
    · exact dck_of_mem_backstopMoves ha h
    · exact key _ (fun _ hr => dck_of_mem_rawAttackerMoves hr) h
  · exact key _ (fun _ hr => dck_of_mem_producerMoves hr) h

/-- A move of a list the acceptance keeps is of the list. -/
theorem mem_of_mem_filterMap_searchAccept {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {rs : List (Reduction Sig)} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rs.filterMap (searchAccept registry D next ctx)) : m.1 ∈ rs := by
  obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp h
  rw [searchAccept_fst hm]
  exact hr

/-- **Every move of the later tiers supplies data that pass the search's tests**
(`laterTierMoves`): each generator proposes only such moves. -/
theorem dck_of_mem_laterTierMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ laterTierMoves registry D ctx memo next) : r.dataChecked = true :=
  of_mem_laterTierMoves (fun _ hr => dck_of_mem_variantEquationMoves hr)
    (fun _ hr => dck_of_mem_completionMoves hr) (fun _ _ _ hr => dck_of_mem_rawAttackerMoves hr)
    (fun _ _ _ hr => dck_of_mem_producerMoves hr) (fun _ hr => dck_of_mem_chainMoves hr)
    (fun _ hr => dck_of_mem_supplyMoves hr)
    (fun _ hr => by obtain ⟨_, _, rfl⟩ := mem_actionMoves hr; rfl)
    (fun _ hr => dck_of_mem_explainMoves hr) (fun _ hr => dck_of_mem_provenanceMoves hr) h

/-- **Every move `rankedMoves` offers supplies data that pass the search's tests**
(`Reduction.dataChecked`: no destructor, every application at its arity): each generator proposes
only such moves. -/
theorem dck_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry D ctx memo next) : m.1.dataChecked = true := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataChecked = true) →
      m ∈ rs.filterMap (searchAccept registry D next ctx) →
      m.1.dataChecked = true :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_searchAccept hm)
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dck_of_substitutionMove? hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dck_of_groupSolveMove? hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dck_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact dck_of_mem_eagerMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact dck_of_mem_eagerMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact dck_of_mem_equationMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact dck_of_mem_equationMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dck_of_saturationStep? hr
  have hchase := hacc (chaseMoves registry D ctx memo next)
    fun _ hr => dck_of_mem_chaseMoves hr
  split at h
  · -- the moves of every tier at once
    refine of_mem_acrossTierMoves (Q := fun m => m.1.dataChecked = true) ?_ ?_ ?_ ?_ ?_ h
    · intro r m hm hr
      rw [searchAccept_fst hm]
      rcases hr with hr | hr | hr
      · exact dck_of_mem_splitAtomsMoves hr
      · exact dck_of_mem_splitEqMoves hr
      · exact dck_of_mem_laterTierMoves hr
    · intro m' hm'
      obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm'
      rw [searchAccept_fst hm]
      exact dck_of_mem_chaseMoves hr
    · exact fun _ hm => dck_of_nameTermMove? hm
    · exact fun _ hm => dck_of_evaluationMove? hm
    · exact fun _ _ hr _ => dck_of_saturationStep? hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact hchase (List.mem_filter.mp h).1
    · exact hchase (List.mem_filter.mp h).1
  split at h
  · split at h
    · rename_i m' hm'
      rw [List.mem_singleton.mp h]
      exact dck_of_nameTermMove? hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [List.mem_singleton.mp h]
        exact dck_of_evaluationMove? hm'
      split at h
      · split at h
        · exact dck_of_mem_deferredMoves (fun _ _ h => searchAccept_fst h) h
        · exact hacc _ (fun _ hr => dck_of_mem_rawAttackerMoves hr) h
      · exact hacc _ (fun _ hr => dck_of_mem_completionMoves hr) h
    · exact hacc _ (fun _ hr => dck_of_mem_variantEquationMoves hr) h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact hacc _ (fun _ hr => dck_of_mem_splitEqMoves hr) h
      · exact hacc _ (fun _ hr => dck_of_mem_splitAtomsMoves hr) h
    · exact hchase h

/-- **The search's moves are `rankedMoves`'**: `acceptedMoves` keeps every one of them. -/
theorem acceptedMoves_eq_rankedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} :
    acceptedMoves registry D ctx memo next = rankedMoves registry D ctx memo next :=
  List.filter_eq_self.mpr fun _ h => dck_of_mem_rankedMoves h

/-! ## The tiers of `rankedMoves` -/

/-- **Where a heuristic that ranks across tiers is offered no move, no tier offers one**
(`acrossTierMoves`): the chases `all` are none, the instance
past `reuseChainBound` is not taken, and the acceptance `accept` keeps no move of the later
tiers' generators. -/
theorem acrossTierMoves_eq_nil {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    {all : List (Reduction Sig × List (Supply × Ctx Sig))}
    (h : acrossTierMoves registry D ctx memo next accept all = []) :
    all = [] ∧
      ((saturationStep? registry ctx memo next (chainBound := false)).bind fun r =>
        (prunedCases registry next ctx r).map fun ctxs => (r, ctxs)) = none ∧
      ∀ r ∈ laterTierMoves registry D ctx memo next, accept r = none := by
  unfold acrossTierMoves at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨-, hall⟩, -⟩, -⟩, hinst⟩, hlater⟩ := h
  subst hall
  simp only [List.map_nil] at hlater
  refine ⟨rfl, ?_, ?_⟩
  · revert hinst
    cases (saturationStep? registry ctx memo next (chainBound := false)).bind fun r =>
      (prunedCases registry next ctx r).map fun ctxs => (r, ctxs) <;> simp
  · intro r hr
    cases ha : accept r with
    | none => rfl
    | some m =>
        exfalso
        have hm : m ∈ (keepFirst [] (laterTierMoves registry D ctx memo next)).filterMap
            accept := List.mem_filterMap.mpr
            ⟨r, (mem_keepFirst (seen := []) hr).resolve_right List.not_mem_nil, ha⟩
        rw [hlater] at hm
        cases hm

/-- **Where `rankedMoves` offers no move, no tier from the chases on accepts one**: every tier
before them offers its move alone where it has one, and so does every later tier where it accepts
one.  The tiers in the search's order: the chases, the splits by variants
(`variantEquationMoves`), the moves for a leaf that is not yet a trace, the raw attacker moves and
the deferred chases. -/
theorem tiers_eq_nil {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry D ctx memo next = []) :
    (chaseMoves registry D ctx memo next).filterMap
        (searchAccept registry D next ctx) = [] ∧
      (variantEquationMoves registry ctx memo).filterMap
        (searchAccept registry D next ctx) = [] ∧
      (completionMoves registry ctx memo).filterMap
        (searchAccept registry D next ctx) = [] ∧
      (rawAttackerMoves registry D ctx memo next).filterMap
        (searchAccept registry D next ctx) = [] ∧
      deferredMoves registry D ctx memo next
        (searchAccept registry D next ctx) = [] := by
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
  · -- the moves of every tier at once
    obtain ⟨hall, hinst, hlater⟩ := acrossTierMoves_eq_nil h
    have key : ∀ (rs : List (Reduction Sig)),
        (∀ r ∈ rs, r ∈ laterTierMoves registry D ctx memo next) →
        rs.filterMap (searchAccept registry D next ctx) = [] :=
      fun rs hrs => List.filterMap_eq_nil_iff.mpr fun r hr => hlater r (hrs r hr)
    have h0 := key (variantEquationMoves registry ctx memo) fun r hr => by
      simp [laterTierMoves, hr]
    have h1 := key (completionMoves registry ctx memo) fun r hr => by simp [laterTierMoves, hr]
    have h2 := key (rawAttackerMoves registry D ctx memo next) fun r hr => by
      simp [laterTierMoves, hr]
    have h3 := key (producerMoves registry D ctx memo (bounded := false)) fun r hr => by
      simp [laterTierMoves, hr]
    have h4 := key (rawAttackerMoves registry D ctx memo next (bounded := false)) fun r hr => by
      simp [laterTierMoves, hr]
    have h5 := key (chainMoves registry ctx (backstops := false)) fun r hr => by
      simp [laterTierMoves, hr]
    have h6 := key (producerMoves registry D ctx memo (bounded := false) (backstops := false))
      fun r hr => by simp [laterTierMoves, hr]
    have h7 := key (rawAttackerMoves registry D ctx memo next (bounded := false)
      (backstops := false)) fun r hr => by simp [laterTierMoves, hr]
    have h8 := key (supplyMoves ctx) fun r hr => by simp [laterTierMoves, hr]
    have h9 := key (actionMoves registry D ctx) fun r hr => by simp [laterTierMoves, hr]
    have h10 := key (explainMoves registry D ctx) fun r hr => by simp [laterTierMoves, hr]
    have h11 := key (provenanceMoves registry D ctx) fun r hr => by simp [laterTierMoves, hr]
    refine ⟨hall, h0, h1, h2, ?_⟩
    simp only [deferredMoves, backstopMoves, h3, h4, h5, h6, h7, h8, h9, h10, h11, hinst]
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
    · rename_i hv
      split at h
      · cases h
      split at h
      · rename_i hc
        split at h
        · rename_i hraw
          exact ⟨hall, hv, hc, hraw, h⟩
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
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ chaseMoves registry D ctx memo next)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).1

/-- **A move for a leaf that is not yet a trace that the search accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_completion {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ completionMoves registry ctx memo)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  exact fun h => filterMap_ne_nil hr ha (tiers_eq_nil h).2.2.1

/-- **Where `rankedMoves` offers no move, the last tier offers none**: the search consults the last
tier (`backstopMoves`) where it accepts no deferred chase. -/
theorem backstopMoves_eq_nil {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : rankedMoves registry D ctx memo next = []) :
    backstopMoves registry D ctx memo next (searchAccept registry D next ctx) = [] := by
  have hd := (tiers_eq_nil h).2.2.2.2
  unfold deferredMoves at hd
  split at hd
  · split at hd
    · exact hd
    · rename_i hne; exact absurd hd hne
  · rename_i hne; exact absurd hd hne

/-- **An instance past `reuseChainBound` is a move**: where no earlier tier offers a move, the last
tier takes the instance alone, and the checker accepts it. -/
theorem acceptedMoves_ne_nil_of_backstopInstance {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hs : saturationStep? registry ctx memo next (chainBound := false) = some r) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  have hb := backstopMoves_eq_nil h
  unfold backstopMoves at hb
  split at hb
  · cases hb
  · rename_i hnone
    have hc := FormulaMoves.checkReductionFrom_isSome_of_saturationStep? hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
    simp [hs, prunedCases, hcs] at hnone

/-- **A move that a loop backstop deferred and that the search accepts is a move.**  The move is one
of these, all with `backstops := false`:
* the next step of a chain past `chainDepthBound` (`chainMoves`);
* the chase of a protocol state fact past `protoChaseBound` (`producerMoves`);
* the chase of a `KU` by the rules past `rawChaseBound` (`rawAttackerMoves`). -/
theorem acceptedMoves_ne_nil_of_backstop {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ chainMoves registry ctx (backstops := false) ∨
      r ∈ producerMoves registry D ctx memo (bounded := false) (backstops := false) ∨
      r ∈ rawAttackerMoves registry D ctx memo next (bounded := false) (backstops := false))
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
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
        · rename_i hraw
          rcases hr with hr | hr | hr
          · exact filterMap_ne_nil hr ha hc
          · exact filterMap_ne_nil hr ha hp
          · exact filterMap_ne_nil hr ha hraw
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-- **A move for a premise position that no edge ends at, which the search accepts, is a move**:
the search's last tier proposes one for every such goal of the reader (`supplyMoves`), after
every other move. -/
theorem acceptedMoves_ne_nil_of_supplyMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hr : r ∈ supplyMoves ctx)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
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
          · rename_i hsup; exact filterMap_ne_nil hr ha hsup
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-- **The origin of an observed action that the steps do not account for, which the search
accepts, is a move**: the search's last tier proposes it for every such goal of the reader
(`actionMoves`), after every other move but those for attacker facts and those that record where
a message variable comes from. -/
theorem acceptedMoves_ne_nil_of_actionMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hr : r ∈ actionMoves registry D ctx)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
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
            · rename_i hact; exact filterMap_ne_nil hr ha hact
            · rename_i hne; exact hne hb
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-- **A move for an attacker fact that nothing explains, which the search accepts, is a move**:
the search's last tier proposes one for every such goal of the reader (`explainMoves`), after every
other move but those that record where a message variable comes from. -/
theorem acceptedMoves_ne_nil_of_explainMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ explainMoves registry D ctx)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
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
            · split at hb
              · rename_i hex; exact filterMap_ne_nil hr ha hex
              · rename_i hne; exact hne hb
            · rename_i hne; exact hne hb
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-- **A move that records where a message variable comes from, which the search accepts, is a
move**: the search's last tier proposes the moves of `provenanceMoves` after every other move. -/
theorem acceptedMoves_ne_nil_of_provenanceMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hr : r ∈ provenanceMoves registry D ctx)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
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
            · split at hb
              · exact filterMap_ne_nil hr ha hb
              · rename_i hne; exact hne hb
            · rename_i hne; exact hne hb
          · rename_i hne; exact hne hb
        · rename_i hne; exact hne hb
      · rename_i hne; exact hne hb
    · rename_i hne; exact hne hb

/-! ## Progress of a case -/

/-- A case that adds, in front of the context, a constraint that is no node and whose normal
form the expansion lacks, progresses. -/
theorem progresses_cons {T : GTheory Sig} {ctx rc : Ctx Sig} {next : Supply} {k : Constraint Sig}
    {rest : Ctx Sig} (hk : k.isNode = false) (hn : k.toNormal T ∉ rc) :
    progresses ctx [next.case T (k :: rest) ctx] rc = true :=
  progresses_case List.mem_cons_self hk hn

/-- **The search accepts a move whose cases each progress**, with the cases of the plan checker's
reduction (`checkReductionFromG`), a graph source's at `solveAction` and `solvePremise` included:
those the search's pruning keeps are none, or progress. -/
theorem accept_of_progressG {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)}
    (hc : checkReductionFromG registry D next ctx r = some cases)
    (hp : ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true) :
    ∃ m, searchAccept registry D next ctx r = some m := by
  unfold searchAccept prunedCasesR
  rw [hc, Option.map_some]
  rcases progresses_filter hp (fun br => !prunedCase registry br.2) with h | h
  · rw [h]; exact ⟨_, rfl⟩
  · generalize cases.filter (fun br => !prunedCase registry br.2) = cs at h ⊢
    cases cs with
    | nil => exact ⟨_, rfl⟩
    | cons c cs => exact ⟨(r, c :: cs), by simp [h]⟩

/-- **The search accepts a move whose cases each progress**: those its pruning keeps are none, or
progress.  The search's pruning reads the plan checker's reduction (`checkReductionFromG`), which
is `checkReductionFromR`'s at a reduction other than `solveAction` and `solvePremise` (`hG`, by
`rfl` there), and at those where the data has no graph source (`checkReductionFromG_of_nil`). -/
theorem accept_of_progress {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)}
    (hc : checkReductionFromR registry D next ctx r = some cases)
    (hp : ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true)
    (hG : checkReductionFromG registry D next ctx r =
      checkReductionFromR registry D next ctx r := by rfl) :
    ∃ m, searchAccept registry D next ctx r = some m :=
  accept_of_progressG (hG.trans hc) hp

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
      ctx (cert.withNodes ctx) = some (.goal (.attacker f)) := by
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
    obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some htv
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
  · obtain ⟨_, h'⟩ := traceFailure_eq_some htv
    cases h'

open SolvedForm in
/-- **An attacker fact the check reports at an open leaf is the condition's failure** on the
leaf's expansion, with the certificate its path replays into. -/
theorem explainedFailure_of_leafFailure {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {f : AttackerFailure Sig}
    (h : leafFailure registry D lemmas l = .ok (some (.goal (.attacker f)))) :
    ∃ cert : Certificate Sig, explainedFailure registry D
      (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx))
      l.ctx (cert.withNodes l.ctx) = some (.goal (.attacker f)) := by
  unfold leafFailure at h
  cases hc : certificate registry l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact ⟨cert, explainedFailure_of_firstFailure h⟩

open SolvedForm in
/-- **An open chain the check reports is a chain of the context that has not settled.** -/
theorem chain_of_explainedFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : explainedFailure registry D v ctx cert = some (.goal (.attacker (.openChainAt s k t l)))) :
    Constraint.chain s k t l ∈ ctx ∧
      chainSettled D.kdBeforeKu v (readCtx ctx) s k t l = false := by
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
    | node s' n =>
        obtain ⟨F, -, hF⟩ := List.exists_of_findSome?_eq_some hcv
        cases F <;> simp only at hF <;> (repeat' split at hF) <;> cases hF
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

/-- An edge is in the expansion exactly where it is in the context. -/
theorem edge_mem_readCtx {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} :
    Constraint.edge s k t l ∈ readCtx ctx ↔ Constraint.edge s k t l ∈ ctx := by
  refine ⟨fun h => ?_, fun h => Ctx.mem_expand_of_mem h rfl⟩
  have h' : Constraint.edge s k t l ∈ ctx.expand := h
  rcases Ctx.mem_expand h' with h1 | ⟨_, _, _, _, _, h1⟩
  · exact h1
  · simp [Constraint.ltIdx] at h1

/-- A chain is in the expansion exactly where it is in the context. -/
theorem chain_mem_readCtx {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} :
    Constraint.chain s k t l ∈ readCtx ctx ↔ Constraint.chain s k t l ∈ ctx := by
  refine ⟨fun h => ?_, fun h => Ctx.mem_expand_of_mem h rfl⟩
  have h' : Constraint.chain s k t l ∈ ctx.expand := h
  rcases Ctx.mem_expand h' with h1 | ⟨_, _, _, _, _, h1⟩
  · exact h1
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
@[expose] def ChainAtKD (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) : Prop :=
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
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} (h : r ∈ chainMoves registry ctx) :
    r ∈ chaseMoves registry D ctx memo next := by
  unfold chaseMoves
  generalize kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize List.partition _ (formulaMoves registry.theory ctx memo) = fe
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

/-! ## A case at a new slot progresses -/

/-- **A case that adds a constraint at a slot from the supply on progresses**: a supply that
bounds the context is above every slot of the context and of its expansion. -/
theorem progresses_of_fresh {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    (hb : next.Bounds ctx) {new : Ctx Sig} {k : Constraint Sig} (hk : k ∈ new) {d : TimeMetaId}
    (hd : d ∈ k.timeMetas) (hle : next.slot ≤ d.val) :
    progresses ctx [next.case T new ctx] (readCtx ctx) = true := by
  rw [← Constraint.timeMetas_toNormal T] at hd
  have h1 : k.toNormal T ∉ ctx := fun h => absurd (hb.slot_lt h hd) (by omega)
  have h2 : k.toNormal T ∉ readCtx ctx := fun h => absurd (hb.slot_lt_expand h hd) (by omega)
  simp only [progresses, Supply.case, List.length_append, List.length_map, Nat.add_sub_cancel,
    List.take_left', List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k.toNormal T, List.mem_map_of_mem hk, by cases (k.toNormal T).isNode <;> simp [h1, h2]⟩

/-- **Every case of a premise source progresses**, from a supply that bounds the context, where
each case it gives has a node at a slot of its own (`GraphSource.PremiseCasesFresh`): the use moves
that slot above the supply (`useSlots`), so the node, renamed, is new to the context, and the case
does not leave it out, the goal's slots being the use's, below the supply
(`GraphSource.useBelow`). -/
theorem graphPremiseCases?_progress {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hP : ∀ g ∈ sources, g.PremiseCasesFresh)
    {next : Supply} {ctx : Ctx Sig} {t : TimeMetaId} {l : Nat} {cases : List (Supply × Ctx Sig)}
    (hb : next.Bounds ctx) (h : graphPremiseCases? registry sources next ctx t l = some cases) :
    ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true := by
  intro c hc
  obtain ⟨g, hg, n, t, l, u, cs, leaf, -, hu, hcs, hleaf, happ, rfl⟩ :=
    graphPremiseCases?_imported h c hc
  obtain ⟨s, m, hm, hle⟩ :=
    hP g hg (GraphSource.premise_ne_none_of_useAtPremise? hu) u ctx cs hcs leaf hleaf
  simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
  have hbelow := happ.1.2
  simp only [GraphSource.useBelow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbelow
  -- the node, renamed, is at a slot from the supply on
  have hslot : next.slot ≤ (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s).val := by
    simp only [useSlots, Nat.not_lt.mpr hle, ↓reduceIte]
    omega
  refine progresses_of_fresh hb (k := g.renameAt next u (.node s m))
    (List.mem_filter.mpr ⟨List.mem_map_of_mem hm, ?_⟩)
    (d := useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s)
    (by simp [GraphSource.renameAt, Constraint.rename, Constraint.timeMetas]) hslot
  -- no constraint of the goal is renamed to it: the goal's slots go below the supply
  cases hin : (g.goal.map (g.renameAt next u)).contains (g.renameAt next u (.node s m))
  · rfl
  · exfalso
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
    have hde' : d.rename (useSubst u.termOf (ctxTermCeil g.goal) next.term)
        (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) =
        .node (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s)
          (Node.ofSubst m.rule fun x => (m.σ x).subst
            (useSubst u.termOf (ctxTermCeil g.goal) next.term)) := hde
    obtain ⟨s₁, n₁, rfl, hs₁, -⟩ := Constraint.rename_eq_node hde'
    have hlt : s₁.val < ctxSlotCeil g.goal :=
      slot_lt_ctxSlotCeil hd (by simp [Constraint.timeMetas])
    have hu' := hbelow.2 s₁.val hlt
    have hs₂ : useSlots u.slotOf (ctxSlotCeil g.goal) next.slot s₁ = u.slotOf s₁ := by
      simp [useSlots, hlt]
    rw [hs₂] at hs₁
    rw [hs₁] at hu'
    exact absurd hu' (Nat.not_lt.mpr hslot)

/-- **The search accepts a solution of a premise the plan checker gives cases of**, from a supply
that bounds the context: those of a premise source, where one applies, which progress
(`graphPremiseCases?_progress`), or the rules', which progress by assumption. -/
theorem accept_solvePremise_of {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} {l : Nat}
    (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh) (hb : next.Bounds ctx)
    {cases : List (Supply × Ctx Sig)}
    (hc : checkReductionFromR registry D next ctx (.solvePremise s l) = some cases)
    (hp : ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true) :
    ∃ m, searchAccept registry D next ctx (.solvePremise s l) = some m := by
  cases hg : graphPremiseCases? registry D.graphSources next ctx s l with
  | some cs =>
      exact accept_of_progressG (cases := cs) (by simp only [checkReductionFromG, hg]; rfl)
        (graphPremiseCases?_progress hD hb hg)
  | none =>
      exact accept_of_progressG (cases := cases)
        (by simp only [checkReductionFromG, hg, Option.orElse_none]; exact hc) hp

/-- **The solution of an open `Out` premise of a chain's receiving step is accepted**, from a
supply that bounds the context: every case of the rules adds an edge into it, which the context
lacks, and every case of a premise source a step at a new slot (`accept_solvePremise_of`). -/
theorem accept_solvePremise_out {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {P : GFactPattern Sig}
    (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh) (hb : next.Bounds ctx)
    (hP : chainOut? ctx s = some P) :
    ∃ m, searchAccept registry D next ctx (.solvePremise s 0) = some m := by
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
        have ho' := Node.premiseN?_of (T := registry.theory) ho
        refine accept_solvePremise_of hD hb
          (cases := solvePremiseBranches registry next ctx ((GFactPattern.Out o).normNode
            registry.theory) s 0) ?_ ?_
        · show checkSolvePremiseReduction registry next ctx s 0 = _
          simp [checkSolvePremiseReduction, hn, ho', DeconstructionFirst.kdArg?,
            GFactPattern.normNode]
        · intro c hc
          unfold solvePremiseBranches at hc
          obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
          obtain ⟨⟨fp, k'⟩, -, hc⟩ := List.mem_filterMap.mp hc
          dsimp only at hc
          split at hc
          · cases hc
          · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
            refine progresses_cons rfl ?_
            rw [Constraint.toNormal_edge]
            exact fun he =>
              edge_not_mem_of_openPosition (beq_iff_eq.mp hpos) _ _ (edge_mem_readCtx.mp he)
      · cases hP
  · cases hP

/-- **The next step of an open chain is accepted where its positions carry `KD`**: its end adds the
edge from its start to its end, which the context lacks, and every step of a deconstruction rule
adds the edge into the step and the chain from it, which the context does not both have. -/
theorem accept_chainStep {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (hc : Constraint.chain s k t l ∈ ctx) (hunf : chainUnfolded ctx s k t l = false)
    (hkd : ChainAtKD ctx s k t l) :
    ∃ m, searchAccept registry D next ctx (.chainStep s k t l) = some m := by
  obtain ⟨a, u, ha, hu⟩ := hkd
  have ha' := bind_conclusionN?_of (T := registry.theory) ha
  have hu' := bind_premiseN?_of (T := registry.theory) hu
  unfold chainUnfolded at hunf
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hunf
  obtain ⟨hnoend, hnolink⟩ := hunf
  refine accept_of_progress (cases := chainStepAtBranchesR registry D.unions next ctx s k t l
    (normNodeTerm registry.theory a) (normNodeTerm registry.theory u)) ?_ ?_
  · show checkChainStepR registry D.unions next ctx s k t l = _
    unfold checkChainStepR
    simp only [show ctx.contains (Constraint.chain s k t l) = true from
      List.contains_iff_mem.mpr hc, ↓reduceIte, ha', hu']
    rfl
  · intro c hc'
    rcases mem_chainStepAtBranchesR hc' with ⟨eqs, -, rfl⟩ | ⟨lr, -, kd, -, found, -, -, -, -, rfl⟩
    · refine progresses_cons rfl ?_
      rw [Constraint.toNormal_edge]
      exact fun he => by
        have h1 := List.contains_iff_mem.mpr (edge_mem_readCtx.mp he)
        rw [h1] at hnoend
        cases hnoend
    · unfold chainLinkCase
      by_cases he : Constraint.edge s k ⟨next.slot⟩ kd ∈ ctx
      · refine progresses_case (k := .chain ⟨next.slot⟩ 0 t l) (by simp) rfl ?_
        rw [Constraint.toNormal_chain]
        intro hch
        have := hnolink _ he
        simp at this
        exact this (chain_mem_readCtx.mp hch)
      · exact progresses_cons rfl (by
          rw [Constraint.toNormal_edge]; exact fun he' => he (edge_mem_readCtx.mp he'))

/-- **An open chain the search does not read as waiting has a move**, where the first nodes at its
slots carry `KD` at its positions (`ChainAtKD`): the solution of its receiving step's `Out`
premise, or its next step, among the chases (`chainMoves`), and the last tier takes the next step
past `chainDepthBound` (`backstopMoves`).  The search accepts the move.  (The check reads a chain
as settled where the search reads it as waiting, `chainWaitsAt?`: `chainWaitsAt?_eq_none`.) -/
theorem acceptedMoves_ne_nil_of_openChainAt {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {i : Nat}
    (hf : SolvedForm.leafFailure registry D lemmas l =
      .ok (some (.goal (.attacker (.openChainAt s k t i)))))
    (hwait : chainWaitsAt? registry l.ctx s k = none) (hkd : ChainAtKD l.ctx s k t i)
    (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh) (hb : l.next.Bounds l.ctx) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨cert, he⟩ := explainedFailure_of_leafFailure hf
  obtain ⟨hraw, hns⟩ := chain_of_explainedFailure he
  have hunf : chainUnfolded l.ctx s k t i = false := by
    apply chainUnfolded_of_readCtx
    unfold SolvedForm.chainSettled at hns
    exact (Bool.or_eq_false_iff.mp hns).1
  have hopen := mem_openChains hraw hunf
  cases hout : chainOut? l.ctx s with
  | some P =>
      obtain ⟨m, hm⟩ := accept_solvePremise_out (registry := registry) (D := D)
        (next := l.next) hD hb hout
      exact acceptedMoves_ne_nil_of_chase
        (mem_chaseMoves_of_mem_chainMoves (solvePremise_mem_chainMoves hopen (by simp [hout]))) hm
  | none =>
      obtain ⟨m, hm⟩ := accept_chainStep (registry := registry) (D := D)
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
    | node s n => simp [Constraint.expandOne] at hd
    | edge s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | chain s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | formula _ | termCondition _
    | irreducible _ | irreducibleAC _ | last _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself. -/
theorem readCtx_idem (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_eq_false_of_mem_readCtx hc

/-! ## The chase of a fact is accepted -/

/-- **The solution of an open position is accepted**, where it is one of the first node at its
slot: every case, of the rules or of a premise source (`accept_solvePremise_of`), adds a step or a
chain at a new slot. -/
theorem accept_solvePremise {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {l : Nat} (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh)
    (hb : next.Bounds ctx)
    (hhead : ∃ n, (nodesAt ctx s).head? = some n ∧ (n.premise? l).isSome = true) :
    ∃ m, searchAccept registry D next ctx (.solvePremise s l) = some m := by
  obtain ⟨n, hn, hp⟩ := hhead
  rw [← Node.premiseN?_isSome (T := registry.theory)] at hp
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hp
  by_cases hkd : (RegistryEvidence.ofChecks registry).kdFromOutputs = true ∧
      (DeconstructionFirst.kdArg? P).isSome = true
  · refine accept_solvePremise_of hD hb (cases := [kdPremiseBranch registry.theory next ctx s l])
      ?_ ?_
    · show checkSolvePremiseReduction registry next ctx s l = _
      simp [checkSolvePremiseReduction, hn, hP, hkd.1, hkd.2]
    · intro c hc
      rw [List.mem_singleton.mp hc]
      exact progresses_of_fresh hb (k := .chain ⟨next.slot⟩ 0 s l) (by simp)
        (d := ⟨next.slot⟩) (by simp [Constraint.timeMetas]) (Nat.le_refl _)
  · refine accept_solvePremise_of hD hb (cases := solvePremiseBranches registry next ctx P s l)
      ?_ ?_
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

/-- **At a leaf the leaf test leaves open, the nodes at one slot are of one rule**: two rules at
one slot close the leaf (`checkCloser`). -/
theorem rule_unique_of_leafCloses {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : leafCloses registry ctx = false) {n n' : Node Sig} {s : TimeMetaId}
    (hR : Constraint.node s n ∈ ctx) (hR' : Constraint.node s n' ∈ ctx) :
    n'.rule = n.rule := by
  unfold leafCloses at h
  simp only [Bool.or_eq_false_iff] at h
  have hc := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  simp only [checkCloserF, Bool.or_eq_false_iff] at hc
  have h3 := hc.1.1.1.1.2
  rw [List.any_eq_false] at h3
  have := h3 _ (Ctx.mem_sourceView_of_mem hR)
  simp only [List.any_eq_true, not_exists, not_and] at this
  by_contra hne
  exact this _ (Ctx.mem_sourceView_of_mem hR') (by simp [hne])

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
                have hrule := rule_unique_of_leafCloses h hc hc0
                unfold Node.premise?
                rw [hrule]
                simp only [Node.premises, List.length_map] at hlt
                simp [List.getElem?_eq_getElem hlt]
              · cases hcv
          | _ => cases hcv
  | _ => simp at hmem

open SolvedForm in
/-- **A failure of the condition on supplies is the condition's own**. -/
theorem supplyFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : PremiseFailure Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.goal (.premise f))) :
    supplyFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx =
      some (.goal (.premise f)) := by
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
    obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some htv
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
  · obtain ⟨_, h'⟩ := traceFailure_eq_some htv
    cases h'

open SolvedForm in
/-- **A premise position the check reports unsupplied is the first the search reads so.** -/
theorem head_unsupplied_of_leafFailure {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {pos : Nat}
    (h : leafFailure registry D lemmas l =
      .ok (some (.goal (.premise (.unsupplied F s pos))))) :
    (unsuppliedOccurrences l.ctx).head? = some (F, s, pos) := by
  unfold leafFailure at h
  cases hc : certificate registry l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      have h' := supplyFailure_of_firstFailure h
      rw [supplyFailure_eq] at h'
      obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h'
      cases hfe
      rcases orElse_eq_some' hf with h1 | h2
      · obtain ⟨⟨F', s', pos'⟩, hx, he⟩ := Option.map_eq_some_iff.mp h1
        cases he
        exact hx
      · rcases orElse_eq_some' h2 with h2 | h2
        · obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h2
          cases r <;> cases hr
        · dsimp only at h2
          obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
          split at h3 <;> cases h3

/-- **A premise position no step supplies is a premise position of a node of the context.** -/
theorem of_mem_unsuppliedOccurrences {ctx : Ctx Sig}
    {F : GFactPattern Sig} {s : TimeMetaId} {pos : Nat}
    (h : (F, s, pos) ∈ unsuppliedOccurrences ctx) : (s, pos, F) ∈ nodePremisePositions ctx := by
  unfold unsuppliedOccurrences at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨⟨t, l, P⟩, hp, hx⟩ := List.mem_filterMap.mp h
    split at hx
    · cases hx
    · cases hx
      exact (List.mem_filter.mp hp).1

/-! ## The tiers that chase a fact -/

/-! ## A premise position no step supplies -/

/-- **A premise position without an edge has a move**: the search's last tier proposes its
solution (`supplyMoves`, `solvePremise`) for every goal of the reader at a premise position,
whatever the path's bookkeeping says, and the search accepts it, with progress: each case adds a
new step at the supply's next slot, with the edge from it into the position
(`accept_solvePremise`).  The assumptions: the supply bounds the leaf, and the leaf test leaves
the leaf open, so that a premise position belongs to the first node at its slot
(`headPosition_of_leafCloses`).  Where an earlier tier takes a move, the search has one all the
more. -/
theorem acceptedMoves_ne_nil_of_unsuppliedAt {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {k : Nat} (hb : l.next.Bounds l.ctx) (hcl : leafCloses registry l.ctx = false)
    (hf : SolvedForm.leafFailure registry D lemmas l =
      .ok (some (.goal (.premise (.unsupplied F s k)))))
    (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  have hmem := List.mem_of_head? (head_unsupplied_of_leafFailure hf)
  have hpos := of_mem_unsuppliedOccurrences hmem
  -- the reader's goal, whose move the last tier proposes
  have hg : SolvedForm.Goal.unsupplied F s k ∈ SolvedForm.unsuppliedGoals l.ctx :=
    List.mem_map.mpr ⟨(F, s, k), hmem, rfl⟩
  have hr : Reduction.solvePremise s k ∈ supplyMoves l.ctx :=
    List.mem_filterMap.mpr ⟨_, hg, rfl⟩
  obtain ⟨m, hm⟩ := accept_solvePremise (D := D) hD hb (headPosition_of_leafCloses hcl hpos)
  exact acceptedMoves_ne_nil_of_supplyMoves hr hm

/-- **A premise of a node is at one of the node's premise positions.** -/
theorem mem_nodePremisePositions_of_premise {ctx : Ctx Sig} {F : GFactPattern Sig}
    {s : TimeMetaId} {n : Node Sig} (hn : Constraint.node s n ∈ ctx) (hF : F ∈ n.premises) :
    ∃ l, (s, l, F) ∈ nodePremisePositions ctx := by
  obtain ⟨l, hl, hget⟩ := List.mem_iff_getElem.mp hF
  refine ⟨l, ?_⟩
  unfold nodePremisePositions
  refine List.mem_flatMap.mpr ⟨_, hn, List.mem_map.mpr ⟨(F, l), ?_, rfl⟩⟩
  exact List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hl, hget])

/-- A premise of a node of the context is one the context has at the node's slot. -/
theorem hasPremise_of_mem {ctx : Ctx Sig} {s : TimeMetaId} {n : Node Sig} {F : GFactPattern Sig}
    (hn : Constraint.node s n ∈ ctx) (hF : F ∈ n.premises) : ctx.hasPremise F s = true :=
  List.any_eq_true.mpr ⟨_, hn, by simp [hF]⟩

/-- **A conclusion of a node of the context is one of a step of it** (`Ctx.hasConclusion`). -/
theorem hasConclusion_of_mem {ctx : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    {F : GFactPattern Sig} (hn : Constraint.node s n ∈ ctx) (hF : F ∈ n.conclusions) :
    ctx.hasConclusion F s = true :=
  List.any_eq_true.mpr ⟨_, hn, by simp [hF]⟩

/-- **Conclusion `k` of a node of the context is one of a step of it.** -/
theorem hasConclusion_of_conclusion? {ctx : Ctx Sig} {s : TimeMetaId} {n : Node Sig} {k : Nat}
    {F : GFactPattern Sig} (hn : Constraint.node s n ∈ ctx) (hk : n.conclusion? k = some F) :
    ctx.hasConclusion F s = true := by
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hk
  exact hasConclusion_of_mem hn (List.mem_map_of_mem (List.mem_of_getElem? hC₀))

/-- **A conclusion of a step of the context is one of a node there.** -/
theorem exists_of_hasConclusion {ctx : Ctx Sig} {s : TimeMetaId} {F : GFactPattern Sig}
    (h : ctx.hasConclusion F s = true) : ∃ n, Constraint.node s n ∈ ctx ∧ F ∈ n.conclusions := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s' n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      obtain ⟨rfl, hF⟩ := hb
      exact ⟨n, hc, hF⟩
  | _ => simp at hb

/-- **A premise a node of the context has at a slot is at a premise position of a node there.** -/
theorem mem_nodePremisePositions_of_hasPremise {ctx : Ctx Sig} {F : GFactPattern Sig}
    {s : TimeMetaId} (h : ctx.hasPremise F s = true) :
    ∃ l, (s, l, F) ∈ nodePremisePositions ctx := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s' n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      obtain ⟨rfl, hF⟩ := hb
      exact mem_nodePremisePositions_of_premise hc hF
  | _ => simp at hb

/-! ## A `KU` or a `KD` nothing explains -/

open SolvedForm in
/-- **What the check reports unexplained is a `KU` or a `KD`**: the condition on attacker facts
reads those alone, an `In` and a logged `K` by the `KU` of their message. -/
theorem unexplained_KU_or_KD {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (h : leafFailure registry D lemmas l = .ok (some (.goal (.attacker (.unexplained F s))))) :
    (∃ t, F = .KU t) ∨ ∃ t, F = .KD t := by
  obtain ⟨cert, he⟩ := explainedFailure_of_leafFailure h
  rw [explainedFailure_eq] at he
  dsimp only at he
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
  cases hfe
  rcases orElse_eq_some' hf with h1 | h2
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | node s' n =>
        obtain ⟨G, -, hG⟩ := List.exists_of_findSome?_eq_some hcv
        cases G <;> simp only at hG <;> (repeat' split at hG) <;>
          first
            | (cases hG; exact .inl ⟨_, rfl⟩)
            | (cases hG; exact .inr ⟨_, rfl⟩)
            | cases hG
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a <;> (try simp only at hcv) <;> (repeat' split at hcv) <;>
              first | (cases hcv; exact .inl ⟨_, rfl⟩) | cases hcv | contradiction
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

/-- A slot at which `hasRuleAt` reads no rule has no node. -/
theorem node_not_mem_of_hasRuleAt {ctx : Ctx Sig} {s : TimeMetaId}
    (h : hasRuleAt ctx s = false) (n : Node Sig) : Constraint.node s n ∉ ctx := by
  intro hn
  have : hasRuleAt ctx s = true :=
    List.any_eq_true.mpr ⟨_, hn, by simp⟩
  rw [h] at this
  cases this

theorem nodesAt_eq_nil_of_hasRuleAt {ctx : Ctx Sig} {s : TimeMetaId}
    (h : hasRuleAt ctx s = false) : nodesAt ctx s = [] := by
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
theorem progresses_of_mem_node {T : GTheory Sig} {ctx rc : Ctx Sig} {next : Supply}
    {k : Constraint Sig} {new : Ctx Sig} (hk : k ∈ new) (hkn : k.isNode = true)
    (hn : k.toNormal T ∉ ctx) : progresses ctx [next.case T new ctx] rc = true := by
  simp only [progresses, Supply.case, List.length_append, List.length_map, Nat.add_sub_cancel,
    List.take_left', List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k.toNormal T, List.mem_map_of_mem hk, by simp [Constraint.isNode_toNormal, hkn, hn]⟩

/-- **The checker takes the cases of the rules for the origin of an action at a slot without a
node**. -/
theorem checkSolveActionReduction_of_hasRuleAt {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hr : hasRuleAt ctx s = false) :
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
    (hr : hasRuleAt ctx s = false) :
    ∀ c ∈ actionOriginBranches registry next ctx A s, progresses ctx [c] (readCtx ctx) = true := by
  intro c hc
  unfold actionOriginBranches at hc
  obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨ap, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · cases hc
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine progresses_of_mem_node (k := .node s (Node.ofSubst lr (u.1.toSubstOffset
      (max (metaCeil A.metas) next.term)))) ?_ rfl
      (by rw [Constraint.toNormal_node]; exact node_not_mem_of_hasRuleAt hr _)
    simp [withExploit, unifiedRuleBody, matchedRuleBody]

/-- **The origins of the observations of the expansion are proposed**, newest first. -/
theorem mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool} {ctx : Ctx Sig}
    {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool}
    {A : GActionPattern Sig} {s : TimeMetaId} {r : Reduction Sig}
    (hobs : Constraint.observed A s ∈ readCtx ctx)
    (h : originMove? settled ctx A s (.solveAction s A) kdF tab = some r) :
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
as trivial. -/
theorem mem_chaseMoves_of_origin {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves (kuSettled registry D ctx) ctx (kdForbidden D)
      (fun t s => sourceAppliesEarly registry D next ctx s t))
    (hkeep : ∀ p, kuOriginOf r = some p →
      !unconstrainedMeta (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1)
          (freshMetasR (ctxDefs registry.theory (readCtx ctx))
            ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx)) p &&
        !publicName (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = true) :
    r ∈ chaseMoves registry D ctx memo next := by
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
          (fun t s => sourceAppliesEarly registry D next ctx s t)).filter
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
  generalize List.partition _ (formulaMoves registry.theory ctx memo) = fe
  obtain ⟨late, early⟩ := fe
  dsimp only
  simp only [List.partition_eq_filter_filter, List.mem_append]
  rcases hin with hin | hin | hin
  · have hm : r ∈ origins ++ freshKU ++ producerMoves registry D ctx memo := by
      simp [hin]
    cases hd : memo.derivedTarget ctx r
    · exact .inl (.inl (.inl (.inr (List.mem_filter.mpr ⟨hm, by simp [hd]⟩))))
    · exact .inl (.inr (List.mem_filter.mpr ⟨hm, hd⟩))
  · have hm : r ∈ origins ++ freshKU ++ producerMoves registry D ctx memo := by
      simp [hin]
    cases hd : memo.derivedTarget ctx r
    · exact .inl (.inl (.inl (.inr (List.mem_filter.mpr ⟨hm, by simp [hd]⟩))))
    · exact .inl (.inr (List.mem_filter.mpr ⟨hm, hd⟩))
  · exact .inl (.inl (.inr hin))

/-- **The leaf places the `KU t` it needs at `#s`**: as a premise of a node there, in the state
before its step, or as the message of an `In` premise of one; or it logs the `KU t`, or the `K t`,
at `#s`, where the expansion records no rule.  Every `KU` the check reports unexplained is placed
so (`kuPlaced_of_leafFailure`, in `Completeness.lean`). -/
@[expose] def KUPlaced (l : OpenLeaf Sig) (t : Sig.GTermPattern) (s : TimeMetaId) : Prop :=
  l.ctx.hasPremise (.KU t) s = true ∨
    l.ctx.hasPremise (.In t) s = true ∨
    (Constraint.observed (.KU t) s ∈ readCtx l.ctx ∧ hasRuleAt l.ctx s = false) ∨
    (Constraint.observed (.K t) s ∈ readCtx l.ctx ∧ hasRuleAt l.ctx s = false)

end AttackerMoves

end Tamalean.Core.Refutation.Search
