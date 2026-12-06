module

import Tamalean.Core.Search.SearchConcrete
import Tamalean.Core.Search.SearchInstances
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.FormulaMoves
public import Tamalean.Core.Search.ReachedSound
public import Tamalean.Core.Search.Invariant.Pieces

/-!
# The search marks a construction node irreducible at a table's head, or to close the leaf

A construction node's normal-form condition (`Reduction.constructionNormal`) is a reduction a plan
may take, over the traces the criteria keep, at the symbols their data name
(`CriteriaData.constructionNormal`, `CriteriaData.constructionNormalAC`).  The search takes it in
two places: as the first tier of its simplification, where the condition is `irreducible` at a
symbol that heads a normal-form pattern of one of the carrier's tables
(`constructionNormalMove?`: Diffie–Hellman's `exp`), and inside the closing suffix, where the leaf
closer closes its one case (`constructionNormalCandidates`, in `closingSuffix`).  So a leaf
the search reaches has such a condition from it only at a table's head, where a split by variants
writes one too.  This module shows that every other move the search takes at a leaf it leaves
open marks nothing (`unm_or_tableMark_of_mem_acceptedMoves`): no other generator of `rankedMoves`
proposes it, tier by tier, as the walk over the same generators in `SearchConcrete.lean` shows of
their data; and what a case of the simplification's marking adds
(`constructionNormalMove?_case`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace SearchUnmarked

open FormulaMoves AttackerMoves SearchInstances


/-! ## The other generators -/

/-- A move of a `filterMap` whose function yields no marking. -/
theorem unm_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.marksConstruction = false)
    (h : r ∈ l.filterMap f) : r.marksConstruction = false := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

/-- The substitution is no marking. -/
theorem unm_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.marksConstruction = false := by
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
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx; rfl
  · cases hx

/-- A substitution of a round is no marking. -/
theorem unm_of_roundMove {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : RoundMove registry next ctx m) :
    m.1.marksConstruction = false := by
  obtain ⟨_, _, hx⟩ := h
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx; rfl
  · cases hx

/-- The collisions are no markings. -/
theorem unm_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.marksConstruction = false := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · unfold chainUniqueMoves at h
    exact unm_of_mem_filterMap (fun _ _ h => by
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
    · exact unm_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals cases h
        rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

/-- The merges, the orderings and the eager splits are no markings. -/
theorem unm_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.marksConstruction = false := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact unm_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        all_goals rfl) h
  · unfold eagerGroupSplitMoves at h
    split at h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        rfl) h

/-- The moves on the goal's equations are no markings. -/
theorem unm_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.marksConstruction = false := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    exact unm_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact unm_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact unm_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h

/-- The saturation move is no marking of a construction node: an instance of a universal. -/
theorem unm_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.marksConstruction = false := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, h⟩ := findGuardMatch_eq_some _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h
  rfl

/-- The saturation step is no marking: each of its two calls of the saturation move. -/
theorem unm_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.marksConstruction = false := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact unm_of_saturationMove? h1
  | none =>
      rw [h1] at h
      exact unm_of_saturationMove? h

/-- The solution of an equation in a group is no marking. -/
theorem unm_of_mem_groupEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ groupEquationMoves registry ctx) :
    r.marksConstruction = false := by
  unfold groupEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨G, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  split at h
  · unfold groupSolutions at h
    obtain ⟨x, -, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    repeat' split at h
    all_goals cases h
    all_goals rfl
  · cases h

/-- The solution of an equation in a group the search takes is no marking
(`unm_of_mem_groupEquationMoves`). -/
theorem unm_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    m.1.marksConstruction = false := by
  unfold groupSolveMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hr' := unm_of_mem_groupEquationMoves hr
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · cases h; exact hr'
    · cases h
  · cases h

/-- The naming of a sorted group term is no marking (`nameTermMoves`). -/
theorem unm_of_nameTermMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : nameTermMove? registry ctx next = some m) :
    m.1.marksConstruction = false := by
  unfold nameTermMove? at h
  obtain ⟨r, -, h⟩ := List.exists_of_findSome?_eq_some h
  cases r <;> simp only at h <;> try cases h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · cases h

theorem unm_of_evaluationMove? {registry : GRuleRegistry Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry ctx next = some m) : m.1.marksConstruction = false := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.marksConstruction = false) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.marksConstruction = false) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.marksConstruction = false := by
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
    · exact unm_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl

theorem unm_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ variantEquationMoves registry ctx memo) :
    r.marksConstruction = false := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
    rfl
  · obtain ⟨⟨l, r'⟩, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h <;>
      (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h
       rw [List.mem_singleton.mp h]; rfl)

theorem unm_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.marksConstruction = false := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem unm_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.marksConstruction = false := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem unm_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.marksConstruction = false := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem unm_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.marksConstruction = false := by
  unfold chainMoves at h
  exact unm_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem unm_of_mem_formulaMoves {T : GTheory Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ formulaMoves T ctx memo) : r.marksConstruction = false := by
  rw [formulaMoves_eq] at h
  refine unm_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem unm_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.marksConstruction = false := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled ctx A s (.solveAction s A) kdF tab =
      some r → r.marksConstruction = false := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact unm_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact unm_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem unm_premiseMove {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : premiseMove ctx F s = some r) : r.marksConstruction = false := by
  unfold premiseMove at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem unm_of_mem_producerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) :
    r.marksConstruction = false := by
  rw [producerMoves_eq] at h
  dsimp only at h
  exact unm_of_mem_filterMap (fun _ _ h => unm_premiseMove h) h

theorem unm_of_mem_chaseMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry D ctx memo next) : r.marksConstruction = false := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves registry.theory ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.marksConstruction = false :=
    fun _ hx => unm_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.marksConstruction = false :=
    fun _ hx => unm_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.marksConstruction = false := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact unm_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact unm_of_mem_falsumMoves h
  · exact unm_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem unm_of_mem_completionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry ctx memo) :
    r.marksConstruction = false := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact unm_of_mem_filterMap (fun _ _ h => by
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h) h
  · obtain ⟨_, _, _, _, rfl⟩ := mem_groupAtomMoves h
    rfl

theorem unm_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) :
    r.marksConstruction = false := by
  unfold kuSplit? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · cases h

theorem unm_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    r.marksConstruction = false := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact AttackerMoves.of_mem_rawLogged (fun _ _ => rfl)
      (fun _ _ _ _ hk => unm_of_kuSplit? hk) h
  obtain ⟨⟨F, s⟩, -, h⟩ := List.mem_filterMap.mp h
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r →
      r.marksConstruction = false := by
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
          | some r₀ => rw [hk] at h; cases h; exact unm_of_kuSplit? hk
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact hraw _ _ _ hr
      | _ => cases h; exact hraw _ _ _ hr

theorem unm_of_mem_supplyMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves ctx) : r.marksConstruction = false := by
  obtain ⟨s, l, rfl⟩ := mem_supplyMoves h
  rfl

/-- **No move of the later tiers is a marking** (`laterTierMoves`). -/
theorem unm_of_mem_laterTierMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ laterTierMoves registry D ctx memo next) :
    r.marksConstruction = false :=
  of_mem_laterTierMoves (fun _ hr => unm_of_mem_variantEquationMoves hr)
    (fun _ hr => unm_of_mem_completionMoves hr)
    (fun _ _ _ hr => unm_of_mem_rawAttackerMoves hr)
    (fun _ _ _ hr => unm_of_mem_producerMoves hr) (fun _ hr => unm_of_mem_chainMoves hr)
    (fun _ hr => unm_of_mem_supplyMoves hr)
    (fun _ hr => by obtain ⟨_, _, rfl⟩ := mem_actionMoves hr; rfl)
    (fun _ hr => by rcases mem_explainMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun _ hr => by obtain ⟨_, _, _, -, rfl⟩ := mem_provenanceMoves hr; rfl) h

/-- **A move `rankedMoves` offers marks no construction node irreducible, or is the normal-form
condition the simplification records** (`constructionNormalMove?`): no generator of any other
tier proposes one, and the search's acceptance keeps the move it is given (`searchAccept_fst`). -/
theorem unm_or_tableMark_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry D ctx memo next) :
    m.1.marksConstruction = false ∨ constructionNormalMove? registry D ctx next = some m := by
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact of_simplificationMove?
      (Q := fun m =>
        m.1.marksConstruction = false ∨ constructionNormalMove? registry D ctx next = some m)
      (fun _ hm => .inr hm) (fun _ hm => .inl (unm_of_substitutionMove? hm))
      (fun _ hm => .inl (unm_of_groupSolveMove? hm))
      (fun _ _ hr _ => .inl (unm_of_mem_collisionMoves hr))
      (fun _ hm => .inl (by obtain ⟨_, _, h1, -⟩ := substituteSlotMove?_spec hm; rw [h1]; rfl))
      (fun _ _ hr hm => .inl (by rw [searchAccept_fst hm]; exact unm_of_mem_eagerMoves hr))
      (fun _ _ hr _ => .inl (unm_of_mem_equationMoves hr))
      (fun _ _ hr _ => .inl (unm_of_saturationStep? hr)) hm'
  · refine .inl (of_mem_acrossTierMoves (Q := fun m => m.1.marksConstruction = false) ?_
      (fun _ hm => unm_of_nameTermMove? hm) (fun _ hm => unm_of_evaluationMove? hm)
      (fun _ _ hr _ => unm_of_saturationStep? hr) h)
    intro r m hm hr
    rw [searchAccept_fst hm]
    rcases hr with hr | hr | hr | hr
    · exact unm_of_mem_splitAtomsMoves hr
    · exact unm_of_mem_splitEqMoves hr
    · exact unm_of_mem_chaseMoves hr
    · exact unm_of_mem_laterTierMoves hr

/-- **A move the search takes at a leaf it leaves open marks no construction node irreducible, or
is the normal-form condition its simplification records** (`constructionNormalMove?`):
`acceptedMoves` keeps moves of `rankedMoves` (`unm_or_tableMark_of_mem_rankedMoves`).  Elsewhere
the search marks a node only in the closing suffix, in a plan that closes the leaf
(`constructionNormalCandidates`). -/
theorem unm_or_tableMark_of_mem_acceptedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.marksConstruction = false ∨ constructionNormalMove? registry D ctx next = some m :=
  unm_or_tableMark_of_mem_rankedMoves (List.mem_filter.mp h).1

/-- **A case of the normal-form condition the simplification records** (`constructionNormalMove?`)
is the context with `irreducible (g(args))` in front, for a symbol `g` that heads a normal-form
pattern of one of the carrier's tables (`GTheory.tableNormalHeadB`). -/
theorem constructionNormalMove?_case {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : constructionNormalMove? registry D ctx next = some m) {c : Supply × Ctx Sig}
    (hc : c ∈ m.2) :
    ∃ g args, registry.theory.tableNormalHeadB g = true ∧
      c = next.case registry.theory [.irreducible (.func g args)] ctx := by
  obtain ⟨s, g, args, h1, hd, hb, hp⟩ := constructionNormalMove?_some h
  rw [h1] at hp
  have hv : registry.theory.variants.isEmpty = false := by
    cases hv : registry.theory.variants with
    | nil => simp [GTheory.tableNormalHeadB, hv] at hb
    | cons _ _ => rfl
  change (checkConstructionNormalReduction registry D.constructionNormal D.constructionNormalAC
    next ctx s).map _ = _ at hp
  simp only [checkConstructionNormalReduction, hv, Bool.false_and, Bool.false_eq_true, ite_false,
    hd, Option.map_some, Option.some.injEq] at hp
  rw [← hp] at hc
  exact ⟨g, args, hb, List.mem_singleton.mp (List.mem_filter.mp hc).1⟩

end SearchUnmarked

end Tamalean.Core.Refutation.Search
