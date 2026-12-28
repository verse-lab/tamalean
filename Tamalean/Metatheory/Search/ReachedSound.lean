module

public import Tamalean.Engine.Search.Reachable
public import Tamalean.Metatheory.Search.Driver
public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
public import Tamalean.Metatheory.Search.CaseSupply
import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
import Tamalean.Metatheory.Search.SubstituteShared
public import Mathlib.Data.List.GetD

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
tactic's reduction (`Reached.of_checkReductionR`), where their data pass the shape tests of the
scope (`Reduction.dataPasses`, `ShapeTest.scope`): the search's moves apply no destructor and
have every application at its arity (`dataChecked_of_mem_acceptedMoves`), and have no public
name with a prime at a context that has none (`SearchNamesUnprimed`, proved in
`Completeness.lean` from the scope).  Each is taken from a
supply that bounds its context: the search and the plan checker start from the root's ceilings,
and every case of a checked reduction is bounded by its supply (`checkReductionFromG_bounds`,
`CaseSupply.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The two checkers agree but on `solveAction` -/

/-- **The checker over every trace and the checker over the traces the criteria keep accept a
reduction other than `solveAction`, `solvePremise` and `chainStep` alike**: the second sends every
other reduction to the first, or, for those sound only on non-redundant traces, has an arm of its
own where the first accepts none.  (At `chainStep` the second takes one element out of a union, at
the union symbols of its data.)  (At `solveAction` the second reads the source table first, and at
both the plan checker's reduction, which the search's pruning reads, reads the data's graph
sources first, `checkReductionFromG`.) -/
theorem prunedCasesR_of_prunedCases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    (hr : ∀ s A, r ≠ .solveAction s A) (hr' : ∀ t l, r ≠ .solvePremise t l)
    (hc : ∀ s k t l, r ≠ .chainStep s k t l)
    (h : prunedCases registry next ctx r = some cs) :
    prunedCasesR registry D next ctx r = some cs := by
  cases r <;> first
    | exact h
    | exact absurd rfl (hr _ _)
    | exact absurd rfl (hr' _ _)
    | exact absurd rfl (hc _ _ _ _)
    | simp [prunedCases, checkReductionFrom] at h

/-- The moves on the goal's equations are no `solveAction`: decompositions and rewritings. -/
theorem ne_solveAction_of_mem_equationMoves {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : ∀ s A, r ≠ .solveAction s A := by
  intro s A hr
  subst hr
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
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

/-- The moves on the goal's equations are no `chainStep`: decompositions and rewritings. -/
theorem ne_chainStep_of_mem_equationMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) :
    ∀ s k t l, r ≠ .chainStep s k t l := by
  intro s k t l hr
  subst hr
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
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
theorem ne_solvePremise_of_mem_equationMoves {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : ∀ t l, r ≠ .solvePremise t l := by
  intro t l hr
  subst hr
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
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
theorem ne_solveAction_of_mem_evaluationMoves {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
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

/-- The moves that evaluate a term are no `chainStep`: the variants of a definition or of a
sorted term. -/
theorem ne_chainStep_of_mem_evaluationMoves {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ evaluationMoves registry ctx) :
    ∀ s k t l, r ≠ .chainStep s k t l := by
  intro s k t l hr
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
theorem ne_solvePremise_of_mem_evaluationMoves {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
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
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α} {a : α} :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      findGuardMatch obs modE same p gs σ ρ = some a → ∃ σ' ρ', p σ' ρ' = some a
  | [], σ, ρ, h => ⟨σ, ρ, by simpa [findGuardMatch] using h⟩
  | (G, i) :: gs, σ, ρ, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, An⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ', -, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_eq_some gs _ _ hσ'
        · obtain ⟨An', -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ', -, h⟩ := List.exists_of_findSome?_eq_some h
          exact findGuardMatch_eq_some gs _ _ h

/-- The saturation move is no `solveAction`: an instance of a universal. -/
theorem ne_solveAction_of_saturationMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
  obtain ⟨_, _, h⟩ := findGuardMatch_eq_some _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h

/-- The saturation move is no `chainStep`: an instance of a universal. -/
theorem ne_chainStep_of_saturationMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    ∀ s k t l, r ≠ .chainStep s k t l := by
  intro s k t l hr
  subst hr
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, h⟩ := findGuardMatch_eq_some _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h

/-- The saturation step is no `solveAction`: an instance, or a simplification in place. -/
theorem ne_solveAction_of_saturationStep? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
      obtain ⟨_, _, rfl, -⟩ := simplifyInPlace?_spec h
      nofun

/-- The saturation step is no `chainStep`: an instance, or a simplification in place. -/
theorem ne_chainStep_of_saturationStep? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    ∀ s k t l, r ≠ .chainStep s k t l := by
  unfold saturationStep? at h
  cases h₁ : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h₁] at h
      cases h
      exact ne_chainStep_of_saturationMove? h₁
  | none =>
      rw [h₁] at h
      obtain ⟨_, _, rfl, -⟩ := simplifyInPlace?_spec h
      nofun

/-- The saturation move is no `solvePremise`: an instance of a universal. -/
theorem ne_solvePremise_of_saturationMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
  obtain ⟨_, _, h⟩ := findGuardMatch_eq_some _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h

/-- The saturation step is no `solvePremise`: an instance, or a simplification in place. -/
theorem ne_solvePremise_of_saturationStep? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
      obtain ⟨_, _, rfl, -⟩ := simplifyInPlace?_spec h
      nofun

/-! ## The moves the search takes are checked -/

/-- A single case, pruned as the search prunes: none where the syntactic closer closes it. -/
theorem filter_singleton_pruned (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (c : Supply × Ctx Sig) :
    [c].filter (fun br => !prunedCase registry br.2) =
      if prunedCase registry c.2 then [] else [c] := by
  cases h : prunedCase registry c.2 <;> simp [h]

/-- **The substitution tier's move for one definition is checked**, with its pruned case, and is
the substitution of that definition. -/
theorem substitutionFor?_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionFor? registry next ctx x t = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 ∧ ∃ pos, m.1 = .substitute x t pos := by
  unfold substitutionFor? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i c hc
    cases h
    refine ⟨?_, _, rfl⟩
    simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom,
      (substituteCase?_eq_some.mp hc).1, Option.map_some, filter_singleton_pruned]
  · cases h

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A substitution of a round is checked**, with its pruned cases. -/
theorem RoundMove.pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : RoundMove registry next ctx m) : prunedCasesR registry D next ctx m.1 = some m.2 :=
  let ⟨_, _, hx⟩ := h
  (substitutionFor?_pruned hx).1

/-- **A substitution of a round supplies no data of its own**: it passes every test. -/
theorem RoundMove.dataPasses {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : RoundMove registry next ctx m)
    (P : ShapeTest Sig) : m.1.dataPasses P = true := by
  obtain ⟨_, _, hx⟩ := h
  obtain ⟨-, pos, he⟩ := substitutionFor?_pruned (D := {}) hx
  rw [he]
  rfl

/-- **A substitution of a round supplies no data the step would check**. -/
theorem RoundMove.dataChecked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : RoundMove registry next ctx m) :
    m.1.dataChecked = true := by
  obtain ⟨_, _, hx⟩ := h
  obtain ⟨-, pos, he⟩ := substitutionFor?_pruned (D := {}) hx
  rw [he]
  rfl

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The substitution move is checked**, with its pruned case. -/
theorem substitutionMove?_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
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
  · rename_i c hc
    cases hx
    simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom,
      (substituteCase?_eq_some.mp hc).1, Option.map_some, filter_singleton_pruned]
  · cases hx

/-- **The substitution of a slot is a `substituteSlot` move**, with its pruned cases. -/
theorem substituteSlotMove?_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substituteSlotMove? registry ctx next = some m) :
    ∃ s t, m.1 = .substituteSlot s t ∧ prunedCases registry next ctx (.substituteSlot s t) = some m.2 := by
  unfold substituteSlotMove? at h
  obtain ⟨⟨s, t⟩, -, h'⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h'
  split at h'
  · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨s, t, rfl, hcs⟩
  · cases h'

/-- **The substitution of a slot is checked**, with its pruned cases. -/
theorem substituteSlotMove?_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substituteSlotMove? registry ctx next = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
  obtain ⟨s, t, h1, h2⟩ := substituteSlotMove?_spec h
  rw [h1]
  exact prunedCasesR_of_prunedCases (fun _ _ => nofun) (fun _ _ => nofun) (fun _ _ _ _ => nofun) h2

/-- **The solution of an equation in a group is checked**, with its pruned case. -/
theorem groupSolveMove?_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
  unfold groupSolveMove? at h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  split at hr
  · split at hr
    · cases hr
    · split at hr
      · rename_i c hc
        split at hr
        · cases hr
        · cases hr
          simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom,
            hc, Option.map_some, filter_singleton_pruned]
      · cases hr
  · cases hr

/-- **The linear moves and the naming are checked**, each with its pruned case. -/
theorem nameTermMove?_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : nameTermMove? registry ctx next = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
  unfold nameTermMove? at h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  cases r <;> simp only at hr <;> try cases hr
  all_goals
    split at hr
    · rename_i c hc
      split at hr
      · cases hr
      · cases hr
        simp only [prunedCasesR, checkReductionFromG, checkReductionFromR, checkReductionFrom, hc,
          Option.map_some, filter_singleton_pruned]
    · cases hr

/-- **The evaluation move is checked**, with its pruned cases: the fold keeps a move the checker
accepts, with its cases, and the moves it folds over are no `solveAction`. -/
theorem evaluationMove?_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry ctx next = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)),
      (∀ r ∈ rs, (∀ s A, r ≠ .solveAction s A) ∧ (∀ t l, r ≠ .solvePremise t l) ∧
        ∀ s k t l, r ≠ .chainStep s k t l) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → prunedCasesR registry D next ctx b.1 = some b.2) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → prunedCasesR registry D next ctx b.1 = some b.2 := by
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
              exact prunedCasesR_of_prunedCases hr.1 hr.2.1 hr.2.2 hc
            · exact hb b hb'
          · cases hb'
            exact prunedCasesR_of_prunedCases hr.1 hr.2.1 hr.2.2 hc
        · exact hb b hb'
  exact key _ (fun _ hr => ⟨ne_solveAction_of_mem_evaluationMoves hr,
    ne_solvePremise_of_mem_evaluationMoves hr, ne_chainStep_of_mem_evaluationMoves hr⟩) none
    (fun _ h => by cases h) m h

/-- An eager collision the search takes is checked, with the cases it keeps. -/
theorem collisionCases_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {next : Supply} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    (h : collisionCases registry D next ctx r rc = some cs) :
    prunedCasesR registry D next ctx r = some cs := by
  have key : ∀ (o : Option (List (Supply × Ctx Sig))),
      (match o with
        | some [] => some []
        | some cases => if progresses ctx cases rc then some cases else none
        | none => none) = some cs → o = some cs := by
    intro o h
    rcases o with _ | _ | ⟨c, cs'⟩
    · cases h
    · exact h
    · simp only at h
      split at h
      · exact h
      · cases h
  exact key _ h

/-! ## The moves of every tier at once -/

/-- **A property of every move of the later tiers** (`laterTierMoves`), from the property of every
move each of their generators proposes. -/
theorem of_mem_laterTierMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {P : Reduction Sig → Prop}
    (hvar : ∀ r ∈ variantEquationMoves registry ctx memo, P r)
    (hcomp : ∀ r ∈ completionMoves registry ctx memo, P r)
    (hraw : ∀ (b k : Bool), ∀ r ∈ rawAttackerMoves registry D ctx memo next b k, P r)
    (hprod : ∀ (b k : Bool), ∀ r ∈ producerMoves registry D ctx memo b k, P r)
    (hchain : ∀ r ∈ chainMoves registry ctx false, P r)
    (hsup : ∀ r ∈ supplyMoves ctx, P r)
    (hact : ∀ r ∈ actionMoves registry D ctx, P r)
    (hexp : ∀ r ∈ explainMoves registry D ctx, P r)
    (hprov : ∀ r ∈ provenanceMoves registry D ctx, P r)
    {r : Reduction Sig} (h : r ∈ laterTierMoves registry D ctx memo next) : P r := by
  simp only [laterTierMoves, List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact hvar r h
  · exact hcomp r h
  · exact hraw _ _ r h
  · exact hprod _ _ r h
  · exact hraw _ _ r h
  · exact hchain r h
  · exact hprod _ _ r h
  · exact hraw _ _ r h
  · exact hsup r h
  · exact hact r h
  · exact hexp r h
  · exact hprov r h

/-- The move the search accepts is the move itself. -/
theorem searchAccept_fst {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : searchAccept registry D next ctx r = some m) : m.1 = r := by
  unfold searchAccept at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- A move the search accepts is checked, with the cases it keeps. -/
theorem searchAccept_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : searchAccept registry D next ctx r = some m) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
  unfold searchAccept at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · split at h
    · cases h
      assumption
    · cases h
  · cases h

/-! ## The moves of the simplification tiers -/

/-- **A property of the move of the simplification tiers** (`simplificationMove?`), from the
property of the move of each tier: the substitution, the solution in a group, a substitution of a
round (`RoundMove`, which the substitution of a group's solution the definitions skip is), a
collision the search takes with its cases (`collisionCases`), the substitution of a slot, an eager
move the search accepts (`searchAccept`), a move on the goal's equations with its checked cases,
kept where they progress or where there are none, a formula move of the simplification the
search accepts, and an instance with its checked cases. -/
theorem of_simplificationMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {Q : Reduction Sig × List (Supply × Ctx Sig) → Prop}
    (hsub : ∀ m, substitutionMove? registry D ctx next = some m → Q m)
    (hgroup : ∀ m, groupSolveMove? registry ctx next = some m → Q m)
    (hround : ∀ m, RoundMove registry next ctx m → Q m)
    (hcol : ∀ r cs,
      r ∈ collisionMoves registry ctx next D.eagerSubstitution D.heuristic.tamarinLineage →
      collisionCases registry D next ctx r (readCtx ctx) = some cs → Q (r, cs))
    (hslot : ∀ m, substituteSlotMove? registry ctx next = some m → Q m)
    (heager : ∀ r m, r ∈ eagerMoves registry D ctx →
      searchAccept registry D next ctx r = some m → Q m)
    (heq : ∀ r cs, r ∈ equationMoves registry ctx →
      prunedCases registry next ctx r = some cs → Q (r, cs))
    (hform : ∀ r m, r ∈ formulaInsertMoves registry.theory ctx memo →
      searchAccept registry D next ctx r = some m → Q m)
    (hsat : ∀ r cs, saturationStep? registry ctx memo next = some r →
      prunedCases registry next ctx r = some cs → Q (r, cs))
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : simplificationMove? registry D ctx memo next = some m) : Q m := by
  unfold simplificationMove? at h
  split at h
  · rename_i m' hm'
    cases h
    exact hsub _ hm'
  unfold laterSimplificationMove? at h
  split at h
  · rename_i m' hm'
    cases h
    exact hgroup _ hm'
  split at h
  · rename_i m' hm'
    cases h
    exact hround _ (skippedSolutionMove?_roundMove hm')
  dsimp only at h
  split at h
  · rename_i m' hm'
    cases h
    rw [collisionMove?_eq] at hm'
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hm'
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr'
    exact hcol r cs hr hcs
  split at h
  · rename_i m' hm'
    cases h
    exact hslot _ hm'
  split at h
  · rename_i m' hm'
    cases h
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hm'
    exact heager r _ hr hr'
  split at h
  · rename_i m' hm'
    cases h
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hm'
    split at hr'
    · rename_i hc
      cases hr'
      exact heq r _ hr hc
    · split at hr'
      · cases hr'
        exact heq r _ hr (by assumption)
      · cases hr'
    · cases hr'
  split at h
  · rename_i m' hm'
    cases h
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hm'
    exact hform r _ hr hr'
  · obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr'
    exact hsat r cs hr hcs

/-- **Where the simplification tiers have no move, none of them has one**: no substitution, no
solution in a group, no collision the search takes (`collisionCases`), no eager move it accepts
(`searchAccept`), no move on the goal's equations whose checked cases are none or progress, and
no instance with checked cases; no substitution of a slot, no substitution of a group's
solution the definitions skip, and no formula move of the simplification it accepts. -/
theorem simplificationMove?_eq_none {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : simplificationMove? registry D ctx memo next = none) :
    substitutionMove? registry D ctx next = none ∧ groupSolveMove? registry ctx next = none ∧
      (∀ r ∈ collisionMoves registry ctx next D.eagerSubstitution
          D.heuristic.tamarinLineage,
        collisionCases registry D next ctx r (readCtx ctx) = none) ∧
      (∀ r ∈ eagerMoves registry D ctx, searchAccept registry D next ctx r = none) ∧
      (∀ r ∈ equationMoves registry ctx, ∀ cs, prunedCases registry next ctx r = some cs →
        cs ≠ [] ∧ progresses ctx cs (readCtx ctx) = false) ∧
      ((saturationStep? registry ctx memo next).bind fun r =>
        (prunedCases registry next ctx r).map fun ctxs => (r, ctxs)) = none ∧
      substituteSlotMove? registry ctx next = none ∧
      skippedSolutionMove? registry ctx next = none ∧
      (∀ r ∈ formulaInsertMoves registry.theory ctx memo,
        searchAccept registry D next ctx r = none) := by
  unfold simplificationMove? at h
  split at h
  · cases h
  rename_i hsub
  unfold laterSimplificationMove? at h
  split at h
  · cases h
  rename_i hgroup
  split at h
  · cases h
  rename_i hskip
  dsimp only at h
  split at h
  · cases h
  rename_i hcol
  rw [collisionMove?_eq] at hcol
  split at h
  · cases h
  rename_i hslot
  split at h
  · cases h
  rename_i heager
  split at h
  · cases h
  rename_i heq
  split at h
  · cases h
  rename_i hform
  refine ⟨hsub, hgroup, fun r hr => ?_, fun r hr => ?_, fun r hr cs hcs => ?_, h, hslot, hskip,
    fun r hr => List.findSome?_eq_none_iff.mp hform r hr⟩
  · have := List.findSome?_eq_none_iff.mp hcol r hr
    cases hc : collisionCases registry D next ctx r (readCtx ctx) with
    | none => rfl
    | some cs => rw [hc] at this; cases this
  · exact List.findSome?_eq_none_iff.mp heager r hr
  · have := List.findSome?_eq_none_iff.mp heq r hr
    rw [hcs] at this
    cases cs with
    | nil => cases this
    | cons c cs' =>
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        simp only at this
        split at this
        · cases this
        · rename_i hp
          simpa using hp

/-! ## The goal moves -/

/-- The cases of an accepted goal move are the search's acceptance. -/
theorem acceptedGoal_run {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} :
    (acceptedGoal registry D next ctx r).run.get = searchAccept registry D next ctx r := rfl

/-- **A property of every goal move the search may take** (`acrossTierMoves`), from the property
of each kind of goal move: the moves the search accepts (`searchAccept`) of the splits, the
chases and the later tiers' generators, the naming of a sorted group term, the evaluation by
variants, and the instance past `reuseChainBound`. -/
theorem of_mem_acrossTierMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {Q : Reduction Sig × List (Supply × Ctx Sig) → Prop}
    (hacc : ∀ r m, searchAccept registry D next ctx r = some m →
      r ∈ splitAtomsMoves registry ctx ∨ r ∈ splitEqMoves registry ctx ∨
        r ∈ chaseMoves registry D ctx memo next ∨
        r ∈ laterTierMoves registry D ctx memo next → Q m)
    (hname : ∀ m, nameTermMove? registry ctx next = some m → Q m)
    (heval : ∀ m, evaluationMove? registry ctx next = some m → Q m)
    (hinst : ∀ r cs, saturationStep? registry ctx memo next (chainBound := false) = some r →
      prunedCases registry next ctx r = some cs → Q (r, cs))
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acrossTierMoves registry D ctx memo next) : Q m := by
  unfold acrossTierMoves at h
  obtain ⟨g, hg, hm⟩ := List.mem_filterMap.mp h
  rcases mem_goalMovesAcross hg with hg | ⟨r, hr, rfl⟩ | hg | hg | hg
  · obtain ⟨r, hr, hrun⟩ := mem_splitGoals hg
    exact hacc r m (hrun m hm) (by rcases hr with hr | hr; exacts [.inl hr, .inr (.inl hr)])
  · exact hacc r m hm
      (by rcases hr with hr | hr; exacts [.inr (.inr (.inl hr)), .inr (.inr (.inr hr))])
  · cases hn : nameTermMove? registry ctx next with
    | none => rw [hn] at hg; cases hg
    | some m' =>
        rw [hn] at hg
        obtain rfl := List.mem_singleton.mp hg
        cases hm
        exact hname _ hn
  · cases hn : evaluationMove? registry ctx next with
    | none => rw [hn] at hg; cases hg
    | some m' =>
        rw [hn] at hg
        obtain rfl := List.mem_singleton.mp hg
        cases hm
        exact heval _ hn
  · cases hn : saturationStep? registry ctx memo next (chainBound := false) with
    | none => rw [hn] at hg; cases hg
    | some r =>
        rw [hn] at hg
        obtain rfl := List.mem_singleton.mp hg
        obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact hinst r cs hn hcs

/-- **Where the search may take no goal move, none is accepted**: the search accepts no move of
a split, a chase or a later tier's generator, and the naming, the evaluation and the instance past
`reuseChainBound` have none. -/
theorem acrossTierMoves_eq_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : acrossTierMoves registry D ctx memo next = []) :
    (∀ r, r ∈ splitAtomsMoves registry ctx ∨ r ∈ chaseMoves registry D ctx memo next ∨
        r ∈ laterTierMoves registry D ctx memo next →
        searchAccept registry D next ctx r = none) ∧
      nameTermMove? registry ctx next = none ∧ evaluationMove? registry ctx next = none ∧
      ((saturationStep? registry ctx memo next (chainBound := false)).bind fun r =>
        (prunedCases registry next ctx r).map fun ctxs => (r, ctxs)) = none := by
  unfold acrossTierMoves at h
  have hnone := List.filterMap_eq_nil_iff.mp h
  unfold goalMovesAcross at hnone
  simp only [laterTierMovesFast_eq, List.mem_append, List.mem_map] at hnone
  refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
  · rcases hr with hr | hr | hr
    · exact hnone _ (.inl (.inl (.inl (.inl (.inl (acceptedGoal_mem_splitGoals hr))))))
    · exact hnone _ (.inl (.inl (.inl (.inl (.inr ⟨r, hr, rfl⟩)))))
    · rcases mem_keepFirst (seen := chaseMoves registry D ctx memo next) hr with hk | hk
      · exact hnone _ (.inr ⟨r, hk, rfl⟩)
      · exact hnone _ (.inl (.inl (.inl (.inl (.inr ⟨r, hk, rfl⟩)))))
  · cases hn : nameTermMove? registry ctx next with
    | none => rfl
    | some m =>
        have := hnone { move := m.1, run := Thunk.pure (some m) }
          (.inl (.inl (.inl (.inr (by rw [hn]; exact List.mem_singleton_self _)))))
        cases this
  · cases hn : evaluationMove? registry ctx next with
    | none => rfl
    | some m =>
        have := hnone { move := m.1, run := Thunk.pure (some m) }
          (.inl (.inl (.inr (by rw [hn]; exact List.mem_singleton_self _))))
        cases this
  · cases hn : saturationStep? registry ctx memo next (chainBound := false) with
    | none => rfl
    | some r =>
        have := hnone _ (.inl (.inr (by rw [hn]; exact List.mem_singleton_self _)))
        exact this

/-- **Every move the search takes is checked**: each move `acceptedMoves` offers comes with the
cases the checker over the traces the criteria keep gives it, without those the syntactic closer
closes (`prunedCasesR`).  The tiers that take a move by a test of their own (a substitution, a
rewriting, a solution in a group) keep its one case unless the closer closes it, which is what
the pruning leaves; those that ask the checker over every trace propose no `solveAction`, on
which alone the two checkers differ. -/
theorem mem_acceptedMoves_pruned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    prunedCasesR registry D next ctx m.1 = some m.2 := by
  unfold acceptedMoves at h
  replace h := (List.mem_filter.mp h).1
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    refine of_simplificationMove? (Q := fun m => prunedCasesR registry D next ctx m.1 = some m.2)
      (fun _ hm => substitutionMove?_pruned hm) (fun _ hm => groupSolveMove?_pruned hm)
      (fun _ hm => hm.pruned) (fun _ _ _ hcs => collisionCases_pruned hcs) (fun _ hm => substituteSlotMove?_pruned hm)
      (fun _ _ _ hm => searchAccept_pruned hm)
      (fun r _ hmem hcs => ?_) (fun _ _ _ hm => searchAccept_pruned hm)
      (fun _ _ hr hcs => prunedCasesR_of_prunedCases (ne_solveAction_of_saturationStep? hr)
        (ne_solvePremise_of_saturationStep? hr) (ne_chainStep_of_saturationStep? hr) hcs) hm'
    exact prunedCasesR_of_prunedCases (ne_solveAction_of_mem_equationMoves hmem)
      (ne_solvePremise_of_mem_equationMoves hmem) (ne_chainStep_of_mem_equationMoves hmem) hcs
  · refine of_mem_acrossTierMoves
      (Q := fun m => prunedCasesR registry D next ctx m.1 = some m.2)
      (fun _ _ hm _ => searchAccept_pruned hm)
      (fun _ hm => nameTermMove?_pruned hm) (fun _ hm => evaluationMove?_pruned hm)
      (fun _ _ hr hcs => prunedCasesR_of_prunedCases (ne_solveAction_of_saturationStep? hr)
        (ne_solvePremise_of_saturationStep? hr) (ne_chainStep_of_saturationStep? hr) hcs) h

/-! ## The leaves of the search, of a plan, of a step tactic are reached -/

/-! ### The data of a move -/

/-- **Data that pass two tests pass both.** -/
theorem Reduction.dataPasses_inf {P Q : ShapeTest Sig} {r : Reduction Sig}
    (hP : r.dataPasses P = true) (hQ : r.dataPasses Q = true) : r.dataPasses (P.inf Q) = true := by
  cases r with
  | instantiate φ σ ρ =>
      simp only [Reduction.dataPasses, List.all_eq_true] at hP hQ ⊢
      exact fun b hb => by rw [GTermPattern.passes_inf, hP b hb, hQ b hb]; rfl
  | solveFor l r x t =>
      simp only [Reduction.dataPasses] at hP hQ ⊢
      rw [GTermPattern.passes_inf, hP, hQ]
      rfl
  | variants l r =>
      simp only [Reduction.dataPasses, Bool.and_eq_true] at hP hQ ⊢
      rw [GTermPattern.passes_inf, GTermPattern.passes_inf, hP.1, hQ.1, hP.2, hQ.2]
      exact ⟨rfl, rfl⟩
  | changeVar x f s =>
      simp only [Reduction.dataPasses, Bool.and_eq_true] at hP hQ ⊢
      rw [GTermPattern.passes_inf, ShapeTest.inf_app, hP.1, hQ.1, hP.2, hQ.2]
      exact ⟨rfl, rfl⟩
  | root l r a b g =>
      simp only [Reduction.dataPasses, Bool.and_eq_true] at hP hQ ⊢
      rw [GTermPattern.passes_inf, GTermPattern.passes_inf, hP.1, hQ.1, hP.2, hQ.2]
      exact ⟨rfl, rfl⟩
  | _ => rfl

/-- **Data that pass each test of the scope pass the scope's tests.** -/
theorem Reduction.dataPasses_scope {r : Reduction Sig} (hd : r.dataPasses .noDestructor = true)
    (hn : r.dataPasses (.concrete GTerm.unprimed) = true) (hw : r.dataPasses .wellFormed = true) :
    r.dataPasses ShapeTest.scope = true :=
  Reduction.dataPasses_inf hd (Reduction.dataPasses_inf hw hn)

mutual
/-- **The data of a plan that pass two tests pass both.** -/
theorem LeafPlan.dataPasses_inf {P Q : ShapeTest Sig} :
    ∀ {p : LeafPlan Sig}, p.dataPasses P = true → p.dataPasses Q = true →
      p.dataPasses (P.inf Q) = true
  | .leaf _, _, _ => rfl
  | .reduce _ _, hP, hQ => by
      simp only [LeafPlan.dataPasses, Bool.and_eq_true] at hP hQ ⊢
      exact ⟨Reduction.dataPasses_inf hP.1 hQ.1, LeafPlan.dataPassesList_inf hP.2 hQ.2⟩
/-- `LeafPlan.dataPasses_inf` of every plan of the list. -/
theorem LeafPlan.dataPassesList_inf {P Q : ShapeTest Sig} :
    ∀ {ps : List (LeafPlan Sig)}, LeafPlan.dataPassesList P ps = true →
      LeafPlan.dataPassesList Q ps = true → LeafPlan.dataPassesList (P.inf Q) ps = true
  | [], _, _ => rfl
  | _ :: _, hP, hQ => by
      simp only [LeafPlan.dataPassesList, Bool.and_eq_true] at hP hQ ⊢
      exact ⟨LeafPlan.dataPasses_inf hP.1 hQ.1, LeafPlan.dataPassesList_inf hP.2 hQ.2⟩
end

/-- **The data of a plan that pass each test of the scope pass the scope's tests.** -/
theorem LeafPlan.dataPasses_scope {p : LeafPlan Sig} (hd : p.dataPasses .noDestructor = true)
    (hn : p.dataPasses (.concrete GTerm.unprimed) = true) (hw : p.dataPasses .wellFormed = true) :
    p.dataPasses ShapeTest.scope = true :=
  LeafPlan.dataPasses_inf hd (LeafPlan.dataPasses_inf hw hn)

/-- A move a substitution proposes supplies no data. -/
theorem dataChecked_of_substitutionMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : substitutionMove? registry D ctx next = some m) :
    m.1.dataChecked = true := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx
    rfl
  · cases hx

/-- The solution of an equation in a group the search proposes has data that apply no destructor
and are well formed. -/
theorem dataChecked_of_groupSolveMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) : m.1.dataChecked = true := by
  unfold groupSolveMove? at h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · split at h
    · cases h
    · rename_i hck
      split at h
      · split at h
        · cases h
        · cases h
          simpa using hck
      · cases h
  · cases h

/-- **The collision moves supply no data**: none is an instance. -/
theorem dataChecked_of_mem_collisionMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {b tam : Bool} {r : Reduction Sig}
    (h : r ∈ collisionMoves registry ctx next b tam) :
    r.dataChecked = true := by
  simp only [collisionMoves, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨⟨n, members⟩, -, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · simp only [List.mem_singleton] at h
      subst h
      rfl
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        rfl
      · cases h
  · obtain ⟨_, _, _, _, rfl⟩ := chainUniqueMoves_shape h
    rfl
  · obtain ⟨_, _, _, rfl⟩ := consumerCollideMoves_shape h
    rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨⟨s, t⟩, -, hst⟩ := List.mem_filterMap.mp h
      unfold nodeEqMove? at hst
      split at hst
      · cases hst
      · split at hst
        · cases hst
          rfl
        · cases hst
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, -, he⟩ := List.mem_filterMap.mp h
      split at he
      · split at he
        · cases he
        · cases he
          rfl
      · split at he
        · cases he
          rfl
        · cases he
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨_, _, rfl⟩ := mem_lastEqualityMoves h; rfl

/-- **The data of every move the search takes apply no destructor and have every application at
its symbol's arity**: `acceptedMoves` keeps no other (`Reduction.dataChecked`). -/
theorem dataChecked_of_mem_acceptedMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.dataPasses .noDestructor = true ∧ m.1.dataPasses .wellFormed = true :=
  Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The search's supplies bound its leaves**: the root's are its ceilings, and every case of a
move the search takes is bounded by its supply (`checkReductionFromG_bounds`), the pruning only
dropping cases. -/
theorem SearchReachable.bounds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) : l.next.Bounds l.ctx := by
  induction hl with
  | root => exact Supply.ofCtx_bounds _
  | step _ hhead hk ih =>
      have hm := mem_acceptedMoves_pruned hhead
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact checkReductionFromG_bounds registry D ih hcs _
        (List.mem_filter.mp (List.mem_of_getElem? hk)).1
  | substitute _ hrm hk ih =>
      have hm := hrm.pruned (D := D)
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact checkReductionFromG_bounds registry D ih hcs _
        (List.mem_filter.mp (List.mem_of_getElem? hk)).1

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The search's moves supply no public name with a prime at the contexts the checker
reaches** from `ctx₀` (`Reduction.dataPasses` at `ShapeTest.concrete GTerm.unprimed`), as they
apply no destructor (`dataChecked_of_mem_acceptedMoves`): the search builds its data from the context, and
on a model and a seed of the scope no context the checker reaches has such a name
(`SearchNamesUnprimed.of_scope`, in `Completeness.lean`, from `SearchConcrete.lean`). -/
def SearchNamesUnprimed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : Prop :=
  ∀ (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (m : Reduction Sig × List (Supply × Ctx Sig)), Reached registry D ctx₀ ctx →
      m ∈ acceptedMoves registry D ctx memo next →
        m.1.dataPasses (.concrete GTerm.unprimed) = true

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The leaves the search reaches are reached by the checker**, where its moves supply no name
with a prime at the contexts the checker reaches (`SearchNamesUnprimed`): every move
the search takes is one the plan checker accepts, with the cases the pruning keeps
(`mem_acceptedMoves_pruned`), from a supply that bounds the leaf (`SearchReachable.bounds`). -/
theorem SearchReachable.reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (hs : SearchNamesUnprimed registry D ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    Reached registry D ctx₀ l.ctx := by
  induction hl with
  | root => exact .seed
  | step hl' hhead hk ih =>
      have hm := mem_acceptedMoves_pruned hhead
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hd := dataChecked_of_mem_acceptedMoves hhead
      have hds := Reduction.dataPasses_scope hd.1 (hs _ _ _ _ ih hhead) hd.2
      exact .step ih hds hl'.bounds hcs
        (List.mem_filter.mp (List.mem_of_getElem? hk)).1
  | substitute hl' hrm hk ih =>
      have hm := hrm.pruned (D := D)
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact .step ih (hrm.dataPasses _) hl'.bounds hcs
        (List.mem_filter.mp (List.mem_of_getElem? hk)).1

/-- **The cases of a step tactic's reduction are reached**, where its data pass the shape tests
of the scope, and the data has no graph source, which the step tactics do not read: it checks
`checkReductionR`, the checker from the context's ceilings, which bound it, which is the plan
checker's where there is no graph source (`checkReductionFromG_of_nil`). -/
theorem Reached.of_checkReductionR {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {r : Reduction Sig} {ctxs : List (Ctx Sig)} (hS : D.graphSources = [])
    (hctx : Reached registry D ctx₀ ctx)
    (hr : r.dataPasses ShapeTest.scope = true) (h : checkReductionR registry D ctx r = some ctxs) :
    ∀ c ∈ ctxs, Reached registry D ctx₀ c := by
  intro c hc
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  rw [← checkReductionFromG_of_nil hS] at hcs
  exact .step hctx hr (Supply.ofCtx_bounds ctx) hcs hc'

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Action sources -/

/-- **Action sources solve no premise**: a use at a premise is of a premise goal only
(`GraphSource.useAtPremise?`). -/
theorem graphPremiseCases?_of_actions {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (h : ∀ g ∈ sources, g.premise = none) (next : Supply)
    (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    graphPremiseCases? registry sources next ctx t l = none := by
  unfold graphPremiseCases?
  split
  · rfl
  · split
    · refine List.findSome?_eq_none_iff.mpr fun g hg => ?_
      simp [GraphSource.useAtPremise?, GraphSource.goalPremise?, h g hg]
    · rfl

/-- **A table's graph sources solve no premise**: each is an action source
(`SourceEntry.toGraphSource`, whose premise is `none`). -/
theorem graphPremiseCases?_graphSources {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    (table : List (SourceEntry Sig)) (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    graphPremiseCases? registry (SourceEntry.graphSources table) next ctx t l = none :=
  graphPremiseCases?_of_actions (fun g hg => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
    rfl) next ctx t l

/-- **`solvePremise` of the plan checker reads no source**, where the data's graph sources are
action sources (`graphPremiseCases?_of_actions`). -/
theorem checkReductionFromG_solvePremise_of_actions {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig}
    (hD : ∀ g ∈ D.graphSources, g.premise = none) (next : Supply) (ctx : Ctx Sig)
    (t : TimeMetaId) (l : Nat) :
    checkReductionFromG registry D next ctx (.solvePremise t l) =
      checkReductionFromR registry D next ctx (.solvePremise t l) := by
  simp only [checkReductionFromG, graphPremiseCases?_of_actions hD]
  rfl

/-- **A reduction the plan checker accepts**: a `solveAction` whose cases are those of the
data's graph sources at the action (`graphActionCases?`), a `solvePremise` whose cases are those
of the data's graph sources at the premise (`graphPremiseCases?`), or a reduction the checker over
the traces the criteria keep accepts with the same cases (`checkReductionFromR`). -/
theorem checkReductionFromG_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (h : checkReductionFromG registry D next ctx r = some cases) :
    (∃ s A, r = .solveAction s A ∧
        graphActionCases? registry D.graphSources next ctx s A = some cases) ∨
      (∃ t l, r = .solvePremise t l ∧
        graphPremiseCases? registry D.graphSources next ctx t l = some cases) ∨
      checkReductionFromR registry D next ctx r = some cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG] at h
      cases hg : graphActionCases? registry D.graphSources next ctx s A with
      | some cs =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact .inl ⟨s, A, rfl, hg⟩
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact .inr (.inr h)
  | solvePremise t l =>
      simp only [checkReductionFromG] at h
      cases hg : graphPremiseCases? registry D.graphSources next ctx t l with
      | some cs =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact .inr (.inl ⟨t, l, rfl, hg⟩)
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact .inr (.inr h)
  | _ => exact .inr (.inr h)

/-! ## Premise sources -/

/-- **A case of a premise source at a premise of the context** (Tamarin's source of a protocol
fact, `protoGoals`, `Theory/Constraint/Solver/Sources.hs`): the case `leaf` of a source `g` of
`sources`, at its use `u` at premise `l` of the first node `n` the context records at `#t`
(`GraphSource.useAtPremise?`), where the check at the use holds (`GraphSource.appliesAt`), put in
front of the context (`GraphSource.caseAt`).  What a case of `graphPremiseCases?` is
(`graphPremiseCases?_imported`). -/
def PremiseImported (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (c : Supply × Ctx Sig) :
    Prop :=
  ∃ g ∈ sources, ∃ (n : Node Sig) (t : TimeMetaId) (l : Nat) (u : EntryUse Sig)
    (cs : List (Ctx Sig)) (leaf : Ctx Sig), (nodesAt ctx t).head? = some n ∧
    g.useAtPremise? n t l = some u ∧ g.cases u ctx = some cs ∧ leaf ∈ cs ∧
    g.appliesAt registry next ctx u cs = true ∧ c = g.caseAt registry.theory next ctx u leaf

/-- **A case of a list of graph sources at a premise** is a case of a premise source at its use
(`PremiseImported`). -/
theorem graphPremiseCases?_imported {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {t : TimeMetaId} {l : Nat}
    {cases : List (Supply × Ctx Sig)}
    (h : graphPremiseCases? registry sources next ctx t l = some cases) :
    ∀ c ∈ cases, PremiseImported registry sources next ctx c := by
  unfold graphPremiseCases? at h
  split at h
  · cases h
  split at h
  · rename_i n hn
    obtain ⟨g, hg, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, hu, hcu⟩ := Option.bind_eq_some_iff.mp hcs
    rw [GraphSource.casesAt?_eq] at hcu
    split at hcu
    · rename_i cs hcases
      split at hcu
      · rename_i happ
        cases hcu
        intro c hc
        obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
        exact ⟨g, hg, n, t, l, u, cs, leaf, hn, hu, hcases, hleaf, happ, rfl⟩
      · cases hcu
    · cases hcu
  · cases h

/-- **A use at a premise is of a premise source**: an action source has no premise goal
(`GraphSource.goalPremise?`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.GraphSource.premise_ne_none_of_useAtPremise?
    {g : GraphSource Sig} {n : Node Sig} {t : TimeMetaId} {l : Nat} {u : EntryUse Sig}
    (h : g.useAtPremise? n t l = some u) : g.premise ≠ none := by
  intro hp
  simp [GraphSource.useAtPremise?, GraphSource.goalPremise?, hp] at h

/-- **A use at an action is of an action source**: a premise source has no action goal
(`GraphSource.goalAction?`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.GraphSource.premise_eq_none_of_useAtAction?
    {g : GraphSource Sig} {A : GActionPattern Sig} {s : TimeMetaId} {u : EntryUse Sig}
    (h : g.useAtAction? A s = some u) : g.premise = none := by
  unfold GraphSource.useAtAction? at h
  cases hga : g.goalAction? with
  | none => rw [hga] at h; cases h
  | some As =>
      unfold GraphSource.goalAction? at hga
      cases hp : g.premise with
      | none => rfl
      | some l => simp [hp] at hga

/-- **Every case of a premise source has a step at a slot of its own**: each case the source
gives has a node at a slot from its goal's slot ceiling up, which a use moves above the using
context's supply (`GraphSource.renameAt`), so that the case adds a step the using context lacks,
as each case of Tamarin's source of a protocol fact adds the step that concludes the fact.  An
action source has it trivially. -/
def _root_.Tamalean.Engine.Refutation.Checker.GraphSource.PremiseCasesFresh (g : GraphSource Sig) :
    Prop :=
  g.premise ≠ none → ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs,
    ∃ s n, Constraint.node s n ∈ leaf ∧ ctxSlotCeil g.goal ≤ s.val

/-- **A reduction the plan checker accepts, where the data's graph sources are action
sources**: a `solveAction` whose cases are those of the data's graph sources at the action
(`graphActionCases?`); or a reduction the checker over the traces the criteria keep accepts with
the same cases (`checkReductionFromR`).  So every argument about the cases of the checker carries
over to the plan checker's, with an arm for the cases of a graph source. -/
theorem checkReductionFromG_cases_of_actions {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig}
    (hD : ∀ g ∈ D.graphSources, g.premise = none) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFromG registry D next ctx r = some cases) :
    (∃ s A, r = .solveAction s A ∧
        graphActionCases? registry D.graphSources next ctx s A = some cases) ∨
      checkReductionFromR registry D next ctx r = some cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG] at h
      cases hg : graphActionCases? registry D.graphSources next ctx s A with
      | some cs =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact .inl ⟨s, A, rfl, hg⟩
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact .inr h
  | solvePremise t l =>
      right
      rwa [checkReductionFromG_solvePremise_of_actions hD] at h
  | _ => exact .inr h

mutual
/-- **The leaves of a plan the checker accepts are reached**, from a context reached whose supply
bounds it, where the data of its reductions pass the shape tests of the scope
(`LeafPlan.dataPasses`): each is a case of a reduction it accepts, case after case down the plan, and
every case is bounded by its supply (`checkReductionFromG_bounds`). -/
theorem checkLeafPlanFrom_reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} :
    ∀ (p : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      p.dataPasses ShapeTest.scope = true → next.Bounds ctx → checkLeafPlanFrom registry D next ctx p = some leaves →
      Reached registry D ctx₀ ctx → ∀ c ∈ leaves, Reached registry D ctx₀ c
  | .leaf .lean, _, _, _, _, _, h, hctx => by
      simp only [checkLeafPlanFrom_lean, Option.some.injEq] at h
      subst h
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hctx
  | .leaf (.closer _ _), _, _, _, _, _, h, _ => by
      simp only [checkLeafPlanFrom_closer] at h
      split at h
      · cases h
        intro _ hc
        cases hc
      · cases h
  | .reduce r ps, next, ctx, _, hd, hnext, h, hctx => by
      simp only [LeafPlan.dataPasses, Bool.and_eq_true] at hd
      simp only [checkLeafPlanFrom_reduce] at h
      split at h
      · cases h
      · rename_i cs hcs
        exact checkLeafPlanListFrom_reached cs ps _ hd.2 (LeafPlan.unguard h) fun c hc =>
          ⟨.step hctx hd.1 hnext hcs hc,
            checkReductionFromG_bounds registry D hnext hcs c hc⟩
/-- Companion of `checkLeafPlanFrom_reached`: each case, with its sub-plan. -/
theorem checkLeafPlanListFrom_reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      LeafPlan.dataPassesList ShapeTest.scope ps = true →
      checkLeafPlanListFrom registry D cs ps = some leaves →
      (∀ c ∈ cs, Reached registry D ctx₀ c.2 ∧ c.1.Bounds c.2) →
      ∀ c ∈ leaves, Reached registry D ctx₀ c
  | [], [], _, _, h, _ => by
      simp only [checkLeafPlanListFrom_nil, Option.some.injEq] at h
      subst h
      intro _ hc
      cases hc
  | [], _ :: _, _, _, h, _ => by simp [checkLeafPlanListFrom_nil_cons] at h
  | _ :: _, [], _, _, h, _ => by simp [checkLeafPlanListFrom_cons_nil] at h
  | c :: cs, p :: ps, _, hd, h, hcs => by
      simp only [LeafPlan.dataPassesList, Bool.and_eq_true] at hd
      simp only [checkLeafPlanListFrom_cons] at h
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro d hd'
        have hc := hcs c List.mem_cons_self
        rcases List.mem_append.mp hd' with hd' | hd'
        · exact checkLeafPlanFrom_reached p c.1 c.2 l₁ hd.1 hc.2 h₁ hc.1 d hd'
        · exact checkLeafPlanListFrom_reached cs ps l₂ hd.2 h₂
            (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) d hd'
      · cases h
end

/-- **The leaves of a plan the checker accepts at the seed are reached** (`checkLeafPlan`, from
the seed's ceilings, which bound it), where the data of its reductions pass the shape tests of
the scope. -/
theorem checkLeafPlan_reached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {p : LeafPlan Sig} {leaves : List (Ctx Sig)}
    (hd : p.dataPasses ShapeTest.scope = true) (h : checkLeafPlan registry D ctx₀ p = some leaves) :
    ∀ c ∈ leaves, Reached registry D ctx₀ c :=
  checkLeafPlanFrom_reached p _ ctx₀ leaves hd (Supply.ofCtx_bounds ctx₀) h .seed

end Tamalean.Metatheory.Refutation.Search
