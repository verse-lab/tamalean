import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.Invariant.GuardedUniversals

/-!
# The formula condition of the solved check, at a leaf of the search

The solved check tests the formulas of a leaf last of its goals (`SolvedForm.formulaFailure`): a
conjunction, a disjunction or an existential not opened, or `⊥` (`unopened`); a universal guarded
by `KU` or by the built-in `Fresh` (`unrecordedGuard`); a guarded universal with a new instance
(`uninstantiated`).  The completeness statements ask, of each, that a move answers it at an open
leaf the search reaches, or that no such leaf fails so (`Completeness.lean`, `GoalMoves`).

* **A failure of the formula condition is the check's on the leaf's expansion**
  (`firstFailure_eq_formula`): no other condition reports one.
* **No leaf whose universals the check decides has a universal guarded by `KU` or `Fresh`**
  (`leafFailure_ne_unrecordedGuard`): the invariant of reached contexts says every universal is
  one the check decides (`GuardedUniversals`), and the check reports the failure only at a
  universal it does not decide.
* **The tiers of `acceptedMoves`** (`FormulaMoves.acceptedMoves_eq_nil`): every tier before the
  chases offers one move alone, whose data apply no destructor, so where the search has no move,
  none of them offers one, and the chases' tier offers no move it accepts whose data apply none.
  So an instance the search's saturation finds is a move
  (`FormulaMoves.acceptedMoves_ne_nil_of_saturation`), and so is a chase the search accepts
  (`FormulaMoves.acceptedMoves_ne_nil_of_chase`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-! ## The formula condition of the check -/

private theorem orElse_some {α : Type} {o : Option α} {f : Unit → Option α} {a : α}
    (h : o.orElse f = some a) : o = some a ∨ f () = some a := by
  cases o with
  | none => exact .inr h
  | some b => exact .inl h

private theorem firstOf_some {α : Type} :
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a → ∃ t ∈ ts, t () = some a
  | [], _, h => by simp [firstOf] at h
  | t :: ts, a, h => by
      simp only [firstOf] at h
      split at h
      · rename_i b hb
        cases h
        exact ⟨t, List.mem_cons_self, hb⟩
      · obtain ⟨t', ht', h'⟩ := firstOf_some h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- **A failure of the formula condition is the formula condition's**, on the context's
expansion: no other condition of the check reports one. -/
theorem firstFailure_eq_formula {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : FormulaFailure Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.goal (.formula f))) :
    formulaFailure registry lemmas (readCtx ctx) next = some (.goal (.formula f)) := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_some h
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
    rcases orElse_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [explainedFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · exact htv
  · obtain ⟨t', ht', htv'⟩ := firstOf_some htv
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

/-- **A failure the check reports at a leaf of the search is the formula condition's**, on the
leaf's expansion, with the certificate its path gives. -/
theorem leafFailure_eq_formula {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {f : FormulaFailure Sig}
    (h : leafFailure registry refs D lemmas l = .ok (some (.goal (.formula f)))) :
    formulaFailure registry lemmas (readCtx l.ctx) l.next = some (.goal (.formula f)) := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact firstFailure_eq_formula h

/-- The formulas the check reads: the context's, without the seeded lemmas. -/
theorem mem_of_mem_own {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {c : Constraint Sig}
    (h : c ∈ ctx.filter fun c => match c with
      | .formula φ => !lemmas.contains φ
      | _ => true) : c ∈ ctx :=
  (List.mem_filter.mp h).1

/-- **A formula of a context's expansion is one of the context**, or the ordering of the two
ends of an edge or a chain: the record of a node has no formula. -/
theorem formula_mem_of_mem_readCtx {ctx : Ctx Sig} {φ : NNFFormula Sig}
    (h : Constraint.formula φ ∈ readCtx ctx) :
    Constraint.formula φ ∈ ctx ∨ ∃ s t, φ = .atom true (.tLt s t) := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, h⟩ | ⟨s, k, t, l, -, he⟩
  · exact .inl h
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      reduceCtorEq, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · simp only [Constraint.ltIdx, Constraint.formula.injEq] at he
    exact .inr ⟨s, t, he⟩

/-! ## No universal guarded by `KU` or `Fresh` -/

/-- **The check reports a universal guarded by `KU` or `Fresh` only at one of the formulas it
reads**, a universal whose guards (`guardedOf`) have such an action. -/
theorem formulaFailure_unrecordedGuard {registry : GRuleRegistry Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {next : Supply} {φ : NNFFormula Sig}
    (h : formulaFailure registry lemmas ctx next = some (.goal (.formula (.unrecordedGuard φ)))) :
    Constraint.formula φ ∈ ctx ∧ isUniversal φ = true ∧ ∃ g, guardedOf φ = some g ∧
      (g.guards.any fun (G, _) => match G with
        | .KU _ | .Fresh _ => true
        | _ => false) = true := by
  unfold formulaFailure at h
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h
  cases hfe
  rcases orElse_some hf with h1 | h2
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | formula ψ => simp only at hcv; split at hcv <;> cases hcv
    | _ => cases hcv
  · rcases orElse_some h2 with h2 | h3
    · obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some h2
      cases c with
      | formula ψ =>
          simp only at hcv
          split at hcv
          · cases hcv
          · rename_i hu
            split at hcv
            · rename_i g hg
              split at hcv
              · rename_i hany
                cases hcv
                exact ⟨mem_of_mem_own hc, by simpa using hu, g, hg, hany⟩
              · cases hcv
            · cases hcv
      | _ => cases hcv
    · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp h3; cases h'

/-- **No leaf whose universals the check decides fails with a universal guarded by `KU` or
`Fresh`**: such a universal is one of the leaf's formulas (its expansion adds none but orderings,
which are atoms), and every universal of the leaf is guarded by other actions
(`GuardedUniversals`, which every context the checker reaches from a seed of the scope has:
`Reached.guardedUniversals`). -/
theorem leafFailure_ne_unrecordedGuard {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} (hg : GuardedUniversals l.ctx)
    (φ : NNFFormula Sig) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.goal (.formula (.unrecordedGuard φ)))) := by
  intro hf
  obtain ⟨hmem, hu, g, hgφ, hany⟩ := formulaFailure_unrecordedGuard (leafFailure_eq_formula hf)
  rcases formula_mem_of_mem_readCtx hmem with hmem | ⟨s, t, rfl⟩
  · have hd : universalsDecided false φ = true := by
      have := List.all_eq_true.mp hg _ hmem
      simpa using this
    have hdec : universalDecided φ = true := by
      cases φ <;> simp_all [isUniversal, universalsDecided]
    simp only [universalDecided, hgφ] at hdec
    obtain ⟨⟨G, i⟩, hm, hG⟩ := List.any_eq_true.mp hany
    have := List.all_eq_true.mp hdec _ hm
    cases G <;> simp_all
  · simp [isUniversal] at hu

/-! ## The tiers of `acceptedMoves`

`acceptedMoves` keeps the moves of `rankedMoves` whose data apply no destructor.  The tiers before
the chases each offer one move alone: a substitution, a rewriting, a collision, an eager move, a
move on the goal's equations, an instance.  Each proposes only moves whose data apply none (the
rewriting and the instance test it, the others supply no data of their own), so where one of them
offers its move, the search has it.  From the chases on, the search takes every move the tier
accepts (`searchAccept`). -/

namespace FormulaMoves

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

/-- A pair `dedupFirst` keeps is one of the list's. -/
theorem mem_of_mem_dedupFirstAux {α β : Type} [BEq α] :
    ∀ {seen : List α} {l : List (α × β)} {x : α × β}, x ∈ dedupFirstAux seen l → x ∈ l
  | _, [], _, h => by simp [dedupFirstAux] at h
  | seen, (a, b) :: rest, x, h => by
      simp only [dedupFirstAux] at h
      split at h
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)

/-- The substitution supplies no data of its own. -/
theorem dco_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataConstructorOnly = true := by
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
  · split at hx
    · cases hx
    · cases hx; rfl
  · cases hx

/-- The rewriting the search takes supplies no data that apply a destructor: it tests it. -/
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
  rename_i hgate
  split at hp
  · split at hp
    · cases hp
    · cases hp
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hgate
      simpa using hgate.2
  · cases hp

/-- The collisions supply no data of their own. -/
theorem dco_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataConstructorOnly = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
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
    · exact dco_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dco_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h

/-- The merges, the orderings and the eager splits supply no data of their own. -/
theorem dco_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataConstructorOnly = true := by
  have hfm : ∀ {α : Type} {f : α → Option (Reduction Sig)} {l : List α},
      (∀ a r, f a = some r → ∀ φ σ ρ, r ≠ .instantiate φ σ ρ) →
      (∀ a r, f a = some r → ∀ p q, r ≠ .normalize p q) →
      r ∈ l.filterMap f → r.dataConstructorOnly = true := fun hi hn h => by
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
    exact dco_of_ne (hi a r ha) (hn a r ha)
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
    · exact dco_of_mem_filterMap (fun _ _ h => by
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
    split at h <;> exact dco_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold orderLogMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    exact dco_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · rcases List.mem_append.mp h with h | h <;> exact dco_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals rfl) h

/-- The moves on the goal's equations supply no data of their own. -/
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
    exact dco_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dco_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h

/-- A test the search passes. -/
theorem eq_true_of_not_not {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

/-- The saturation move supplies no data that apply a destructor: it tests an instance's
bindings. -/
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
  all_goals (try cases h)
  all_goals first
    | rfl
    | exact eq_true_of_not_not ‹_›

/-- **The checker accepts the saturation move**: the logging of a `KU` and the sending of an
`In` are taken where it does, and an instance where it is useful, which asks the checker. -/
theorem checkReductionFrom_isSome_of_saturationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {chainBound : Bool} {next : Supply} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next = some r) :
    (checkReductionFrom registry refs next ctx r).isSome = true := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, _, h⟩ := findGuardMatch_eq_some _ _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals (try cases h)
  all_goals (try (simp only [checkReductionFrom]; assumption))
  have key : ∀ {φ g σ ρ}, usefulInstance registry next ctx φ g σ ρ = true →
      (checkInstantiateReduction registry next ctx φ σ ρ).isSome = true := by
    intro φ g σ ρ hu
    unfold usefulInstance at hu
    split at hu
    · rename_i heq
      obtain ⟨_, h1, -⟩ := Option.map_eq_some_iff.mp heq
      rw [h1]; rfl
    · rename_i heq
      obtain ⟨_, h1, -⟩ := Option.map_eq_some_iff.mp heq
      rw [h1]; rfl
    · cases hu
  simp only [checkReductionFrom]
  exact key ‹_›

/-- **The search accepts the move `r`** at `ctx`, whose supply is `next`, as it accepts the
moves of every tier from the chases on: the checker's cases over the traces the criteria keep,
without those the syntactic closer closes, with progress, or none left. -/
def searchAccept (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match prunedCasesR registry refs D next ctx r with
  | some [] => some (r, [])
  | some ctxs => if progresses ctx ctxs (readCtx ctx) then some (r, ctxs) else none
  | none => none

/-- The move the search accepts is the move itself. -/
theorem searchAccept_fst {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : searchAccept registry refs D next ctx r = some m) : m.1 = r := by
  unfold searchAccept at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- The search accepts a move whose pruned cases are none, or progress. -/
theorem searchAccept_isSome {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hc : prunedCasesR registry refs D next ctx r = some cases)
    (hp : cases = [] ∨ progresses ctx cases (readCtx ctx) = true) :
    (searchAccept registry refs D next ctx r).isSome = true := by
  unfold searchAccept
  rw [hc]
  rcases hp with rfl | hp
  · rfl
  · cases cases with
    | nil => rfl
    | cons c cs => simp [hp]

/-- **Where the search has no move, no tier before the chases offers one, and the chases offer
none whose data apply no destructor**: every tier before them offers one move alone, whose data
apply no destructor, and the chases' tier offers every move it accepts. -/
theorem acceptedMoves_eq_nil {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    (h : acceptedMoves registry refs D ctx memo next = []) :
    ((saturationMove? registry ctx memo (next := next)).bind fun r =>
        (prunedCases registry refs next ctx r).map fun ctxs => [(r, ctxs)]) = none ∧
      ∀ m ∈ (chaseMoves registry refs D ctx memo next).filterMap
        (searchAccept registry refs D next ctx), m.1.dataConstructorOnly = false := by
  have hall := List.filter_eq_nil_iff.mp h
  unfold rankedMoves at hall
  split at hall
  · rename_i m hm
    exact absurd (dco_of_substitutionMove? hm) (hall m (List.mem_singleton_self _))
  split at hall
  · rename_i m hm
    exact absurd (dco_of_normalizationMove? hm) (hall m (List.mem_singleton_self _))
  dsimp only at hall
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hcs
    exact absurd (dco_of_mem_collisionMoves hr') (hall _ (List.mem_singleton_self _))
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := List.exists_of_findSome?_eq_some hms
    split at hcs
    · cases hcs
      exact absurd (dco_of_mem_eagerMoves hr') (hall _ (List.mem_singleton_self _))
    · split at hcs
      · cases hcs
        exact absurd (dco_of_mem_eagerMoves hr') (hall _ (List.mem_singleton_self _))
      · cases hcs
    · cases hcs
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := List.exists_of_findSome?_eq_some hms
    split at hcs
    · cases hcs
      exact absurd (dco_of_mem_equationMoves hr') (hall _ (List.mem_singleton_self _))
    · split at hcs
      · cases hcs
        exact absurd (dco_of_mem_equationMoves hr') (hall _ (List.mem_singleton_self _))
      · cases hcs
    · cases hcs
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hcs
    exact absurd (dco_of_saturationMove? hr') (hall _ (List.mem_singleton_self _))
  rename_i hsat
  refine ⟨hsat, fun m hm => ?_⟩
  cases hd : m.1.dataConstructorOnly
  · rfl
  exfalso
  split at hall
  · refine hall m ?_ hd
    by_cases hw : m.2.isEmpty
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hm, hw⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simpa using hw⟩)
  · split at hall
    · rename_i hnil
      exact absurd (List.append_eq_nil_iff.mp hnil).2 (List.ne_nil_of_mem hm)
    · exact hall m (List.mem_append_right _ hm) hd

/-- **A chase the search accepts, whose data apply no destructor, is a move.** -/
theorem acceptedMoves_ne_nil_of_chase {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hr : r ∈ chaseMoves registry refs D ctx memo next) (hd : r.dataConstructorOnly = true)
    (ha : (searchAccept registry refs D next ctx r).isSome = true) :
    acceptedMoves registry refs D ctx memo next ≠ [] := fun h => by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ha
  have := (acceptedMoves_eq_nil h).2 m (List.mem_filterMap.mpr ⟨r, hr, hm⟩)
  rw [searchAccept_fst hm, hd] at this
  cases this

/-- **An instance the search's saturation finds is a move**: the tier before the chases, where no
earlier one offers a move, takes it alone, the checker accepting it. -/
theorem acceptedMoves_ne_nil_of_saturation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hs : saturationMove? registry ctx memo (next := next) = some r) :
    acceptedMoves registry refs D ctx memo next ≠ [] := fun h => by
  have hnone := (acceptedMoves_eq_nil h).1
  rw [hs] at hnone
  have hc := checkReductionFrom_isSome_of_saturationMove? (refs := refs) hs
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
  simp [prunedCases, hcs] at hnone

end FormulaMoves

end Tamalean.Core.Refutation.Search
