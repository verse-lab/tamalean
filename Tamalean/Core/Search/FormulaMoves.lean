import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Search.GoalReader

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
  chases offers one move alone, whose data pass the search's two tests (no destructor, every
  application at its arity: `Reduction.dataChecked`), so where the search has no move, none of
  them offers one, and the chases' tier offers no move it accepts whose data pass them.
  So an instance the search's saturation finds is a move
  (`FormulaMoves.acceptedMoves_ne_nil_of_saturation`), and so is a chase the search accepts
  (`FormulaMoves.acceptedMoves_ne_nil_of_chase`).
* **A formula not opened has its opening** (`FormulaMoves.acceptedMoves_ne_nil_of_unopened`):
  a conjunction, a disjunction, or an existential of a time point over a conjunction of atoms
  one of which mentions the bound slot, which the leaf has not opened: the opening is among the
  chases (the search reads such a formula as opened as the check does, `openedIn`, whatever the
  path's bookkeeping says), the checker accepts it on a formula of the leaf, and its case adds a
  part the leaf lacks, or an atom at the supply's next slot, new to a context the supply
  bounds.  Every other existential has its opening too, in the scope
  (`acceptedMoves_ne_nil_of_unopened_msg`, in `OpeningMoves.lean`).
* **`⊥` has a move** (`FormulaMoves.acceptedMoves_ne_nil_of_falsum`): its instance with no
  binding, first among the chases, which the checker accepts with no case.
* **A guarded universal with an instance the check finds has one the search's last tier finds**
  (`FormulaMoves.saturationMove?_isSome_of_uninstantiated`), over a structural carrier.  The
  check asks the saturation on the leaf's expansion, from an empty path, with the seeded lemmas
  not instantiated but read, as the search reads them, as formulas the leaf has; the search's
  last tier asks it on the leaf, with no instance taken and no logging done.  The two read one
  context (a context's expansion has its definitions, `ctxDefs_expand`), and every match the
  check accepts, the search's last tier walks and accepts.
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
    rcases orElse_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [explainedFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · exact htv
  · obtain ⟨t', ht', htv'⟩ := firstOf_some htv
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

/-! ## The definitions of a context's expansion -/

/-- The expansion of a context has its equations, in its order. -/
theorem ctxEqPairs_expand (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxEqPairs T ctx.expand = ctxEqPairs T ctx := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he]
  rw [he]
  unfold ctxEqPairs
  rw [List.flatMap_assoc]
  congr 1
  funext c
  cases c
  case node s n =>
    refine List.flatMap_eq_nil_iff.mpr fun d hd => ?_
    simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hd
    rcases hd with rfl | ⟨F, -, hF⟩ | ⟨_, -, rfl⟩
    · rfl
    · unfold Node.recordPremise at hF
      split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
        rcases hF with rfl | rfl <;> rfl
    · rfl
  all_goals simp [Constraint.expandOne, Constraint.ltIdx]

/-- The definitions of a context are its expansion's. -/
theorem ctxDefs_expand (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxDefs T ctx.expand = ctxDefs T ctx := by
  simp only [ctxDefs, ctxEqPairs_expand]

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
  rw [formulaFailure_eq] at h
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

`acceptedMoves` keeps the moves of `rankedMoves` whose data apply no destructor and have every
application at its symbol's arity (`Reduction.dataChecked`).  The tiers before the chases each
offer one move alone: a substitution, a rewriting, a collision, an eager move, a move on the
goal's equations, an instance.  Each proposes only moves whose data pass the two tests (the
rewriting and the instance test them, the others supply no data of their own), so where one of
them offers its move, the search has it.  From the chases on, the search takes every move the tier
accepts (`searchAccept`). -/

namespace FormulaMoves

/-- A reduction other than an instance and a rewriting supplies no data of its own. -/
theorem dck_of_ne {r : Reduction Sig} (hi : ∀ φ σ ρ, r ≠ .instantiate φ σ ρ)
    (hn : ∀ p q, r ≠ .normalize p q) : r.dataChecked = true := by
  cases r <;> first | rfl | exact absurd rfl (hi _ _ _) | exact absurd rfl (hn _ _)

/-- A move of a `filterMap` whose function yields only moves that supply no data. -/
theorem dck_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataChecked = true)
    (h : r ∈ l.filterMap f) : r.dataChecked = true := by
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
theorem dck_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataChecked = true := by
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

/-- The rewriting the search takes supplies no data that apply a destructor or a symbol at
another arity: it tests them. -/
theorem dck_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataChecked = true := by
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
theorem dck_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataChecked = true := by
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
    exact dck_of_mem_filterMap (fun _ _ h => by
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
    · exact dck_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dck_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

/-- The merges, the orderings and the eager splits supply no data of their own. -/
theorem dck_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataChecked = true := by
  have hfm : ∀ {α : Type} {f : α → Option (Reduction Sig)} {l : List α},
      (∀ a r, f a = some r → ∀ φ σ ρ, r ≠ .instantiate φ σ ρ) →
      (∀ a r, f a = some r → ∀ p q, r ≠ .normalize p q) →
      r ∈ l.filterMap f → r.dataChecked = true := fun hi hn h => by
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
    exact dck_of_ne (hi a r ha) (hn a r ha)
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
    · exact dck_of_mem_filterMap (fun _ _ h => by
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
    split at h <;> exact dck_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold orderLogMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    exact dck_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · rcases List.mem_append.mp h with h | h <;> exact dck_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals rfl) h

/-- The moves on the goal's equations supply no data of their own. -/
theorem dck_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataChecked = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact dck_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dck_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h

/-- A test the search passes. -/
theorem eq_true_of_not_not {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

/-- **An instance passes the search's tests on data where each binding does**: it applies no
destructor and is well formed. -/
theorem dataChecked_instantiate (φ : NNFFormula Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) :
    (Reduction.instantiate φ σ ρ).dataChecked =
      σ.all fun b => b.2.constructorOnly && b.2.wellFormed := by
  simp only [Reduction.dataChecked, Reduction.dataConstructorOnly, Reduction.dataWellFormed]
  induction σ with
  | nil => rfl
  | cons b σ ih =>
      simp only [List.all_cons, ← ih]
      cases b.2.constructorOnly <;> cases b.2.wellFormed <;> simp

/-- The saturation move supplies no data that apply a destructor or a symbol at another arity:
it tests an instance's bindings. -/
theorem dck_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.dataChecked = true := by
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
    | (rw [dataChecked_instantiate]; exact eq_true_of_not_not ‹_›)

/-- **The checker accepts the saturation move**: the logging of a `KU` and the sending of an
`In` are taken where it does, and an instance where it is useful, which asks the checker. -/
theorem checkReductionFrom_isSome_of_saturationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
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

/-- The saturation step supplies no data that apply a destructor: neither of its two calls of
the saturation move does. -/
theorem dck_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.dataChecked = true := by
  unfold saturationStep? at h
  rcases orElse_some h with h | h
  · exact dck_of_saturationMove? h
  · exact dck_of_saturationMove? h

/-- **The checker accepts the saturation step**, either call's move. -/
theorem checkReductionFrom_isSome_of_saturationStep? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    (checkReductionFrom registry refs next ctx r).isSome = true := by
  unfold saturationStep? at h
  rcases orElse_some h with h | h
  · exact checkReductionFrom_isSome_of_saturationMove? h
  · exact checkReductionFrom_isSome_of_saturationMove? h

/-- **The saturation step finds nothing only where the call the check reads finds nothing**:
the call without the path's instances and loggings (`Memo.unbooked`). -/
theorem saturationMove?_unbooked_eq_none {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool}
    (h : saturationStep? registry ctx memo next chainBound = none) :
    saturationMove? registry ctx memo.unbooked chainBound next chainBound = none := by
  unfold saturationStep? at h
  cases h₁ : saturationMove? registry ctx memo chainBound next chainBound with
  | some r => rw [h₁] at h; cases h
  | none => rw [h₁] at h; exact h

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
none whose data pass the search's tests** (`Reduction.dataChecked`): every tier before them offers
one move alone, whose data pass them, and the chases' tier offers every move it accepts. -/
theorem acceptedMoves_eq_nil {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply}
    (h : acceptedMoves registry refs D ctx memo next = []) :
    ((saturationStep? registry ctx memo next).bind fun r =>
        (prunedCases registry refs next ctx r).map fun ctxs => [(r, ctxs)]) = none ∧
      ∀ m ∈ (chaseMoves registry refs D ctx memo next).filterMap
        (searchAccept registry refs D next ctx), m.1.dataChecked = false := by
  have hall := List.filter_eq_nil_iff.mp h
  unfold rankedMoves at hall
  split at hall
  · rename_i m hm
    exact absurd (dck_of_substitutionMove? hm) (hall m (List.mem_singleton_self _))
  split at hall
  · rename_i m hm
    exact absurd (dck_of_normalizationMove? hm) (hall m (List.mem_singleton_self _))
  dsimp only at hall
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hcs
    exact absurd (dck_of_mem_collisionMoves hr') (hall _ (List.mem_singleton_self _))
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := List.exists_of_findSome?_eq_some hms
    split at hcs
    · cases hcs
      exact absurd (dck_of_mem_eagerMoves hr') (hall _ (List.mem_singleton_self _))
    · split at hcs
      · cases hcs
        exact absurd (dck_of_mem_eagerMoves hr') (hall _ (List.mem_singleton_self _))
      · cases hcs
    · cases hcs
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := List.exists_of_findSome?_eq_some hms
    split at hcs
    · cases hcs
      exact absurd (dck_of_mem_equationMoves hr') (hall _ (List.mem_singleton_self _))
    · split at hcs
      · cases hcs
        exact absurd (dck_of_mem_equationMoves hr') (hall _ (List.mem_singleton_self _))
      · cases hcs
    · cases hcs
  split at hall
  · rename_i ms hms
    obtain ⟨r', hr', hcs⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hcs
    exact absurd (dck_of_saturationStep? hr') (hall _ (List.mem_singleton_self _))
  rename_i hsat
  refine ⟨hsat, fun m hm => ?_⟩
  cases hd : m.1.dataChecked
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

/-- **A chase the search accepts, whose data pass the search's tests, is a move.** -/
theorem acceptedMoves_ne_nil_of_chase {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hr : r ∈ chaseMoves registry refs D ctx memo next) (hd : r.dataChecked = true)
    (ha : (searchAccept registry refs D next ctx r).isSome = true) :
    acceptedMoves registry refs D ctx memo next ≠ [] := fun h => by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ha
  have := (acceptedMoves_eq_nil h).2 m (List.mem_filterMap.mpr ⟨r, hr, hm⟩)
  rw [searchAccept_fst hm, hd] at this
  cases this

/-- **An instance the search's saturation finds is a move**: the tier before the chases, where no
earlier one offers a move, takes it alone, the checker accepting it; with the path's bookkeeping
or, where that finds none, without its instances and loggings (`saturationStep?`). -/
theorem acceptedMoves_ne_nil_of_saturation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hs : saturationStep? registry ctx memo next = some r) :
    acceptedMoves registry refs D ctx memo next ≠ [] := fun h => by
  have hnone := (acceptedMoves_eq_nil h).1
  rw [hs] at hnone
  have hc := checkReductionFrom_isSome_of_saturationStep? (refs := refs) hs
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
  simp [prunedCases, hcs] at hnone

/-! ## A formula not opened -/

/-- **The check reports a formula not opened only at one of the formulas it reads**, which the
context does not open (`openedIn`, with the slots of the context). -/
theorem formulaFailure_unopened {registry : GRuleRegistry Sig} {lemmas : List (NNFFormula Sig)}
    {ctx : Ctx Sig} {next : Supply} {φ : NNFFormula Sig}
    (h : formulaFailure registry lemmas ctx next = some (.goal (.formula (.unopened φ)))) :
    Constraint.formula φ ∈ ctx ∧
      openedIn ctx (ctx.flatMap Constraint.timeMetas).eraseDups φ = false := by
  rw [formulaFailure_eq] at h
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h
  cases hfe
  rcases orElse_some hf with h1 | h2
  · obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | formula ψ =>
        simp only at hcv
        split at hcv
        · cases hcv
        · rename_i hop
          cases hcv
          exact ⟨mem_of_mem_own hc, by simpa using hop⟩
    | _ => cases hcv
  · rcases orElse_some h2 with h2 | h3
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h2
      cases c with
      | formula ψ =>
          simp only at hcv
          repeat' split at hcv
          all_goals cases hcv
      | _ => cases hcv
    · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp h3; cases h'

private theorem isNode_of_mem_readCtx' {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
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
    | conclusionAt _ _ | irreducible _ | irreducibleAC _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

private theorem readCtx_readCtx' (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_of_mem_readCtx' hc

/-- A move `formulaMove?` proposes for a formula of the context's expansion is a formula move. -/
theorem mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {φ : NNFFormula Sig}
    {r : Reduction Sig} (h : Constraint.formula φ ∈ readCtx ctx)
    (hr : formulaMove? (readCtx ctx) memo φ = some (some r)) : r ∈ formulaMoves ctx memo := by
  unfold formulaMoves
  exact List.mem_filterMap.mpr ⟨φ, List.mem_filterMap.mpr ⟨_, h, rfl⟩, by simp [hr]⟩

/-- **A formula move is a chase**: the formula moves come among the chases, those `deferSplit`
puts last included. -/
theorem mem_chaseMoves_of_mem_formulaMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} (h : r ∈ formulaMoves ctx memo) :
    r ∈ chaseMoves registry refs D ctx memo next := by
  unfold chaseMoves
  generalize kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  dsimp only
  generalize List.partition (memo.derivedTarget ctx) _ = dg
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only
  simp only [List.partition_eq_filter_filter, List.mem_append, List.mem_filter]
  cases hd : deferSplit registry next ctx memo r
  · exact .inl (.inl (.inl (.inl (.inr ⟨h, by simp [hd]⟩))))
  · exact .inr ⟨h, rfl⟩

/-- A case that adds a constraint other than a node the expansion lacks progresses. -/
theorem progresses_case {ctx rc : Ctx Sig} {next : Supply} {X : Ctx Sig} {k : Constraint Sig}
    (hk : k ∈ X) (hn : k.isNode = false) (hnot : k ∉ rc) :
    progresses ctx [next.case X ctx] rc = true := by
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
    List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k, hk, by simp [hn, hnot]⟩

/-- Cases each of which progresses progress, whichever of them the pruning keeps. -/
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

/-- **The search accepts a move the checker accepts with progress in every case.** -/
theorem searchAccept_of_progress {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hr : ∀ s A, r ≠ .solveAction s A) (hr' : ∀ t l, r ≠ .solvePremise t l)
    (hc : checkReductionFrom registry refs next ctx r = some cases)
    (hp : ∀ c ∈ cases, progresses ctx [c] (readCtx ctx) = true) :
    (searchAccept registry refs D next ctx r).isSome = true :=
  searchAccept_isSome (cases := cases.filter fun br => !prunedCase registry br.2)
    (prunedCasesR_of_prunedCases hr hr' (by simp [prunedCases, hc])) (progresses_filter hp _)

/-- A constraint at the supply's next slot is none of a context's expansion the supply bounds. -/
theorem not_mem_readCtx_of_slot {next : Supply} {ctx : Ctx Sig} (hb : next.Bounds ctx)
    {k : Constraint Sig} (hk : (⟨next.slot⟩ : TimeMetaId) ∈ k.timeMetas) : k ∉ readCtx ctx :=
  fun hm => Nat.lt_irrefl _ (hb.slot_lt_expand hm hk)

/-- An atom that mentions the bound slot mentions the slot it is renamed to. -/
theorem mem_timeMetas_renameSlot {b : Bool} {a : FormulaAtom Sig} {i p : TimeMetaId}
    (h : i ∈ (NNFFormula.atom b a).timeMetas) :
    p ∈ (NNFFormula.atom b (a.renameSlot i p)).timeMetas := by
  cases b <;> cases a <;>
    simp only [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
      TraceFormula.timeMetas, FormulaAtom.renameSlot, List.mem_cons, List.not_mem_nil,
      or_false] at h ⊢ <;>
    (rcases h with rfl | rfl <;> simp)

/-- **A formula of the leaf that the leaf has not opened, whose opening progresses, has a
move**: its opening (`formulaMove?`, which reads the formula as the check does, `openedIn`,
whatever the path's bookkeeping says), among the chases, which the checker accepts on a formula
of the leaf and whose case adds a part the leaf lacks, or an atom at the supply's next slot, new
to a context the supply bounds. -/
theorem acceptedMoves_ne_nil_of_not_openedIn {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {φ : NNFFormula Sig} (hb : l.next.Bounds l.ctx)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ =
      false)
    (hp : opensWithProgress φ = true) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  have hin : Constraint.formula φ ∈ l.ctx := by
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨s, t, rfl⟩
    · exact h
    · simp [opensWithProgress] at hp
  have hcontains : l.ctx.contains (Constraint.formula φ) = true := List.contains_iff_mem.mpr hin
  -- the move, the chase it is, and that the search accepts it
  suffices ∃ r, formulaMove? (readCtx l.ctx) l.memo φ = some (some r) ∧
      (∀ s A, r ≠ .solveAction s A) ∧ r.dataChecked = true ∧
      (searchAccept registry refs D l.next l.ctx r).isSome = true by
    obtain ⟨r, hr, hsa, hd, ha⟩ := this
    exact acceptedMoves_ne_nil_of_chase
      (mem_chaseMoves_of_mem_formulaMoves (mem_formulaMoves hmem hr)) hd ha
  have hnew : ∀ {k : Constraint Sig}, (⟨l.next.slot⟩ : TimeMetaId) ∈ k.timeMetas →
      k ∉ readCtx l.ctx := fun hk => not_mem_readCtx_of_slot hb hk
  -- the search reads the formula as the check does: not opened, whatever the bookkeeping says
  have hsolved : ∀ c : Bool, (c && openedIn (readCtx l.ctx)
      ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ) = false := by
    intro c; rw [hop]; simp
  have hsolved' : ∀ c : Bool, (c && openedIn (readCtx (readCtx l.ctx))
      ((readCtx (readCtx l.ctx)).flatMap Constraint.timeMetas).eraseDups φ) = false := by
    rw [readCtx_readCtx']; exact hsolved
  cases φ with
  | and a b =>
      refine ⟨.decomposeFormula (.and a b), by simp [formulaMove?, hsolved'], fun _ _ => nofun, rfl,
        ?_⟩
      have hc : checkReductionFrom registry refs l.next l.ctx (.decomposeFormula (.and a b)) =
          some [l.next.case [.formula a, .formula b] l.ctx] := by
        simp [checkReductionFrom, checkDecomposeFormula, hin]
      refine searchAccept_of_progress (fun _ _ => nofun) (fun _ _ => nofun) hc fun c hc' => ?_
      rw [List.mem_singleton.mp hc']
      simp only [openedIn, Bool.and_eq_false_iff] at hop
      rcases hop with ha | hb'
      · exact progresses_case (k := .formula a) (by simp) rfl (by simpa using ha)
      · exact progresses_case (k := .formula b) (by simp) rfl (by simpa using hb')
  | or a b =>
      refine ⟨.decomposeFormula (.or a b), by simp [formulaMove?, hsolved'], fun _ _ => nofun, rfl,
        ?_⟩
      have hc : checkReductionFrom registry refs l.next l.ctx (.decomposeFormula (.or a b)) =
          some [l.next.case [.formula a] l.ctx, l.next.case [.formula b] l.ctx] := by
        simp [checkReductionFrom, checkDecomposeFormula, hin]
      refine searchAccept_of_progress (fun _ _ => nofun) (fun _ _ => nofun) hc fun c hc' => ?_
      simp only [openedIn, Bool.or_eq_false_iff] at hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact progresses_case (k := .formula a) (by simp) rfl (by simpa using hop.1)
      · exact progresses_case (k := .formula b) (by simp) rfl (by simpa using hop.2)
  | exT i body =>
      obtain ⟨atoms, hatoms, hany⟩ : ∃ atoms, conjSignedAtoms body = some atoms ∧
          (atoms.any fun sa => (NNFFormula.atom sa.1 sa.2).timeMetas.contains i) = true := by
        cases h : conjSignedAtoms body <;> simp_all [opensWithProgress]
      by_cases hact : ∃ A, body = .atom true (.action A i)
      · obtain ⟨A, rfl⟩ := hact
        -- the context observes `A` nowhere: an observation would open the existential
        have hobs : ∀ A' s, Constraint.formula (.atom true (.action A' s)) ∈ readCtx l.ctx →
            A' ≠ A := by
          rintro A' s hc rfl
          have hs : s ∈ ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups :=
            List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_, hc, by
              simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
                FormulaAtom.toTrace, TraceFormula.timeMetas]⟩)
          simp only [openedIn, conjSignedAtoms, FormulaAtom.renameSlot, ite_true,
            List.all_cons, List.all_nil, Bool.and_true, List.any_eq_false] at hop
          exact hop s hs (List.contains_iff_mem.mpr hc)
        refine ⟨.openExistsAction (.exT i (.atom true (.action A i))), ?_, fun _ _ => nofun, rfl,
          ?_⟩
        · simp only [formulaMove?, readCtx_readCtx', hsolved]
          simp only [ite_true, Option.some.injEq, ite_eq_right_iff, reduceCtorEq, imp_false,
            Bool.false_or, List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
          refine fun c hc => ?_
          split
          · rename_i A' s
            simpa using hobs A' s hc
          · rfl
        · have hc : checkReductionFrom registry refs l.next l.ctx
              (.openExistsAction (.exT i (.atom true (.action A i)))) =
              some [l.next.case [Constraint.observed A ⟨l.next.slot⟩] l.ctx] := by
            simp [checkReductionFrom, checkOpenExistsAction, hin]
          refine searchAccept_of_progress (fun _ _ => nofun) (fun _ _ => nofun) hc fun c hc' => ?_
          rw [List.mem_singleton.mp hc']
          exact progresses_case (List.mem_singleton_self _) rfl (hnew (by
            simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas,
              NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]))
      · refine ⟨.openExistsFormula (.exT i body), ?_, fun _ _ => nofun, rfl, ?_⟩
        · cases body
          case atom b a =>
            cases b <;> cases a
            case true.action A j =>
              have hj : ¬ j = i := fun h => hact ⟨A, by rw [h]⟩
              simp [formulaMove?, hsolved', hj]
            all_goals simp [formulaMove?, hsolved']
          all_goals simp [formulaMove?, hsolved']
        · have hc : checkReductionFrom registry refs l.next l.ctx (.openExistsFormula (.exT i body)) =
              some [l.next.case (atoms.map fun sa =>
                Constraint.formula (.atom sa.1 (sa.2.renameSlot i ⟨l.next.slot⟩))) l.ctx] := by
            simp [checkReductionFrom, checkOpenExistsFormula, hin, hatoms]
          refine searchAccept_of_progress (fun _ _ => nofun) (fun _ _ => nofun) hc fun c hc' => ?_
          rw [List.mem_singleton.mp hc']
          obtain ⟨sa, hsa, hi⟩ := List.any_eq_true.mp hany
          exact progresses_case (List.mem_map_of_mem hsa) rfl
            (hnew (mem_timeMetas_renameSlot (List.contains_iff_mem.mp hi)))
  | _ => simp [opensWithProgress] at hp

/-- **A formula not opened, whose opening progresses, has a move**: the check reports it at a
formula of the leaf that the leaf has not opened (`formulaFailure_unopened`), whose opening is a
move (`acceptedMoves_ne_nil_of_not_openedIn`). -/
theorem acceptedMoves_ne_nil_of_unopened {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hb : l.next.Bounds l.ctx)
    (hf : leafFailure registry refs D lemmas l = .ok (some (.goal (.formula (.unopened φ)))))
    (hp : opensWithProgress φ = true) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨hmem, hop⟩ := formulaFailure_unopened (leafFailure_eq_formula hf)
  exact acceptedMoves_ne_nil_of_not_openedIn hb hmem hop hp

/-! ## `⊥` -/

/-- **The checker closes a `⊥` of the context**: the instance of `⊥` with no binding has no case,
its one disjunct refuted. -/
theorem checkReductionFrom_falsum {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {next : Supply} {ctx : Ctx Sig}
    (h : Constraint.formula .ff ∈ ctx) :
    checkReductionFrom registry refs next ctx (.instantiate .ff [] []) = some [] := by
  simp [checkReductionFrom, checkInstantiateReduction, h, instantiateE, NNFFormula.peelAll,
    NNFFormula.peelAllAux, NNFFormula.disjuncts, NNFFormula.subst, refutedIn, orList]

/-- **A context with `⊥` has a move**: the instance of `⊥` with no binding (`falsumMoves`), first
among the chases, which the checker accepts with no case and whose data apply no destructor. -/
theorem acceptedMoves_ne_nil_of_mem_falsum {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : Constraint.formula .ff ∈ ctx) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  refine acceptedMoves_ne_nil_of_chase (r := .instantiate .ff [] []) ?_ rfl
    (searchAccept_of_progress (fun _ _ => nofun) (fun _ _ => nofun)
      (checkReductionFrom_falsum h) nofun)
  unfold chaseMoves
  generalize kuDiscipline registry ctx _ = kd
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  dsimp only
  generalize List.partition (memo.derivedTarget ctx) _ = dg
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (by simp [falsumMoves, h]))))))

/-- **A leaf that fails the check with `⊥` not opened has a move**: the `⊥` is one of the leaf's
formulas (its expansion adds none but orderings), which the instance of `⊥` closes. -/
theorem acceptedMoves_ne_nil_of_falsum {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (hf : leafFailure registry refs D lemmas l = .ok (some (.goal (.formula (.unopened .ff))))) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨hmem, -⟩ := formulaFailure_unopened (leafFailure_eq_formula hf)
  rcases formula_mem_of_mem_readCtx hmem with h | ⟨_, _, h⟩
  · exact acceptedMoves_ne_nil_of_mem_falsum h
  · cases h

/-! ## A guarded universal with a new instance

The check asks the saturation for the next instance on the leaf's expansion, from an empty path,
without `reuseChainBound`, and with the seeded lemmas not instantiated (`formulaGoals`).  The
search's last tier asks it on the leaf, with no instance taken and no logging done
(`Memo.unbooked`), past `reuseChainBound` and `dealCap` (`saturationStep?`).  The two calls read
one context: an expansion is its own expansion, the checker reads a context's definitions and
refutations off its expansion (`ctxDefs_expand`), and an instance asks the checker about a
universal of the context, which its expansion has too (`usefulInstance_readCtx`).  Neither has
taken an instance or a logging.  The check's universals are among the search's, it matches them
against the same observations, and over a structural carrier both match a guard syntactically,
so `dealCap` is never reached.  So where the check finds an instance, the search's last tier
finds a move (`saturationMove?_isSome_of_uninstantiated`). -/

/-- **An instance is useful on a context's expansion where it is on the context**, for a formula
of the context: the checker reads the formula in both, and reads the definitions and the
refutations off the expansion (`ctxDefs_expand`), and the instance reads whether its result is
present or holds off the expansion. -/
theorem usefulInstance_readCtx {registry : GRuleRegistry Sig} {next : Supply} {X : Ctx Sig}
    {φ : NNFFormula Sig} {g : Guarded Sig} {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hφ : Constraint.formula φ ∈ X) :
    usefulInstance registry next (readCtx X) φ g σ ρ = usefulInstance registry next X φ g σ ρ := by
  have h₁ : (readCtx X).contains (.formula φ) = true :=
    List.contains_iff_mem.mpr (Ctx.mem_expand_of_mem hφ rfl)
  have h₂ : X.contains (.formula φ) = true := List.contains_iff_mem.mpr hφ
  have he : (readCtx X).expand = readCtx X := readCtx_readCtx' X
  unfold usefulInstance checkInstantiateReduction
  simp only [h₁, h₂, ↓reduceIte, readCtx_readCtx', he]
  rw [show ctxDefs registry.theory (readCtx X) = ctxDefs registry.theory X from
    ctxDefs_expand _ _, show X.expand = readCtx X from rfl]
  generalize instantiateE registry (ctxDefs registry.theory X) _ (readCtx X) φ σ ρ = I
  rcases I with _ | ψ
  · rfl
  · cases ψ <;> rfl

/-- The logging of a `KU` is accepted on a context's expansion where it is on the context: the
checker reads the fact off the expansion. -/
theorem checkKuLogReduction_isSome_readCtx {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {next : Supply} {X : Ctx Sig} {t : Sig.GTermPattern}
    {s : TimeMetaId} :
    (checkKuLogReduction registry next (readCtx X) t s).isSome =
      (checkKuLogReduction registry next X t s).isSome := by
  unfold checkKuLogReduction
  rw [show (readCtx X).expand = readCtx X from readCtx_readCtx' X,
    show X.expand = readCtx X from rfl]
  split <;> rfl

/-- **The matcher reads an equation guard alike whatever `capped` says, where it matches
syntactically** (`modE` false): only the matching modulo the theory reads it. -/
theorem matchEqGuard_capped {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} (c c' : Bool) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (e : FormulaAtom Sig) :
    matchEqGuard T acs false defs n xs is c σ ρ e =
      matchEqGuard T acs false defs n xs is c' σ ρ e := by
  cases e <;> simp only [matchEqGuard, Bool.not_false, ↓reduceIte]

/-- A pass of the matcher over the equation guards reads them alike whatever `capped` says, where
it matches syntactically (`matchEqGuard_capped`). -/
theorem matchEqGuardsPass_capped {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} (c c' : Bool) :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      matchEqGuardsPass T acs false defs n xs is c es σ ρ =
        matchEqGuardsPass T acs false defs n xs is c' es σ ρ
  | [], _, _ => rfl
  | e :: es, σ, ρ => by
      simp only [matchEqGuardsPass, matchEqGuard_capped c c' σ ρ e]
      cases matchEqGuard T acs false defs n xs is c' σ ρ e with
      | none => simp only [matchEqGuardsPass_capped c c' es σ ρ]
      | some bs => simp only [matchEqGuardsPass_capped c c' es]

/-- The passes of the matcher over the equation guards read them alike whatever `capped` says,
where it matches syntactically (`matchEqGuardsPass_capped`, at every pass). -/
theorem matchEqGuardsFrom_capped {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} (c c' : Bool) :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      matchEqGuardsFrom T acs false defs n xs is c fuel es σ ρ =
        matchEqGuardsFrom T acs false defs n xs is c' fuel es σ ρ
  | 0, _, _, _ => rfl
  | fuel + 1, es, σ, ρ => by
      simp only [matchEqGuardsFrom, matchEqGuardsPass_capped c c' es σ ρ,
        matchEqGuardsFrom_capped c c' fuel]

/-- **The equation guards match alike whatever `capped` says, where they are matched
syntactically** (`modE` false): only the matching modulo the theory reads it
(`matchEqGuardsFrom_capped`). -/
theorem matchEqGuards_capped {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} (c c' : Bool) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) :
    matchEqGuards T acs false defs n xs is c es σ ρ =
      matchEqGuards T acs false defs n xs is c' es σ ρ :=
  matchEqGuardsFrom_capped c c' _ es σ ρ

/-- **A match of the guards against observations matched syntactically is a match against more
observations**, whatever the matching modulo the theory, where the continuation `p'` accepts
what `p` accepts: the walk over `obs'` passes the matches of the walk over `obs`. -/
theorem findGuardMatch_isSome_of_sub {α β : Type}
    {obs obs' : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE modE' : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same same' : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α}
    {p' : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option β}
    (hnone : ∀ o ∈ obs, o.2.2.2 = none) (hsub : ∀ o ∈ obs, o ∈ obs')
    (hp : ∀ σ ρ virt, (p σ ρ virt).isSome = true → (p' σ ρ virt).isSome = true) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      (findGuardMatch obs modE same p gs σ ρ virt).isSome = true →
        (findGuardMatch obs' modE' same' p' gs σ ρ virt).isSome = true
  | [], σ, ρ, virt, h => by
      simp only [findGuardMatch] at h ⊢
      exact hp σ ρ virt h
  | (G, i) :: gs, σ, ρ, virt, h => by
      simp only [findGuardMatch, List.findSome?_isSome_iff] at h ⊢
      obtain ⟨⟨A, s, src, An⟩, hmem, h⟩ := h
      refine ⟨(A, s, src, An), hsub _ hmem, ?_⟩
      obtain rfl : An = none := hnone _ hmem
      dsimp only at h ⊢
      split at h
      · cases h
      split
      · contradiction
      -- the syntactic match is the one taken: the observation has no normal form to match
      split at h
      · rename_i b hb
        obtain ⟨σ', hσ', hb⟩ := Option.bind_eq_some_iff.mp hb
        have ih := findGuardMatch_isSome_of_sub (modE' := modE') (same' := same') hnone hsub hp
          gs σ' _ _ (by rw [hb]; rfl)
        split
        · rfl
        · rename_i hnone'
          rw [hσ', Option.bind_some] at hnone'
          rw [hnone'] at ih
          cases ih
      · cases h

/-- **Where the check finds an instance, the search's last tier finds a move**, over a
structural carrier: the saturation asked as the check asks it, on the expansion of `X` from an
empty path with the universals `exempt` not instantiated, finds a move only where the search's
last tier, on `X` with no instance taken and no logging done, finds one.  The two read one
context, the check's universals are among the search's, and both match their guards against
the same observations, syntactically; each match the check accepts, the search accepts. -/
theorem saturationMove?_isSome_of_exempt {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {exempt : List (NNFFormula Sig)} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true)
    (h : saturationMove? registry (readCtx X) {} false next true exempt = some r) :
    (saturationMove? registry X memo.unbooked false next false).isSome = true := by
  unfold saturationMove? at h ⊢
  dsimp only at h ⊢
  simp only [readCtx_readCtx', hT, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Memo.unbooked] at h ⊢
  split at h
  · cases h
  rename_i hany
  split
  · exact absurd ‹_› hany
  obtain ⟨⟨φ, g⟩, hcl, hx⟩ := List.exists_of_findSome?_eq_some h
  have hcl' := (List.mem_filter.mp hcl).1
  -- the universal is one of the leaf's: an ordering atom has no guard
  have hφX : Constraint.formula φ ∈ X := by
    obtain ⟨φ', hφ', hφg⟩ := List.mem_filterMap.mp hcl'
    obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hmem : Constraint.formula φ' ∈ readCtx X := by
      obtain ⟨c, hc, hcφ⟩ := List.mem_filterMap.mp hφ'
      split at hcφ
      · cases hcφ; exact hc
      · cases hcφ
    rcases formula_mem_of_mem_readCtx hmem with h' | ⟨s, t, rfl⟩
    · exact h'
    · simp [guardedOf, NNFFormula.peelAll, NNFFormula.peelAllAux] at hg'
  rw [List.findSome?_isSome_iff]
  refine ⟨(φ, g), List.mem_filter.mpr ⟨hcl', by simp⟩, ?_⟩
  dsimp only at hx ⊢
  refine findGuardMatch_isSome_of_sub ?_ (fun o ho => ho) ?_ _ _ _ _ (by rw [hx]; rfl)
  · -- the carrier is structural: no observation has a normal form to match
    intro o ho
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ho
    rfl
  · intro σ ρ virt hp
    rw [matchEqGuards_capped true false] at hp
    rw [List.findSome?_isSome_iff] at hp ⊢
    obtain ⟨⟨σ', ρ'⟩, hm, hy⟩ := hp
    refine ⟨⟨σ', ρ'⟩, hm, ?_⟩
    rcases virt with _ | ⟨_ | ⟨t, s⟩, rest⟩ <;> dsimp only at hy ⊢
    · rwa [usefulInstance_readCtx hφX] at hy
    · rwa [usefulInstance_readCtx hφX] at hy
    · rwa [checkKuLogReduction_isSome_readCtx] at hy

/-- **The check reports a guarded universal with a new instance only where the saturation, asked
as the check asks it, finds one**: on the context, from an empty path, without
`reuseChainBound`, with the seeded lemmas not instantiated. -/
theorem formulaFailure_uninstantiated {registry : GRuleRegistry Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {next : Supply} {r : Reduction Sig}
    (h : formulaFailure registry lemmas ctx next = some (.goal (.formula (.uninstantiated r)))) :
    saturationMove? registry ctx {} false next true lemmas = some r := by
  rw [formulaFailure_eq] at h
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp h
  cases hfe
  rcases orElse_some hf with h1 | h2
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | formula ψ => simp only at hcv; split at hcv <;> cases hcv
    | _ => cases hcv
  · rcases orElse_some h2 with h2 | h3
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h2
      cases c with
      | formula ψ =>
          simp only at hcv
          repeat' split at hcv
          all_goals cases hcv
      | _ => cases hcv
    · obtain ⟨r', hr', hrr⟩ := Option.map_eq_some_iff.mp h3
      cases hrr
      exact hr'

/-- **A guarded universal with an instance the check finds has one the search's last tier
finds**, over a structural carrier: the check's call of the saturation finds a move only where
the search's last tier, with no instance taken and no logging done, finds one
(`saturationMove?_isSome_of_exempt`).  The seeded lemmas are formulas of the leaf for both: an
instance whose result one of them is, or one of whose disjuncts one of them makes true, is new
to neither. -/
theorem saturationMove?_isSome_of_uninstantiated {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true)
    (hf : leafFailure registry refs D lemmas l =
      .ok (some (.goal (.formula (.uninstantiated r))))) :
    (saturationMove? registry l.ctx l.memo.unbooked false l.next false).isSome = true :=
  saturationMove?_isSome_of_exempt hT (formulaFailure_uninstantiated (leafFailure_eq_formula hf))

end FormulaMoves

end Tamalean.Core.Refutation.Search
