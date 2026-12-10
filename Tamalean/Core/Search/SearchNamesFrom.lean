module

public import Tamalean.Core.Search.CaseNames
import Tamalean.Core.Search.MatchModuloShapes
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.SearchInstances
import Tamalean.Core.Search.Invariant.SplitRecordsKept
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Search.GuardsMatch
import Tamalean.Core.Search.SearchMetas

/-!
# The names the search's moves take from the context

The checker does not read every name of a move's data from the context (`Reduction.NamesFrom`):
the two names `splitEq` equates, the variable a group equation is solved for, and the binders an
instance binds.  The search takes the first two from the context: the names of a split are
metavariables of the context's equations, sort conditions or logged terms after its definitions
(`namesMetas_of_mem_splitEqMoves`), and the variable a group equation is solved for is one of its
sides (`namesMetas_of_mem_groupEquationMoves`).  Every other generator supplies none of them,
generator by generator as in `SearchMetas.lean`.  The binders of the saturation's instances are
asked of the saturation (`SaturationBinds`, proved in `SaturationBinds.lean`).  With the search's
data (`SearchMove.dataMetas`), every move the search's model takes has data the checker's cases
read (`SearchMove.namesFrom`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The names of a reduction's data that `Reduction.dataMetas` does not test**, tested by `S`,
and the binders of an instance bound: the two names `splitEq` equates and the variable a group
equation is solved for.  Every other reduction is `true`. -/
@[expose] def _root_.Tamalean.Core.Refutation.Reduction.namesMetas (S : TermMetaId → Bool) :
    Reduction Sig → Bool
  | .instantiate φ σ _ => φ.peelAll.1.all fun x => (Bindings.lookup σ x).isSome
  | .splitEq a b => S a && S b
  | .solveFor _ _ x _ => S x
  | .changeVar x _ _ => S x
  | _ => true

namespace SearchNamesMoves

open FormulaMoves AttackerMoves SearchInstances

variable {S : TermMetaId → Bool}

/-- A move of a `filterMap` whose function yields only moves that supply no data. -/
theorem dne_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.namesMetas S = true)
    (h : r ∈ l.filterMap f) : r.namesMetas S = true := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

/-- The substitution supplies no data of its own. -/
theorem dne_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.namesMetas S = true := by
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


/-- The collisions supply no data of their own. -/
theorem dne_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.namesMetas S = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · unfold chainUniqueMoves at h
    exact dne_of_mem_filterMap (fun _ _ h => by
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
    · exact dne_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals cases h
        rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨_, _, rfl⟩ := mem_lastEqualityMoves h; rfl

/-- The merges, the orderings and the eager splits supply no data of their own. -/
theorem dne_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.namesMetas S = true := by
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
    split at h <;> exact dne_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        all_goals rfl) h
  · unfold eagerGroupSplitMoves at h
    split at h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        rfl) h

/-- The moves on the goal's equations supply no data of their own. -/
theorem dne_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.namesMetas S = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    exact dne_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact dne_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dne_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h


/-- **A linear move names a variable of its equation**: a change of variables is for one of the
equation's metavariables, and a root names none. -/
theorem linearMove_namesMetas {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    {l r : Sig.GTermPattern} {sorted defined : TermMetaId → Bool} {m : Reduction Sig}
    (hS : ∀ x ∈ l.metas ++ r.metas, S x = true)
    (h : linearMove T sorted defined G l r = some m) : m.namesMetas S = true := by
  unfold linearMove at h
  dsimp only at h
  split at h
  · cases h
  rename_i hnot
  split at h
  · rename_i x a y b _ hsort
    cases h
    have hx : (x, a) ∈ linearVars sorted (groupCoefs G (normPat T (G.divP l r))) :=
      mem_sortBy.mp (by rw [hsort]; exact List.mem_cons_self)
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and,
      Bool.not_eq_true] at hnot
    have := hnot.1.2 (x, a) hx
    simp only [Bool.not_eq_false'] at this
    exact hS x (List.contains_iff_mem.mp this.2)
  · split at h
    · cases h
    split at h <;> cases h <;> rfl
  · cases h

/-- **The naming tier names variables of the context's equations**: a change of variables names a
variable of an equation of the context (`linearMove_namesMetas`), and the naming and a root name
none. -/
theorem namesMetas_of_nameTermMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : nameTermMove? registry ctx next = some m) :
    m.1.namesMetas (freeIn ctx) = true := by
  unfold nameTermMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hm : m.1 = r := by
    cases r <;> simp only at h <;> try cases h
    all_goals
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h
  rw [hm]
  rcases List.mem_append.mp (List.mem_filter.mp hr).1 with hr | hr
  · obtain ⟨G, -, l, r', hlr, sorted, defined, hm⟩ := SearchNames.mem_linearMoves hr
    obtain ⟨hlM, hrM⟩ := metasIn_of_eq_mem (SearchNames.eq_mem_of_mem_eqTermList hlr)
    refine linearMove_namesMetas (fun x hx => ?_) hm
    simp only [freeIn, decide_eq_true_eq]
    rcases List.mem_append.mp hx with hx | hx
    · exact hlM x hx
    · exact hrM x hx
  · unfold nameTermMoves at hr
    dsimp only at hr
    split at hr
    · cases hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
      rfl

theorem dne_of_evaluationMove? {registry : GRuleRegistry Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry ctx next = some m) : m.1.namesMetas S = true := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.namesMetas S = true) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.namesMetas S = true) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.namesMetas S = true := by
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
    · exact dne_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl


theorem dne_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.namesMetas S = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl


theorem dne_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.namesMetas S = true := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem dne_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.namesMetas S = true := by
  unfold chainMoves at h
  exact dne_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dne_of_mem_formulaMoves {T : GTheory Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ formulaMoves T ctx memo) :
    r.namesMetas S = true := by
  rw [formulaMoves_eq] at h
  refine dne_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem dne_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.namesMetas S = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled ctx A s (.solveAction s A) kdF tab =
      some r → r.namesMetas S = true := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact dne_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact dne_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem dne_premiseMove {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : premiseMove ctx F s = some r) : r.namesMetas S = true := by
  unfold premiseMove at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem dne_of_mem_producerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) :
    r.namesMetas S = true := by
  rw [producerMoves_eq] at h
  dsimp only at h
  exact dne_of_mem_filterMap (fun _ _ h => dne_premiseMove h) h

theorem dne_of_mem_chaseMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry D ctx memo next) : r.namesMetas S = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves registry.theory ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.namesMetas S = true :=
    fun _ hx => dne_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.namesMetas S = true :=
    fun _ hx => dne_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.namesMetas S = true := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact dne_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact dne_of_mem_falsumMoves h
  · exact dne_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dne_of_mem_completionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry ctx memo) :
    r.namesMetas S = true := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact dne_of_mem_filterMap (fun _ _ h => by
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h) h
  · obtain ⟨_, _, _, _, rfl⟩ := mem_groupAtomMoves h
    rfl


theorem dne_of_mem_supplyMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves ctx) : r.namesMetas S = true := by
  obtain ⟨s, l, rfl⟩ := mem_supplyMoves h
  rfl


theorem dne_of_roundMove {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : RoundMove registry next ctx m) :
    m.1.namesMetas S = true := by
  obtain ⟨x, t, hx⟩ := h
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx; rfl
  · cases hx

end SearchNamesMoves

/-! ## The generators that name data -/

open FormulaMoves AttackerMoves SearchInstances SearchNamesMoves

/-- The metavariables of the context's patterns after its definitions are free in it. -/
theorem freeIn_resolveN {T : GTheory Sig} {X : Ctx Sig} {p : Sig.GTermPattern}
    (hp : MetasIn (CtxFree X) p) {m : TermMetaId}
    (hm : m ∈ (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) p).metas) : CtxFree X m :=
  metasIn_resolveN_ctxDefs hp _ m hm

/-- **The names of a split of two metavariables are metavariables the context has free**: they
are metavariables, after the context's definitions, of a pair of its equations, of a pattern of a
sort condition, or of the atoms of a `KU` it logs. -/
theorem namesMetas_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) :
    r.namesMetas (freeIn ctx) = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp h
  have hab := List.mem_eraseDups.mp hab
  have key : CtxFree (readCtx ctx) a ∧ CtxFree (readCtx ctx) b := by
    have hpairs : ∀ {ms : List TermMetaId} (P : TermMetaId → Prop), (∀ m ∈ ms, P m) →
        ∀ {f : TermMetaId → TermMetaId → Bool}, (a, b) ∈ ms.flatMap (fun a =>
          (ms.filter (f a)).map fun b => (a, b)) → P a ∧ P b := by
      intro ms P hP f hm
      obtain ⟨a', ha', hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨b', hb', he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hP _ ha', hP _ (List.mem_filter.mp hb').1⟩
    simp only [List.mem_append] at hab
    rcases hab with (hab | hab) | hab
    · obtain ⟨⟨l, r⟩, hlr, hab⟩ := List.mem_flatMap.mp hab
      dsimp only at hab
      split at hab
      · cases hab
      · refine hpairs _ (fun m hm => ?_) hab
        rcases List.mem_append.mp (List.mem_eraseDups.mp hm) with hm | hm
        · exact freeIn_resolveN (fun m hm => freeMetas_of_mem_ctxEqPairs hlr (.inl hm)) hm
        · exact freeIn_resolveN (fun m hm => freeMetas_of_mem_ctxEqPairs hlr (.inr hm)) hm
    · obtain ⟨c, hc, hab⟩ := List.mem_flatMap.mp hab
      split at hab
      · cases hab
      · refine hpairs _ (fun m hm => ?_) hab
        obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
        split at hdc
        · cases hdc
          exact freeIn_resolveN (fun m hm => ⟨_, hd, by cases c <;> exact hm⟩)
            (List.mem_eraseDups.mp hm)
        · cases hdc
    · obtain ⟨⟨A, s⟩, hA, hab⟩ := List.mem_flatMap.mp hab
      cases A with
      | KU t =>
        obtain ⟨G, -, hab⟩ := List.mem_flatMap.mp hab
        split at hab
        · cases hab
        · obtain ⟨a', ha', hab⟩ := List.mem_flatMap.mp hab
          obtain ⟨b', hb', he⟩ := List.mem_map.mp hab
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have htM : MetasIn (CtxFree (readCtx ctx)) t := fun m hm =>
            ⟨_, SolvedForm.mem_of_observedList hA, by
              rw [show Constraint.formula (.atom true (.action (.KU t) s)) =
                Constraint.observed (.KU t) s from rfl, freeMetas_observed]
              exact hm⟩
          have hms : ∀ m ∈ ((G.atomsP (resolveN (ctxDefs registry.theory (readCtx ctx))
              ((ctxDefs registry.theory (readCtx ctx)).length + 1) t)).eraseDups).filterMap
              (fun u => match u with | .metaVar m => some m | _ => none),
              CtxFree (readCtx ctx) m := by
            intro m hm
            obtain ⟨u, hu, hum⟩ := List.mem_filterMap.mp hm
            split at hum
            · cases hum
              exact freeIn_resolveN htM (mem_metas_of_mem_atomsP G _
                (List.mem_eraseDups.mp hu) m (by simp [GTermPattern.metas]))
            · cases hum
          exact ⟨hms _ ha', hms _ (List.mem_filter.mp hb').1⟩
      | _ => simp at hab
  simp only [Reduction.namesMetas, Bool.and_eq_true, freeIn, decide_eq_true_eq]
  exact ⟨CtxFree.of_expand key.1, CtxFree.of_expand key.2⟩

/-- **The variable a group equation is solved for is one the context has free**: one of the
equation's sides' metavariables (`groupSolutions`). -/
theorem namesMetas_of_mem_groupEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ groupEquationMoves registry ctx) :
    r.namesMetas (freeIn ctx) = true := by
  unfold groupEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨G, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
  obtain ⟨hlM, hrM⟩ := metasIn_of_eq_mem (SearchNames.eq_mem_of_mem_eqTermList
    (List.mem_filter.mp hlr).1)
  split at h
  · unfold groupSolutions at h
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp h
    have hx' := List.mem_eraseDups.mp (List.mem_filter.mp (mem_sortBy.mp hx)).1
    have hxF : CtxFree ctx x := (List.mem_append.mp hx').elim (hlM x) (hrM x)
    dsimp only at h
    split at h
    · cases h
      simpa [Reduction.namesMetas, freeIn] using hxF
    · split at h
      · cases h
        simpa [Reduction.namesMetas, freeIn] using hxF
      · cases h
  · cases h

/-- **The saturation's instances bind every binder of their universal**, at every leaf the search
reaches, from the leaf's supply. -/
@[expose] def SaturationBinds (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx₀ : Ctx Sig) : Prop :=
  ∀ {l : OpenLeaf Sig} {memo : Memo Sig} {chainBound : Bool} {capped : Bool}
    {r : Reduction Sig}, SearchReachable registry D ctx₀ l →
    saturationMove? registry l.ctx memo chainBound l.next capped = some r →
    r.namesMetas (freeIn l.ctx) = true

section Accepted

variable {S : TermMetaId → Bool}

theorem namesMetas_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (hsat : ∀ {memo : Memo Sig} {chainBound : Bool} {capped : Bool}
      {r : Reduction Sig}, saturationMove? registry ctx memo chainBound next capped = some r →
      r.namesMetas S = true)
    (h : saturationStep? registry ctx memo next chainBound = some r) : r.namesMetas S = true := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' => rw [h1] at h; cases h; exact hsat h1
  | none => rw [h1] at h; exact hsat h

theorem namesMetas_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.namesMetas S = true := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals cases h
      rfl
    · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp h with h | h <;>
        (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h
         rw [List.mem_singleton.mp h]; rfl)
  · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
    repeat' split at h
    all_goals cases h
    rfl

theorem namesMetas_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) : r.namesMetas S = true := by
  unfold kuSplit? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h

theorem namesMetas_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {bounded backstops : Bool}
    {r : Reduction Sig} (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    r.namesMetas S = true := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact AttackerMoves.of_mem_rawLogged (fun _ _ => rfl)
      (fun _ _ _ _ hk => namesMetas_of_kuSplit? hk) h
  obtain ⟨⟨F, s⟩, -, h⟩ := List.mem_filterMap.mp h
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r →
      r.namesMetas S = true := by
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
          | some r₀ => rw [hk] at h; cases h; exact namesMetas_of_kuSplit? hk
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact hraw _ _ _ hr
      | _ => cases h; exact hraw _ _ _ hr

theorem namesMetas_of_mem_laterTierMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ laterTierMoves registry D ctx memo next) : r.namesMetas S = true :=
  of_mem_laterTierMoves (fun _ hr => namesMetas_of_mem_variantEquationMoves hr)
    (fun _ hr => dne_of_mem_completionMoves hr)
    (fun _ _ _ hr => namesMetas_of_mem_rawAttackerMoves hr)
    (fun _ _ _ hr => dne_of_mem_producerMoves hr) (fun _ hr => dne_of_mem_chainMoves hr)
    (fun _ hr => dne_of_mem_supplyMoves hr)
    (fun _ hr => by obtain ⟨_, _, rfl⟩ := mem_actionMoves hr; rfl)
    (fun _ hr => by rcases mem_explainMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun _ hr => by obtain ⟨_, _, _, -, rfl⟩ := mem_provenanceMoves hr; rfl) h

end Accepted

/-- **Every move `acceptedMoves` offers names data the context has free**, where the saturation's
instances bind every binder: a split's names and a group solution's variable are the context's
(`namesMetas_of_mem_splitEqMoves`, `namesMetas_of_mem_groupEquationMoves`), and every other
generator names none. -/
theorem namesMetas_of_mem_acceptedMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hsat : ∀ {memo : Memo Sig} {chainBound : Bool} {capped : Bool}
      {r : Reduction Sig}, saturationMove? registry ctx memo chainBound next capped = some r →
      r.namesMetas (freeIn ctx) = true)
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.namesMetas (freeIn ctx) = true := by
  have h := (List.mem_filter.mp h).1
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact of_simplificationMove? (Q := fun m => m.1.namesMetas (freeIn ctx) = true)
      (fun _ hm => dne_of_substitutionMove? hm)
      (fun _ hm => by
        unfold groupSolveMove? at hm
        obtain ⟨r, hr, hm⟩ := List.exists_of_findSome?_eq_some hm
        have hr' := namesMetas_of_mem_groupEquationMoves hr
        split at hm
        · split at hm
          · cases hm
          split at hm
          · split at hm
            · cases hm
            · cases hm; exact hr'
          · cases hm
        · cases hm)
      (fun _ hm => dne_of_roundMove hm) (fun _ _ hr _ => dne_of_mem_collisionMoves hr)
      (fun _ hm => by obtain ⟨_, _, h1, -⟩ := substituteSlotMove?_spec hm; rw [h1]; rfl)
      (fun _ _ hr hm => by rw [searchAccept_fst hm]; exact dne_of_mem_eagerMoves hr)
      (fun _ _ hr _ => dne_of_mem_equationMoves hr)
      (fun _ _ hr _ => namesMetas_of_saturationStep? hsat hr) hm'
  · refine of_mem_acrossTierMoves
      (Q := fun m => m.1.namesMetas (freeIn ctx) = true) ?_
      (fun _ hm => namesMetas_of_nameTermMove? hm) (fun _ hm => dne_of_evaluationMove? hm)
      (fun _ _ hr _ => namesMetas_of_saturationStep? hsat hr)
      (fun _ _ hm hr => by
        rw [searchAccept_fst hm]; exact namesMetas_of_mem_variantEquationMoves hr) h
    intro r m hm hr
    rw [searchAccept_fst hm]
    rcases hr with hr | hr | hr | hr
    · exact dne_of_mem_splitAtomsMoves hr
    · exact namesMetas_of_mem_splitEqMoves hr
    · exact dne_of_mem_chaseMoves hr
    · exact namesMetas_of_mem_laterTierMoves hr

/-- **The data of a reduction that both tests pass are data the checker's cases read**
(`Reduction.NamesFrom`). -/
theorem Reduction.namesFrom_of {ctx : Ctx Sig} {r : Reduction Sig}
    (hd : r.dataMetas (freeIn ctx) (freeIn ctx) = true) (hn : r.namesMetas (freeIn ctx) = true) :
    r.NamesFrom ctx := by
  cases r with
  | instantiate φ σ ρ =>
      simp only [Reduction.dataMetas, Reduction.namesMetas, List.all_eq_true] at hd hn
      exact ⟨fun b hb => all_freeIn_iff.mp (List.all_eq_true.mpr (hd b hb)), hn⟩
  | splitEq a b =>
      simp only [Reduction.namesMetas, Bool.and_eq_true, freeIn, decide_eq_true_eq] at hn
      exact hn
  | solveFor l r x t =>
      simp only [Reduction.namesMetas, freeIn, decide_eq_true_eq] at hn
      exact ⟨hn, all_freeIn_iff.mp hd⟩
  | changeVar x f t =>
      simp only [Reduction.namesMetas, freeIn, decide_eq_true_eq] at hn
      exact ⟨hn, all_freeIn_iff.mp hd⟩
  | root l r a b g =>
      simp only [Reduction.dataMetas, Bool.and_eq_true] at hd
      exact ⟨all_freeIn_iff.mp hd.1, all_freeIn_iff.mp hd.2⟩
  | variants l r =>
      simp only [Reduction.dataMetas, Bool.and_eq_true] at hd
      exact ⟨all_freeIn_iff.mp hd.1, all_freeIn_iff.mp hd.2⟩
  | _ => trivial

/-- **Every move the search's model takes has data the checker's cases read**, at a leaf the
search reaches that passes the scope's tests, over a carrier whose normal forms invent no name and
that has the shape law, where the saturation's instances bind every binder (`SaturationBinds`). -/
theorem SearchMove.namesFrom {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hb : SaturationBinds registry D ctx₀) (hl : SearchReachable registry D ctx₀ l)
    (hd : Passes ShapeTest.scope l.ctx) (h : SearchMove registry D l m) :
    m.1.NamesFrom l.ctx := by
  refine Reduction.namesFrom_of (SearchMove.dataMetas hK hlaw hd h) ?_
  rcases h with h | h
  · exact namesMetas_of_mem_acceptedMoves (fun hs => hb hl hs) h
  · exact dne_of_roundMove h

end Tamalean.Core.Refutation.Search
