module

public import Tamalean.Metatheory.Search.ReachedSound

/-!
# One walk over the search's move generators

A property of every move the search may take (`rankedMoves`, `acceptedMoves`) is shown here once,
generator by generator (`rankedMoves_forall`).  Most generators propose only plain moves
(`Reduction.plain`), which supply no data of their own and mark no construction node.  Five supply
data of their own: the saturation's instances, the solutions of an equation in a group and the
cancellations in a ring, the linear moves in a group, the splits of equations by variants, and
the split of a `KU` before its chase.  The walk asks the property of a plain move, and of a move
of each of the five, of which it knows that its data pass the search's tests and that it marks no
construction node (`Reduction.Checked`).  A generator added to the search is one case of the walk.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}
  {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
  {m : Reduction Sig × List (Supply × Ctx Sig)}

/-! ## Plain moves -/

/-- **The reduction supplies no data of its own and marks no construction node**: no reduction
`Reduction.dataPasses` reads but an instance without bindings, and no `constructionNormal`. -/
@[expose, reducible] def Reduction.plain : Reduction Sig → Bool
  | .instantiate _ [] _ => true
  | .instantiate .. => false
  | .solveFor .. | .changeVar .. | .root .. | .cancel .. | .variants .. | .constructionNormal _ =>
    false
  | _ => true

/-- **The reduction's data pass the search's tests and it marks no construction node**: what the
walk knows of a move that supplies data of its own. -/
@[expose] def Reduction.Checked (r : Reduction Sig) : Prop :=
  r.dataChecked = true ∧ r.marksConstruction = false

/-- **A term whose `KU` the search splits before its chase**: of an open premise, or logged. -/
@[expose] def KUSplitSource (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (t : Sig.GTermPattern) : Prop :=
  (∃ s, (.KU t, s) ∈ openPremises registry ctx) ∨ ∃ s, (t, s) ∈ loggedKUGoals ctx (readCtx ctx)

theorem Reduction.dataPasses_of_plain (h : Reduction.plain r = true) (P : ShapeTest Sig) :
    r.dataPasses P = true := by
  cases r
  case instantiate _ σ _ => cases σ <;> first | rfl | cases h
  all_goals first | rfl | cases h

theorem Reduction.checked_of_plain (h : Reduction.plain r = true) : Reduction.Checked r := by
  cases r
  case instantiate _ σ _ => cases σ <;> first | exact ⟨rfl, rfl⟩ | cases h
  all_goals first | exact ⟨rfl, rfl⟩ | cases h

/-- Takes a hypothesis `h : r ∈ …` or `h : (match … with …) = some r` apart, down to the
reductions it names, and closes each where it is plain. -/
macro "plain_cases " h:ident : tactic =>
  `(tactic| (repeat' (first
    | (cases $h:ident; done)
    | (with_reducible rfl)
    | (rw [List.mem_append] at $h:ident; obtain $h:ident | $h:ident := $h:ident)
    | (rw [List.mem_cons] at $h:ident; obtain $h:ident | $h:ident := $h:ident)
    | (rw [List.mem_filterMap] at $h:ident; obtain ⟨_, -, $h:ident⟩ := $h:ident)
    | (rw [List.mem_flatMap] at $h:ident; obtain ⟨_, -, $h:ident⟩ := $h:ident)
    | (rw [List.mem_map] at $h:ident; obtain ⟨_, -, rfl⟩ := $h:ident)
    | (rw [Option.map_eq_some_iff] at $h:ident; obtain ⟨_, -, rfl⟩ := $h:ident)
    | (subst $h:ident)
    | (cases $h:ident; ((repeat' split) <;> with_reducible rfl))
    | (obtain ⟨-, $h:ident⟩ : _ ∧ _ := $h:ident)
    | (simp only [Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at $h:ident)
    | ((try dsimp only at $h:ident); split at $h:ident))))

/-- What a partition puts in either part is in the list. -/
theorem mem_of_partition {α : Type} {p : α → Bool} {l a b : List α} {x : α}
    (h : l.partition p = (a, b)) (hx : x ∈ a ∨ x ∈ b) : x ∈ l := by
  rw [List.partition_eq_filter_filter, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases hx with hx | hx <;> exact (List.mem_filter.mp hx).1

/-- What `kuDiscipline` places in its three classes is among the moves it is given. -/
theorem mem_of_mem_kuDiscipline {moves : List (Reduction Sig)}
    (h : r ∈ (kuDiscipline registry ctx moves).1 ∨
      r ∈ (kuDiscipline registry ctx moves).2.1 ∨
      r ∈ (kuDiscipline registry ctx moves).2.2) : r ∈ moves := by
  unfold kuDiscipline at h
  dsimp only at h
  split at h
  · simpa using h
  · simp only [List.partition_eq_filter_filter, List.mem_filter] at h
    rcases h with h | h | h <;> first | exact h.1.1 | exact h.1.1.1

/-! ## The generators of plain moves -/

theorem plain_of_substitutionMove? (h : substitutionMove? registry D ctx next = some m) :
    Reduction.plain m.1 = true := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [substitutionFor?] at h
  plain_cases h

theorem plain_of_roundMove (h : RoundMove registry next ctx m) : Reduction.plain m.1 = true := by
  obtain ⟨_, _, h⟩ := h
  simp only [substitutionFor?] at h
  plain_cases h

theorem plain_of_mem_collisionMoves {b tam : Bool} (h : r ∈ collisionMoves registry ctx next b tam) :
    Reduction.plain r = true := by
  simp only [collisionMoves, nodeEqMoves, nodeEqMove?, edgeUniqueMoves, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · plain_cases h
  · obtain ⟨_, _, _, _, rfl⟩ := chainUniqueMoves_shape h; rfl
  · obtain ⟨_, _, _, rfl⟩ := consumerCollideMoves_shape h; rfl
  · plain_cases h
  · plain_cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨_, _, rfl⟩ := mem_lastEqualityMoves h; rfl

/-- The merges, the orderings and the eager splits. -/
theorem plain_of_mem_eagerMoves (h : r ∈ eagerMoves registry D ctx) : Reduction.plain r = true := by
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
  all_goals simp only [kdBeforeKuMoves, eagerSplitMoves, eagerGroupSplitMoves] at h; plain_cases h

theorem plain_of_mem_formulaMoves {T : GTheory Sig} (h : r ∈ formulaMoves T ctx memo) :
    Reduction.plain r = true := by
  simp only [formulaMoves_eq, formulaMove?] at h
  plain_cases h

theorem plain_of_mem_chainMoves {backstops : Bool} (h : r ∈ chainMoves registry ctx backstops) :
    Reduction.plain r = true := by
  simp only [chainMoves] at h
  plain_cases h

theorem plain_of_mem_producerMoves {bounded backstops : Bool}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) : Reduction.plain r = true := by
  rw [producerMoves_eq] at h
  obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- The chases: `⊥`, chains, formulas, origins and producers. -/
theorem plain_of_mem_chaseMoves (h : r ∈ chaseMoves registry D ctx memo next) :
    Reduction.plain r = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves registry.theory ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → Reduction.plain x = true :=
    fun _ hx => plain_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins → Reduction.plain x = true := by
    intro x hx
    have hx := mem_of_mem_kuDiscipline (by rw [hkd]; exact hx)
    simp only [actionOriginMoves, originMove?] at hx
    plain_cases hx
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → Reduction.plain x = true := by
    intro x hx
    rcases List.mem_append.mp (mem_of_partition hdg hx) with hx | hx
    · exact (List.mem_append.mp hx).elim (fun hx => hk x (.inl hx)) fun hx => hk x (.inr (.inl hx))
    · exact plain_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · simp only [falsumMoves] at h
    plain_cases h
  · exact plain_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem plain_of_evaluationMove? (h : evaluationMove? registry ctx next = some m) :
    Reduction.plain m.1 = true := by
  have h := (evaluationMove?_spec h).1
  generalize m.1 = r at h ⊢
  unfold evaluationMoves at h
  dsimp only at h
  split at h
  · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
      cases h; rfl
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

/-! ## The generators of moves that supply data of their own -/

/-- A test the search passes. -/
theorem eq_true_of_not_not {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

/-- **An instance passes the search's tests on data where each binding does**: it applies no
destructor and is well formed. -/
theorem dataChecked_instantiate (φ : NNFFormula Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) :
    (Reduction.instantiate φ σ ρ).dataChecked =
      σ.all fun b => b.2.constructorOnly && b.2.wellFormed := by
  simp only [Reduction.dataChecked, Reduction.dataPasses, GTermPattern.passes_noDestructor,
    GTermPattern.passes_wellFormed]
  induction σ with
  | nil => rfl
  | cons b σ ih =>
      simp only [List.all_cons, ← ih]
      cases b.2.constructorOnly <;> cases b.2.wellFormed <;> simp

/-- **The saturation move is an instance whose bindings pass the search's tests.** -/
theorem checked_of_saturationMove? {chainBound capped : Bool}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    Reduction.Checked r := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨_, _, h⟩ := findGuardMatch_eq_some _ _ _ h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at h
  all_goals cases h
  exact ⟨by rw [dataChecked_instantiate]; exact eq_true_of_not_not ‹_›, rfl⟩

/-- **The saturation step is the saturation move, or a simplification in place.** -/
theorem saturationStep?_cases {chainBound : Bool}
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    saturationMove? registry ctx memo chainBound next chainBound = some r ∨
      Reduction.plain r = true := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' => rw [h1] at h; exact .inl h
  | none =>
      rw [h1] at h
      obtain ⟨_, _, rfl, -⟩ := simplifyInPlace?_spec h
      exact .inr rfl

/-- **The solution of an equation in a group or the cancellation the search takes is one of
`groupEquationMoves` or `ringCancelMoves`**, whose data pass the search's tests. -/
theorem groupSolveMove?_spec (h : groupSolveMove? registry ctx next = some m) :
    m.1 ∈ groupEquationMoves registry ctx ++ ringCancelMoves registry ctx ∧
      Reduction.Checked m.1 := by
  unfold groupSolveMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  rename_i hck
  split at h
  · rw [(replacingMove?_spec h).1]; exact ⟨hr, by simpa using hck, rfl⟩
  · rw [(replacingMove?_spec h).1]; exact ⟨hr, by simpa using hck, rfl⟩
  · cases h

/-- **A split of an equation by variants is a decomposition, or a split whose sides pass the
search's tests** (`variantEquationMoves`). -/
theorem variantEquationMoves_cases (h : r ∈ variantEquationMoves registry ctx memo) :
    Reduction.plain r = true ∨ Reduction.Checked r := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact .inl (by plain_cases h)
    · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp h with h | h <;>
        (obtain ⟨hc, h⟩ := List.mem_ite_nil_right.mp h
         rw [List.mem_singleton.mp h]
         simp only [Bool.and_eq_true] at hc
         exact .inr ⟨hc.2, rfl⟩)
  · obtain ⟨t, -, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        exact .inr ⟨hc.2, rfl⟩
      · cases h
    · cases h

/-- **The split of a `KU` before its chase splits its term on its variants where it stands**,
a split whose sides pass the search's tests. -/
theorem kuSplit?_eq {t : Sig.GTermPattern} (h : kuSplit? registry D ctx memo t = some r) :
    r = .variants t t ∧ Reduction.Checked r := by
  unfold kuSplit? at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true'] at hc
  exact ⟨rfl, by simpa using hc.2, rfl⟩

/-- **A raw attacker move is plain, or the split of a `KU`** (`rawAttackerMoves`). -/
theorem rawAttackerMoves_cases {bounded backstops : Bool}
    (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    Reduction.plain r = true ∨
      ∃ t, KUSplitSource registry ctx t ∧ kuSplit? registry D ctx memo t = some r := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · split at h
    · cases h
    obtain ⟨⟨t, s⟩, hts, h⟩ := List.mem_filterMap.mp h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    cases hk : kuSplit? registry D ctx memo t with
    | some r₀ => rw [Option.getD_some]; exact .inr ⟨t, .inr ⟨s, hts⟩, hk⟩
    | none =>
        rw [Option.getD_none]
        unfold rawLoggedKUMove? at hr'
        exact .inl (by plain_cases hr')
  obtain ⟨⟨F, s⟩, hFs, h⟩ := List.mem_filterMap.mp h
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r → Reduction.plain r = true := by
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
          | some r₀ => rw [hk] at h; cases h; exact .inr ⟨t, .inl ⟨s, hFs⟩, hk⟩
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact .inl (hraw _ _ _ hr)
      | _ => cases h; exact .inl (hraw _ _ _ hr)

theorem dataChecked_of_substitutionMove? (h : substitutionMove? registry D ctx next = some m) :
    m.1.dataChecked = true :=
  (Reduction.checked_of_plain (plain_of_substitutionMove? h)).1

theorem dataChecked_of_groupSolveMove? (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataChecked = true :=
  (groupSolveMove?_spec h).2.1

theorem dataChecked_of_mem_collisionMoves {b tam : Bool}
    (h : r ∈ collisionMoves registry ctx next b tam) : r.dataChecked = true :=
  (Reduction.checked_of_plain (plain_of_mem_collisionMoves h)).1

/-! ## The walk -/

section Walk

variable {Q : Reduction Sig → Prop} (hplain : ∀ r, Reduction.plain r = true → Q r)
  (hvar : ∀ r ∈ variantEquationMoves registry ctx memo, Reduction.Checked r → Q r)
  (hku : ∀ t r, KUSplitSource registry ctx t → kuSplit? registry D ctx memo t = some r →
    Reduction.Checked r → Q r)
include hplain hvar hku

/-- **A property of every move of the later tiers** (`laterTierMoves`). -/
theorem laterTierMoves_forall (h : r ∈ laterTierMoves registry D ctx memo next) : Q r :=
  of_mem_laterTierMoves
    (fun r hr => (variantEquationMoves_cases hr).elim (hplain r) (hvar r hr))
    (fun r hr => hplain r (by
      simp only [completionMoves, resolvedEquationMoves, notBeforeMoves, stepActionMoves,
        producerAtMoves, groupAtomMoves] at hr
      plain_cases hr))
    (fun _ _ r hr => (rawAttackerMoves_cases hr).elim (hplain r)
      fun ⟨_, ht, hk⟩ => hku _ r ht hk (kuSplit?_eq hk).2)
    (fun _ _ r hr => hplain r (plain_of_mem_producerMoves hr))
    (fun r hr => hplain r (plain_of_mem_chainMoves hr))
    (fun r hr => hplain r (by simp only [supplyMoves] at hr; plain_cases hr))
    (fun r hr => hplain r (by simp only [actionMoves] at hr; plain_cases hr))
    (fun r hr => hplain r (by
      simp only [explainMoves, explainKUMoves, explainKDMoves, kdPositionMoves,
        positionMoves] at hr
      plain_cases hr))
    (fun r hr => hplain r (by simp only [provenanceMoves] at hr; plain_cases hr)) h

/-- **A property of every move `rankedMoves` offers**, from the property of every plain move
(`Reduction.plain`) and of every move of the five generators that supply data of their own, which
the walk knows to pass the search's tests and to mark no construction node (`Reduction.Checked`):
the saturation's instances, the solutions of an equation in a group and the cancellations in a
ring, the linear moves in a group, the splits of equations by variants, and the split of a `KU`
before its chase. -/
theorem rankedMoves_forall
    (hsat : ∀ cb cap r, saturationMove? registry ctx memo cb next cap = some r →
      Reduction.Checked r → Q r)
    (hgroup : ∀ r ∈ groupEquationMoves registry ctx ++ ringCancelMoves registry ctx,
      Reduction.Checked r → Q r)
    (hlinear : ∀ r ∈ linearMoves registry ctx, Reduction.Checked r → Q r)
    (h : m ∈ rankedMoves registry D ctx memo next) : Q m.1 := by
  have hstep : ∀ cb r, saturationStep? registry ctx memo next cb = some r → Q r := fun _ r hr =>
    (saturationStep?_cases hr).elim (fun h => hsat _ _ r h (checked_of_saturationMove? h))
      (hplain r)
  have hname : ∀ m, nameTermMove? registry ctx next = some m → Q m.1 := by
    intro m h
    unfold nameTermMove? at h
    obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hr, hd⟩ := List.mem_filter.mp hr
    have hm : m.1 = r ∧ r.marksConstruction = false := by
      cases r <;> simp only at h <;> try cases h
      all_goals
        split at h
        · split at h
          · cases h
          · cases h; exact ⟨rfl, rfl⟩
        · cases h
    rw [hm.1]
    rcases List.mem_append.mp hr with hr | hr
    · exact hlinear r hr ⟨hd, hm.2⟩
    · unfold nameTermMoves at hr
      dsimp only at hr
      split at hr
      · cases hr
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; exact hplain _ rfl
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact of_simplificationMove? (Q := fun m => Q m.1)
      (fun _ hm => hplain _ (plain_of_substitutionMove? hm))
      (fun _ hm => hgroup _ (groupSolveMove?_spec hm).1 (groupSolveMove?_spec hm).2)
      (fun _ hm => hplain _ (plain_of_roundMove hm))
      (fun _ _ hr _ => hplain _ (plain_of_mem_collisionMoves hr))
      (fun _ hm => by
        obtain ⟨_, _, h1, -⟩ := substituteSlotMove?_spec hm; rw [h1]; exact hplain _ rfl)
      (fun _ _ hr hm => by
        rw [searchAccept_fst hm]
        exact hplain _ (plain_of_mem_eagerMoves hr))
      (fun _ _ hr _ => hplain _ (by
        simp only [equationMoves, argwiseEquationMoves, decomposeTermEqMoves] at hr
        plain_cases hr))
      (fun _ _ hr hm => by
        rw [searchAccept_fst hm]
        exact hplain _ (plain_of_mem_formulaMoves (List.mem_filter.mp hr).1))
      (fun _ _ hr _ => hstep _ _ hr) hm'
  · refine of_mem_acrossTierMoves (Q := fun m => Q m.1) ?_ hname
      (fun _ hm => hplain _ (plain_of_evaluationMove? hm)) (fun _ _ hr _ => hstep _ _ hr) h
    intro r m hm hr
    rw [searchAccept_fst hm]
    rcases hr with hr | hr | hr | hr
    iterate 2
      · simp only [splitAtomsMoves, splitEqMoves] at hr
        split at hr
        · cases hr
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; exact hplain _ rfl
    · exact hplain _ (plain_of_mem_chaseMoves hr)
    · exact laterTierMoves_forall hplain hvar hku hr

/-- **A property of every move the search takes** (`acceptedMoves`): `acceptedMoves` keeps moves
of `rankedMoves` (`rankedMoves_forall`). -/
theorem acceptedMoves_forall
    (hsat : ∀ cb cap r, saturationMove? registry ctx memo cb next cap = some r →
      Reduction.Checked r → Q r)
    (hgroup : ∀ r ∈ groupEquationMoves registry ctx ++ ringCancelMoves registry ctx,
      Reduction.Checked r → Q r)
    (hlinear : ∀ r ∈ linearMoves registry ctx, Reduction.Checked r → Q r)
    (h : m ∈ acceptedMoves registry D ctx memo next) : Q m.1 :=
  rankedMoves_forall hplain hvar hku hsat hgroup hlinear (List.mem_filter.mp h).1

end Walk

/-- **The data of every move `rankedMoves` offers pass a test** where those of every move of the
five generators that supply data of their own do (`rankedMoves_forall`): a plain move passes
every test. -/
theorem dataPasses_of_mem_rankedMoves {P : ShapeTest Sig}
    (hvar : ∀ r ∈ variantEquationMoves registry ctx memo, Reduction.Checked r →
      r.dataPasses P = true)
    (hku : ∀ t r, KUSplitSource registry ctx t → kuSplit? registry D ctx memo t = some r →
      Reduction.Checked r → r.dataPasses P = true)
    (hsat : ∀ cb cap r, saturationMove? registry ctx memo cb next cap = some r →
      Reduction.Checked r → r.dataPasses P = true)
    (hgroup : ∀ r ∈ groupEquationMoves registry ctx ++ ringCancelMoves registry ctx,
      Reduction.Checked r → r.dataPasses P = true)
    (hlinear : ∀ r ∈ linearMoves registry ctx, Reduction.Checked r → r.dataPasses P = true)
    (h : m ∈ rankedMoves registry D ctx memo next) : m.1.dataPasses P = true :=
  rankedMoves_forall (fun _ hr => Reduction.dataPasses_of_plain hr P) hvar hku hsat hgroup hlinear h

/-- **The data of every move `rankedMoves` offers pass the search's tests**
(`Reduction.dataChecked`: no destructor, every application at its arity), each of which is the
generators' own test (`dataPasses_of_mem_rankedMoves` at each). -/
theorem dataChecked_of_mem_rankedMoves (h : m ∈ rankedMoves registry D ctx memo next) :
    m.1.dataChecked = true := by
  have hP : ∀ (P : ShapeTest Sig), (∀ r : Reduction Sig, r.dataChecked = true →
      r.dataPasses P = true) → m.1.dataPasses P = true := fun _ hP =>
    dataPasses_of_mem_rankedMoves (fun _ _ hr => hP _ hr.1) (fun _ _ _ _ hr => hP _ hr.1)
      (fun _ _ _ _ hr => hP _ hr.1) (fun _ _ hr => hP _ hr.1) (fun _ _ hr => hP _ hr.1) h
  exact Bool.and_eq_true_iff.mpr ⟨hP _ fun _ hr => (Bool.and_eq_true_iff.mp hr).1,
    hP _ fun _ hr => (Bool.and_eq_true_iff.mp hr).2⟩

end Tamalean.Metatheory.Refutation.Search
