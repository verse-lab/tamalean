import Tamalean.Core.Search.ProgressMoves
import Tamalean.Core.Search.Resolution

/-!
# The eager moves the search has at a leaf that is not solved

The solved check fails a leaf with a pending merge (`Failure.unmerged`) or a pending split
(`Failure.unsplit`) when the eager moves the search proposes on the leaf, read after its
definitions, are not done: the merges of two loggings of one `KU` or two conclusions of one `KD`
(`mergeMoves`), the loggings a merge needs (`mergeLogMoves`), and the splits of a logged `KU` of
a transparent application with the loggings they need (`eagerSplitMoves`).  Where the search has
no move the check reads the leaf as it is, so it calls these generators as the search does
(`eagerMoves`); this file shows that the search accepts every move they propose, with progress
(`acceptR_of_mergeMoves`, `acceptR_of_mergeLogMoves`, `acceptR_of_eagerSplitMoves`), so that
the eager tier offers one (`acceptedMoves_ne_nil_of_eager`).

* **A merge** adds the equality of two slots, which `mergePairs` proposes only where the leaf
  lacks it, and the checker reads the two facts after the definitions as the generator does.
* **A logging** (`kuLog`) adds the `KU` logged at a new slot before the reachable one, where
  every rule that concludes `KU` logs it, which the requirements of deconstruction before
  construction give (`kuLoggedB_of_deconstructionFirst`); the leaf has no logging of the term
  before the slot, so it lacks one of the two.
* **A split** (`kuImplicit`) is under the recorded application, or under the resolved pattern,
  which the definitions leave alone (`resolveN_ctxDefs_resolveN`): the checker finds the logging
  either way; and the leaf lacks the logging of one argument before the split's slot.

The merges' pairs come with the oldest logging of a term (`oldestBefore`), and two loggings of
one `KU` at two classes of slots get a merge the search takes too
(`exists_mergeMove_of_twoLoggings`), which the check's condition on merges asks of slots without
a step whatever the criteria.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The expansion of an expansion is itself: it has no node. -/
theorem readCtx_idem (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_eq_false_of_mem_readCtx hc

/-! ## The eager tier -/

/-- **An eager move the search accepts is a move**: where no earlier tier offers one, the eager
tier offers the first it accepts. -/
theorem acceptedMoves_ne_nil_of_eager {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} (hr : r ∈ eagerMoves registry D ctx)
    (ha : (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  intro h
  unfold acceptedMoves at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    cases h
  split at h
  · rename_i ms hms
    obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'; cases h
    · split at hr'
      · cases hr'; cases h
      · cases hr'
    · cases hr'
  · rename_i hnone
    have := List.findSome?_eq_none_iff.mp hnone r hr
    unfold acceptR at ha
    cases hc : prunedCasesR registry refs D next ctx r with
    | none => rw [hc] at ha; cases ha
    | some cs =>
        rw [hc] at this ha
        cases cs with
        | nil => cases this
        | cons c cs =>
            dsimp only at ha this
            cases hp : progresses ctx (c :: cs) (readCtx ctx)
            · rw [hp] at ha; cases ha
            · rw [hp] at this; cases this

/-- The merges, the loggings they need and the eager splits are eager moves, where the criteria
merge logged `KU`. -/
theorem mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (hD : D.kuUnique = true)
    (h : r ∈ mergeMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) ∨
      r ∈ mergeLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) ∨
      r ∈ eagerSplitMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    r ∈ eagerMoves registry D ctx := by
  unfold eagerMoves
  simp only [hD, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  rcases h with h | h | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inr h

/-! ## The logged `KU` after the definitions -/

/-- The resolution the eager moves read: the definitions of the context's expansion. -/
theorem Resolved.of_res (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    (Resolved.of registry (readCtx ctx)).res = resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) := by
  simp only [Resolved.of, readCtx_idem]

/-- **A logged `KU` the eager moves read is one the expansion observes**, with what its pattern
resolves to. -/
theorem mem_logged {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {ρ a : Sig.GTermPattern}
    {s : TimeMetaId} (h : (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).logged) :
    Constraint.observed (.KU a) s ∈ readCtx ctx ∧
      ρ = (Resolved.of registry (readCtx ctx)).res a := by
  rw [Resolved.of_res]
  simp only [Resolved.of, readCtx_idem] at h
  obtain ⟨⟨A, s'⟩, hA, hAs⟩ := List.mem_filterMap.mp h
  cases A <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hAs
  obtain ⟨rfl, rfl, rfl⟩ := hAs
  refine ⟨?_, rfl⟩
  obtain ⟨c, hc, hcA⟩ := List.mem_filterMap.mp hA
  split at hcA
  · cases hcA
    exact hc
  · cases hcA

/-- **A `KU` the expansion observes is a logged `KU` the eager moves read.** -/
theorem mem_logged_of {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {a : Sig.GTermPattern}
    {s : TimeMetaId} (h : Constraint.observed (.KU a) s ∈ readCtx ctx) :
    ((Resolved.of registry (readCtx ctx)).res a, a, s) ∈
      (Resolved.of registry (readCtx ctx)).logged := by
  rw [Resolved.of_res]
  simp only [Resolved.of, readCtx_idem]
  exact List.mem_filterMap.mpr ⟨(.KU a, s), List.mem_filterMap.mpr ⟨_, h, rfl⟩, rfl⟩

/-- A recorded conclusion `KD` the merges read is one the expansion records, with what its
pattern resolves to. -/
theorem mem_concludedKD {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {ρ a : Sig.GTermPattern}
    {s : TimeMetaId}
    (h : (ρ, a, s) ∈ (readCtx ctx).filterMap fun c => match c with
      | .conclusionAt (.KD t) s => some ((Resolved.of registry (readCtx ctx)).res t, t, s)
      | _ => none) :
    Constraint.conclusionAt (.KD a) s ∈ readCtx ctx ∧
      ρ = (Resolved.of registry (readCtx ctx)).res a := by
  obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp h
  split at hcs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl, rfl⟩ := hcs
    exact ⟨hc, rfl⟩
  · cases hcs

/-- A reachable fact the eager moves read is one the expansion places in a state. -/
theorem factInState_of_mem_factInStateList {ctx : Ctx Sig} {F : GFactPattern Sig}
    {s : TimeMetaId} (h : (F, s) ∈ factInStateList ctx) : Constraint.factInState F s ∈ ctx := by
  obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp h
  split at hcs
  · cases hcs
    exact hc
  · cases hcs

/-! ## The pairs the merges propose -/

/-- **The fold `mergePairs` picks the oldest entry with**: one of the list or the start, at a slot
no later than any of them. -/
theorem foldl_oldest {α : Type}
    {g : Option (α × TimeMetaId) → α × TimeMetaId → Option (α × TimeMetaId)}
    (hnone : ∀ x, g none x = some x)
    (hsome : ∀ u k x, g (some (u, k)) x = if x.2.val < k.val then some x else some (u, k)) :
    ∀ (l : List (α × TimeMetaId)) (init : Option (α × TimeMetaId)) (x : α × TimeMetaId),
      l.foldl g init = some x → (x ∈ l ∨ init = some x) ∧ (∀ y ∈ l, x.2.val ≤ y.2.val) ∧
        ∀ y, init = some y → x.2.val ≤ y.2.val := by
  intro l
  induction l with
  | nil =>
      intro init x h
      simp only [List.foldl_nil] at h
      exact ⟨.inr h, nofun, fun y hy => by rw [h] at hy; cases hy; exact Nat.le_refl _⟩
  | cons y₀ l ih =>
      intro init x h
      rw [List.foldl_cons] at h
      obtain ⟨hm, hl, hi⟩ := ih _ x h
      -- the start after the first entry, and its slot
      have hstep : ∃ z, g init y₀ = some z ∧ (z = y₀ ∨ init = some z) ∧ z.2.val ≤ y₀.2.val ∧
          ∀ y, init = some y → z.2.val ≤ y.2.val := by
        cases init with
        | none => exact ⟨y₀, hnone y₀, .inl rfl, Nat.le_refl _, nofun⟩
        | some uk =>
            obtain ⟨u, k⟩ := uk
            rw [hsome]
            split
            · rename_i hlt
              exact ⟨y₀, rfl, .inl rfl, Nat.le_refl _, fun y hy => by
                cases hy; exact Nat.le_of_lt hlt⟩
            · rename_i hlt
              exact ⟨(u, k), rfl, .inr rfl, Nat.le_of_not_lt hlt, fun y hy => by
                cases hy; exact Nat.le_refl _⟩
      obtain ⟨z, hz, hzm, hzy, hzi⟩ := hstep
      have hxz : x.2.val ≤ z.2.val := hi z hz
      refine ⟨?_, ?_, fun y hy => Nat.le_trans hxz (hzi y hy)⟩
      · rcases hm with hm | hm
        · exact .inl (List.mem_cons_of_mem _ hm)
        · rw [hz] at hm
          cases hm
          rcases hzm with rfl | hzm
          · exact .inl List.mem_cons_self
          · exact .inr hzm
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_trans hxz hzy
        · exact hl y hy

/-- The oldest entry of the term `ρ` before the slot `#j`, as `mergePairs` finds it: its pattern
and its slot. -/
def oldestBefore (slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId))
    (ρ : Sig.GTermPattern) (j : TimeMetaId) : Option (Sig.GTermPattern × TimeMetaId) :=
  ((slots.filter fun e => e.1 == ρ && decide (e.2.2.val < j.val)).map (·.2)).foldl
    (fun m x => match m with
      | some (u, k) => if x.2.val < k.val then some x else some (u, k)
      | none => some x) none

/-- `mergePairs` merges every entry with the oldest entry of its term before it, unless the
context has their equality. -/
theorem mergePairs_eq (ctx : Ctx Sig)
    (slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) :
    mergePairs ctx slots = slots.filterMap fun e =>
      match oldestBefore slots e.1 e.2.2 with
      | some (t, i) => if ctx.contains (Constraint.eqIdx i e.2.2) then none else some (t, i, e.2.2)
      | none => none := rfl

/-- **The oldest entry before a slot** is an entry of the term before the slot, no younger than
any other. -/
theorem oldestBefore_spec {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)}
    {ρ : Sig.GTermPattern} {j : TimeMetaId} {x : Sig.GTermPattern × TimeMetaId}
    (h : oldestBefore slots ρ j = some x) :
    (ρ, x.1, x.2) ∈ slots ∧ x.2.val < j.val ∧
      ∀ b y, (ρ, b, y) ∈ slots → y.val < j.val → x.2.val ≤ y.val := by
  obtain ⟨hm, hmin, -⟩ := foldl_oldest (fun _ => rfl) (fun _ _ _ => rfl) _ none x h
  rcases hm with hm | hm
  swap
  · cases hm
  obtain ⟨⟨ρ', b, y⟩, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨he', hρ⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hρ
  obtain ⟨rfl, hlt⟩ := hρ
  exact ⟨he', hlt, fun b' y' hy hy' => hmin (b', y')
    (List.mem_map.mpr ⟨(ρ', b', y'), List.mem_filter.mpr ⟨hy, by simp [hy']⟩, rfl⟩)⟩

/-- There is an oldest entry before a slot where there is an entry of the term before it. -/
theorem oldestBefore_isSome {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)}
    {ρ b : Sig.GTermPattern} {j y : TimeMetaId} (h : (ρ, b, y) ∈ slots) (hy : y.val < j.val) :
    ∃ x, oldestBefore slots ρ j = some x := by
  have hsomes : ∀ (l : List (Sig.GTermPattern × TimeMetaId)) z, ∃ w, l.foldl
      (fun m x => match m with
        | some (u, k) => if x.2.val < k.val then some x else some (u, k)
        | none => some x) (some z) = some w := by
    intro l
    induction l with
    | nil => exact fun z => ⟨z, rfl⟩
    | cons x l ih =>
        intro z
        obtain ⟨u, k⟩ := z
        rw [List.foldl_cons]
        dsimp only
        split
        · exact ih x
        · exact ih (u, k)
  unfold oldestBefore
  cases hl : (slots.filter fun e => e.1 == ρ && decide (e.2.2.val < j.val)).map (·.2) with
  | nil =>
      have : (b, y) ∈ (slots.filter fun e => e.1 == ρ && decide (e.2.2.val < j.val)).map (·.2) :=
        List.mem_map.mpr ⟨(ρ, b, y), List.mem_filter.mpr ⟨h, by simp [hy]⟩, rfl⟩
      rw [hl] at this
      cases this
  | cons x l => exact hsomes l x

/-- **The oldest entry `mergePairs` merges a younger one with**: an entry of the same term no
younger than any older one, merged with the younger unless the context has their equality. -/
theorem mergePairs_oldest {ctx : Ctx Sig}
    {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)} {ρ a a' : Sig.GTermPattern}
    {s s' : TimeMetaId} (h : (ρ, a, s) ∈ slots) (h' : (ρ, a', s') ∈ slots) (hlt : s.val < s'.val) :
    ∃ tₒ o, (ρ, tₒ, o) ∈ slots ∧ o.val ≤ s.val ∧
      (∀ b y, (ρ, b, y) ∈ slots → y.val < s'.val → o.val ≤ y.val) ∧
      ((tₒ, o, s') ∈ mergePairs ctx slots ∨ ctx.contains (Constraint.eqIdx o s') = true) := by
  obtain ⟨⟨tₒ, o⟩, hx⟩ := oldestBefore_isSome h hlt
  obtain ⟨hmem, -, hmin⟩ := oldestBefore_spec hx
  refine ⟨tₒ, o, hmem, hmin a s h hlt, hmin, ?_⟩
  cases hc : ctx.contains (Constraint.eqIdx o s')
  · left
    rw [mergePairs_eq]
    exact List.mem_filterMap.mpr ⟨(ρ, a', s'), h', by
      simp only [hx]
      rw [hc]
      rfl⟩
  · exact .inr rfl

/-- **A pair `mergePairs` proposes**: two entries of one term, the older one's pattern, the older
slot first, whose equality the context lacks. -/
theorem mem_mergePairs {ctx : Ctx Sig}
    {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)} {t : Sig.GTermPattern}
    {i j : TimeMetaId} (h : (t, i, j) ∈ mergePairs ctx slots) :
    ∃ ρ tj, (ρ, tj, j) ∈ slots ∧ (ρ, t, i) ∈ slots ∧ i.val < j.val ∧
      ctx.contains (Constraint.eqIdx i j) = false := by
  rw [mergePairs_eq] at h
  obtain ⟨⟨ρ, tj, j'⟩, hmem, hj⟩ := List.mem_filterMap.mp h
  dsimp only at hj
  split at hj
  · rename_i t' i' hx
    split at hj
    · cases hj
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl, rfl⟩ := hj
      obtain ⟨hm, hlt, -⟩ := oldestBefore_spec hx
      exact ⟨ρ, tj, hmem, hm, hlt, by simpa using hne⟩
  · cases hj

/-- Two slots with one number are one slot. -/
theorem timeMetaId_eq_of_val {a b : TimeMetaId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- An equality of two slots puts them in one class. -/
theorem classRep_eq_of_eqIdx {ctx : Ctx Sig} {i j : TimeMetaId}
    (h : Constraint.eqIdx i j ∈ ctx) :
    classRep (slotClasses ctx) i.val = classRep (slotClasses ctx) j.val := by
  unfold Constraint.eqIdx at h
  split at h
  · exact classRep_eq_of_tEq h
  · exact (classRep_eq_of_tEq h).symm

/-! ## The eager moves the search accepts -/

/-- An equality of two slots is no node. -/
theorem isNode_eqIdx (i j : TimeMetaId) :
    (Constraint.eqIdx i j : Constraint Sig).isNode = false := by
  unfold Constraint.eqIdx
  split <;> rfl

/-- A move whose checker cases are one, that adds a constraint the leaf lacks, is accepted. -/
theorem acceptR_of_single {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Reduction Sig} {new : Ctx Sig}
    (hc : checkReductionFromR registry refs D next ctx r = some [next.case new ctx])
    (hp : progresses ctx [next.case new ctx] (readCtx ctx) = true) :
    (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true := by
  refine acceptR_isSome (cases := [next.case new ctx].filter (!prunedCase registry ·.2))
    (by simp [prunedCasesR, hc]) ?_
  exact progresses_filter (fun c hc' => by rw [List.mem_singleton.mp hc']; exact hp) _

/-- A case that adds a constraint the leaf lacks, other than a node, progresses. -/
theorem progresses_of_mem {ctx rc new : Ctx Sig} {next : Supply} {k : Constraint Sig}
    (hk : k ∈ new) (hn : k.isNode = false) (hr : k ∉ rc) :
    progresses ctx [next.case new ctx] rc = true := by
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
    List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k, hk, by simp [hn, hr]⟩

/-- The leaf logs at `#i` the `KU` of a pattern its definitions resolve as `a`. -/
theorem logsKUAfter_of_mem {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    {i : TimeMetaId} (h : Constraint.observed (.KU a) i ∈ readCtx ctx)
    (hab : (Resolved.of registry (readCtx ctx)).res a =
      (Resolved.of registry (readCtx ctx)).res b) :
    logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) b) i = true := by
  rw [Resolved.of_res] at hab
  refine List.any_eq_true.mpr ⟨_, h, ?_⟩
  simp only [Constraint.observed, decide_true, Bool.true_and, decide_eq_true_eq]
  exact hab

/-- The leaf records at `#i` a conclusion `KD` of a pattern its definitions resolve as `a`. -/
theorem concludesKDAfter_of_mem {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} {i : TimeMetaId}
    (h : Constraint.conclusionAt (.KD a) i ∈ readCtx ctx)
    (hab : (Resolved.of registry (readCtx ctx)).res a =
      (Resolved.of registry (readCtx ctx)).res b) :
    concludesKDAfter (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) b) i = true := by
  rw [Resolved.of_res] at hab
  refine List.any_eq_true.mpr ⟨_, h, ?_⟩
  simp only [decide_true, Bool.true_and, decide_eq_true_eq]
  exact hab

/-- **A merge of two loggings of one `KU` that the eager moves propose is accepted, with
progress**: the checker reads the two loggings after the definitions, as the moves do, and adds
the equality of the two slots, which the leaf lacks. -/
theorem acceptR_kuUnique {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {i j : TimeMetaId} (hD : D.kuUnique = true)
    (h : (t, i, j) ∈ mergePairs (readCtx ctx) (Resolved.of registry (readCtx ctx)).logged) :
    (acceptR registry refs D next ctx (readCtx ctx) (.kuUnique t i j)).isSome = true := by
  obtain ⟨ρ, tj, hj, hi, hlt, hne⟩ := mem_mergePairs h
  obtain ⟨hoj, hρj⟩ := mem_logged hj
  obtain ⟨hoi, hρi⟩ := mem_logged hi
  have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  refine acceptR_of_single (new := [Constraint.eqIdx i j]) ?_ ?_
  · simp only [checkReductionFromR, checkKuUniqueReduction, hD, ne_eq, hij, not_false_eq_true,
      decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    split
    · rfl
    · rename_i hc
      exact absurd (.inr ⟨logsKUAfter_of_mem hoi rfl, logsKUAfter_of_mem hoj (hρj ▸ hρi)⟩) hc
  · exact progresses_single (isNode_eqIdx i j) (by simpa using hne)

/-- **A merge of two conclusions of one `KD` that the eager moves propose is accepted, with
progress**, as for `KU` (`acceptR_kuUnique`). -/
theorem acceptR_kdUnique {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {i j : TimeMetaId} (hD : D.kdUnique = true)
    (h : (t, i, j) ∈ mergePairs (readCtx ctx) ((readCtx ctx).filterMap fun c => match c with
      | .conclusionAt (.KD t) s => some ((Resolved.of registry (readCtx ctx)).res t, t, s)
      | _ => none)) :
    (acceptR registry refs D next ctx (readCtx ctx) (.kdUnique t i j)).isSome = true := by
  obtain ⟨ρ, tj, hj, hi, hlt, hne⟩ := mem_mergePairs h
  obtain ⟨hoj, hρj⟩ := mem_concludedKD hj
  obtain ⟨hoi, hρi⟩ := mem_concludedKD hi
  have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  refine acceptR_of_single (new := [Constraint.eqIdx i j]) ?_ ?_
  · simp only [checkReductionFromR, checkKdUniqueReduction, hD, ne_eq, hij, not_false_eq_true,
      decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    split
    · rfl
    · rename_i hc
      exact absurd (.inr ⟨concludesKDAfter_of_mem hoi rfl,
        concludesKDAfter_of_mem hoj (hρj ▸ hρi)⟩) hc
  · exact progresses_single (isNode_eqIdx i j) (by simpa using hne)

/-- **Where the registry passes deconstruction before construction's requirements, every rule
that concludes `KU` logs it**: such a rule is `coerce`, `pub`, `gen_fresh` or a construction
rule. -/
theorem kuLoggedB_of_deconstructionFirst {registry : GRuleRegistry Sig}
    (hr : DeconstructionFirst.Requirements registry) : registry.kuLoggedB = true := by
  unfold GRuleRegistry.kuLoggedB
  refine List.all_eq_true.mpr fun lr hlr => List.all_eq_true.mpr fun fp hfp => ?_
  cases fp with
  | KU p =>
      have hku : DeconstructionFirst.concludesKU lr.rule = true :=
        List.any_eq_true.mpr ⟨_, hfp, rfl⟩
      rcases DeconstructionFirst.ku_classified (hr.ruleOk hlr) hku with rfl | rfl | rfl | ⟨f, -, hf⟩
      · simp only [AttackerRules.coerce, List.mem_singleton, GFactPattern.KU.injEq] at hfp ⊢
        simp [hfp]
      · simp only [AttackerRules.pub, List.mem_singleton, GFactPattern.KU.injEq] at hfp ⊢
        simp [hfp]
      · simp only [AttackerRules.genFresh, List.mem_singleton, GFactPattern.KU.injEq] at hfp ⊢
        simp [hfp]
      · rw [hf] at hfp ⊢
        simp only [AttackerRules.kuApplyRule, List.mem_singleton, GFactPattern.KU.injEq] at hfp ⊢
        simp [hfp]
  | _ => rfl

/-- **A logging of a reachable `KU` that the eager moves propose is accepted, with progress**,
where every rule that concludes `KU` logs it: the checker adds the `KU` logged at a new slot
before, and the leaf has no logging of the term before the slot. -/
theorem acceptR_kuLog {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {s : TimeMetaId} (hku : registry.kuLoggedB = true)
    (hF : Constraint.factInState (.KU t) s ∈ readCtx ctx)
    (hnot : kuLoggedBefore (readCtx ctx) (Resolved.of registry (readCtx ctx)).logged
      ((Resolved.of registry (readCtx ctx)).res t) s = false) :
    (acceptR registry refs D next ctx (readCtx ctx) (.kuLog t s)).isSome = true := by
  have hc : checkReductionFromR registry refs D next ctx (.kuLog t s) =
      some [next.case [Constraint.observed (.KU t) ⟨next.slot⟩,
        Constraint.ltIdx ⟨next.slot⟩ s] ctx] := by
    simp only [checkReductionFromR, checkReductionFrom, checkKuLogReduction]
    have : ((RegistryEvidence.ofChecks registry).kuLogged &&
        ctx.expand.contains (.factInState (.KU t) s)) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨hku, by simpa [readCtx] using hF⟩
    rw [this]
    rfl
  refine acceptR_of_single hc ?_
  by_cases ho : Constraint.observed (.KU t) ⟨next.slot⟩ ∈ readCtx ctx
  · refine progresses_of_mem (k := Constraint.ltIdx ⟨next.slot⟩ s) (by simp) rfl fun hl => ?_
    have := List.any_eq_false.mp hnot _ (mem_logged_of ho)
    simp [hl] at this
  · exact progresses_of_mem (by simp) rfl ho

/-- The split of a logged `KU` adds, for each argument, its `KU` logged at a slot and that slot
before the split's. -/
theorem mem_kuImplicitAdded {c : Nat} {j : TimeMetaId} {a : Sig.GTermPattern} :
    ∀ (k : Nat) (as : List Sig.GTermPattern), a ∈ as → ∃ p : TimeMetaId,
      Constraint.observed (.KU a) p ∈ (kuImplicitAdded c j k as : Ctx Sig) ∧
        Constraint.ltIdx p j ∈ (kuImplicitAdded c j k as : Ctx Sig)
  | _, [], h => by cases h
  | k, b :: as, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨⟨c + k⟩, by simp [kuImplicitAdded], by simp [kuImplicitAdded]⟩
      · obtain ⟨p, h₁, h₂⟩ := mem_kuImplicitAdded (c := c) (j := j) (k + 1) as h
        exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)⟩

/-- **A split of a logged `KU` of a transparent application that the eager moves propose is
accepted, with progress**: the checker reads the logging as recorded, when the split is under
that pattern, or after the definitions, which leave the resolved pattern alone
(`resolveN_ctxDefs_resolveN`); and it adds the `KU` of each argument logged before, of which the
leaf lacks one. -/
theorem acceptR_kuImplicit {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {ρ t u : Sig.GTermPattern} {j : TimeMetaId}
    (hl : (ρ, t, j) ∈ (Resolved.of registry (readCtx ctx)).logged)
    (htr : transparentApp registry D ρ = true)
    (hu : u = ρ ∨ (u = t ∧ ∃ f as, t = .func f as))
    (hsplit : splitDone (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
      (Resolved.of registry (readCtx ctx)).logged u j = false) :
    (acceptR registry refs D next ctx (readCtx ctx) (.kuImplicit u j)).isSome = true := by
  obtain ⟨ho, hρ⟩ := mem_logged hl
  -- the split pattern: an application of a transparent head, logged at `#j`
  obtain ⟨f, as, hfu, htr', hlog⟩ : ∃ f as, u = .func f as ∧
      (D.transparent.any (fun p => p.1 == f && p.2 == as.length) &&
        registry.theory.argwise f) = true ∧
      (ctx.expand.contains (Constraint.observed (.KU (.func f as)) j) ||
        logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
          (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1) (.func f as)) j) = true := by
    rcases hu with hu | ⟨rfl, f, as, rfl⟩
    · cases hρf : ρ with
      | func f as =>
          rw [hρf] at htr
          refine ⟨f, as, hu.trans hρf, by simpa [transparentApp] using htr, ?_⟩
          simp only [Bool.or_eq_true]
          refine .inr (logsKUAfter_of_mem ho ?_)
          rw [← hρf, hρ]
          simp only [Resolved.of_res]
          rw [resolveN_ctxDefs_resolveN]
      | _ => rw [hρf] at htr; simp [transparentApp] at htr
    · obtain ⟨bs, hb, hbl⟩ := resolveN_func (ctxDefs registry.theory (readCtx ctx)) f
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) as
      rw [hρ, Resolved.of_res, hb] at htr
      refine ⟨f, as, rfl, by simpa [transparentApp, hbl] using htr, ?_⟩
      simp only [Bool.or_eq_true]
      exact .inl (by simpa [readCtx] using ho)
  subst hfu
  have hc : checkReductionFromR registry refs D next ctx (.kuImplicit (.func f as) j) =
      some [next.case (kuImplicitAdded next.slot j 0 as) ctx] := by
    simp only [checkReductionFromR, checkKuImplicitReduction]
    split
    · rfl
    · rename_i hn
      simp only [Bool.and_eq_true] at htr'
      exact absurd (by simp_all) hn
  refine acceptR_of_single hc ?_
  -- an argument whose `KU` the leaf has not logged before `#j`
  simp only [splitDone, List.all_eq_false] at hsplit
  obtain ⟨a, ha, hna⟩ := hsplit
  obtain ⟨p, h₁, h₂⟩ := mem_kuImplicitAdded (c := next.slot) (j := j) 0 as ha
  by_cases ho' : Constraint.observed (.KU a) p ∈ readCtx ctx
  · refine progresses_of_mem h₂ rfl fun hl' => hna ?_
    exact List.any_eq_true.mpr ⟨_, mem_logged_of ho', by simp [hl']⟩
  · exact progresses_of_mem h₁ rfl ho'

/-! ## Every merge and every split the search proposes -/

/-- **Every merge the search proposes is accepted, with progress** (`acceptR_kuUnique`,
`acceptR_kdUnique`). -/
theorem acceptR_of_mergeMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig}
    (h : m ∈ mergeMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
  unfold mergeMoves at h
  simp only [readCtx_idem] at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · rename_i hD
      obtain ⟨⟨t, i, j⟩, hp, rfl⟩ := List.mem_map.mp h
      exact acceptR_kuUnique hD hp
    · cases h
  · split at h
    · rename_i hD
      obtain ⟨⟨t, i, j⟩, hp, rfl⟩ := List.mem_map.mp h
      exact acceptR_kdUnique hD hp
    · cases h

/-- **Every logging of a merge the search proposes is accepted, with progress**, where every rule
that concludes `KU` logs it (`acceptR_kuLog`). -/
theorem acceptR_of_mergeLogMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig} (hku : registry.kuLoggedB = true)
    (h : m ∈ mergeLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
  unfold mergeLogMoves at h
  simp only [readCtx_idem] at h
  split at h
  · cases h
  obtain ⟨⟨F, s⟩, hF, hm⟩ := List.mem_filterMap.mp h
  dsimp only at hm
  split at hm
  · split at hm
    · rename_i hc
      cases hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact acceptR_kuLog hku (factInState_of_mem_factInStateList hF) hc.2
    · cases hm
  · cases hm

/-- **Every eager split the search proposes is accepted, with progress**, where the criteria
split no union and every rule that concludes `KU` logs it: a split (`acceptR_kuImplicit`) or the
logging of a reachable `KU` it needs (`acceptR_kuLog`). -/
theorem acceptR_of_eagerSplitMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig} (hun : D.unions = []) (hku : registry.kuLoggedB = true)
    (h : m ∈ eagerSplitMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
  unfold eagerSplitMoves at h
  simp only [readCtx_idem] at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨ρ, t, j⟩, hl, hm⟩ := List.mem_filterMap.mp h
    -- the split is under the recorded application, or under the resolved pattern
    have key : ∀ u, (u = ρ ∨ (u = t ∧ ∃ f as, t = .func f as)) →
        (if transparentApp registry D ρ = true then
          if (!splitDone (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
              (Resolved.of registry (readCtx ctx)).logged u j &&
              !kuMergedAway registry D (readCtx ctx) t j) = true then
            some (Reduction.kuImplicit u j) else none
        else if unionApp D ρ = true then
          let u := unionSplitPattern registry (readCtx ctx) t ρ
          if (!unionSplitDone registry (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
              (Resolved.of registry (readCtx ctx)).logged u j &&
              !kuMergedAway registry D (readCtx ctx) t j) = true then
            some (Reduction.kuImplicit u j) else none
        else none) = some m →
        (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
      intro u hu hm
      split at hm
      · rename_i htr
        split at hm
        · rename_i hc
          cases hm
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact acceptR_kuImplicit hl htr hu hc.1
        · cases hm
      · split at hm
        · rename_i hunion
          simp only [unionApp, hun, List.contains_nil, Bool.false_and] at hunion
          split at hunion <;> cases hunion
        · cases hm
    cases t with
    | func f as => exact key _ (.inr ⟨rfl, f, as, rfl⟩) hm
    | metaVar _ => exact key _ (.inl rfl) hm
    | concrete _ => exact key _ (.inl rfl) hm
  · obtain ⟨⟨F, s⟩, hF, hm⟩ := List.mem_filterMap.mp h
    dsimp only at hm
    split at hm
    · rename_i t
      split at hm
      · rename_i hc
        cases hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact acceptR_kuLog hku (factInState_of_mem_factInStateList hF) hc.2
      · cases hm
    · cases hm

/-- A pair `mergePairs` proposes on the logged `KU` is a merge move. -/
theorem kuUnique_mem_mergeMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} {i j : TimeMetaId} (hD : D.kuUnique = true)
    (h : (t, i, j) ∈ mergePairs (readCtx ctx) (Resolved.of registry (readCtx ctx)).logged) :
    .kuUnique t i j ∈ mergeMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) := by
  unfold mergeMoves
  simp only [readCtx_idem, hD, ↓reduceIte, List.mem_append, List.mem_map]
  exact .inl ⟨(t, i, j), h, rfl⟩

/-- **Two loggings of one `KU` at two classes of slots have a merge the search takes**: the
younger has an oldest logging of the term before it, which `mergePairs` merges it with unless the
leaf has their equality; and that one is the older of the two, or older than both, and then
merged with the older too, unless that equality is the leaf's as well: then the two are one
class. -/
theorem exists_mergeMove_of_twoLoggings {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} (hD : D.kuUnique = true) {ρ a a' : Sig.GTermPattern} {s s' : TimeMetaId}
    (h : (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).logged)
    (h' : (ρ, a', s') ∈ (Resolved.of registry (readCtx ctx)).logged)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) s'.val) :
    ∃ m ∈ mergeMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)),
      (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
  have aux : ∀ {a a' : Sig.GTermPattern} {s s' : TimeMetaId},
      (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).logged →
      (ρ, a', s') ∈ (Resolved.of registry (readCtx ctx)).logged → s.val < s'.val →
      classRep (slotClasses (readCtx ctx)) s.val ≠ classRep (slotClasses (readCtx ctx)) s'.val →
      ∃ m ∈ mergeMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)),
        (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
    intro a a' s s' h h' hlt hcls
    obtain ⟨tₒ, o, hom, hos, hmin, hor⟩ := mergePairs_oldest (ctx := readCtx ctx) h h' hlt
    rcases hor with hp | hc
    · exact ⟨_, kuUnique_mem_mergeMoves hD hp, acceptR_kuUnique hD hp⟩
    have hos' := classRep_eq_of_eqIdx (List.contains_iff_mem.mp hc)
    rcases Nat.lt_or_eq_of_le hos with hlt' | heq
    · obtain ⟨tₒ', o', hom', ho'o, -, hor'⟩ := mergePairs_oldest (ctx := readCtx ctx) hom h hlt'
      have hoo : o' = o := timeMetaId_eq_of_val (Nat.le_antisymm ho'o
        (hmin _ _ hom' (by omega)))
      subst hoo
      rcases hor' with hp | hc'
      · exact ⟨_, kuUnique_mem_mergeMoves hD hp, acceptR_kuUnique hD hp⟩
      · exact absurd ((classRep_eq_of_eqIdx (List.contains_iff_mem.mp hc')).symm.trans hos') hcls
    · rw [timeMetaId_eq_of_val heq] at hos'
      exact absurd hos' hcls
  rcases Nat.lt_trichotomy s.val s'.val with hlt | heq | hlt
  · exact aux h h' hlt hcls
  · exact absurd (by rw [timeMetaId_eq_of_val heq]) hcls
  · exact aux h' h hlt (Ne.symm hcls)

end Tamalean.Core.Refutation.Search
