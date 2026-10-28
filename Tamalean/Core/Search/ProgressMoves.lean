import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.GraphProgress

/-!
# Moves the search has at a leaf that is not solved

The statement of progress (`SearchReachable.move_of_unsolved`, in `Completeness.lean`) needs, for
each way a leaf fails the solved check, that `acceptedMoves` offers a move there.  The search's
tiers and the acceptance it applies to them are read as in `AttackerMoves.lean`
(`AttackerMoves.acceptedMoves_eq_rankedMoves`, `FormulaMoves.searchAccept`); this file adds the
eager tier (`acceptedMoves_ne_nil_of_eager`), the classes of the slots, and the moves for an
undecided negated ordering and for an action at a slot without a step; and where the search reads
a leaf as the check does: the step of the class of a slot (`stepAt_eq_classNode`), and a chain it
reads as waiting, which the check reads as settled (`chainWaitsAt?_eq_none`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open AttackerMoves FormulaMoves

variable {Sig : GProtocolSignature}

/-- The leaf test reads `openContra` on the context's expansion. -/
theorem leafCloses_of_openContra {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : openContra registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  unfold leafCloses
  simp [h]

/-! ## The eager tier -/

/-- **Where the search ranks no move, it accepts no eager move**: every tier before the eager one
offers its move alone where it has one, and the eager tier offers the first it accepts. -/
theorem eager_eq_none {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : rankedMoves registry refs D ctx memo next = []) (hr : r ∈ eagerMoves registry D ctx) :
    searchAccept registry refs D next ctx r = none := by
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
    obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hms
    repeat' split at hr'
    all_goals (cases hr'; try cases h)
  rename_i heager
  have := List.findSome?_eq_none_iff.mp heager r hr
  unfold searchAccept
  cases hc : prunedCasesR registry refs D next ctx r with
  | none => rfl
  | some cs =>
      simp only [hc] at this
      cases cs with
      | nil => cases this
      | cons c cs' =>
          simp only at this ⊢
          split at this
          · cases this
          · rename_i hp
            simp [hp]

/-- **An eager move the search accepts is a move**: where no earlier tier offers one, the eager
tier offers the first it accepts. -/
theorem acceptedMoves_ne_nil_of_eager {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hr : r ∈ eagerMoves registry D ctx)
    (ha : searchAccept registry refs D next ctx r = some m) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro h
  rw [eager_eq_none h hr] at ha
  cases ha


/-! ## The classes of the slots -/

/-- A slot has an entry in a table of classes. -/
def HasEntry (cls : List (Nat × Nat)) (x : Nat) : Prop := ∃ q ∈ cls, q.1 = x

/-- **A table of classes is well formed**: the class each entry names has an entry, and its first
entry names it. -/
def ClassTable (cls : List (Nat × Nat)) : Prop :=
  ∀ p ∈ cls, HasEntry cls p.2 ∧ classRep cls p.2 = p.2

/-- A slot without an entry is its own class. -/
theorem classRep_of_not_entry {cls : List (Nat × Nat)} {x : Nat} (h : ¬ HasEntry cls x) :
    classRep cls x = x := by
  unfold classRep
  cases hf : cls.find? (·.1 == x) with
  | none => rfl
  | some q => exact absurd ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩ h

/-- The class of a slot with an entry is named by an entry. -/
theorem classRep_mem {cls : List (Nat × Nat)} {x : Nat} (h : HasEntry cls x) :
    ∃ p ∈ cls, p.1 = x ∧ p.2 = classRep cls x := by
  unfold classRep
  cases hf : cls.find? (·.1 == x) with
  | none =>
      obtain ⟨q, hq, rfl⟩ := h
      exact absurd (List.find?_eq_none.mp hf q hq) (by simp)
  | some q => exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

/-- The class of every slot, in a well-formed table, is its own class, with an entry, or is a
slot without an entry. -/
theorem classRep_classRep {cls : List (Nat × Nat)} (hw : ClassTable cls) (x : Nat) :
    (HasEntry cls (classRep cls x) ∧ classRep cls (classRep cls x) = classRep cls x) ∨
      (¬ HasEntry cls x ∧ classRep cls x = x) := by
  by_cases hx : HasEntry cls x
  · obtain ⟨p, hp, -, hpx⟩ := classRep_mem hx
    rw [← hpx]
    exact .inl (hw p hp)
  · exact .inr ⟨hx, classRep_of_not_entry hx⟩

/-- Entering a slot with its class keeps the classes. -/
theorem classRep_enter {cls : List (Nat × Nat)} {x r : Nat} (hr : r = classRep cls x) (y : Nat) :
    classRep (if cls.any (·.1 == x) then cls else (x, r) :: cls) y = classRep cls y := by
  split
  · rfl
  · rename_i hx
    have hne : ¬ HasEntry cls x := fun ⟨q, hq, hqx⟩ =>
      hx (List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr hqx⟩)
    by_cases hy : x = y
    · subst hy
      rw [hr, classRep_of_not_entry hne]
      simp [classRep]
    · simp [classRep, hy]

/-- Entering a slot with its class keeps a table well formed, and gives the class an entry. -/
theorem classTable_enter {cls : List (Nat × Nat)} (hw : ClassTable cls) {x r : Nat}
    (hr : r = classRep cls x) :
    ClassTable (if cls.any (·.1 == x) then cls else (x, r) :: cls) ∧
      HasEntry (if cls.any (·.1 == x) then cls else (x, r) :: cls) r := by
  have hrep := classRep_enter (cls := cls) hr
  split
  · rename_i hs
    obtain ⟨q, hq, hqs⟩ := List.any_eq_true.mp hs
    obtain ⟨p, hp, -, hps⟩ := classRep_mem ⟨q, hq, beq_iff_eq.mp hqs⟩
    rw [hr, ← hps]
    exact ⟨hw, (hw p hp).1⟩
  · rename_i hs
    have hne : ¬ HasEntry cls x := fun ⟨q, hq, hqs⟩ =>
      hs (List.any_eq_true.mpr ⟨q, hq, beq_iff_eq.mpr hqs⟩)
    rw [ite_eq_right hs] at hrep
    rw [hr, classRep_of_not_entry hne] at hrep ⊢
    refine ⟨fun p hp => ?_, ⟨(x, x), List.mem_cons_self, rfl⟩⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨(x, x), List.mem_cons_self, rfl⟩, by rw [hrep]; exact classRep_of_not_entry hne⟩
    · obtain ⟨⟨q, hq, hq1⟩, hr'⟩ := hw p hp
      exact ⟨⟨q, List.mem_cons_of_mem _ hq, hq1⟩, by rw [hrep]; exact hr'⟩

/-- The class of a slot in a table whose entries are renamed, the slots kept. -/
theorem classRep_map {cls : List (Nat × Nat)} {g : Nat × Nat → Nat × Nat}
    (hg : ∀ p, (g p).1 = p.1) (y : Nat) :
    classRep (cls.map g) y = ((cls.find? (·.1 == y)).map fun p => (g p).2).getD y := by
  unfold classRep
  rw [List.find?_map]
  have : ((fun x : Nat × Nat => x.1 == y) ∘ g) = (·.1 == y) := by
    funext p
    simp [Function.comp, hg]
  rw [this, Option.map_map]
  rfl

/-- In a well-formed table the class of a class is itself. -/
theorem classRep_idem {cls : List (Nat × Nat)} (hw : ClassTable cls) (x : Nat) :
    classRep cls (classRep cls x) = classRep cls x := by
  rcases classRep_classRep hw x with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · rw [h, h]

/-- **What a merge maps**: the table with both slots entered with their classes, well formed,
with the classes of the table, and an entry for each of the two classes. -/
theorem mergeClass_entered {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    let c1 := if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls
    let c2 := if c1.any (·.1 == t) then c1 else (t, classRep cls t) :: c1
    ClassTable c2 ∧ (∀ y, classRep c2 y = classRep cls y) ∧
      HasEntry c2 (classRep cls s) ∧ HasEntry c2 (classRep cls t) := by
  intro c1 c2
  obtain ⟨hw1, hs1⟩ := classTable_enter hw (x := s) rfl
  have hrep1 := classRep_enter (cls := cls) (x := s) rfl
  have hrt : classRep cls t = classRep c1 t := (hrep1 t).symm
  obtain ⟨hw2, ht2⟩ := classTable_enter hw1 (x := t) hrt
  have hrep2 := classRep_enter (cls := c1) (x := t) hrt
  refine ⟨hw2, fun y => (hrep2 y).trans (hrep1 y), ?_, ht2⟩
  obtain ⟨q, hq, hq1⟩ := hs1
  refine ⟨q, ?_, hq1⟩
  show q ∈ (if c1.any (·.1 == t) then c1 else (t, classRep cls t) :: c1)
  split
  · exact hq
  · exact List.mem_cons_of_mem _ hq

/-- The renaming of a merge: the greater of the two classes to the lesser. -/
def renameClass (a b r : Nat) : Nat := if r = max a b then min a b else r

/-- **The classes after a merge**: the class of every slot is its class before, renamed where
the two classes differ. -/
theorem classRep_mergeClass {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t y : Nat) :
    classRep (mergeClass cls s t) y =
      if classRep cls s = classRep cls t then classRep cls y
      else renameClass (classRep cls s) (classRep cls t) (classRep cls y) := by
  obtain ⟨-, hrep, hs2, ht2⟩ := mergeClass_entered hw s t
  unfold mergeClass
  dsimp only
  split
  · rename_i heq
    rw [ite_eq_left (beq_iff_eq.mp heq)]
  · rename_i hne
    rw [ite_eq_right (fun h => hne (beq_iff_eq.mpr h))]
    generalize hc2 : (if (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls).any
      (·.1 == t) then (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls)
      else (t, classRep cls t) :: (if cls.any (·.1 == s) then cls else
        (s, classRep cls s) :: cls)) = c2 at hrep hs2 ht2
    rw [← hrep y, classRep_map fun p => by split <;> rfl]
    cases hf : c2.find? (·.1 == y) with
    | some q =>
        have hq : classRep c2 y = q.2 := by simp [classRep, hf]
        rw [hq]
        simp only [Option.map_some, Option.getD_some, renameClass]
        split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> simp [h]
    | none =>
        have hq : classRep c2 y = y := by simp [classRep, hf]
        rw [hq]
        simp only [Option.map_none, Option.getD_none, renameClass]
        have hy : ¬ HasEntry c2 y := fun ⟨q, hq, hq1⟩ =>
          absurd (List.find?_eq_none.mp hf q hq) (by simp [hq1])
        have hmax : y ≠ max (classRep cls s) (classRep cls t) := by
          intro h
          rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
          · rw [Nat.max_eq_right hle] at h
            exact hy (h ▸ ht2)
          · rw [Nat.max_eq_left hle] at h
            exact hy (h ▸ hs2)
        simp [hmax]

/-- A merge keeps a table well formed. -/
theorem classTable_mergeClass {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    ClassTable (mergeClass cls s t) := by
  obtain ⟨hw2, hrep, hs2, ht2⟩ := mergeClass_entered hw s t
  have hrep' := classRep_mergeClass hw s t
  intro p hp
  have hentry : ∀ z, HasEntry (mergeClass cls s t) z ↔
      (if classRep cls s = classRep cls t then HasEntry cls z
        else HasEntry (if (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls).any
          (·.1 == t) then (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls)
          else (t, classRep cls t) :: (if cls.any (·.1 == s) then cls else
            (s, classRep cls s) :: cls)) z) := by
    intro z
    unfold mergeClass HasEntry
    dsimp only
    split
    · rename_i heq
      rw [ite_eq_left (beq_iff_eq.mp heq)]
    · rename_i hne
      rw [ite_eq_right (fun h => hne (beq_iff_eq.mpr h))]
      constructor
      · rintro ⟨q, hq, hq1⟩
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ⟨q', hq', by obtain ⟨x, r⟩ := q'; dsimp only at hq1 ⊢; split at hq1 <;> exact hq1⟩
      · rintro ⟨q, hq, hq1⟩
        refine ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
        obtain ⟨x, r⟩ := q
        dsimp only at hq1 ⊢
        split <;> exact hq1
  by_cases heq : classRep cls s = classRep cls t
  · have hm : mergeClass cls s t = cls := by
      unfold mergeClass
      simp [heq]
    rw [hm] at hp ⊢
    exact hw p hp
  · -- an entry of the merged table renames an entry of the entered table
    unfold mergeClass at hp
    dsimp only at hp
    rw [ite_eq_right (fun h => heq (beq_iff_eq.mp h))] at hp
    obtain ⟨⟨x, r⟩, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨q', hq', hq1⟩, hrr⟩ := hw2 _ hq
    have hrcls : classRep cls r = r := (hrep r).symm.trans hrr
    -- the class an entry names is renamed, and the renamed class has an entry and is its own
    have hmin : HasEntry (if (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls).any
          (·.1 == t) then (if cls.any (·.1 == s) then cls else (s, classRep cls s) :: cls)
          else (t, classRep cls t) :: (if cls.any (·.1 == s) then cls else
            (s, classRep cls s) :: cls)) (min (classRep cls s) (classRep cls t)) := by
      rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
      · rw [Nat.min_eq_left hle]; exact hs2
      · rw [Nat.min_eq_right hle]; exact ht2
    have hmin' : classRep cls (min (classRep cls s) (classRep cls t)) =
        min (classRep cls s) (classRep cls t) := by
      rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
      · rw [Nat.min_eq_left hle]; exact classRep_idem hw s
      · rw [Nat.min_eq_right hle]; exact classRep_idem hw t
    have hminmax :
        min (classRep cls s) (classRep cls t) ≠ max (classRep cls s) (classRep cls t) := by
      omega
    dsimp only
    split
    · refine ⟨(hentry _).mpr (by rw [ite_eq_right heq]; exact hmin), ?_⟩
      rw [hrep', ite_eq_right heq, hmin', renameClass, ite_eq_right hminmax]
    · rename_i hr
      have hr' : r ≠ max (classRep cls s) (classRep cls t) := fun h => hr (beq_iff_eq.mpr h)
      refine ⟨(hentry _).mpr (by rw [ite_eq_right heq]; exact ⟨q', hq', hq1⟩), ?_⟩
      rw [hrep', ite_eq_right heq, hrcls, renameClass, ite_eq_right hr']

/-- A merge puts its two slots in one class. -/
theorem classRep_mergeClass_self {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    classRep (mergeClass cls s t) s = classRep (mergeClass cls s t) t := by
  rw [classRep_mergeClass hw, classRep_mergeClass hw]
  split
  · assumption
  · rename_i hne
    simp only [renameClass]
    rcases Nat.le_total (classRep cls s) (classRep cls t) with hle | hle
    · rw [Nat.max_eq_right hle, Nat.min_eq_left hle, ite_eq_right hne, ite_eq_left rfl]
    · rw [Nat.max_eq_left hle, Nat.min_eq_right hle, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]

/-- **An equality of two slots puts them in one class.** -/
theorem classRep_eq_of_tEq {ctx : Ctx Sig} {s t : TimeMetaId}
    (h : Constraint.formula (.atom true (.tEq s t)) ∈ ctx) :
    classRep (slotClasses ctx) s.val = classRep (slotClasses ctx) t.val := by
  unfold slotClasses
  have key : ∀ (l : Ctx Sig) (cls : List (Nat × Nat)), ClassTable cls → ∀ x y : Nat,
      (classRep cls x = classRep cls y ∨
        ∃ a b : TimeMetaId,
          Constraint.formula (.atom true (.tEq a b)) ∈ l ∧ a.val = x ∧ b.val = y) →
      classRep (l.foldl (fun cls c => match c with
        | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
        | _ => cls) cls) x =
      classRep (l.foldl (fun cls c => match c with
        | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
        | _ => cls) cls) y := by
    intro l
    induction l with
    | nil =>
        rintro cls - x y (hxy | ⟨a, b, hab, -⟩)
        · exact hxy
        · cases hab
    | cons c l ih =>
        intro cls hw x y hxy
        rw [List.foldl_cons]
        split
        · rename_i a b
          have hw' := classTable_mergeClass hw a.val b.val
          refine ih _ hw' x y ?_
          have hm := classRep_mergeClass hw a.val b.val
          rcases hxy with hxy | ⟨a', b', hab', rfl, rfl⟩
          · left
            rw [hm, hm, hxy]
          · rcases List.mem_cons.mp hab' with hc | hab'
            · cases hc
              exact .inl (classRep_mergeClass_self hw _ _)
            · exact .inr ⟨a', b', hab', rfl, rfl⟩
        · refine ih _ hw x y ?_
          rcases hxy with hxy | ⟨a', b', hab', rfl, rfl⟩
          · exact .inl hxy
          · rcases List.mem_cons.mp hab' with hc | hab'
            · subst hc
              rename_i hno
              exact absurd rfl (hno a' b')
            · exact .inr ⟨a', b', hab', rfl, rfl⟩
  exact key ctx [] (fun _ h => nomatch h) _ _ (.inr ⟨s, t, h, rfl, rfl⟩)

/-- The rounds of the ordering's reachability only add slots. -/
theorem mem_reachN {lts eqs les : List (TimeMetaId × TimeMetaId)} {x : TimeMetaId} :
    ∀ (n : Nat) (st : List TimeMetaId × List TimeMetaId), x ∈ st.2 →
      x ∈ (reachN lts eqs les n st).2
  | 0, _, h => h
  | n + 1, st, h => by
      unfold reachN
      dsimp only
      split
      · exact h
      · exact mem_reachN n _ (List.mem_append_left _ h)

/-- **An ordering of two slots orders them** (`before`). -/
theorem before_of_tLt {ctx : Ctx Sig} {j i : TimeMetaId}
    (h : Constraint.formula (.atom true (.tLt j i)) ∈ ctx) : before ctx j i = true := by
  have hl : (j, i) ∈ ltEdges ctx := List.mem_filterMap.mpr ⟨_, h, rfl⟩
  unfold before
  dsimp only
  generalize hn : (ltEdges ctx).length + (eqEdges ctx).length +
    (leEdges (ltEdges ctx) (adjEdges ctx)).length + 1 = n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold reachN
  dsimp only
  have hi : i ∈ (reachStep (ltEdges ctx) (eqEdges ctx) (leEdges (ltEdges ctx) (adjEdges ctx))
      [j] []).2 := by
    unfold reachStep
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by simp⟩)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_filterMap.mpr ⟨(j, i), hl, by simp⟩)))
  split
  · rename_i hlen
    have := hlen.2
    rw [List.length_eq_zero_iff.mp this] at hi
    cases hi
  · exact List.contains_iff_mem.mpr (mem_reachN m _ hi)

/-! ## A negated ordering left undecided -/

/-- A negated ordering of a context's expansion is the context's: the expansion adds a node's
record, whose formulas are actions, and the orderings of edges and chains. -/
theorem notBefore_mem_of_mem_readCtx {ctx : Ctx Sig} {i j : TimeMetaId}
    (h : Constraint.formula (.atom false (.tLt i j)) ∈ readCtx ctx) :
    Constraint.formula (.atom false (.tLt i j)) ∈ ctx := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, hr⟩ | ⟨s, k, t, l, -, he⟩
  · exact h
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      reduceCtorEq, false_or] at hr
    rcases hr with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · cases he

/-- **A negated ordering the leaf leaves undecided has a move**: its split, which the completion
moves propose (`notBeforeMoves`) and whose cases each add an equality or an ordering the leaf
lacks: the leaf's classes keep the two slots apart, and its orderings neither way. -/
theorem acceptedMoves_ne_nil_of_notBefore {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {i j : TimeMetaId}
    (hφ' : Constraint.formula (.atom false (.tLt i j)) ∈ readCtx ctx)
    (hcls : classRep (slotClasses (readCtx ctx)) i.val ≠ classRep (slotClasses (readCtx ctx)) j.val)
    (hji : before (readCtx ctx) j i = false) (hij : before (readCtx ctx) i j = false) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  have hφ := notBefore_mem_of_mem_readCtx hφ'
  have hc : checkReductionFromR registry refs D next ctx (.splitNotBefore i j) =
      some [next.case [Constraint.eqIdx i j] ctx, next.case [Constraint.ltIdx j i] ctx] := by
    simp [checkReductionFromR, checkReductionFrom, checkSplitNotBeforeReduction, hφ]
  -- each case adds what the leaf lacks
  obtain ⟨m, hm⟩ := accept_of_progress hc fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · refine progresses_cons (by unfold Constraint.eqIdx; split <;> rfl) fun hin => hcls ?_
      unfold Constraint.eqIdx at hin
      split at hin
      · exact classRep_eq_of_tEq hin
      · exact (classRep_eq_of_tEq hin).symm
    · rw [List.mem_singleton.mp hc]
      refine progresses_cons rfl fun hin => ?_
      rw [before_of_tLt hin] at hji
      cases hji
  refine AttackerMoves.acceptedMoves_ne_nil_of_completion (r := .splitNotBefore i j) ?_ hm
  -- the completion moves propose the split
  have hmem : Reduction.splitNotBefore i j ∈ notBeforeMoves ctx := by
    unfold notBeforeMoves
    dsimp only
    split
    · rename_i hnil
      have hm : (i, j) ∈ ([] : List (TimeMetaId × TimeMetaId)) := by
        rw [← hnil]
        exact List.mem_filterMap.mpr ⟨_, hφ', rfl⟩
      cases hm
    · refine List.mem_filterMap.mpr ⟨(i, j),
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hφ', rfl⟩), ?_⟩
      simp [hji, hij, hcls]
  unfold completionMoves
  simp only [List.mem_append]
  exact .inl (.inl (.inr hmem))

/-! ## An action at a slot without a step -/

/-- **Every case of an entry of a source table has a step at the slot of the entry's goal**: the
goal is an action at a slot (`SourceEntry.goalAction?`), and every case contains a node at that
slot.  Each case of a precomputed source of Tamarin has this property, because Tamarin solves the
goal by a rule at that slot.  The test is decided once per entry, and the scope asks it of every
entry of the table (`SourceEntry.inScopeB`). -/
def _root_.Tamalean.Core.Refutation.Checker.SourceEntry.recordsGoalStepB (e : SourceEntry Sig) :
    Bool :=
  match e.goalAction? with
  | some (_, s₀) => e.cases.all fun leaf => leaf.any fun c => match c with
      | .node t _ => t == s₀
      | _ => false
  | none => true

/-- **A case of an entry at an action goal adds a node at the slot of the goal**.  Two
assumptions are used:
* every case of the entry contains a node at the slot of the entry's goal;
* the goal contains formulas only.

The renaming at the use moves that node to the slot of the use.  `SourceEntry.caseAt` removes only
the constraints of the goal, which are formulas, so the case keeps the node. -/
theorem node_mem_caseAt {e : SourceEntry Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    {u : EntryUse Sig} {next : Supply} {leaf : Ctx Sig} (hu : e.useAt? A s = some u)
    (hgoal : e.goal.formulasAndSortsB = true) (hstep : e.recordsGoalStepB = true)
    (hleaf : leaf ∈ e.cases) :
    ∃ N, Constraint.node s N ∈ (leaf.map (e.renameAt next u)).filter
      fun c => !(e.goal.map (e.renameAt next u)).contains c := by
  unfold SourceEntry.useAt? at hu
  split at hu
  · rename_i A₀ s₀ hga
    obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold SourceEntry.recordsGoalStepB at hstep
    rw [hga] at hstep
    obtain ⟨c, hc, hcs⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstep leaf hleaf)
    cases c with
    | node t N =>
        have ht : t = s₀ := by simpa using hcs
        subst ht
        -- the goal's slot is below the goal's slot ceiling: the goal logs its action there
        have hlt : t.val < ctxSlotCeil e.goal := by
          unfold SourceEntry.goalAction? at hga
          split at hga
          · rename_i A' t' rest heq
            cases hga
            exact slot_lt_ctxSlotCeil (heq ▸ List.mem_cons_self) (by
              simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
                FormulaAtom.toTrace, TraceFormula.timeMetas])
          · cases hga
        refine ⟨Node.ofSubst N.rule fun m => (N.σ m).subst
            (useSubst (EntryUse.termOf ⟨σ, [(t, s)]⟩) (ctxTermCeil e.goal) next.term),
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hc, ?_⟩, ?_⟩⟩
        · simp [SourceEntry.renameAt, Constraint.rename, useSlots, hlt, EntryUse.slotOf]
        · -- every constraint of the goal is a formula, and so is its renaming
          have hno : ∀ g ∈ e.goal.map (e.renameAt next ⟨σ, [(t, s)]⟩), g.isNode = false := by
            intro g hg
            obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
            have := List.all_eq_true.mp hgoal g' hg'
            cases g' <;> simp_all [Constraint.isFormulaOrSort, SourceEntry.renameAt,
              Constraint.rename, Constraint.isNode]
          cases hin : (e.goal.map (e.renameAt next ⟨σ, [(t, s)]⟩)).contains
              (Constraint.node s (Node.ofSubst N.rule fun m => (N.σ m).subst
                (useSubst (EntryUse.termOf ⟨σ, [(t, s)]⟩) (ctxTermCeil e.goal) next.term)))
          · rfl
          · exact absurd (hno _ (List.contains_iff_mem.mp hin)) (by simp [Constraint.isNode])
    | _ => simp at hcs
  · cases hu

/-- **The search accepts the origin of an action at a slot without a node**, where every entry of
the source table has a goal of formulas and has a node at the goal's slot in every case.  Where an
entry applies, each case of the entry adds a node at the slot (`node_mem_caseAt`), and the context
contains no node there.  Where no entry applies, the checker takes the cases of the rules, and
each of them adds a node at the slot too (`actionOriginBranches_progress`). -/
theorem accept_solveAction_table {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {table : List (SourceEntry Sig)} {next : Supply}
    {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hr : hasRuleAt (readCtx ctx) s = false)
    (htable : ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ e.recordsGoalStepB = true)
    (hD : GraphTable D table) :
    ∃ m, searchAccept registry refs D next ctx (.solveAction s A) = some m := by
  have hnodes := nodesAt_eq_nil_of_hasRuleAt hr
  cases ht : tableSolveActionCases? registry table next ctx s A with
  | none =>
      refine accept_of_progress_of_eq (cases := actionOriginBranches registry next ctx A s) ?_
        (actionOriginBranches_progress hr) (hD.checkReductionFromG_eq _ _ _)
      show ((tableSolveActionCases? registry table next ctx s A).orElse fun _ =>
        checkSolveActionReduction registry next ctx s A) = _
      rw [ht]
      simp only [Option.orElse_none]
      exact checkSolveActionReduction_of_hasRuleAt hobs hr
  | some cs =>
      refine accept_of_progress_of_eq (cases := cs) ?_ ?_ (hD.checkReductionFromG_eq _ _ _)
      · show ((tableSolveActionCases? registry table next ctx s A).orElse fun _ =>
          checkSolveActionReduction registry next ctx s A) = _
        rw [ht]
        rfl
      · intro c hc
        unfold tableSolveActionCases? at ht
        split at ht
        · cases ht
        · rw [hnodes] at ht
          simp only [List.isEmpty_nil, ↓reduceIte] at ht
          unfold tableCasesAt? at ht
          obtain ⟨e, he, hev⟩ := List.exists_of_findSome?_eq_some ht
          obtain ⟨u, hu, hcs⟩ := Option.bind_eq_some_iff.mp hev
          unfold SourceEntry.casesAt? at hcs
          split at hcs
          · cases hcs
            obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
            obtain ⟨N, hN⟩ := node_mem_caseAt (next := next) hu (htable e he).1 (htable e he).2
              hleaf
            exact progresses_of_mem_node hN rfl (node_not_mem_of_hasRuleAt hr _)
          · cases hcs

/-- **An action observed at a slot without a step, other than a `KU`, has a move**: the move is
the origin of the action, `solveAction`, which the chases propose (`actionOriginMoves`,
`kuDiscipline`).  Every case of the origin adds a node at the slot: a case of the rules, or a case
of an entry of the source table, where an entry applies (`accept_solveAction_table`).  For the
`K t` of a sending, the case of the rules is the node of `isend` at the slot, with its `KU t`
logged before it. -/
theorem acceptedMoves_ne_nil_of_actionWithoutStep {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {table : List (SourceEntry Sig)} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx) (hku : ∀ t, A ≠ .KU t)
    (hnr : ∀ R, Constraint.ruleAt R s ∉ readCtx ctx)
    (htable : ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ e.recordsGoalStepB = true)
    (hD : GraphTable D table) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  have hnoRule : hasRuleAt (readCtx ctx) s = false := by
    cases h : hasRuleAt (readCtx ctx) s
    · rfl
    · obtain ⟨c, hc, hcs⟩ := List.any_eq_true.mp h
      split at hcs
      · rename_i R u
        rw [of_decide_eq_true hcs] at hc
        exact absurd hc (hnr R)
      · cases hcs
  obtain ⟨m, hm⟩ := accept_solveAction_table (refs := refs) (D := D) (next := next) hobs hnoRule
    htable hD
  refine AttackerMoves.acceptedMoves_ne_nil_of_chase (mem_chaseMoves_of_origin
    (mem_actionOriginMoves hobs ?_) (fun p hp => ?_)) hm
  · unfold originMove?
    rw [AttackerMoves.readCtx_idem, ite_eq_right (by rw [hnoRule]; decide)]
    cases A with
    | KU t => exact absurd rfl (hku t)
    | _ => rfl
  · cases A with
    | KU t => exact absurd rfl (hku t)
    | _ => cases hp

/-! ## Where the search reads a leaf as the check reads it -/

open SolvedForm in
/-- **The step of the class of `#s` the check reads is the search's** (`classNode?`), at a leaf
whose certificate has no instances of its own, as a leaf's of the search
(`certificateOf_nodes`): the first node of the leaf, in its order, at a slot of the class, with
the instance its node gives. -/
theorem stepAt_eq_classNode {registry : GRuleRegistry Sig} {X : Ctx Sig} {cert : Certificate Sig}
    (hcert : cert.nodes = []) (s : TimeMetaId) :
    (View.of registry (readCtx X) (cert.withNodes X)).stepAt s =
      (classNode? X s).map fun x =>
        (x.2.rule, (⟨x.1, x.2.rule, paramPatterns x.2.rule x.2.σ⟩ : SolvedForm.Node Sig)) := by
  simp only [View.stepAt, View.of, View.instances, Certificate.withNodes, hcert, List.nil_append,
    List.reverse_reverse, classNode?, View.rep, List.find?_map, Option.map_map]
  generalize slotClasses (readCtx X) = cls
  induction X with
  | nil => rfl
  | cons c X ih =>
      cases c with
      | node t n =>
          simp only [List.filterMap_cons, List.find?_cons, Function.comp_apply]
          cases (classRep cls t.val == classRep cls s.val) <;> simp_all
      | _ => simpa only [List.filterMap_cons] using ih

open SolvedForm in
/-- **A chain the check reads as open, the search does not read as waiting**: both read the
`KD` conclusion of the step of the class of its start (`stepAt_eq_classNode`), under the step's
instance, after the definitions, and the sorts of the leaf (`freshMetasR`, `publicVars`). -/
theorem chainWaitsAt?_eq_none_of_chainSettled {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} (hcert : cert.nodes = []) {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : chainSettled (View.of registry (readCtx X) (cert.withNodes X)) (readCtx X) s k t l =
      false) :
    chainWaitsAt? registry X s k = none := by
  unfold chainSettled at h
  rw [Bool.or_eq_false_iff, stepAt_eq_classNode hcert] at h
  obtain ⟨-, h⟩ := h
  unfold chainWaitsAt? chainStart?
  cases hc : classNode? X s with
  | none => rfl
  | some x =>
      obtain ⟨u, N⟩ := x
      simp only [hc, Option.map_some, Option.bind_some] at h ⊢
      unfold Checker.Node.conclusion?
      cases hk : N.rule.rule.conclusions[k]? with
      | none => rfl
      | some C =>
          have hC : C ∈ N.rule.rule.conclusions := List.mem_of_getElem? hk
          have hsub : C.subst (⟨u, N.rule, paramPatterns N.rule N.σ⟩ : SolvedForm.Node Sig).inst =
              C.subst N.σ :=
            GFactPattern.subst_congr C fun m hm =>
              inst_of_paramPatterns (Checker.Node.mem_params_of_conclusion (n := N) hC m hm)
          simp only [hk, Option.map_some, hsub] at h
          simp only [Option.map_some]
          cases hF : C.subst N.σ with
          | KD a =>
              rw [hF] at h
              simp only [View.resFact, View.of, resolveFact, GFactPattern.subst] at h
              rw [← resolveN_eq_subst] at h
              simp only
              cases hr : resolveN (ctxDefs registry.theory (readCtx X))
                  ((ctxDefs registry.theory (readCtx X)).length + 1) a with
              | metaVar m =>
                  rw [hr] at h
                  simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at h
                  simp only [Bool.or_eq_true, ite_eq_left_iff, reduceCtorEq, imp_false,
                    not_not]
                  exact h.imp id id
              | _ => rfl
          | _ => rfl

open SolvedForm in
/-- **An open chain the check reports, the search does not read as waiting**
(`chainWaitsAt?_eq_none_of_chainSettled`), on the certificate the leaf's path gives, which has no
instance of its own (`certificateOf_nodes`). -/
theorem chainWaitsAt?_eq_none {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {i : Nat}
    (hf : leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.openChainAt s k t i))))) :
    chainWaitsAt? registry l.ctx s k = none := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨-, hns⟩ := chain_of_explainedFailure (explainedFailure_of_firstFailure hff)
  exact chainWaitsAt?_eq_none_of_chainSettled (certificateOf_nodes hc) hns

/-! ## A `KU` or a `KD` that nothing explains

The search's last tier proposes a move for every goal of the reader that nothing explains
(`explainMoves`), read with the certificate that the path's bookkeeping records.  The check reads
the leaf with the certificate it recovers from the path, which is that one at a leaf the search
reaches (`SearchReachable.certificate_eq`).  So the goal of the check's failure is a goal of the
last tier, and the move for it is a move: the chase of the fact that the leaf places in a state,
whose cases progress where every case of the sources adds a fact or a step, the fact a logged
`KU` comes from, or the origin of a logged `K`. -/

open SolvedForm in
/-- **The check's goal of an attacker fact that nothing explains is one the last tier reads**, at
a leaf whose certificate is the one its bookkeeping records: the check reports the first goal of
the reader (`explainedFailure`), and the last tier reads the reader with that certificate
(`explainMoves`). -/
theorem unexplained_mem_attackerGoals {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (hcert : certificate registry refs l = .ok { explanations := l.memo.explanations })
    (hf : leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.unexplained F s))))) :
    ∃ need, Goal.unexplained F s need ∈ attackerGoals registry D
      (View.of registry (readCtx l.ctx)
        (({ explanations := l.memo.explanations } : Certificate Sig).withNodes l.ctx))
      (readCtx l.ctx) (({ explanations := l.memo.explanations } : Certificate Sig).withNodes l.ctx) := by
  unfold leafFailure at hf
  rw [hcert] at hf
  simp only [Except.map, Except.ok.injEq] at hf
  have he := explainedFailure_of_firstFailure hf
  unfold explainedFailure at he
  obtain ⟨g, hg, hgf⟩ := Option.map_eq_some_iff.mp he
  cases g with
  | unexplained F' s' need =>
      simp only [Goal.failure] at hgf
      cases hgf
      exact ⟨need, List.mem_of_head? hg⟩
  | _ => simp [Goal.failure] at hgf

/-- **A `KU` that nothing explains has a move**, at a leaf whose certificate is the one its
bookkeeping records, which places the `KU` (`KUPlaced`), from a supply that bounds the leaf, where
the leaf test leaves it open, the leaf stores no fact in a state (every one is a node's premise,
`mem_nodePremisePositions_of_mem_readCtx`), and every entry of the source table has a goal of
formulas and a node at the goal's slot in every case.  The move is in the search's last tier
(`explainMoves`): the solution of the premise position of the `KU`, or of the `In` it is needed
for, that the leaf places in a state (`positionMoves`, `solvePremise`), or, at a slot without a
rule, the origin of a logged `KU` or `K` (`solveAction`, by the rules or by an entry of the table:
`accept_solveAction_table`). -/
theorem acceptedMoves_ne_nil_of_unexplained {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {table : List (SourceEntry Sig)}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hb : l.next.Bounds l.ctx) (hcl : leafCloses registry l.ctx = false)
    (hst : ∀ F s, Constraint.factInState F s ∉ l.ctx)
    (htable : ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ e.recordsGoalStepB = true)
    (hD : GraphTable D table)
    (hcert : SolvedForm.certificate registry refs l = .ok { explanations := l.memo.explanations })
    (hf : SolvedForm.leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.unexplained (.KU t) s)))))
    (hp : KUPlaced l t s) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨need, hg⟩ := unexplained_mem_attackerGoals hcert hf
  have hmem : ∀ r ∈ explainKUMoves registry l.ctx (readCtx l.ctx) t s,
      r ∈ explainMoves registry D l.ctx l.memo := fun r hr => by
    unfold explainMoves
    exact List.mem_flatMap.mpr ⟨_, hg, hr⟩
  have hin : ∀ (c : Constraint Sig), c ∈ readCtx l.ctx → (readCtx l.ctx).contains c = true :=
    fun _ h => List.contains_iff_mem.mpr h
  -- a fact in a state is a node's premise, whose solution is accepted
  have hpos : ∀ F, Constraint.factInState F s ∈ readCtx l.ctx →
      ∃ k, (s, k, F) ∈ nodePremisePositions l.ctx ∧
        ∃ m, searchAccept registry refs D l.next l.ctx (.solvePremise s k) = some m := by
    intro F h
    obtain ⟨k, hk⟩ := mem_nodePremisePositions_of_mem_readCtx h (hst F s)
    exact ⟨k, hk, accept_solvePremise hD hb (headPosition_of_leafCloses hcl hk)⟩
  rcases hp with h | h | ⟨h, hr⟩ | ⟨h, hr⟩
  · obtain ⟨k, hk, m, hm⟩ := hpos _ h
    refine acceptedMoves_ne_nil_of_explainMoves (hmem _ ?_) hm
    simp only [explainKUMoves, hin _ h, ite_true]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (mem_positionMoves_of_mem hk)))
  · obtain ⟨k, hk, m, hm⟩ := hpos _ h
    refine acceptedMoves_ne_nil_of_explainMoves (hmem _ ?_) hm
    simp only [explainKUMoves, hin _ h, ite_true]
    exact List.mem_append_left _ (List.mem_append_right _ (mem_positionMoves_of_mem hk))
  · obtain ⟨m, hm⟩ := accept_solveAction_table (refs := refs) (D := D) (next := l.next) h hr
      htable hD
    refine acceptedMoves_ne_nil_of_explainMoves (hmem _ ?_) hm
    simp only [explainKUMoves, hr, hin _ h, ite_true]
    exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  · obtain ⟨m, hm⟩ := accept_solveAction_table (refs := refs) (D := D) (next := l.next) h hr
      htable hD
    refine acceptedMoves_ne_nil_of_explainMoves (hmem _ ?_) hm
    simp only [explainKUMoves, hr, hin _ h, ite_true]
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)

/-- **A `KD` that nothing explains has a move**, at a leaf whose certificate is the one its
bookkeeping records, which places the `KD` in a state at its slot, from a supply that bounds the
leaf, where the leaf test leaves it open and the leaf stores no fact in a state.  The move is in
the search's last tier (`explainMoves`): the solution of the premise position of the node whose
premise the `KD` is (`positionMoves`, `solvePremise`), by its chain. -/
theorem acceptedMoves_ne_nil_of_unexplainedKD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {table : List (SourceEntry Sig)}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hb : l.next.Bounds l.ctx) (hcl : leafCloses registry l.ctx = false)
    (hst : ∀ F s, Constraint.factInState F s ∉ l.ctx)
    (hcert : SolvedForm.certificate registry refs l = .ok { explanations := l.memo.explanations })
    (hf : SolvedForm.leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.unexplained (.KD t) s)))))
    (hp : Constraint.factInState (.KD t) s ∈ readCtx l.ctx) (hD : GraphTable D table) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨need, hg⟩ := unexplained_mem_attackerGoals hcert hf
  obtain ⟨k, hk⟩ := mem_nodePremisePositions_of_mem_readCtx hp (hst _ _)
  obtain ⟨m, hm⟩ := accept_solvePremise (refs := refs) (D := D) (next := l.next) hD hb
    (headPosition_of_leafCloses hcl hk)
  have hr : Reduction.solvePremise s k ∈ explainKDMoves l.ctx (readCtx l.ctx) t s need := by
    have hc : (readCtx l.ctx).contains (.factInState (.KD t) s) = true :=
      List.contains_iff_mem.mpr hp
    have hpm := List.mem_append_right (kdPositionMoves l.ctx t s) (mem_positionMoves_of_mem hk)
    unfold explainKDMoves
    simp only [hc, ite_true]
    cases need with
    | premise k' => exact List.mem_cons_of_mem _ hpm
    | _ => exact hpm
  refine acceptedMoves_ne_nil_of_explainMoves ?_ hm
  unfold explainMoves
  exact List.mem_flatMap.mpr ⟨_, hg, hr⟩

end Tamalean.Core.Refutation.Search
