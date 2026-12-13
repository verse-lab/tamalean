module

public import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Core.Normalized.ConstraintLanguageSound
import Tamalean.Core.Proof.Matching.UnifySound
import Tamalean.Core.Normalized.ConstraintNormalSound
public import Mathlib.Data.Finset.Basic

/-!
# The ceilings of a refutation context, and the supply of new names: the proofs

That every slot and every term meta of a context lies below its ceilings (`slot_lt_ctxSlotCeil`,
`le_ctxTermCeil_of_mem`), and the invariant the checker keeps of a context and its supply: **the
supply bounds the context** (`Supply.Bounds`), every slot and metavariable of the context is
below it.  The ceilings of a context bound it (`Supply.ofCtx_bounds`), and a case that adds
constraints keeps the invariant (`Supply.Bounds.case`).  A case has the constraints it adds and
those of its context, and no others: a sort condition it does not add again is one of the
context's, or one it adds before (`mem_dropKnownSorts_append`).  Where the supply is the ceilings of the
context, the supply of such a case is the ceilings of the case (`Supply.ofCtx_append`): a
reduction then takes the new names it would take from the context's ceilings.

The code they are about is in `Constraint.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

theorem foldr_max_gt {l : List Nat} {v : Nat} (h : v ∈ l) :
    v < l.foldr (fun v acc => max (v + 1) acc) 0 := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h') (Nat.le_max_right _ _)

theorem slot_lt_ctxSlotCeil {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {s : TimeMetaId} (hs : s ∈ c.timeMetas) : s.val < ctxSlotCeil ctx :=
  foldr_max_gt
    (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)

theorem le_ctxTermCeil_of_mem {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {id : TermMetaId} (hid : id ∈ c.termMetas) : id.val < ctxTermCeil ctx :=
  metaCeil_gt (List.mem_flatMap.mpr ⟨c, hc, hid⟩)

/-! ## The ceilings of two contexts together -/

theorem foldr_max_append (l₁ l₂ : List Nat) :
    (l₁ ++ l₂).foldr (fun v acc => max (v + 1) acc) 0 =
      max (l₁.foldr (fun v acc => max (v + 1) acc) 0)
        (l₂.foldr (fun v acc => max (v + 1) acc) 0) := by
  induction l₁ with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.max_assoc]

/-- The slot ceiling of two contexts together is the larger of the two. -/
theorem ctxSlotCeil_append (new ctx : Ctx Sig) :
    ctxSlotCeil (new ++ ctx) = max (ctxSlotCeil new) (ctxSlotCeil ctx) := by
  simp only [ctxSlotCeil, List.flatMap_append, foldr_max_append]

/-- The term ceiling of two contexts together is the larger of the two. -/
theorem ctxTermCeil_append (new ctx : Ctx Sig) :
    ctxTermCeil (new ++ ctx) = max (ctxTermCeil new) (ctxTermCeil ctx) := by
  simp only [ctxTermCeil, List.flatMap_append]
  generalize new.flatMap Constraint.termMetas = xs
  generalize ctx.flatMap Constraint.termMetas = ys
  induction xs with
  | nil => simp [metaCeil]
  | cons a as ih =>
      simp only [metaCeil, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih, Nat.max_assoc]

/-! ## The supply bounds its context -/

/-- The ceilings of a context bound it. -/
theorem Supply.ofCtx_bounds (ctx : Ctx Sig) : (Supply.ofCtx ctx).Bounds ctx :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- A metavariable of a context is below a supply that bounds it. -/
theorem Supply.Bounds.term_lt {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {c : Constraint Sig} (hc : c ∈ ctx) {m : TermMetaId} (hm : m ∈ c.termMetas) :
    m.val < next.term :=
  Nat.lt_of_lt_of_le (le_ctxTermCeil_of_mem hc hm) hnext.1

/-- A slot of a context is below a supply that bounds it. -/
theorem Supply.Bounds.slot_lt {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {c : Constraint Sig} (hc : c ∈ ctx) {s : TimeMetaId} (hs : s ∈ c.timeMetas) :
    s.val < next.slot :=
  Nat.lt_of_lt_of_le (slot_lt_ctxSlotCeil hc hs) hnext.2

/-- A supply raised above more names is at least the supply. -/
theorem Supply.le_over (next : Supply) (new : Ctx Sig) :
    next.term ≤ (next.over new).term ∧ next.slot ≤ (next.over new).slot :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

/-- **The constraints in normal form have the slots of the constraints.** -/
theorem ctxSlotCeil_map_toNormal (T : GTheory Sig) (new : Ctx Sig) :
    ctxSlotCeil (new.map (Constraint.toNormal T)) = ctxSlotCeil new := by
  simp only [ctxSlotCeil, List.flatMap_map, Constraint.timeMetas_toNormal]

/-- **The constraints in normal form name no metavariable above the constraints' ceiling.** -/
theorem ctxTermCeil_map_toNormal_le (T : GTheory Sig) (new : Ctx Sig) :
    ctxTermCeil (new.map (Constraint.toNormal T)) ≤ ctxTermCeil new := by
  have key : ∀ ms : List TermMetaId, (∀ m ∈ ms, m.val < ctxTermCeil new) →
      metaCeil ms ≤ ctxTermCeil new := by
    intro ms h
    induction ms with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
        show max (a.val + 1) (metaCeil as) ≤ _
        exact Nat.max_le.mpr ⟨h a (List.mem_cons_self ..),
          ih fun m hm => h m (List.mem_cons_of_mem _ hm)⟩
  refine key _ fun m hm => ?_
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact le_ctxTermCeil_of_mem hc₀ (Constraint.mem_termMetas_toNormal T hm)

/-! ## The sort conditions a case drops -/

/-- A sort condition in normal form is a sort condition, and nothing else becomes one. -/
@[simp] theorem Constraint.isSort_toNormal (T : GTheory Sig) (c : Constraint Sig) :
    (c.toNormal T).isSort = c.isSort := by
  unfold Constraint.toNormal
  split
  · rfl
  · split <;> rfl

@[simp] theorem Constraint.isSort_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isSort = false := rfl
@[simp] theorem Constraint.isSort_solved (φ : NNFFormula Sig) :
    (Constraint.solved φ).isSort = false := rfl
@[simp] theorem Constraint.isSort_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isSort = false := rfl
@[simp] theorem Constraint.isSort_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge (Sig := Sig) s k t l).isSort = false := rfl
@[simp] theorem Constraint.isSort_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain (Sig := Sig) s k t l).isSort = false := rfl
@[simp] theorem Constraint.isSort_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isSort = false := rfl
@[simp] theorem Constraint.isSort_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isSort = false := rfl
@[simp] theorem Constraint.isSort_last (s : TimeMetaId) :
    (Constraint.last (Sig := Sig) s).isSort = false := rfl
@[simp] theorem Constraint.isSort_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c).isSort = true := rfl
@[simp] theorem Constraint.isSort_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isSort = false := rfl
@[simp] theorem Constraint.isSort_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isSort = false := rfl
@[simp] theorem Constraint.isSort_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx (Sig := Sig) s t).isSort = false := rfl
@[simp] theorem Constraint.isSort_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx (Sig := Sig) s t).isSort = false := by
  unfold Constraint.eqIdx; split <;> rfl
@[simp] theorem Constraint.isSort_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx (Sig := Sig) s t).isSort = false := by
  unfold Constraint.neIdx; split <;> rfl

/-- **For a sort condition, `sortIn` is membership.** -/
theorem sortIn_iff {ctx : Ctx Sig} {c : Constraint Sig} (h : c.isSort = true) :
    sortIn ctx c = true ↔ c ∈ ctx := by
  cases c with
  | termCondition e =>
    simp only [sortIn, List.any_eq_true]
    constructor
    · rintro ⟨d, hd, hde⟩
      cases d <;> simp at hde
      subst hde
      exact hd
    · intro hc
      exact ⟨_, hc, by simp⟩
  | _ => simp [Constraint.isSort] at h

@[simp] theorem dropKnownSorts_nil (ctx : Ctx Sig) : dropKnownSorts ctx [] = [] := rfl

/-- A constraint that is not a sort condition is kept, in front. -/
@[simp] theorem dropKnownSorts_cons_of_not_isSort {ctx : Ctx Sig} {c : Constraint Sig}
    (h : c.isSort = false) (new : Ctx Sig) :
    dropKnownSorts ctx (c :: new) = c :: dropKnownSorts ctx new := by
  simp [dropKnownSorts, h]

/-- **Constraints without sort conditions are kept as they are.** -/
theorem dropKnownSorts_of_forall {ctx new : Ctx Sig} (h : ∀ c ∈ new, c.isSort = false) :
    dropKnownSorts ctx new = new := by
  induction new generalizing ctx with
  | nil => rfl
  | cons c new ih =>
    rw [dropKnownSorts_cons_of_not_isSort (h c (List.mem_cons_self ..)),
      ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The constraints kept are among the given ones, in order. -/
theorem dropKnownSorts_sublist (ctx new : Ctx Sig) : (dropKnownSorts ctx new).Sublist new := by
  induction new generalizing ctx with
  | nil => exact List.Sublist.slnil
  | cons c new ih =>
    unfold dropKnownSorts
    split
    · split
      · exact (ih ctx).cons c
      · exact (ih (c :: ctx)).cons_cons c
    · exact (ih ctx).cons_cons c

theorem mem_of_mem_dropKnownSorts {ctx new : Ctx Sig} {x : Constraint Sig}
    (h : x ∈ dropKnownSorts ctx new) : x ∈ new :=
  (dropKnownSorts_sublist ctx new).subset h

/-- **A constraint dropped is in the context**: each of the given constraints is kept, or is in
the context, so the case has all of them. -/
theorem mem_dropKnownSorts_or {ctx new : Ctx Sig} {x : Constraint Sig} (h : x ∈ new) :
    x ∈ dropKnownSorts ctx new ∨ x ∈ ctx := by
  induction new generalizing ctx with
  | nil => simp at h
  | cons c new ih =>
    unfold dropKnownSorts
    rcases List.mem_cons.mp h with rfl | h
    · split
      · split
        · exact .inr ((sortIn_iff ‹_›).mp ‹_›)
        · exact .inl (List.mem_cons_self ..)
      · exact .inl (List.mem_cons_self ..)
    · split
      · split
        · exact ih h
        · rcases ih (ctx := c :: ctx) h with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl (List.mem_cons_self ..)
            · exact .inr h
      · exact (ih h).imp (List.mem_cons_of_mem _) id

/-- **A constraint other than a sort condition is kept.** -/
theorem mem_dropKnownSorts_of_not_isSort {ctx new : Ctx Sig} {x : Constraint Sig} (h : x ∈ new)
    (hs : x.isSort = false) : x ∈ dropKnownSorts ctx new := by
  induction new generalizing ctx with
  | nil => simp at h
  | cons c new ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rw [dropKnownSorts_cons_of_not_isSort hs]
      exact List.mem_cons_self ..
    · unfold dropKnownSorts
      split
      · split
        · exact ih h
        · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_of_mem _ (ih h)

/-- **A fold that passes over sort conditions folds the constraints kept as the given ones.** -/
theorem foldl_dropKnownSorts {α : Type} (f : α → Constraint Sig → α)
    (hf : ∀ a c, c.isSort = true → f a c = a) (ctx new : Ctx Sig) (a : α) :
    (dropKnownSorts ctx new).foldl f a = new.foldl f a := by
  induction new generalizing ctx a with
  | nil => rfl
  | cons c new ih =>
    unfold dropKnownSorts
    split
    · rename_i hc
      split
      · rw [List.foldl_cons, hf a c hc, ih]
      · rw [List.foldl_cons, List.foldl_cons, ih]
    · rw [List.foldl_cons, List.foldl_cons, ih]

/-- **A case has what it adds and its context, and nothing else**: dropping the sort conditions
the context has already changes no constraint the case holds. -/
theorem mem_dropKnownSorts_append {ctx new : Ctx Sig} {x : Constraint Sig} :
    x ∈ dropKnownSorts ctx new ++ ctx ↔ x ∈ new ++ ctx := by
  simp only [List.mem_append]
  constructor
  · exact fun h => h.imp_left mem_of_mem_dropKnownSorts
  · rintro (h | h)
    · exact mem_dropKnownSorts_or h
    · exact .inr h

/-- The slot ceiling of fewer constraints is at most the ceiling. -/
theorem ctxSlotCeil_le_of_subset {a b : Ctx Sig} (h : ∀ c ∈ a, c ∈ b) :
    ctxSlotCeil a ≤ ctxSlotCeil b := by
  have key : ∀ vs : List Nat, (∀ v ∈ vs, v < ctxSlotCeil b) →
      vs.foldr (fun v acc => max (v + 1) acc) 0 ≤ ctxSlotCeil b := by
    intro vs hv
    induction vs with
    | nil => exact Nat.zero_le _
    | cons v vs ih =>
      exact Nat.max_le.mpr ⟨hv v (List.mem_cons_self ..),
        ih fun w hw => hv w (List.mem_cons_of_mem _ hw)⟩
  refine key _ fun v hv => ?_
  obtain ⟨c, hc, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  exact slot_lt_ctxSlotCeil (h c hc) hs

/-- The term ceiling of fewer constraints is at most the ceiling. -/
theorem ctxTermCeil_le_of_subset {a b : Ctx Sig} (h : ∀ c ∈ a, c ∈ b) :
    ctxTermCeil a ≤ ctxTermCeil b := by
  have key : ∀ ms : List TermMetaId, (∀ m ∈ ms, m.val < ctxTermCeil b) →
      metaCeil ms ≤ ctxTermCeil b := by
    intro ms hm
    induction ms with
    | nil => exact Nat.zero_le _
    | cons m ms ih =>
      show max (m.val + 1) (metaCeil ms) ≤ _
      exact Nat.max_le.mpr ⟨hm m (List.mem_cons_self ..),
        ih fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')⟩
  refine key _ fun m hm => ?_
  obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
  exact le_ctxTermCeil_of_mem (h c hc) hm

/-- **A case that adds constraints is bounded by its supply**, when the context is by its own:
the supply is raised above the names of what the case adds, as given; their normal forms name no
others, and the sort conditions the case drops take none away from the supply. -/
theorem Supply.Bounds.case {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    (T : GTheory Sig) (new : Ctx Sig) : (next.case T new ctx).1.Bounds (next.case T new ctx).2 := by
  have hsub : ∀ c ∈ dropKnownSorts ctx (new.map (Constraint.toNormal T)),
      c ∈ new.map (Constraint.toNormal T) := fun _ => mem_of_mem_dropKnownSorts
  refine ⟨?_, ?_⟩
  · show ctxTermCeil (dropKnownSorts ctx (new.map (Constraint.toNormal T)) ++ ctx) ≤
      max next.term (ctxTermCeil new)
    rw [ctxTermCeil_append]
    exact Nat.max_le.mpr ⟨Nat.le_trans (ctxTermCeil_le_of_subset hsub)
      (Nat.le_trans (ctxTermCeil_map_toNormal_le T new) (Nat.le_max_right _ _)),
      Nat.le_trans hnext.1 (Nat.le_max_left _ _)⟩
  · show ctxSlotCeil (dropKnownSorts ctx (new.map (Constraint.toNormal T)) ++ ctx) ≤
      max next.slot (ctxSlotCeil new)
    rw [ctxSlotCeil_append]
    exact Nat.max_le.mpr ⟨Nat.le_trans (ctxSlotCeil_le_of_subset hsub)
      (by rw [ctxSlotCeil_map_toNormal]; exact Nat.le_max_right _ _),
      Nat.le_trans hnext.2 (Nat.le_max_left _ _)⟩

/-- **From the ceilings of a context, the supply of a case that adds constraints is the ceilings
of the case.**  So as long as no name has left a context, the new names a reduction takes from
the supply are those it would take from the context's ceilings. -/
theorem Supply.ofCtx_append (new ctx : Ctx Sig) :
    Supply.ofCtx (new ++ ctx) = (Supply.ofCtx ctx).over new := by
  simp only [Supply.ofCtx, Supply.over, ctxTermCeil_append, ctxSlotCeil_append]
  rw [Nat.max_comm (ctxTermCeil new), Nat.max_comm (ctxSlotCeil new)]

end Tamalean.Core.Refutation.Checker

