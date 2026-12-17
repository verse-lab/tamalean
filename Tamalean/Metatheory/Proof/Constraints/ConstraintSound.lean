module

public import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import Tamalean.Metatheory.Proof.Matching.UnifySound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
public import Mathlib.Data.Finset.Basic

/-!
# The ceilings of a refutation context, and the supply of new names: the proofs

That every slot and every term meta of a context lies below its ceilings (`slot_lt_ctxSlotCeil`,
`le_ctxTermCeil_of_mem`), and the invariant the checker keeps of a context and its supply: **the
supply bounds the context** (`Supply.Bounds`), every slot and metavariable of the context is
below it.  The ceilings of a context bound it (`Supply.ofCtx_bounds`), and a case that adds
constraints keeps the invariant (`Supply.Bounds.case`).  Where the supply is the ceilings of the
context, the supply of such a case is the ceilings of the case (`Supply.ofCtx_append`): a
reduction then takes the new names it would take from the context's ceilings.

The code they are about is in `Constraint.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A case that adds constraints is bounded by its supply**, when the context is by its own:
the supply is raised above the names of what the case adds, and their normal forms name no
others. -/
theorem Supply.Bounds.case {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    (T : GTheory Sig) (new : Ctx Sig) : (next.case T new ctx).1.Bounds (next.case T new ctx).2 := by
  refine ⟨?_, ?_⟩
  · show ctxTermCeil (new.map (Constraint.toNormal T) ++ ctx) ≤ max next.term (ctxTermCeil new)
    rw [ctxTermCeil_append]
    exact Nat.max_le.mpr ⟨Nat.le_trans (ctxTermCeil_map_toNormal_le T new) (Nat.le_max_right _ _),
      Nat.le_trans hnext.1 (Nat.le_max_left _ _)⟩
  · show ctxSlotCeil (new.map (Constraint.toNormal T) ++ ctx) ≤ max next.slot (ctxSlotCeil new)
    rw [ctxSlotCeil_append, ctxSlotCeil_map_toNormal]
    exact Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.le_trans hnext.2 (Nat.le_max_left _ _)⟩

/-- **From the ceilings of a context, the supply of a case that adds constraints is the ceilings
of the case.**  So as long as no name has left a context, the new names a reduction takes from
the supply are those it would take from the context's ceilings. -/
theorem Supply.ofCtx_append (new ctx : Ctx Sig) :
    Supply.ofCtx (new ++ ctx) = (Supply.ofCtx ctx).over new := by
  simp only [Supply.ofCtx, Supply.over, ctxTermCeil_append, ctxSlotCeil_append]
  rw [Nat.max_comm (ctxTermCeil new), Nat.max_comm (ctxSlotCeil new)]

end Tamalean.Engine.Refutation.Checker
