import TamaleanCore.Normalized.ConstraintLanguage
import TamaleanCore.Proof.Matching.Unify

/-!
# The ceilings of a refutation context

The first slot and the first term meta a context leaves unused (`ctxSlotCeil`,
`ctxTermCeil`), from which reductions take fresh ones.  The constraints themselves, and what
they mean on a trace, are in `ConstraintLanguage.lean`.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

def ctxSlotCeil (ctx : Ctx Sig) : Nat :=
  (ctx.flatMap (fun c => c.timeMetas.map TimeMetaId.val)).foldr
    (fun v acc => max (v + 1) acc) 0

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

def ctxTermCeil (ctx : Ctx Sig) : Nat :=
  metaCeil (ctx.flatMap Constraint.termMetas)

theorem le_ctxTermCeil_of_mem {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {id : TermMetaId} (hid : id ∈ c.termMetas) : id.val < ctxTermCeil ctx :=
  metaCeil_gt (List.mem_flatMap.mpr ⟨c, hc, hid⟩)

end TamaleanCore.Refutation.Checker
