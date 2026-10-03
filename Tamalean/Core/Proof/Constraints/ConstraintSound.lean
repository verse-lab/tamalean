import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Core.Normalized.ConstraintLanguageSound
import Tamalean.Core.Proof.Matching.UnifySound

/-!
# The ceilings of a refutation context: the proofs

That every slot and every term meta of a context lies below its ceilings (`slot_lt_ctxSlotCeil`,
`le_ctxTermCeil_of_mem`).  The code they are about is in `Constraint.lean`.
-/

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

end Tamalean.Core.Refutation.Checker
