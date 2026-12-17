module

public import Tamalean.Engine.Proof.Matching.Unify
import Tamalean.Metatheory.Proof.Matching.MatchDom
import Tamalean.Metatheory.Proof.Matching.ValuationsBridge

/-!
# Unification chasing: the proofs

The chase bridge: introducing fresh metas for unmatched parameters is sound.  The code they are
about is in `Unify.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Soundness ingredients for the unification chase
-- ============================================================================

/-- `metaCeil` strictly bounds the value of every meta in the list. -/
theorem metaCeil_gt {ms : List TermMetaId} {id : TermMetaId} (h : id ∈ ms) :
    id.val < metaCeil ms := by
  induction ms with
  | nil => simp at h
  | cons a as ih =>
    have he : metaCeil (a :: as) = max (a.val + 1) (metaCeil as) := rfl
    rw [he]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h') (Nat.le_max_right _ _)

theorem freshVal_lt {off : Nat} {qv val : Sig.TermValuation} {id : TermMetaId}
    (h : id.val < off) : freshVal off qv val id = qv id := by
  simp only [freshVal]; rw [ite_eq_right (by omega)]

theorem freshVal_offset {off : Nat} {qv val : Sig.TermValuation} (id : TermMetaId) :
    freshVal off qv val ⟨id.val + off⟩ = val id := by
  simp only [freshVal]
  rw [ite_eq_left (Nat.le_add_left off id.val)]
  have : id.val + off - off = id.val := by omega
  rw [this]

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature}

/-- A fact pattern whose metas all lie below `off` evaluates the same under the
extended valuation as under `qv` (the fresh metas it never mentions). -/
theorem GFactPattern.eval_freshVal {off : Nat} {qv val : Sig.TermValuation}
    {p : GFactPattern Sig} (h : metaCeil p.metas ≤ off) :
    p.eval (freshVal off qv val) = p.eval qv :=
  GFactPattern.eval_congr p fun _ hid => freshVal_lt (Nat.lt_of_lt_of_le (metaCeil_gt hid) h)

/-- Likewise for an action pattern. -/
theorem GActionPattern.eval_freshVal {off : Nat} {qv val : Sig.TermValuation}
    {p : GActionPattern Sig} (h : metaCeil p.metas ≤ off) :
    p.eval (freshVal off qv val) = p.eval qv :=
  GActionPattern.eval_congr p fun _ hid => freshVal_lt (Nat.lt_of_lt_of_le (metaCeil_gt hid) h)

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- **The chase bridge.**  Evaluating the chased premise (determined metas
substituted, the rest renamed fresh) under the extended valuation recovers the
producing step's actual premise value `p.eval val` — provided the bindings agree
with `val` on the *determined* metas (the matcher-soundness output). -/
theorem toSubstOffset_eval (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (p : GFactPattern Sig)
    (hagree : ∀ id ∈ p.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (p.subst (σ.toSubstOffset off)).eval (freshVal off qv val) = p.eval val := by
  rw [GFactPattern.eval_subst]
  refine GFactPattern.eval_congr p ?_
  intro id hid
  show (σ.toSubstOffset off id).eval (freshVal off qv val) = val id
  cases hl : σ.lookup id with
  | some t =>
    have h1 : σ.toSubstOffset off id = t := by simp [Bindings.toSubstOffset, hl]
    have h2 : σ.toSubst id = t := by simp [Bindings.toSubst, hl]
    rw [h1]
    exact (h2 ▸ hagree id hid (by simp [hl])).symm
  | none =>
    have h1 : σ.toSubstOffset off id = .metaVar ⟨id.val + off⟩ := by
      simp [Bindings.toSubstOffset, hl]
    rw [h1, GTermPattern.eval_metaVar]
    exact freshVal_offset id

end Tamalean.Metatheory
