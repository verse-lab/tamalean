import TamaleanCore.ReplayCert
import TamaleanCore.MatchDom
import TamaleanCore.ValuationsBridge

/-!
# Unification chasing: introducing fresh metas for unmatched parameters

The projection search only chases a premise whose metas are *all* determined by
the matched source (`premise.metas ⊆ src.metas`).  That blocks the standard
authentication chases: a rule's session-state premise carries parameters (keys,
session ids) that the observed action does not mention — e.g. `b2Send`'s
`Running(I,R,n)` leaves `psk`/`sid` of its premise `St_R_1(R,sid,I,psk,n)`
undetermined.

This module relaxes that to a **unification** step: chase *any* premise, by
substituting the determined metas (via the match bindings `σ`) and **renaming
the undetermined ones to fresh metas** — offset above every meta currently in
scope (the query `F` and the consequent `C`), so they cannot clash.  Those fresh
metas are new existential unknowns that further chasing constrains.

This file provides the query-construction (`chaseFactQuery`) and an untrusted
search that uses it, for review.  Wiring it into the verified
`checkActionCert`/soundness (which needs the fresh metas' trace values threaded
into the valuation) is the follow-up.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Fresh-meta substitution
-- ============================================================================

/-- Like `toSubst`, but unbound metas are *renamed* to a fresh meta (shifted by
`offset`) rather than left in place — so a premise's undetermined parameters
become fresh unknowns instead of clashing with the query's metas. -/
def Bindings.toSubstOffset (σ : Bindings Sig) (offset : Nat) :
    TermMetaId → Sig.GTermPattern :=
  fun id => (σ.lookup id).getD (.metaVar ⟨id.val + offset⟩)

/-- One past the largest meta value in a list (`0` if empty). -/
def metaCeil (ms : List TermMetaId) : Nat :=
  ms.foldr (fun m acc => max (m.val + 1) acc) 0

/-- An offset strictly above every meta in the fact query `F` and consequent
`C` — so renamed metas are globally fresh w.r.t. the current scope. -/
def freshOffset (F : GFactPattern Sig) (C : GActionPattern Sig) : Nat :=
  max (metaCeil F.metas) (metaCeil C.metas)

/-- The new fact query obtained by chasing premise `p` of a source matched to
fact query `F` with bindings `σ`: determined parameters substituted, the rest
renamed fresh. -/
def chaseFactQuery (C : GActionPattern Sig) (F : GFactPattern Sig)
    (σ : Bindings Sig) (p : GFactPattern Sig) : GFactPattern Sig :=
  p.subst (σ.toSubstOffset (freshOffset F C))

/-- The new fact query when chasing from an *action* source matched to query
`Q`. -/
def chaseFactQueryA (C : GActionPattern Sig) (Q : GActionPattern Sig)
    (σ : Bindings Sig) (p : GFactPattern Sig) : GFactPattern Sig :=
  p.subst (σ.toSubstOffset (max (metaCeil Q.metas) (metaCeil C.metas)))

-- ============================================================================
-- Untrusted unification search (chases any premise)
-- ============================================================================

/-- Emit check (unchanged from projection: an emitted action must be fully
determined by the matched source to equal `C`). -/
private def emitsCU (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (srcMetas : List TermMetaId) (C : GActionPattern Sig) : Bool :=
  lr.rule.actions.any fun a2 =>
    a2.metas.all (· ∈ srcMetas) && decide (a2.subst σ.toSubst = C)

mutual

partial def reachFactCertU (registry : GRuleRegistry Sig) (C : GActionPattern Sig) :
    Nat → GFactPattern Sig → Option (FactCert Sig)
  | fuel, F =>
    (registry.factSourcesIdx F).mapM fun (i, src, σ) =>
      reachFactSourceU registry C fuel i src σ

/-- Close one fact producer: emit `C`, or chase **any** premise (introducing
fresh metas for its undetermined parameters). -/
partial def reachFactSourceU (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) (i : Nat) (src : GFactPattern Sig) (σ : Bindings Sig) :
    Option (FactSource Sig) :=
  match registry.rules[i]? with
  | none => none
  | some lr =>
    if emitsCU lr σ src.metas C then
      some (.emit i src)
    else
      match fuel with
      | 0 => none
      | n + 1 =>
        lr.rule.premises.findSome? fun p =>
          (reachFactCertU registry C n (chaseFactQuery C src σ p)).map fun sub =>
            .chase i src p sub

end

/-- Trace an antecedent action to its emitters with unification chasing. -/
partial def GRuleRegistry.backwardCertU (registry : GRuleRegistry Sig)
    (C : GActionPattern Sig) (fuel : Nat) (Q : GActionPattern Sig) :
    Option (ActionCert Sig) :=
  (registry.actionSourcesIdx Q).mapM fun (i, src, σ) =>
    match registry.rules[i]? with
    | none => none
    | some lr =>
      if emitsCU lr σ src.metas C then
        some (.emit i src)
      else
        lr.rule.premises.findSome? fun p =>
          (reachFactCertU registry C fuel (chaseFactQueryA C src σ p)).map fun sub =>
            .chase i src p sub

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

/-- The valuation extending the property valuation `qv` with the producing
step's values `val` at the renamed fresh metas (`id + off ↦ val id`).  Below
`off` it is `qv`; at `off` and above it reads `val` shifted back down. -/
def freshVal (off : Nat) (qv val : Sig.TermValuation) : Sig.TermValuation :=
  fun m => if off ≤ m.val then val ⟨m.val - off⟩ else qv m

theorem freshVal_lt {off : Nat} {qv val : Sig.TermValuation} {id : TermMetaId}
    (h : id.val < off) : freshVal off qv val id = qv id := by
  simp only [freshVal]; rw [if_neg (by omega)]

theorem freshVal_offset {off : Nat} {qv val : Sig.TermValuation} (id : TermMetaId) :
    freshVal off qv val ⟨id.val + off⟩ = val id := by
  simp only [freshVal]
  rw [if_pos (Nat.le_add_left off id.val)]
  have : id.val + off - off = id.val := by omega
  rw [this]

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

end TamaleanCore
