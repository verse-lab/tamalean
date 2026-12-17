module

public import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Metatheory.Normalized.FormulaInstSound
public import Tamalean.Metatheory.Normalized.TraceFormula

/-!
# Guarded formulas cannot see `KU` actions or silent steps: the proofs

That a guarded formula's value depends only on a trace's labels without `KU` actions (Tamarin's
Lemma 19, `TraceFormula.evalT_congr_kuFreeLabels`), which the bridge to non-redundant traces rests
on, and that `bridgeableB` decides the side condition.  The code they are about is in
`GuardedInvariance.lean`.

The proof is an induction over the negation normal form, with the free time points at
corresponding visible positions of the two traces.  A guarded quantifier needs only the visible
positions: off them, a universal's guard is false and an existential's cannot hold.  For a guard
by actions and equalities this is Tamarin's `remainingUnguarded` read semantically
(`remainingUnguarded_sound`): an action marks a visible position, a time point bound further out
is at one by the induction, and a time point equal to a visible one is visible.

The lemmas about guards are stated for any predicate on positions that a formula's actions mark
(`NNFFormula.Marks`): the visible positions, marked by every action but `KU`, are one; the
positions of a prefix of a trace, marked by every action of the prefix, are another, which
Tamarin's induction reads (`Prefixes.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The labels a bridgeable formula reads -/

/-- The labels of a trace once its `KU` actions and then its silent steps are dropped: the labels
that are not `KU` actions, in order.  A redundancy elimination keeps them. -/
def GDetailedTrace.kuFreeLabels (dt : GDetailedTrace Sig) : List (ActionLabel Sig) :=
  (dt.map fun st => st.label.filter fun a => a.isKU = false).filter (· ≠ 0)

/-! ## Positions in order: ranks in a filtered list -/

namespace GuardedInvariance
open Tamalean.Engine.GuardedInvariance

variable {α : Type _} (p : α → Bool)

@[simp] theorem rank_zero (l : List α) : rank p l 0 = 0 := by simp [rank]

theorem rank_cons_succ (a : α) (l : List α) (k : Nat) :
    rank p (a :: l) (k + 1) = (if p a then 1 else 0) + rank p l k := by
  simp only [rank, List.take_succ_cons, List.filter_cons]
  split <;> simp [Nat.add_comm]

/-- The element at a position that satisfies `p` sits in `l.filter p` at its rank. -/
theorem getElem?_filter_rank : ∀ {l : List α} {k : Nat} (hk : k < l.length), p l[k] = true →
    (l.filter p)[rank p l k]? = some l[k]
  | a :: l, 0, _, hp => by simp_all
  | a :: l, k + 1, hk, hp => by
      have ih := getElem?_filter_rank (l := l) (k := k) (by simpa using hk) (by simpa using hp)
      rw [rank_cons_succ]
      by_cases ha : p a = true
      · simp only [List.filter_cons, ha, ↓reduceIte, Nat.add_comm 1]
        simpa using ih
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        simpa using ih

/-- Ranks grow strictly past a position that satisfies `p`. -/
theorem rank_lt_rank : ∀ {l : List α} {k₁ k₂ : Nat} (hk : k₁ < l.length), k₁ < k₂ →
    p l[k₁] = true → rank p l k₁ < rank p l k₂
  | _ :: _, _, 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | a :: l, 0, k₂ + 1, _, _, hp => by
      simp only [List.getElem_cons_zero] at hp
      rw [rank_cons_succ, rank_zero]
      simp only [hp, ↓reduceIte]
      omega
  | a :: l, k₁ + 1, k₂ + 1, hk, hlt, hp => by
      rw [rank_cons_succ, rank_cons_succ]
      have := rank_lt_rank (l := l) (k₁ := k₁) (k₂ := k₂) (by simpa using hk) (by omega)
        (by simpa using hp)
      omega

/-- Between two positions that satisfy `p`, the order is the order of their ranks. -/
theorem lt_iff_rank_lt {l : List α} {k₁ k₂ : Nat} (hk₁ : k₁ < l.length) (hk₂ : k₂ < l.length)
    (hp₁ : p l[k₁] = true) (hp₂ : p l[k₂] = true) : k₁ < k₂ ↔ rank p l k₁ < rank p l k₂ := by
  refine ⟨fun h => rank_lt_rank p hk₁ h hp₁, fun h => ?_⟩
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact hlt
  · subst heq; omega
  · have := rank_lt_rank p hk₂ hgt hp₂; omega

/-- Every entry of `l.filter p` is the element at some position of `l`, of that rank. -/
theorem exists_rank_eq : ∀ {l : List α} {m : Nat}, m < (l.filter p).length →
    ∃ k, ∃ hk : k < l.length, p l[k] = true ∧ rank p l k = m
  | [], m, h => by simp at h
  | a :: l, m, h => by
      by_cases ha : p a = true
      · cases m with
        | zero => exact ⟨0, by simp, by simpa using ha, by simp⟩
        | succ m =>
          have h' : m < (l.filter p).length := by
            simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons] at h; omega
          obtain ⟨k, hk, hpk, hr⟩ := exists_rank_eq h'
          refine ⟨k + 1, by simp; omega, by simpa using hpk, ?_⟩
          rw [rank_cons_succ]; simp only [ha, ↓reduceIte]; omega
      · have h' : m < (l.filter p).length := by
          simpa [List.filter_cons, ha] using h
        obtain ⟨k, hk, hpk, hr⟩ := exists_rank_eq h'
        refine ⟨k + 1, by simp; omega, by simpa using hpk, ?_⟩
        rw [rank_cons_succ]; simp [ha, hr]

end GuardedInvariance

open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance

/-! ## Tamarin's `remainingUnguarded` is sound -/

/-- **What `remainingUnguarded` guards has the property the guard's atoms give**: when every
variable of `S` outside `ug` has `V`, the two sides of each equality have `V` together, and
their variables are in `S`, then so does every variable of `S` that the equalities, read in
order, leave guarded.  For the time points of a guard, `V` is visibility: a time point equal to a
visible one is visible. -/
theorem remainingUnguarded_sound {α : Type} [BEq α] [LawfulBEq α] (V S : α → Prop) :
    ∀ (eqs : List (List α × List α)) (ug : List α),
      (∀ e ∈ eqs, (∀ x ∈ e.1, S x) ∧ ∀ x ∈ e.2, S x) →
      (∀ e ∈ eqs, (∀ x ∈ e.1, V x) ↔ ∀ x ∈ e.2, V x) →
      (∀ x, S x → x ∉ ug → V x) →
      ∀ x, S x → x ∉ remainingUnguarded ug eqs → V x
  | [], _, _, _, h => h
  | (s, t) :: eqs, ug, hS, hV, h => by
      have hS₀ := hS (s, t) List.mem_cons_self
      have hV₀ := hV (s, t) List.mem_cons_self
      -- a side with no unguarded variable has `V` at every variable
      have cov : ∀ vs : List α, (∀ y ∈ vs, S y) → vs.any ug.contains = false →
          ∀ y ∈ vs, V y := by
        intro vs hvs hc y hy
        refine h y (hvs y hy) fun hyu => ?_
        have := List.any_eq_false.mp hc y hy
        simp [hyu] at this
      refine remainingUnguarded_sound V S eqs _ (fun e he => hS e (List.mem_cons_of_mem _ he))
        (fun e he => hV e (List.mem_cons_of_mem _ he)) ?_
      intro x hx hxu
      split at hxu
      · rename_i hc
        by_cases hxt : x ∈ t
        · exact hV₀.mp (cov s hS₀.1 (by simpa using hc)) x hxt
        · exact h x hx fun hm => hxu (List.mem_filter.mpr ⟨hm, by simpa using hxt⟩)
      · split at hxu
        · rename_i hc
          by_cases hxs : x ∈ s
          · exact hV₀.mpr (cov t hS₀.2 (by simpa using hc)) x hxs
          · exact h x hx fun hm => hxu (List.mem_filter.mpr ⟨hm, by simpa using hxs⟩)
        · exact h x hx hxu

/-! ## Positions a guarded formula can see -/

/-- A step's label once its `KU` actions are dropped: what a bridgeable formula reads there. -/
def GStep.kuFreeLabel (st : GStep Sig) : ActionLabel Sig :=
  st.label.filter fun a => a.isKU = false

theorem GDetailedTrace.kuFreeLabels_eq (dt : GDetailedTrace Sig) :
    dt.kuFreeLabels = (dt.map GStep.kuFreeLabel).filter (· ≠ 0) := rfl

/-- The step at `k` has an action that is not `KU`: `k` is one of the positions a guarded time
quantifier can range over. -/
def GDetailedTrace.Visible (dt : GDetailedTrace Sig) (k : Nat) : Prop :=
  ∃ hk : k < dt.length, dt[k].kuFreeLabel ≠ 0

/-- The rank of position `k` among the visible positions of `dt`. -/
def GDetailedTrace.visibleRank (dt : GDetailedTrace Sig) (k : Nat) : Nat :=
  rank (fun l : ActionLabel Sig => decide (l ≠ 0)) (dt.map GStep.kuFreeLabel) k

/-- Position `k` of `dt` and position `k'` of `dt'` are both visible and of the same rank among
the visible positions: when `dt` and `dt'` have the same `kuFreeLabels`, they carry the same
entry. -/
def GDetailedTrace.Corresponding (dt dt' : GDetailedTrace Sig) (k k' : Nat) : Prop :=
  ∃ (hk : k < dt.length) (hk' : k' < dt'.length), dt[k].kuFreeLabel ≠ 0 ∧
    dt'[k'].kuFreeLabel ≠ 0 ∧ dt.visibleRank k = dt'.visibleRank k'

namespace GDetailedTrace

variable {dt dt' : GDetailedTrace Sig}

theorem Corresponding.symm {k k' : Nat} (h : dt.Corresponding dt' k k') :
    dt'.Corresponding dt k' k :=
  let ⟨hk, hk', h₁, h₂, hr⟩ := h
  ⟨hk', hk, h₂, h₁, hr.symm⟩

theorem Corresponding.visible {k k' : Nat} (h : dt.Corresponding dt' k k') : dt.Visible k :=
  let ⟨hk, _, h₁, _, _⟩ := h
  ⟨hk, h₁⟩

/-- The entry of `kuFreeLabels` a visible position carries. -/
theorem getElem?_kuFreeLabels_visibleRank {k : Nat} (hk : k < dt.length)
    (hv : dt[k].kuFreeLabel ≠ 0) :
    dt.kuFreeLabels[dt.visibleRank k]? = some dt[k].kuFreeLabel := by
  rw [kuFreeLabels_eq, visibleRank]
  have := getElem?_filter_rank (fun l : ActionLabel Sig => decide (l ≠ 0))
    (l := dt.map GStep.kuFreeLabel) (k := k) (by simpa using hk) (by simpa using hv)
  simpa using this

/-- **A visible position of one trace has a counterpart in every trace with the same
`kuFreeLabels`.** -/
theorem exists_corresponding (h : dt.kuFreeLabels = dt'.kuFreeLabels) {k : Nat}
    (hv : dt.Visible k) : ∃ k', dt.Corresponding dt' k k' := by
  obtain ⟨hk, hne⟩ := hv
  have hget := getElem?_kuFreeLabels_visibleRank hk hne
  have hlt : dt.visibleRank k < ((dt'.map GStep.kuFreeLabel).filter (· ≠ 0)).length := by
    rw [← kuFreeLabels_eq, ← h]
    exact (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨k', hk', hp, hr⟩ := exists_rank_eq (fun l : ActionLabel Sig => decide (l ≠ 0)) hlt
  refine ⟨k', hk, by simpa using hk', hne, by simpa using hp, ?_⟩
  exact hr.symm

theorem exists_corresponding_left (h : dt.kuFreeLabels = dt'.kuFreeLabels) {k' : Nat}
    (hv : dt'.Visible k') : ∃ k, dt.Corresponding dt' k k' :=
  let ⟨k, hk⟩ := exists_corresponding h.symm hv
  ⟨k, hk.symm⟩

/-- Corresponding positions carry the same label, once `KU` actions are dropped. -/
theorem Corresponding.kuFreeLabel_eq (h : dt.kuFreeLabels = dt'.kuFreeLabels) {k k' : Nat}
    (hc : dt.Corresponding dt' k k') :
    ∃ (hk : k < dt.length) (hk' : k' < dt'.length), dt[k].kuFreeLabel = dt'[k'].kuFreeLabel := by
  obtain ⟨hk, hk', h₁, h₂, hr⟩ := hc
  refine ⟨hk, hk', ?_⟩
  have e₁ := getElem?_kuFreeLabels_visibleRank hk h₁
  have e₂ := getElem?_kuFreeLabels_visibleRank hk' h₂
  rw [h, hr, e₂] at e₁
  exact (Option.some.inj e₁).symm

/-- Corresponding positions have the same actions other than `KU`. -/
theorem Corresponding.actionAtIdx_iff (h : dt.kuFreeLabels = dt'.kuFreeLabels) {k k' : Nat}
    (hc : dt.Corresponding dt' k k') {a : GAction Sig} (ha : a.isKU = false) :
    dt.actionAtIdx a k ↔ dt'.actionAtIdx a k' := by
  obtain ⟨hk, hk', heq⟩ := hc.kuFreeLabel_eq h
  have key : ∀ st : GStep Sig, a ∈ st.label ↔ a ∈ st.kuFreeLabel := fun st => by
    simp [GStep.kuFreeLabel, Multiset.mem_filter, ha]
  constructor
  · rintro ⟨_, hm⟩
    exact ⟨hk', (key _).mpr (heq ▸ (key _).mp hm)⟩
  · rintro ⟨_, hm⟩
    exact ⟨hk, (key _).mpr (heq.symm ▸ (key _).mp hm)⟩

/-- Corresponding positions are in the same order. -/
theorem Corresponding.lt_iff {k₁ k₁' k₂ k₂' : Nat} (h₁ : dt.Corresponding dt' k₁ k₁')
    (h₂ : dt.Corresponding dt' k₂ k₂') : k₁ < k₂ ↔ k₁' < k₂' := by
  obtain ⟨hk₁, hk₁', v₁, v₁', r₁⟩ := h₁
  obtain ⟨hk₂, hk₂', v₂, v₂', r₂⟩ := h₂
  have e := lt_iff_rank_lt (fun l : ActionLabel Sig => decide (l ≠ 0))
    (l := dt.map GStep.kuFreeLabel) (k₁ := k₁) (k₂ := k₂) (by simpa using hk₁)
    (by simpa using hk₂) (by simpa using v₁) (by simpa using v₂)
  have e' := lt_iff_rank_lt (fun l : ActionLabel Sig => decide (l ≠ 0))
    (l := dt'.map GStep.kuFreeLabel) (k₁ := k₁') (k₂ := k₂') (by simpa using hk₁')
    (by simpa using hk₂') (by simpa using v₁') (by simpa using v₂')
  rw [e, e']
  simp only [visibleRank] at r₁ r₂
  rw [r₁, r₂]

/-- Corresponding positions are equal together. -/
theorem Corresponding.eq_iff {k₁ k₁' k₂ k₂' : Nat} (h₁ : dt.Corresponding dt' k₁ k₁')
    (h₂ : dt.Corresponding dt' k₂ k₂') : k₁ = k₂ ↔ k₁' = k₂' := by
  have a := h₁.lt_iff h₂
  have b := h₂.lt_iff h₁
  constructor
  · intro he
    rcases Nat.lt_trichotomy k₁' k₂' with hlt | heq | hgt
    · exact absurd (a.mpr hlt) (by omega)
    · exact heq
    · exact absurd (b.mpr hgt) (by omega)
  · intro he
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact absurd (a.mp hlt) (by omega)
    · exact heq
    · exact absurd (b.mp hgt) (by omega)

/-- A position with an action other than `KU` is visible. -/
theorem visible_of_actionAtIdx {a : GAction Sig} {k : Nat} (ha : a.isKU = false)
    (h : dt.actionAtIdx a k) : dt.Visible k := by
  obtain ⟨hk, hm⟩ := h
  refine ⟨hk, fun h0 => ?_⟩
  have : a ∈ dt[k].kuFreeLabel := by simp [GStep.kuFreeLabel, Multiset.mem_filter, ha, hm]
  rw [h0] at this
  exact Multiset.notMem_zero a this

end GDetailedTrace

/-! ## Formulas without `KU` atoms -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance

/-- An evaluated action pattern is a `KU` action exactly when the pattern is one. -/
@[simp] theorem GActionPattern.evalT_isKU (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : (A.evalT T tv).isKU = A.isKU := by
  rw [GActionPattern.evalT, T.normAction_eq]
  cases A <;> rfl

theorem TraceFormula.kuFree_toNNF {φ : TraceFormula Sig} (h : φ.mentionsKU = false) :
    ∀ b, (φ.toNNF b).kuFree = true := by
  induction φ with
  | tt | ff => intro b; cases b <;> rfl
  | action A i => intro b; simpa [TraceFormula.toNNF, NNFFormula.kuFree, mentionsKU] using h
  | tLt _ _ | tEq _ _ | mEq _ _ => intro b; rfl
  | neg φ ih => intro b; simpa [TraceFormula.toNNF] using ih h (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      simp only [mentionsKU, Bool.or_eq_false_iff] at h
      intro b; cases b <;> simp [TraceFormula.toNNF, NNFFormula.kuFree, iha h.1, ihc h.2]
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b; cases b <;> simp [TraceFormula.toNNF, NNFFormula.kuFree, ih h]

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance

namespace NNFFormula

variable {T : GTheory Sig} {dt : GDetailedTrace Sig}

/-! ### Guards, over a predicate on positions

A guarded quantifier ranges only over the positions its guard marks.  The lemmas below hold for
every predicate `V` on positions that the actions passing a test `ok` mark (`Marks`), of a formula
whose actions all pass it (`actionsOk`).  Two instances read them: the visible positions, marked
by every action but `KU` (Lemma 19, below), and the positions of a prefix of a trace, marked by
every action of the prefix (Tamarin's induction, `Prefixes.lean`). -/

/-- **Every action that passes `ok` marks a position `V`**, on the trace `dt`. -/
def Marks (T : GTheory Sig) (dt : GDetailedTrace Sig) (V : Nat → Prop)
    (ok : GActionPattern Sig → Bool) : Prop :=
  ∀ (A : GActionPattern Sig) (tv : Sig.TermValuation) (k : Nat), ok A = true →
    dt.actionAtIdx (A.evalT T tv) k → V k

/-- **The actions but `KU` mark the visible positions.** -/
theorem visible_marks : Marks T dt dt.Visible (fun A => !A.isKU) := fun A tv _ hA h =>
  GDetailedTrace.visible_of_actionAtIdx (by simpa using hA) h

/-- No `KU` action atom is every action atom's pattern passing the test `!isKU`. -/
theorem kuFree_eq_actionsOk : ∀ ψ : NNFFormula Sig, ψ.kuFree = ψ.actionsOk (fun A => !A.isKU)
  | .tt | .ff | .atom _ (.action _ _) | .atom _ (.tLt _ _) | .atom _ (.tEq _ _)
  | .atom _ (.mEq _ _) => rfl
  | .and a b | .or a b => by simp only [kuFree, actionsOk, kuFree_eq_actionsOk a,
      kuFree_eq_actionsOk b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [kuFree, actionsOk, kuFree_eq_actionsOk b]

variable {V : Nat → Prop} {ok : GActionPattern Sig → Bool}

/-- **A positive guard is marked**: when `ψ` holds, its guard `A @ i` marks `i`. -/
theorem marked_of_posGuard (hM : Marks T dt V ok) {i : TimeMetaId} :
    ∀ (ψ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation},
      ψ.actionsOk ok = true → ψ.posGuard i = true → ψ.evalT T dt tv iv → V (iv i)
  | .atom true (.action A j), tv, iv, hK, hG, h => by
      simp only [posGuard, beq_iff_eq] at hG
      subst hG
      exact hM A tv _ (by simpa [actionsOk] using hK) h
  | .and a b, tv, iv, hK, hG, h => by
      simp only [actionsOk, Bool.and_eq_true] at hK
      simp only [posGuard, Bool.or_eq_true] at hG
      rcases hG with hG | hG
      · exact marked_of_posGuard hM a hK.1 hG h.1
      · exact marked_of_posGuard hM b hK.2 hG h.2
  | .exM _ _ body, tv, iv, hK, hG, h => by
      obtain ⟨_, _, h⟩ := h
      exact marked_of_posGuard hM body hK hG h
  | .exT j body, tv, iv, hK, hG, h => by
      simp only [posGuard, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG
      obtain ⟨k, h⟩ := h
      have := marked_of_posGuard hM body hK hG.2 h
      simpa [TimeValuation.set, Ne.symm hG.1] using this
  | .tt, _, _, _, hG, _ | .ff, _, _, _, hG, _ | .atom false _, _, _, _, hG, _
  | .atom true (.tLt _ _), _, _, _, hG, _ | .atom true (.tEq _ _), _, _, _, hG, _
  | .atom true (.mEq _ _), _, _, _, hG, _ | .or _ _, _, _, _, hG, _
  | .allM _ _ _, _, _, _, hG, _ | .allT _ _, _, _, _, hG, _ => by simp [posGuard] at hG

/-- **A negative guard off the marked positions makes the formula true**: `∀ #i. ¬ A @ i ∨ …`
holds at every `i` that is not marked. -/
theorem evalT_of_negGuard (hM : Marks T dt V ok) {i : TimeMetaId} :
    ∀ (ψ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation},
      ψ.actionsOk ok = true → ψ.negGuard i = true → ¬ V (iv i) → ψ.evalT T dt tv iv
  | .atom false (.action A j), tv, iv, hK, hG, hv => by
      simp only [negGuard, beq_iff_eq] at hG
      subst hG
      exact fun h => hv (hM A tv _ (by simpa [actionsOk] using hK) h)
  | .or a b, tv, iv, hK, hG, hv => by
      simp only [actionsOk, Bool.and_eq_true] at hK
      simp only [negGuard, Bool.or_eq_true] at hG
      rcases hG with hG | hG
      · exact .inl (evalT_of_negGuard hM a hK.1 hG hv)
      · exact .inr (evalT_of_negGuard hM b hK.2 hG hv)
  | .allM _ _ body, tv, iv, hK, hG, hv => fun _ _ => evalT_of_negGuard hM body hK hG hv
  | .allT j body, tv, iv, hK, hG, hv => by
      simp only [negGuard, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG
      intro k
      exact evalT_of_negGuard hM body hK hG.2
        (by simpa [TimeValuation.set, Ne.symm hG.1] using hv)
  | .tt, _, _, _, hG, _ | .ff, _, _, _, hG, _ | .atom true _, _, _, _, hG, _
  | .atom false (.tLt _ _), _, _, _, hG, _ | .atom false (.tEq _ _), _, _, _, hG, _
  | .atom false (.mEq _ _), _, _, _, hG, _ | .and _ _, _, _, _, hG, _
  | .exM _ _ _, _, _, _, hG, _ | .exT _ _, _, _, _, hG, _ => by simp [negGuard] at hG

/-! ### Tamarin's guards: actions, then equalities -/

/-- When `φ` is false, the atoms its negative guard negates hold: its actions mark positions,
and the two sides of each of its equalities are marked together. -/
theorem negGuard_of_not_evalT (hM : Marks T dt V ok) {tv : Sig.TermValuation}
    {iv : TimeValuation} :
    ∀ (φ : NNFFormula Sig), φ.actionsOk ok = true → ¬ φ.evalT T dt tv iv →
      (∀ j ∈ φ.negGuardActs, V (iv j)) ∧
        ∀ e ∈ φ.negGuardEqs, (∀ x ∈ e.1, V (iv x)) ↔ ∀ x ∈ e.2, V (iv x)
  | .atom false (.action A j), hK, h => by
      refine ⟨fun j' hj' => ?_, fun e he => by simp [negGuardEqs] at he⟩
      simp only [negGuardActs, List.mem_singleton] at hj'
      subst hj'
      simp only [NNFFormula.evalT, FormulaAtom.evalT, not_not] at h
      exact hM A tv _ (by simpa [actionsOk] using hK) h
  | .atom false (.tEq a b), _, h => by
      refine ⟨fun j hj => by simp [negGuardActs] at hj, fun e he => ?_⟩
      simp only [negGuardEqs, List.mem_singleton] at he
      subst he
      simp only [NNFFormula.evalT, FormulaAtom.evalT, not_not] at h
      simp [h]
  | .or a b, hK, h => by
      simp only [actionsOk, Bool.and_eq_true] at hK
      simp only [NNFFormula.evalT, not_or] at h
      obtain ⟨ha₁, ha₂⟩ := negGuard_of_not_evalT hM a hK.1 h.1
      obtain ⟨hb₁, hb₂⟩ := negGuard_of_not_evalT hM b hK.2 h.2
      refine ⟨fun j hj => ?_, fun e he => ?_⟩
      · simp only [negGuardActs, List.mem_append] at hj
        exact hj.elim (ha₁ j) (hb₁ j)
      · simp only [negGuardEqs, List.mem_append] at he
        exact he.elim (ha₂ e) (hb₂ e)
  | .tt, _, _ | .ff, _, _ | .atom true _, _, _ | .atom false (.tLt _ _), _, _
  | .atom false (.mEq _ _), _, _ | .and _ _, _, _ | .allM _ _ _, _, _ | .exM _ _ _, _, _
  | .allT _ _, _, _ | .exT _ _, _, _ =>
      ⟨fun _ hj => by simp [negGuardActs] at hj, fun _ he => by simp [negGuardEqs] at he⟩

/-- When `φ` holds, the atoms of its positive guard hold. -/
theorem posGuard_of_evalT (hM : Marks T dt V ok) {tv : Sig.TermValuation} {iv : TimeValuation} :
    ∀ (φ : NNFFormula Sig), φ.actionsOk ok = true → φ.evalT T dt tv iv →
      (∀ j ∈ φ.posGuardActs, V (iv j)) ∧
        ∀ e ∈ φ.posGuardEqs, (∀ x ∈ e.1, V (iv x)) ↔ ∀ x ∈ e.2, V (iv x)
  | .atom true (.action A j), hK, h => by
      refine ⟨fun j' hj' => ?_, fun e he => by simp [posGuardEqs] at he⟩
      simp only [posGuardActs, List.mem_singleton] at hj'
      subst hj'
      exact hM A tv _ (by simpa [actionsOk] using hK) h
  | .atom true (.tEq a b), _, h => by
      refine ⟨fun j hj => by simp [posGuardActs] at hj, fun e he => ?_⟩
      simp only [posGuardEqs, List.mem_singleton] at he
      subst he
      simp only [NNFFormula.evalT, FormulaAtom.evalT] at h
      simp [h]
  | .and a b, hK, h => by
      simp only [actionsOk, Bool.and_eq_true] at hK
      obtain ⟨ha₁, ha₂⟩ := posGuard_of_evalT hM a hK.1 h.1
      obtain ⟨hb₁, hb₂⟩ := posGuard_of_evalT hM b hK.2 h.2
      refine ⟨fun j hj => ?_, fun e he => ?_⟩
      · simp only [posGuardActs, List.mem_append] at hj
        exact hj.elim (ha₁ j) (hb₁ j)
      · simp only [posGuardEqs, List.mem_append] at he
        exact he.elim (ha₂ e) (hb₂ e)
  | .tt, _, _ | .ff, _, _ | .atom false _, _, _ | .atom true (.tLt _ _), _, _
  | .atom true (.mEq _ _), _, _ | .or _ _, _, _ | .allM _ _ _, _, _ | .exM _ _ _, _, _
  | .allT _ _, _, _ | .exT _ _, _, _ =>
      ⟨fun _ hj => by simp [posGuardActs] at hj, fun _ he => by simp [posGuardEqs] at he⟩

/-- The time points of a guard's equalities are free in the formula. -/
theorem negGuardEqs_free : ∀ (φ : NNFFormula Sig), ∀ e ∈ φ.negGuardEqs,
    (∀ x ∈ e.1, x ∈ φ.freeTimeMetas) ∧ ∀ x ∈ e.2, x ∈ φ.freeTimeMetas
  | .atom false (.tEq a b), e, he => by
      simp only [negGuardEqs, List.mem_singleton] at he
      subst he
      simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .or a b, e, he => by
      simp only [negGuardEqs, List.mem_append] at he
      rcases he with he | he
      · have := negGuardEqs_free a e he
        exact ⟨fun x hx => by simp [freeTimeMetas, this.1 x hx],
          fun x hx => by simp [freeTimeMetas, this.2 x hx]⟩
      · have := negGuardEqs_free b e he
        exact ⟨fun x hx => by simp [freeTimeMetas, this.1 x hx],
          fun x hx => by simp [freeTimeMetas, this.2 x hx]⟩
  | .tt, _, he | .ff, _, he | .atom true _, _, he | .atom false (.action _ _), _, he
  | .atom false (.tLt _ _), _, he | .atom false (.mEq _ _), _, he | .and _ _, _, he
  | .allM _ _ _, _, he | .exM _ _ _, _, he | .allT _ _, _, he | .exT _ _, _, he => by
      simp [negGuardEqs] at he

theorem posGuardEqs_free : ∀ (φ : NNFFormula Sig), ∀ e ∈ φ.posGuardEqs,
    (∀ x ∈ e.1, x ∈ φ.freeTimeMetas) ∧ ∀ x ∈ e.2, x ∈ φ.freeTimeMetas
  | .atom true (.tEq a b), e, he => by
      simp only [posGuardEqs, List.mem_singleton] at he
      subst he
      simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .and a b, e, he => by
      simp only [posGuardEqs, List.mem_append] at he
      rcases he with he | he
      · have := posGuardEqs_free a e he
        exact ⟨fun x hx => by simp [freeTimeMetas, this.1 x hx],
          fun x hx => by simp [freeTimeMetas, this.2 x hx]⟩
      · have := posGuardEqs_free b e he
        exact ⟨fun x hx => by simp [freeTimeMetas, this.1 x hx],
          fun x hx => by simp [freeTimeMetas, this.2 x hx]⟩
  | .tt, _, he | .ff, _, he | .atom false _, _, he | .atom true (.action _ _), _, he
  | .atom true (.tLt _ _), _, he | .atom true (.mEq _ _), _, he | .or _ _, _, he
  | .allM _ _ _, _, he | .exM _ _ _, _, he | .allT _ _, _, he | .exT _ _, _, he => by
      simp [posGuardEqs] at he

/-- What a guard leaves guarded is marked, Tamarin's way: when the guard's actions mark
positions, the two sides of each of its equalities are marked together, and every time point
outside `ug` that the formula mentions is marked, so is every time point of `ug` the guard
guards (`remainingUnguarded_sound`). -/
private theorem marked_of_unguarded {φ : NNFFormula Sig} {iv : TimeValuation}
    {ug acts : List TimeMetaId} {eqs : List (List TimeMetaId × List TimeMetaId)} {i : TimeMetaId}
    (hacts : ∀ j ∈ acts, V (iv j))
    (heqs : ∀ e ∈ eqs, (∀ x ∈ e.1, V (iv x)) ↔ ∀ x ∈ e.2, V (iv x))
    (hfreeEqs : ∀ e ∈ eqs, (∀ x ∈ e.1, x ∈ φ.freeTimeMetas) ∧ ∀ x ∈ e.2, x ∈ φ.freeTimeMetas)
    (hfree : ∀ x ∈ φ.freeTimeMetas, x ∉ ug → V (iv x)) (hi : i ∈ ug)
    (hG : (!(remainingUnguarded (ug.filter (!acts.contains ·)) eqs).contains i) = true) :
    V (iv i) := by
  refine remainingUnguarded_sound (fun x => V (iv x))
    (fun x => x ∈ ug ∨ x ∈ φ.freeTimeMetas) eqs (ug.filter (!acts.contains ·))
    (fun e he => ⟨fun x hx => .inr ((hfreeEqs e he).1 x hx),
      fun x hx => .inr ((hfreeEqs e he).2 x hx)⟩) heqs ?_ i (.inl hi) (by simpa using hG)
  intro x hx hxu
  by_cases ha : x ∈ acts
  · exact hacts x ha
  · rcases hx with hx | hx
    · exact absurd (List.mem_filter.mpr ⟨hx, by simpa using ha⟩) hxu
    · exact hfree x hx fun hm => hxu (List.mem_filter.mpr ⟨hm, by simpa using ha⟩)

/-- **A universal block's guard, off the marked positions**: when the guard of the matrix `φ`
leaves `i` guarded (`negUnguarded`), every time point `φ` mentions outside `ug` is marked and `i`
is not, `φ` holds, through the negation of one of its guard's atoms. -/
theorem evalT_of_negUnguarded (hM : Marks T dt V ok) {i : TimeMetaId} {ug : List TimeMetaId}
    (φ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation}
    (hK : φ.actionsOk ok = true) (hG : (!(φ.negUnguarded ug).contains i) = true) (hi : i ∈ ug)
    (hfree : ∀ x ∈ φ.freeTimeMetas, x ∉ ug → V (iv x))
    (hv : ¬ V (iv i)) : φ.evalT T dt tv iv := by
  refine Classical.byContradiction fun h => hv ?_
  obtain ⟨hacts, heqs⟩ := negGuard_of_not_evalT hM φ hK h
  exact marked_of_unguarded hacts heqs (negGuardEqs_free φ) hfree hi hG

/-- **An existential block's guard marks a position**: when `φ` holds, the guard of the matrix
`φ` leaves `i` guarded, and every time point `φ` mentions outside `ug` is marked, so is `i`. -/
theorem marked_of_posUnguarded (hM : Marks T dt V ok) {i : TimeMetaId} {ug : List TimeMetaId}
    (φ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation}
    (hK : φ.actionsOk ok = true) (hG : (!(φ.posUnguarded ug).contains i) = true) (hi : i ∈ ug)
    (hfree : ∀ x ∈ φ.freeTimeMetas, x ∉ ug → V (iv x))
    (h : φ.evalT T dt tv iv) : V (iv i) := by
  obtain ⟨hacts, heqs⟩ := posGuard_of_evalT hM φ hK h
  exact marked_of_unguarded hacts heqs (posGuardEqs_free φ) hfree hi hG

/-- **A guarded universal block, off the marked positions**: below `∀ #i`, with `ug` the
block's time points bound so far, `i` among them, the block's guard makes the formula true at
every valuation where `i` is not marked and every free time point outside `ug` is. -/
theorem evalT_of_negBlockGuards (hM : Marks T dt V ok) {i : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) {ug : List TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation},
      φ.actionsOk ok = true → φ.negBlockGuards i ug = true → i ∈ ug →
      (∀ x ∈ φ.freeTimeMetas, x ∉ ug → V (iv x)) → ¬ V (iv i) →
      φ.evalT T dt tv iv
  | .allT j body, ug, tv, iv, hK, hG, hi, hfree, hv => by
      simp only [negBlockGuards, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG
      intro k
      refine evalT_of_negBlockGuards hM body hK hG.2 (List.mem_append_left _ hi)
        (fun x hx hxu => ?_) (by simpa [TimeValuation.set, Ne.symm hG.1] using hv)
      have hxj : x ≠ j := fun e => hxu (List.mem_append_right _ (by simp [e]))
      simpa [TimeValuation.set, hxj] using
        hfree x (by simp [freeTimeMetas, hx, hxj]) fun hm => hxu (List.mem_append_left _ hm)
  | .allM _ _ body, ug, tv, iv, hK, hG, hi, hfree, hv => fun _ _ =>
      evalT_of_negBlockGuards hM body hK hG hi hfree hv
  | .tt, _, _, _, hK, hG, hi, hfree, hv | .ff, _, _, _, hK, hG, hi, hfree, hv
  | .atom _ _, _, _, _, hK, hG, hi, hfree, hv | .and _ _, _, _, _, hK, hG, hi, hfree, hv
  | .or _ _, _, _, _, hK, hG, hi, hfree, hv | .exM _ _ _, _, _, _, hK, hG, hi, hfree, hv
  | .exT _ _, _, _, _, hK, hG, hi, hfree, hv => evalT_of_negUnguarded hM _ hK hG hi hfree hv

/-- **A guarded existential block marks a position**: below `∃ #i`, with `ug` the block's time
points bound so far, `i` among them, `i` is marked wherever the formula holds and every free
time point outside `ug` is marked. -/
theorem marked_of_posBlockGuards (hM : Marks T dt V ok) {i : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) {ug : List TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation},
      φ.actionsOk ok = true → φ.posBlockGuards i ug = true → i ∈ ug →
      (∀ x ∈ φ.freeTimeMetas, x ∉ ug → V (iv x)) → φ.evalT T dt tv iv → V (iv i)
  | .exT j body, ug, tv, iv, hK, hG, hi, hfree, h => by
      simp only [posBlockGuards, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG
      obtain ⟨k, hk⟩ := h
      have := marked_of_posBlockGuards hM body hK hG.2 (List.mem_append_left _ hi)
        (fun x hx hxu => by
          have hxj : x ≠ j := fun e => hxu (List.mem_append_right _ (by simp [e]))
          simpa [TimeValuation.set, hxj] using
            hfree x (by simp [freeTimeMetas, hx, hxj]) fun hm => hxu (List.mem_append_left _ hm))
        hk
      simpa [TimeValuation.set, Ne.symm hG.1] using this
  | .exM _ _ body, ug, tv, iv, hK, hG, hi, hfree, h => by
      obtain ⟨_, _, h⟩ := h
      exact marked_of_posBlockGuards hM body hK hG hi hfree h
  | .tt, _, _, _, hK, hG, hi, hfree, h | .ff, _, _, _, hK, hG, hi, hfree, h
  | .atom _ _, _, _, _, hK, hG, hi, hfree, h | .and _ _, _, _, _, hK, hG, hi, hfree, h
  | .or _ _, _, _, _, hK, hG, hi, hfree, h | .allM _ _ _, _, _, _, hK, hG, hi, hfree, h
  | .allT _ _, _, _, _, hK, hG, hi, hfree, h => marked_of_posUnguarded hM _ hK hG hi hfree h

/-- **Off the marked positions, the body of a guarded universal holds**, when the free time
points of `∀ #i. body` are marked: by the action at `i` (`negGuard`), or by its block's guard
(`negBlockGuards`). -/
theorem evalT_of_allT_unmarked (hM : Marks T dt V ok) {i : TimeMetaId}
    {blockA : List TimeMetaId} {body : NNFFormula Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} {k : Nat} (hK : body.actionsOk ok = true)
    (hG : body.negGuard i = true ∨ body.negBlockGuards i (blockA ++ [i]) = true)
    (hfree : ∀ x ∈ (NNFFormula.allT i body).freeTimeMetas, V (iv x))
    (hv : ¬ V k) : body.evalT T dt tv (iv.set i k) := by
  have hvi : ¬ V ((iv.set i k) i) := by simpa [TimeValuation.set] using hv
  rcases hG with hG | hG
  · exact evalT_of_negGuard hM body hK hG hvi
  · refine evalT_of_negBlockGuards hM body hK hG (by simp) (fun x hx hxu => ?_) hvi
    have hxi : x ≠ i := fun e => hxu (by simp [e])
    simpa [TimeValuation.set, hxi] using hfree x (by simp [freeTimeMetas, hx, hxi])

/-- **The witness of a guarded existential is marked**, when the free time points of
`∃ #i. body` are: by the action at `i` (`posGuard`), or by its block's guard
(`posBlockGuards`). -/
theorem marked_of_exT_guarded (hM : Marks T dt V ok) {i : TimeMetaId}
    {blockE : List TimeMetaId} {body : NNFFormula Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} {k : Nat} (hK : body.actionsOk ok = true)
    (hG : body.posGuard i = true ∨ body.posBlockGuards i (blockE ++ [i]) = true)
    (hfree : ∀ x ∈ (NNFFormula.exT i body).freeTimeMetas, V (iv x))
    (h : body.evalT T dt tv (iv.set i k)) : V k := by
  rcases hG with hG | hG
  · simpa [TimeValuation.set] using marked_of_posGuard hM body hK hG h
  · have := marked_of_posBlockGuards hM body hK hG (by simp) (fun x hx hxu => by
      have hxi : x ≠ i := fun e => hxu (by simp [e])
      simpa [TimeValuation.set, hxi] using hfree x (by simp [freeTimeMetas, hx, hxi])) h
    simpa [TimeValuation.set] using this

/-! ### The visible positions -/

/-- **Off the visible positions, the body of a guarded universal holds**, when the free time
points of `∀ #i. body` are visible (`evalT_of_allT_unmarked`). -/
theorem evalT_of_allT_guarded {i : TimeMetaId} {blockA : List TimeMetaId} {body : NNFFormula Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {k : Nat} (hK : body.kuFree = true)
    (hG : body.negGuard i = true ∨ body.negBlockGuards i (blockA ++ [i]) = true)
    (hfree : ∀ x ∈ (NNFFormula.allT i body).freeTimeMetas, dt.Visible (iv x))
    (hv : ¬ dt.Visible k) : body.evalT T dt tv (iv.set i k) :=
  evalT_of_allT_unmarked visible_marks (by rwa [← kuFree_eq_actionsOk]) hG hfree hv

/-- **The witness of a guarded existential is visible**, when the free time points of
`∃ #i. body` are (`marked_of_exT_guarded`). -/
theorem visible_of_exT_guarded {i : TimeMetaId} {blockE : List TimeMetaId} {body : NNFFormula Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {k : Nat} (hK : body.kuFree = true)
    (hG : body.posGuard i = true ∨ body.posBlockGuards i (blockE ++ [i]) = true)
    (hfree : ∀ x ∈ (NNFFormula.exT i body).freeTimeMetas, dt.Visible (iv x))
    (h : body.evalT T dt tv (iv.set i k)) : dt.Visible k :=
  marked_of_exT_guarded visible_marks (by rwa [← kuFree_eq_actionsOk]) hG hfree h

/-- Valuations that correspond at every free time variable still do once a bound variable is
set to corresponding positions. -/
theorem corresponding_set {dt' : GDetailedTrace Sig} {vars : List TimeMetaId} {i : TimeMetaId}
    {iv iv' : TimeValuation} {k k' : Nat}
    (hC : ∀ j ∈ vars.filter (· ≠ i), dt.Corresponding dt' (iv j) (iv' j))
    (hk : dt.Corresponding dt' k k') :
    ∀ j ∈ vars, dt.Corresponding dt' ((iv.set i k) j) ((iv'.set i k') j) := by
  intro j hj
  by_cases hji : j = i
  · simpa [TimeValuation.set, hji] using hk
  · simpa [TimeValuation.set, hji] using hC j (List.mem_filter.mpr ⟨hj, by simpa using hji⟩)

/-- **Tamarin's Lemma 19, for formulas in negation normal form.**  A formula without `KU`
atoms whose time quantifiers are guarded reads a trace only through its `kuFreeLabels`: on two
traces with the same `kuFreeLabels`, it has the same value under valuations whose free time
variables are at corresponding positions.  The formula may continue a block of quantifiers
(`timeGuardedIn`): the free time points are at corresponding positions all the same. -/
theorem evalT_congr_kuFreeLabels {dt' : GDetailedTrace Sig}
    (h : dt.kuFreeLabels = dt'.kuFreeLabels) :
    ∀ (ψ : NNFFormula Sig) {blockA blockE : List TimeMetaId} {tv : Sig.TermValuation}
      {iv iv' : TimeValuation},
      ψ.kuFree = true → ψ.timeGuardedIn blockA blockE = true →
      (∀ j ∈ ψ.freeTimeMetas, dt.Corresponding dt' (iv j) (iv' j)) →
      (ψ.evalT T dt tv iv ↔ ψ.evalT T dt' tv iv') := by
  intro ψ
  induction ψ with
  | tt | ff => intros; exact Iff.rfl
  | atom b a =>
      intro _ _ tv iv iv' hK _ hC
      cases a with
      | action A j =>
          have hc := hC j (by simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
          have hA : (A.evalT T tv).isKU = false := by simpa [kuFree] using hK
          have e := hc.actionAtIdx_iff h hA
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
      | tLt i j =>
          have e := (hC i (by simp [freeTimeMetas, FormulaAtom.toTrace,
            TraceFormula.timeMetas])).lt_iff
            (hC j (by simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]))
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
      | tEq i j =>
          have e := (hC i (by simp [freeTimeMetas, FormulaAtom.toTrace,
            TraceFormula.timeMetas])).eq_iff
            (hC j (by simp [freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]))
          cases b <;> simp only [NNFFormula.evalT, FormulaAtom.evalT, e]
      | mEq _ _ => cases b <;> exact Iff.rfl
  | and a c iha ihc | or a c iha ihc =>
      intro _ _ tv iv iv' hK hG hC
      simp only [kuFree, timeGuardedIn, Bool.and_eq_true] at hK hG
      have ea := iha (tv := tv) hK.1 hG.1 fun j hj => hC j (by simp [freeTimeMetas, hj])
      have ec := ihc (tv := tv) hK.2 hG.2 fun j hj => hC j (by simp [freeTimeMetas, hj])
      simp only [NNFFormula.evalT, ea, ec]
  | allM s x body ih | exM s x body ih =>
      intro _ _ tv iv iv' hK hG hC
      simp only [kuFree, timeGuardedIn] at hK hG
      simp only [NNFFormula.evalT]
      first
        | exact forall_congr' fun t => imp_congr_right fun _ => ih hK hG hC
        | exact exists_congr fun t => and_congr_right fun _ => ih hK hG hC
  | allT i body ih =>
      intro _ _ tv iv iv' hK hG hC
      simp only [kuFree] at hK
      simp only [timeGuardedIn, Bool.and_eq_true, Bool.or_eq_true] at hG
      -- the free time points of `∀ #i. body` are visible on both traces
      have hv₁ := fun x hx => (hC x hx).visible
      have hv₂ := fun x hx => (hC x hx).symm.visible
      simp only [freeTimeMetas] at hC
      simp only [NNFFormula.evalT]
      constructor
      · intro hall k'
        by_cases hv : dt'.Visible k'
        · obtain ⟨k, hk⟩ := GDetailedTrace.exists_corresponding_left h hv
          exact (ih hK hG.2 (corresponding_set hC hk)).mp (hall k)
        · exact evalT_of_allT_guarded hK hG.1 hv₂ hv
      · intro hall k
        by_cases hv : dt.Visible k
        · obtain ⟨k', hk⟩ := GDetailedTrace.exists_corresponding h hv
          exact (ih hK hG.2 (corresponding_set hC hk)).mpr (hall k')
        · exact evalT_of_allT_guarded hK hG.1 hv₁ hv
  | exT i body ih =>
      intro _ _ tv iv iv' hK hG hC
      simp only [kuFree] at hK
      simp only [timeGuardedIn, Bool.and_eq_true, Bool.or_eq_true] at hG
      have hv₁ := fun x hx => (hC x hx).visible
      have hv₂ := fun x hx => (hC x hx).symm.visible
      simp only [freeTimeMetas] at hC
      simp only [NNFFormula.evalT]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨k', hc⟩ :=
          GDetailedTrace.exists_corresponding h (visible_of_exT_guarded hK hG.1 hv₁ hk)
        exact ⟨k', (ih hK hG.2 (corresponding_set hC hc)).mp hk⟩
      · rintro ⟨k', hk'⟩
        obtain ⟨k, hc⟩ :=
          GDetailedTrace.exists_corresponding_left h (visible_of_exT_guarded hK hG.1 hv₂ hk')
        exact ⟨k, (ih hK hG.2 (corresponding_set hC hc)).mpr hk'⟩

end NNFFormula

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
open Tamalean.Metatheory.GuardedInvariance Tamalean.Engine.GuardedInvariance

/-- **Tamarin's Lemma 19** (CSF'12, extended version, Lemma 19): a bridgeable formula has the
same value on any two traces with the same labels once `KU` actions and silent steps are
dropped, whatever the valuations. -/
theorem TraceFormula.evalT_congr_kuFreeLabels {φ : TraceFormula Sig}
    (hb : φ.bridgeableB = true) {T : GTheory Sig} {dt dt' : GDetailedTrace Sig}
    (h : dt.kuFreeLabels = dt'.kuFreeLabels) (tv : Sig.TermValuation) (iv iv' : TimeValuation) :
    φ.evalT T dt tv iv ↔ φ.evalT T dt' tv iv' := by
  simp only [bridgeableB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
  obtain ⟨⟨hK, hG⟩, hC⟩ := hb
  have h₁ := φ.toNNF_evalT T true dt tv iv
  have h₂ := φ.toNNF_evalT T true dt' tv iv'
  simp only [↓reduceIte] at h₁ h₂
  rw [← h₁, ← h₂]
  refine NNFFormula.evalT_congr_kuFreeLabels h _ (kuFree_toNNF hK true) hG fun j hj => ?_
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hC
  simp [hC.2] at hj

/-! ## Negation keeps a formula bridgeable -/

namespace TraceFormula

/-- A positive guard of a formula is a negative guard of its negation. -/
theorem posGuard_toNNF_not (i : TimeMetaId) :
    ∀ (φ : TraceFormula Sig) (b : Bool), (φ.toNNF b).posGuard i = (φ.toNNF !b).negGuard i := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; cases b <;> rfl
  | neg φ ih => intro b; simpa [toNNF] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b; cases b <;> simp [toNNF, NNFFormula.posGuard, NNFFormula.negGuard, iha, ihc]
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b; cases b <;> simp [toNNF, NNFFormula.posGuard, NNFFormula.negGuard, ih]

/-- The actions of a positive guard are those of the negation's negative guard. -/
theorem posGuardActs_toNNF_not :
    ∀ (φ : TraceFormula Sig) (b : Bool),
      (φ.toNNF b).posGuardActs = (φ.toNNF !b).negGuardActs := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; cases b <;> rfl
  | neg φ ih => intro b; simpa [toNNF] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp [toNNF, NNFFormula.posGuardActs, NNFFormula.negGuardActs, iha, ihc]
  | allM _ _ _ _ | exM _ _ _ _ | allT _ _ _ | exT _ _ _ => intro b; cases b <;> rfl

/-- The equalities of a positive guard are those of the negation's negative guard. -/
theorem posGuardEqs_toNNF_not :
    ∀ (φ : TraceFormula Sig) (b : Bool),
      (φ.toNNF b).posGuardEqs = (φ.toNNF !b).negGuardEqs := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; cases b <;> rfl
  | neg φ ih => intro b; simpa [toNNF] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp [toNNF, NNFFormula.posGuardEqs, NNFFormula.negGuardEqs, iha, ihc]
  | allM _ _ _ _ | exM _ _ _ _ | allT _ _ _ | exT _ _ _ => intro b; cases b <;> rfl

/-- What a positive guard leaves unguarded, its negation's negative guard does. -/
theorem posUnguarded_toNNF_not (φ : TraceFormula Sig) (b : Bool) (ug : List TimeMetaId) :
    (φ.toNNF b).posUnguarded ug = (φ.toNNF !b).negUnguarded ug := by
  simp only [NNFFormula.posUnguarded, NNFFormula.negUnguarded, posGuardActs_toNNF_not,
    posGuardEqs_toNNF_not]

/-- An existential block of a formula guards its time points as its negation's universal block
does. -/
theorem posBlockGuards_toNNF_not (i : TimeMetaId) :
    ∀ (φ : TraceFormula Sig) (b : Bool) (ug : List TimeMetaId),
      (φ.toNNF b).posBlockGuards i ug = (φ.toNNF !b).negBlockGuards i ug := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b ug; cases b <;> rfl
  | neg φ ih => intro b ug; simpa [toNNF] using ih (!b) ug
  | and a c _ _ =>
      intro b ug
      cases b
      · exact congrArg (fun l => !l.contains i) (posUnguarded_toNNF_not (.and a c) false ug)
      · exact congrArg (fun l => !l.contains i) (posUnguarded_toNNF_not (.and a c) true ug)
  | or a c _ _ =>
      intro b ug
      cases b
      · exact congrArg (fun l => !l.contains i) (posUnguarded_toNNF_not (.or a c) false ug)
      · exact congrArg (fun l => !l.contains i) (posUnguarded_toNNF_not (.or a c) true ug)
  | imp a c _ _ =>
      intro b ug
      cases b
      · exact congrArg (fun l => !l.contains i) (posUnguarded_toNNF_not (.imp a c) false ug)
      · exact congrArg (fun l => !l.contains i) (posUnguarded_toNNF_not (.imp a c) true ug)
  | allM _ _ φ ih => intro b ug; cases b; exacts [ih false ug, rfl]
  | exM _ _ φ ih => intro b ug; cases b; exacts [rfl, ih true ug]
  | allT j φ ih => intro b ug; cases b; exacts [congrArg (j != i && ·) (ih false _), rfl]
  | exT j φ ih => intro b ug; cases b; exacts [rfl, congrArg (j != i && ·) (ih true _)]

/-- A formula and its negation are time-guarded together, the blocks they continue swapped. -/
theorem timeGuardedIn_toNNF_not :
    ∀ (φ : TraceFormula Sig) (b : Bool) (blockA blockE : List TimeMetaId),
      (φ.toNNF b).timeGuardedIn blockA blockE = (φ.toNNF !b).timeGuardedIn blockE blockA := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b _ _; cases b <;> rfl
  | neg φ ih => intro b A E; simpa [toNNF] using ih (!b) A E
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b _ _
      cases b <;> simp only [toNNF, NNFFormula.timeGuardedIn, ↓reduceIte, Bool.false_eq_true,
        Bool.not_true, Bool.not_false] <;> rw [iha, ihc] <;> rfl
  | allM _ _ φ ih | exM _ _ φ ih =>
      intro b _ _
      cases b <;> simp only [toNNF, NNFFormula.timeGuardedIn, ↓reduceIte, Bool.false_eq_true,
        Bool.not_true, Bool.not_false] <;> rw [ih] <;> rfl
  | allT i φ ih | exT i φ ih =>
      intro b _ _
      cases b <;> simp only [toNNF, NNFFormula.timeGuardedIn, ↓reduceIte, Bool.false_eq_true,
        Bool.not_true, Bool.not_false] <;>
        rw [posGuard_toNNF_not, posBlockGuards_toNNF_not, ih] <;> rfl

/-- A formula and its negation are time-guarded together. -/
theorem timeGuarded_toNNF_not (φ : TraceFormula Sig) (b : Bool) :
    (φ.toNNF b).timeGuarded = (φ.toNNF !b).timeGuarded :=
  timeGuardedIn_toNNF_not φ b [] []

/-- A formula and its negation have the same free time variables. -/
theorem freeTimeMetas_toNNF_not :
    ∀ (φ : TraceFormula Sig) (b : Bool),
      (φ.toNNF b).freeTimeMetas = (φ.toNNF !b).freeTimeMetas := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; cases b <;> rfl
  | neg φ ih => intro b; simpa [toNNF] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.freeTimeMetas, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [iha, ihc] <;> rfl
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.freeTimeMetas, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [ih] <;> rfl

/-- A formula and its negation have the same free message variables. -/
theorem freeTermMetas_toNNF_not :
    ∀ (φ : TraceFormula Sig) (b : Bool),
      (φ.toNNF b).freeTermMetas = (φ.toNNF !b).freeTermMetas := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; cases b <;> rfl
  | neg φ ih => intro b; simpa [toNNF] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.freeTermMetas, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [iha, ihc] <;> rfl
  | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.freeTermMetas, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [ih] <;> rfl

/-- **The negation of a bridgeable formula is bridgeable**: a counterexample to a bridgeable lemma
is a witness of a bridgeable formula. -/
@[simp] theorem bridgeableB_neg (φ : TraceFormula Sig) : φ.neg.bridgeableB = φ.bridgeableB := by
  simp only [bridgeableB, mentionsKU, toNNF, Bool.not_true, NNFFormula.closed]
  rw [timeGuarded_toNNF_not φ false, freeTermMetas_toNNF_not φ false,
    freeTimeMetas_toNNF_not φ false]
  rfl

end TraceFormula

end Tamalean.Spec
