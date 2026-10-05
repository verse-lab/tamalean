import TamaleanCore.Normalized.FormulaInst

/-!
# Guarded formulas cannot see `KU` actions or silent steps

A redundancy elimination (`Redundancy.lean`) changes a trace: it adds and drops attacker steps,
and with them `KU` actions and *silent* steps, whose label is empty once its `KU` actions are
dropped.  What it keeps is `GDetailedTrace.kuFreeLabels`: the labels without their `KU` actions,
silent steps dropped, in order.  A formula cannot tell two traces with the same `kuFreeLabels`
apart when it is *bridgeable* (`TraceFormula.bridgeableB`):

* it has no `KU` action atom (`TraceFormula.mentionsKU`), so it reads a label only through its
  other actions;
* every time quantifier is guarded by an action atom at its variable (`NNFFormula.timeGuarded`),
  so it ranges only over the positions whose label has an action other than `KU`, the *visible*
  positions (`GDetailedTrace.Visible`).  Time points range over all of `Nat`, and an unguarded
  quantifier would also see the silent steps and the positions past the end of the trace;
* it is closed, so no free time variable is fixed at a position outside that range.

Positions shift from one trace to the other, but the visible positions of the two correspond in
order (`GDetailedTrace.Corresponding`: the same rank among the visible positions), and
corresponding positions carry the same actions other than `KU`.  The atoms of a formula read the
actions at a time variable (`action`) and compare two time variables (`tLt`, `tEq`); message
equality (`mEq`) reads no trace at all.  No atom compares a time point with the length of the
trace or names its last position, so no atom has to be excluded besides `KU` actions.

This is Tamarin's Lemma 19 (CSF'12, extended version): guarded formulas are invariant under
removing empty trace elements.  Here an element is empty when it has no action other than `KU`,
because the traces of Tamarin's paper have no `KU` actions at all
(`TraceFormula.evalT_congr_kuFreeLabels`).  Neither trace has to be valid.  The negation of a
bridgeable formula is bridgeable (`TraceFormula.bridgeableB_neg`), so the invariance serves both
directions of the bridge to non-redundant traces (`RedundancyCriteria.holds_iff`,
`RedundancyCriteria.sat_iff`): a bridgeable lemma that holds on every non-redundant trace holds on
every trace, and a counterexample on any trace yields a non-redundant one.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## The labels a bridgeable formula reads -/

/-- An action of the attacker's construction knowledge, `KU(t)`. -/
def GAction.isKU : GAction Sig → Bool
  | .KU _ => true
  | .Fresh _ | .K _ | .ProtoAction _ _ => false

/-- The labels of a trace once its `KU` actions and then its silent steps are dropped: the labels
that are not `KU` actions, in order.  A redundancy elimination keeps them. -/
def GDetailedTrace.kuFreeLabels (dt : GDetailedTrace Sig) : List (ActionLabel Sig) :=
  (dt.map fun st => st.label.filter fun a => a.isKU = false).filter (· ≠ 0)

/-! ## The bridge's side condition

The formulas that cannot tell a trace from the non-redundant trace its redundancy elimination
yields: no `KU` action, every time quantifier guarded, closed.  An elimination only adds and drops
`KU` labels and silent steps, which such a formula cannot see
(`TraceFormula.evalT_congr_kuFreeLabels`).  The check is on the negation normal form the checker
reads a formula in, and is decided by evaluation. -/

/-- An action pattern of the attacker's construction knowledge, `KU(t)`. -/
def GActionPattern.isKU : GActionPattern Sig → Bool
  | .KU _ => true
  | .Fresh _ | .K _ | .ProtoAction _ _ => false

/-- The formula has an action atom `KU(t) @ i`. -/
def TraceFormula.mentionsKU : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ | .mEq _ _ => false
  | .action A _ => A.isKU
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.mentionsKU
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.mentionsKU || ψ.mentionsKU

namespace NNFFormula

/-- A positive action atom `A @ i` among the conjuncts of `φ`, looking through further
existential quantifiers: the guard of `∃ #i. φ`.  A quantifier that binds `i` again hides the
atoms below it. -/
def posGuard (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom true (.action _ j) => j == i
  | .and a b => a.posGuard i || b.posGuard i
  | .exM _ _ body => body.posGuard i
  | .exT j body => j != i && body.posGuard i
  | _ => false

/-- A negative action atom `¬ A @ i` among the disjuncts of `φ`, looking through further
universal quantifiers: the guard of `∀ #i. φ`, whose negation normal form reads Tamarin's
`∀ #i. A @ i ∧ … ⇒ ψ` as `∀ #i. ¬ A @ i ∨ … ∨ ψ`. -/
def negGuard (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom false (.action _ j) => j == i
  | .or a b => a.negGuard i || b.negGuard i
  | .allM _ _ body => body.negGuard i
  | .allT j body => j != i && body.negGuard i
  | _ => false

/-- Every time quantifier is guarded by an action atom at its variable: `∃ #i. φ` by a positive
one among `φ`'s conjuncts (`posGuard`), `∀ #i. φ` by a negative one among its disjuncts
(`negGuard`).  Time quantifiers range over all of `Nat` (`TraceFormula.evalT`); a guarded one
ranges only over the positions whose label has the guard's action. -/
def timeGuarded : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.timeGuarded && b.timeGuarded
  | .allM _ _ body | .exM _ _ body => body.timeGuarded
  | .allT i body => body.negGuard i && body.timeGuarded
  | .exT i body => body.posGuard i && body.timeGuarded

end NNFFormula

/-- **The bridge's side condition**: `φ` mentions no `KU` action, and its negation normal form is
time-guarded and closed (`NNFFormula.closed`: no free variable).  Such a formula sees only a
trace's `kuFreeLabels` (`TraceFormula.evalT_congr_kuFreeLabels`), so holding on every trace and
holding on every non-redundant trace are the same for it, whatever the criteria
(`RedundancyCriteria.holds_iff`). -/
def TraceFormula.bridgeableB (φ : TraceFormula Sig) : Bool :=
  !φ.mentionsKU && (φ.toNNF true).timeGuarded && (φ.toNNF true).closed

/-! ## Positions in order: ranks in a filtered list -/

namespace GuardedInvariance

variable {α : Type _} (p : α → Bool)

/-- How many elements before position `k` satisfy `p`: the position, in `l.filter p`, of the
element at `k` when it satisfies `p`. -/
def rank (l : List α) (k : Nat) : Nat := ((l.take k).filter p).length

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

open GuardedInvariance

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

/-- An evaluated action pattern is a `KU` action exactly when the pattern is one. -/
@[simp] theorem GActionPattern.evalT_isKU (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : (A.evalT T tv).isKU = A.isKU := by
  rw [GActionPattern.evalT, T.normAction_eq]
  cases A <;> rfl

/-- No `KU` action atom, in either polarity. -/
def NNFFormula.kuFree : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ (.action A _) => !A.isKU
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) | .atom _ (.mEq _ _) => true
  | .and a b | .or a b => a.kuFree && b.kuFree
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.kuFree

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

namespace NNFFormula

variable {T : GTheory Sig} {dt : GDetailedTrace Sig}

/-- **A positive guard is visible**: when `ψ` holds, its guard `A @ i` makes `i` a visible
position. -/
theorem visible_of_posGuard {i : TimeMetaId} :
    ∀ (ψ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation}, ψ.kuFree = true →
      ψ.posGuard i = true → ψ.evalT T dt tv iv → dt.Visible (iv i)
  | .atom true (.action A j), tv, iv, hK, hG, h => by
      simp only [posGuard, beq_iff_eq] at hG
      subst hG
      exact GDetailedTrace.visible_of_actionAtIdx (by simpa [kuFree] using hK) h
  | .and a b, tv, iv, hK, hG, h => by
      simp only [kuFree, Bool.and_eq_true] at hK
      simp only [posGuard, Bool.or_eq_true] at hG
      rcases hG with hG | hG
      · exact visible_of_posGuard a hK.1 hG h.1
      · exact visible_of_posGuard b hK.2 hG h.2
  | .exM _ _ body, tv, iv, hK, hG, h => by
      obtain ⟨_, _, h⟩ := h
      exact visible_of_posGuard body hK hG h
  | .exT j body, tv, iv, hK, hG, h => by
      simp only [posGuard, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG
      obtain ⟨k, h⟩ := h
      have := visible_of_posGuard body hK hG.2 h
      simpa [TimeValuation.set, Ne.symm hG.1] using this
  | .tt, _, _, _, hG, _ | .ff, _, _, _, hG, _ | .atom false _, _, _, _, hG, _
  | .atom true (.tLt _ _), _, _, _, hG, _ | .atom true (.tEq _ _), _, _, _, hG, _
  | .atom true (.mEq _ _), _, _, _, hG, _ | .or _ _, _, _, _, hG, _
  | .allM _ _ _, _, _, _, hG, _ | .allT _ _, _, _, _, hG, _ => by simp [posGuard] at hG

/-- **A negative guard off the visible positions makes the formula true**: `∀ #i. ¬ A @ i ∨ …`
holds at every `i` that is not visible. -/
theorem evalT_of_negGuard {i : TimeMetaId} :
    ∀ (ψ : NNFFormula Sig) {tv : Sig.TermValuation} {iv : TimeValuation}, ψ.kuFree = true →
      ψ.negGuard i = true → ¬ dt.Visible (iv i) → ψ.evalT T dt tv iv
  | .atom false (.action A j), tv, iv, hK, hG, hv => by
      simp only [negGuard, beq_iff_eq] at hG
      subst hG
      exact fun h => hv (GDetailedTrace.visible_of_actionAtIdx (by simpa [kuFree] using hK) h)
  | .or a b, tv, iv, hK, hG, hv => by
      simp only [kuFree, Bool.and_eq_true] at hK
      simp only [negGuard, Bool.or_eq_true] at hG
      rcases hG with hG | hG
      · exact .inl (evalT_of_negGuard a hK.1 hG hv)
      · exact .inr (evalT_of_negGuard b hK.2 hG hv)
  | .allM _ _ body, tv, iv, hK, hG, hv => fun _ _ => evalT_of_negGuard body hK hG hv
  | .allT j body, tv, iv, hK, hG, hv => by
      simp only [negGuard, Bool.and_eq_true, bne_iff_ne, ne_eq] at hG
      intro k
      exact evalT_of_negGuard body hK hG.2 (by simpa [TimeValuation.set, Ne.symm hG.1] using hv)
  | .tt, _, _, _, hG, _ | .ff, _, _, _, hG, _ | .atom true _, _, _, _, hG, _
  | .atom false (.tLt _ _), _, _, _, hG, _ | .atom false (.tEq _ _), _, _, _, hG, _
  | .atom false (.mEq _ _), _, _, _, hG, _ | .and _ _, _, _, _, hG, _
  | .exM _ _ _, _, _, _, hG, _ | .exT _ _, _, _, _, hG, _ => by simp [negGuard] at hG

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
variables are at corresponding positions. -/
theorem evalT_congr_kuFreeLabels {dt' : GDetailedTrace Sig}
    (h : dt.kuFreeLabels = dt'.kuFreeLabels) :
    ∀ (ψ : NNFFormula Sig) {tv : Sig.TermValuation} {iv iv' : TimeValuation},
      ψ.kuFree = true → ψ.timeGuarded = true →
      (∀ j ∈ ψ.freeTimeMetas, dt.Corresponding dt' (iv j) (iv' j)) →
      (ψ.evalT T dt tv iv ↔ ψ.evalT T dt' tv iv') := by
  intro ψ
  induction ψ with
  | tt | ff => intros; exact Iff.rfl
  | atom b a =>
      intro tv iv iv' hK _ hC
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
      intro tv iv iv' hK hG hC
      simp only [kuFree, timeGuarded, Bool.and_eq_true] at hK hG
      have ea := iha (tv := tv) hK.1 hG.1 fun j hj => hC j (by simp [freeTimeMetas, hj])
      have ec := ihc (tv := tv) hK.2 hG.2 fun j hj => hC j (by simp [freeTimeMetas, hj])
      simp only [NNFFormula.evalT, ea, ec]
  | allM s x body ih | exM s x body ih =>
      intro tv iv iv' hK hG hC
      simp only [kuFree, timeGuarded] at hK hG
      simp only [NNFFormula.evalT]
      first
        | exact forall_congr' fun t => imp_congr_right fun _ => ih hK hG hC
        | exact exists_congr fun t => and_congr_right fun _ => ih hK hG hC
  | allT i body ih =>
      intro tv iv iv' hK hG hC
      simp only [kuFree] at hK
      simp only [timeGuarded, Bool.and_eq_true] at hG
      simp only [freeTimeMetas] at hC
      simp only [NNFFormula.evalT]
      constructor
      · intro hall k'
        by_cases hv : dt'.Visible k'
        · obtain ⟨k, hk⟩ := GDetailedTrace.exists_corresponding_left h hv
          exact (ih hK hG.2 (corresponding_set hC hk)).mp (hall k)
        · exact evalT_of_negGuard body hK hG.1 (by simpa [TimeValuation.set] using hv)
      · intro hall k
        by_cases hv : dt.Visible k
        · obtain ⟨k', hk⟩ := GDetailedTrace.exists_corresponding h hv
          exact (ih hK hG.2 (corresponding_set hC hk)).mpr (hall k')
        · exact evalT_of_negGuard body hK hG.1 (by simpa [TimeValuation.set] using hv)
  | exT i body ih =>
      intro tv iv iv' hK hG hC
      simp only [kuFree] at hK
      simp only [timeGuarded, Bool.and_eq_true] at hG
      simp only [freeTimeMetas] at hC
      simp only [NNFFormula.evalT]
      constructor
      · rintro ⟨k, hk⟩
        have hv : dt.Visible k := by
          simpa [TimeValuation.set] using visible_of_posGuard body hK hG.1 hk
        obtain ⟨k', hc⟩ := GDetailedTrace.exists_corresponding h hv
        exact ⟨k', (ih hK hG.2 (corresponding_set hC hc)).mp hk⟩
      · rintro ⟨k', hk'⟩
        have hv : dt'.Visible k' := by
          simpa [TimeValuation.set] using visible_of_posGuard body hK hG.1 hk'
        obtain ⟨k, hc⟩ := GDetailedTrace.exists_corresponding_left h hv
        exact ⟨k, (ih hK hG.2 (corresponding_set hC hc)).mpr hk'⟩

end NNFFormula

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

/-- A formula and its negation are time-guarded together. -/
theorem timeGuarded_toNNF_not :
    ∀ (φ : TraceFormula Sig) (b : Bool), (φ.toNNF b).timeGuarded = (φ.toNNF !b).timeGuarded := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; cases b <;> rfl
  | neg φ ih => intro b; simpa [toNNF] using ih (!b)
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.timeGuarded, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [iha, ihc] <;> rfl
  | allM _ _ φ ih | exM _ _ φ ih =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.timeGuarded, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [ih] <;> rfl
  | allT i φ ih | exT i φ ih =>
      intro b
      cases b <;> simp only [toNNF, NNFFormula.timeGuarded, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
        rw [posGuard_toNNF_not, ih] <;> rfl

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

end TamaleanCore
