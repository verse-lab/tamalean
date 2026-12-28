module

public import Tamalean.Engine.Search.Seed
import Tamalean.Metatheory.Proof.Checker.InstantiateSound
public import Tamalean.Metatheory.NonRedundant.Redundancy
import Tamalean.Metatheory.Normalized.NodeSound

/-!
# The seed of a lemma: the proofs

`certify` refutes a lemma `φ` from its seed, `Seed.seedOf φ` (`Tamalean/Engine/Search/Seed.lean`).
This module proves that the seed means the lemma's negation: on every trace of the model, a
closed `φ` is false exactly where some valuation realizes the seed (`seedOf_spec`).  So a
refutation of the seed proves the lemma, over non-redundant traces
(`holdsNonRedundant_of_seedOf`) and over every trace (`holds_of_seedOf`), which is how the tactic
enters a goal (`enterSeed`); and a trace that realizes the seed violates the lemma, which is what
the statements about where `certify`'s search ends need (`Tamalean/Metatheory/Search/Completeness.lean`).

The proof follows `seedOf`:

* the formula as `simp` leaves the goal means the formula (`simpGoal_evalT`);
* the formula is its prefix of universals over its body (`peelPrefix_spec`), which holds where the
  body holds at every value of the prefix's variables (`closeAll_evalT`);
* a formula with its variables renamed, as the reflection reads it back, means the formula, where
  the valuations agree at the free variables up to normal forms (`reflectFormula_evalT`);
* the antecedent's time equations, solved by substitution, hold where the substitution keeps the
  time points' values (`solveTimeEqs_sound`), and the slots cover every time point a conjunct or
  the consequent mentions (`mem_slotPositions`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Seed
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Seed

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Term patterns -/

theorem renamePats_eq (σ : List (TermMetaId × Sig.GTermPattern)) :
    ∀ ps : List Sig.GTermPattern, renamePats σ ps = ps.map (renamePat σ)
  | [] => rfl
  | p :: ps => by rw [renamePats, renamePats_eq σ ps, List.map_cons]

/-- **A pattern with its variables renamed has the normal form of the pattern**, where the
renaming's pattern for each variable has the normal form of the variable's value. -/
theorem normTerm_renamePat (T : GTheory Sig) {σ : List (TermMetaId × Sig.GTermPattern)}
    {tv tv' : Sig.TermValuation} :
    ∀ p : Sig.GTermPattern, (∀ x ∈ p.metas, ∃ q, σ.lookup x = some q ∧
        T.normTerm (q.eval tv) = T.normTerm (tv' x)) →
      T.normTerm ((renamePat σ p).eval tv) = T.normTerm (p.eval tv') := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro h
      obtain ⟨q, hq, he⟩ := h x (by simp)
      simp only [renamePat, hq, Option.getD_some, GTermPattern.eval_metaVar]
      exact he
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [renamePat, renamePats_eq, GTermPattern.eval_func, GTermPattern.eval_func]
      refine T.normFunc_congr f _ _ ?_
      simp only [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      exact ih q hq fun x hx => h x (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hx⟩)

/-- A pattern with no variable renamed evaluates as the pattern. -/
theorem renamePat_nil_eval (tv : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, (renamePat [] p).eval tv = p.eval tv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      rw [renamePat, renamePats_eq, GTermPattern.eval_func, GTermPattern.eval_func, List.map_map]
      exact congrArg _ (List.map_congr_left fun q hq => ih q hq)

/-- **An action with its variables renamed has the normal form of the action**, under the same
condition as `normTerm_renamePat`. -/
theorem renameAction_evalT (T : GTheory Sig) {σ : List (TermMetaId × Sig.GTermPattern)}
    {tv tv' : Sig.TermValuation} (A : GActionPattern Sig.toGActionSignature)
    (h : ∀ x ∈ A.metas, ∃ q, σ.lookup x = some q ∧
        T.normTerm (q.eval tv) = T.normTerm (tv' x)) :
    (renameAction σ A).evalT T tv = A.evalT T tv' := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [renameAction, GAction.eval, GAction.mapTerms]
      rw [normTerm_renamePat T p fun x hx => h x (by simpa using hx)]
  | ProtoAction a args =>
      simp only [renameAction, GAction.eval, GAction.mapTerms, renamePats_eq,
        List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      exact normTerm_renamePat T p fun x hx => h x (by
        simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]; exact ⟨p, hp, hx⟩)

/-! ## Free variables -/

/-- The free message variables of a formula, those of its atoms that no quantifier of theirs
binds. -/
def freeMetas : TraceFormula Sig → List TermMetaId
  | .action A _ => A.metas
  | .mEq a b => a.metas ++ b.metas
  | .tt | .ff | .tLt _ _ | .tEq _ _ => []
  | .neg a | .allT _ a | .exT _ a => freeMetas a
  | .allM _ x a | .exM _ x a => (freeMetas a).filter (· ≠ x)
  | .and a b | .or a b | .imp a b => freeMetas a ++ freeMetas b

/-- The free message variables of a formula in negation normal form are the formula's. -/
theorem freeTermMetas_toNNF (φ : TraceFormula Sig) :
    ∀ b : Bool, (φ.toNNF b).freeTermMetas = freeMetas φ := by
  induction φ with
  | tt | ff => intro b; cases b <;> rfl
  | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; rfl
  | neg a ih => intro b; rw [TraceFormula.toNNF, ih, freeMetas]
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b; cases b <;> simp [TraceFormula.toNNF, NNFFormula.freeTermMetas, iha, ihc, freeMetas]
  | allM s x a ih | exM s x a ih | allT i a ih | exT i a ih =>
      intro b; cases b <;> simp [TraceFormula.toNNF, NNFFormula.freeTermMetas, ih, freeMetas]

/-- The free time points of a formula in negation normal form are the formula's. -/
theorem freeTimeMetas_toNNF (φ : TraceFormula Sig) :
    ∀ b : Bool, (φ.toNNF b).freeTimeMetas = freeTimes φ := by
  induction φ with
  | tt | ff => intro b; cases b <;> rfl
  | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ => intro b; rfl
  | neg a ih => intro b; rw [TraceFormula.toNNF, ih, freeTimes]
  | and a c iha ihc | or a c iha ihc | imp a c iha ihc =>
      intro b; cases b <;> simp [TraceFormula.toNNF, NNFFormula.freeTimeMetas, iha, ihc, freeTimes]
  | allM s x a ih | exM s x a ih | allT i a ih | exT i a ih =>
      intro b; cases b <;> simp [TraceFormula.toNNF, NNFFormula.freeTimeMetas, ih, freeTimes]

/-- A formula whose negation normal form is closed has no free variable. -/
theorem free_nil_of_closed {φ : TraceFormula Sig} (hc : (φ.toNNF true).closed = true) :
    freeMetas φ = [] ∧ freeTimes φ = [] := by
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc
  exact ⟨freeTermMetas_toNNF φ true ▸ hc.1, freeTimeMetas_toNNF φ true ▸ hc.2⟩

/-! ## Reflecting a formula -/

theorem lookup_cons_self {α β : Type} [DecidableEq α] (x : α) (b : β) (l : List (α × β)) :
    ((x, b) :: l).lookup x = some b := by
  simp [List.lookup]

theorem lookup_cons_ne {α β : Type} [DecidableEq α] {x y : α} (b : β) (l : List (α × β))
    (h : y ≠ x) : ((x, b) :: l).lookup y = l.lookup y := by
  rw [List.lookup, show (y == x) = false from beq_false_of_ne h]

/-- **A formula with its variables renamed, as the reflection reads it back, means the formula**,
where the renaming gives each free message variable a pattern with the normal form of its value,
whose metas are below `m`, and each free time point a slot below `n` with its value. -/
theorem reflectFormula_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (ψ : TraceFormula Sig) :
    ∀ (σ : List (TermMetaId × Sig.GTermPattern)) (ρ : List (TimeMetaId × TimeMetaId)) (m n : Nat)
      (tv tv' : Sig.TermValuation) (iv iv' : TimeValuation),
      (∀ x ∈ freeMetas ψ, ∃ q, σ.lookup x = some q ∧ (∀ z ∈ q.metas, z.val < m) ∧
        T.normTerm (q.eval tv) = T.normTerm (tv' x)) →
      (∀ i ∈ freeTimes ψ, ∃ s, ρ.lookup i = some s ∧ s.val < n ∧ iv s = iv' i) →
      ((Seed.reflectFormula σ ρ m n ψ).evalT T dt tv iv ↔ ψ.evalT T dt tv' iv') := by
  induction ψ with
  | tt | ff => intros; exact Iff.rfl
  | action A i =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      obtain ⟨s, hs, -, hv⟩ := hρ i (by simp [freeTimes])
      simp only [Seed.reflectFormula, TraceFormula.evalT, slotOf, hs, Option.getD_some, hv]
      rw [renameAction_evalT T A fun x hx => by
        obtain ⟨q, hq, -, he⟩ := hσ x (by simpa [freeMetas] using hx); exact ⟨q, hq, he⟩]
  | tLt i j | tEq i j =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      obtain ⟨s, hs, -, hv⟩ := hρ i (by simp [freeTimes])
      obtain ⟨s', hs', -, hv'⟩ := hρ j (by simp [freeTimes])
      simp only [Seed.reflectFormula, TraceFormula.evalT, slotOf, hs, hs', Option.getD_some, hv, hv']
  | mEq a b =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      simp only [Seed.reflectFormula, TraceFormula.evalT, GTheory.TermEq]
      rw [normTerm_renamePat T a fun x hx => by
          obtain ⟨q, hq, -, he⟩ := hσ x (by simp [freeMetas, hx]); exact ⟨q, hq, he⟩,
        normTerm_renamePat T b fun x hx => by
          obtain ⟨q, hq, -, he⟩ := hσ x (by simp [freeMetas, hx]); exact ⟨q, hq, he⟩]
  | neg a ih =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      exact not_congr (ih σ ρ m n tv tv' iv iv' hσ hρ)
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      have ha := iha σ ρ m n tv tv' iv iv' (fun x hx => hσ x (by simp [freeMetas, hx]))
        (fun i hi => hρ i (by simp [freeTimes, hi]))
      have hb := ihb σ ρ m n tv tv' iv iv' (fun x hx => hσ x (by simp [freeMetas, hx]))
        (fun i hi => hρ i (by simp [freeTimes, hi]))
      first
        | exact and_congr ha hb
        | exact or_congr ha hb
        | exact imp_congr ha hb
  | allM sort x b ih | exM sort x b ih =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      have key : ∀ t, (Seed.reflectFormula ((x, .metaVar ⟨m⟩) :: σ) ρ (m + 1) n b).evalT T dt
          (tv.set ⟨m⟩ (T.normTerm t)) iv ↔ b.evalT T dt (tv'.set x (T.normTerm t)) iv' := by
        intro t
        refine ih _ ρ (m + 1) n _ _ iv iv' (fun y hy => ?_) hρ
        by_cases hyx : y = x
        · subst hyx
          refine ⟨.metaVar ⟨m⟩, lookup_cons_self _ _ _, by simp, ?_⟩
          simp [TermValuation.set]
        · obtain ⟨q, hq, hlt, he⟩ := hσ y (by simp [freeMetas, hy, hyx])
          refine ⟨q, by rw [lookup_cons_ne _ _ hyx, hq], fun z hz => by
            have := hlt z hz; omega, ?_⟩
          have hq' : q.eval (tv.set ⟨m⟩ (T.normTerm t)) = q.eval tv :=
            GTermPattern.eval_congr q fun z hz => by
              have := hlt z hz
              simp only [TermValuation.set]
              split
              · rename_i h; subst h; exact absurd this (Nat.lt_irrefl _)
              · rfl
          rw [hq', he]
          simp [TermValuation.set, hyx]
      first
        | exact forall_congr' fun t => imp_congr_right fun _ => key t
        | exact exists_congr fun t => and_congr_right fun _ => key t
  | allT i b ih | exT i b ih =>
      intro σ ρ m n tv tv' iv iv' hσ hρ
      have key : ∀ k, (Seed.reflectFormula σ ((i, ⟨n⟩) :: ρ) m (n + 1) b).evalT T dt tv
          (iv.set ⟨n⟩ k) ↔ b.evalT T dt tv' (iv'.set i k) := by
        intro k
        refine ih σ _ m (n + 1) tv tv' _ _ hσ fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          exact ⟨⟨n⟩, lookup_cons_self _ _ _, by simp, by simp [TimeValuation.set]⟩
        · obtain ⟨s, hs, hlt, hv⟩ := hρ j (by simp [freeTimes, hj, hji])
          refine ⟨s, by rw [lookup_cons_ne _ _ hji, hs], by omega, ?_⟩
          have hsn : s ≠ ⟨n⟩ := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
          simp [TimeValuation.set, hsn, hji, hv]
      first
        | exact forall_congr' key
        | exact exists_congr key

/-! ## The goal as `simp` leaves it -/

theorem andGoal_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (a b : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (andGoal a b).evalT T dt tv iv ↔ a.evalT T dt tv iv ∧ b.evalT T dt tv iv := by
  unfold andGoal
  split <;> simp [TraceFormula.evalT]

theorem impGoal_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (a b : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (impGoal a b).evalT T dt tv iv ↔ (a.evalT T dt tv iv → b.evalT T dt tv iv) := by
  unfold impGoal
  split <;> simp [TraceFormula.evalT]

/-- **The formula as `simp` leaves the goal means the formula.** -/
theorem simpGoal_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (ψ : TraceFormula Sig) :
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation),
      (simpGoal ψ).evalT T dt tv iv ↔ ψ.evalT T dt tv iv := by
  induction ψ with
  | tt | ff | action _ _ | tLt _ _ => intros; exact Iff.rfl
  | mEq a b =>
      intro tv iv
      unfold simpGoal
      split
      · rename_i h
        simp only [TraceFormula.evalT, GTheory.TermEq, true_iff]
        rw [← renamePat_nil_eval tv a, ← renamePat_nil_eval tv b, h]
      · exact Iff.rfl
  | tEq i j =>
      intro tv iv
      unfold simpGoal
      split
      · rename_i h; subst h; simp [TraceFormula.evalT]
      · exact Iff.rfl
  | neg a ih => intro tv iv; exact not_congr (ih tv iv)
  | and a b iha ihb =>
      intro tv iv; rw [simpGoal, andGoal_evalT]; exact and_congr (iha tv iv) (ihb tv iv)
  | or a b iha ihb => intro tv iv; exact or_congr (iha tv iv) (ihb tv iv)
  | imp a b iha ihb =>
      intro tv iv; rw [simpGoal, impGoal_evalT]; exact imp_congr (iha tv iv) (ihb tv iv)
  | allM s x b ih => intro tv iv; exact forall_congr' fun t => imp_congr_right fun _ => ih _ iv
  | exM s x b ih => intro tv iv; exact exists_congr fun t => and_congr_right fun _ => ih _ iv
  | allT i b ih => intro tv iv; exact forall_congr' fun k => ih tv _
  | exT i b ih => intro tv iv; exact exists_congr fun k => ih tv _

theorem freeMetas_andGoal (a b : TraceFormula Sig) :
    ∀ x ∈ freeMetas (andGoal a b), x ∈ freeMetas a ∨ x ∈ freeMetas b := by
  unfold andGoal; split <;> simp_all [freeMetas]

theorem freeTimes_andGoal (a b : TraceFormula Sig) :
    ∀ i ∈ freeTimes (andGoal a b), i ∈ freeTimes a ∨ i ∈ freeTimes b := by
  unfold andGoal; split <;> simp_all [freeTimes]

theorem freeMetas_impGoal (a b : TraceFormula Sig) :
    ∀ x ∈ freeMetas (impGoal a b), x ∈ freeMetas a ∨ x ∈ freeMetas b := by
  unfold impGoal; split <;> simp_all [freeMetas]

theorem freeTimes_impGoal (a b : TraceFormula Sig) :
    ∀ i ∈ freeTimes (impGoal a b), i ∈ freeTimes a ∨ i ∈ freeTimes b := by
  unfold impGoal; split <;> simp_all [freeTimes]

/-- The formula as `simp` leaves the goal has no free message variable the formula has not. -/
theorem freeMetas_simpGoal (ψ : TraceFormula Sig) :
    ∀ x ∈ freeMetas (simpGoal ψ), x ∈ freeMetas ψ := by
  induction ψ with
  | tt | ff | action _ _ | tLt _ _ => intro x hx; exact hx
  | mEq a b => intro x hx; unfold simpGoal at hx; split at hx <;> simp_all [freeMetas]
  | tEq i j => intro x hx; unfold simpGoal at hx; split at hx <;> simp_all [freeMetas]
  | neg a ih => intro x hx; exact ih x hx
  | and a b iha ihb =>
      intro x hx
      rcases freeMetas_andGoal _ _ x hx with h | h
      · exact List.mem_append_left _ (iha x h)
      · exact List.mem_append_right _ (ihb x h)
  | or a b iha ihb =>
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (iha x h)
      · exact List.mem_append_right _ (ihb x h)
  | imp a b iha ihb =>
      intro x hx
      rcases freeMetas_impGoal _ _ x hx with h | h
      · exact List.mem_append_left _ (iha x h)
      · exact List.mem_append_right _ (ihb x h)
  | allM s y b ih | exM s y b ih =>
      intro x hx
      simp only [simpGoal, freeMetas, List.mem_filter] at hx ⊢
      exact ⟨ih x hx.1, hx.2⟩
  | allT i b ih | exT i b ih => intro x hx; exact ih x hx

/-- The formula as `simp` leaves the goal has no free time point the formula has not. -/
theorem freeTimes_simpGoal (ψ : TraceFormula Sig) :
    ∀ i ∈ freeTimes (simpGoal ψ), i ∈ freeTimes ψ := by
  induction ψ with
  | tt | ff | action _ _ | tLt _ _ => intro x hx; exact hx
  | mEq a b => intro x hx; unfold simpGoal at hx; split at hx <;> simp_all [freeTimes]
  | tEq i j => intro x hx; unfold simpGoal at hx; split at hx <;> simp_all [freeTimes]
  | neg a ih => intro x hx; exact ih x hx
  | and a b iha ihb =>
      intro x hx
      rcases freeTimes_andGoal _ _ x hx with h | h
      · exact List.mem_append_left _ (iha x h)
      · exact List.mem_append_right _ (ihb x h)
  | or a b iha ihb =>
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (iha x h)
      · exact List.mem_append_right _ (ihb x h)
  | imp a b iha ihb =>
      intro x hx
      rcases freeTimes_impGoal _ _ x hx with h | h
      · exact List.mem_append_left _ (iha x h)
      · exact List.mem_append_right _ (ihb x h)
  | allM s y b ih | exM s y b ih => intro x hx; exact ih x hx
  | allT j b ih | exT j b ih =>
      intro x hx
      simp only [simpGoal, freeTimes, List.mem_filter] at hx ⊢
      exact ⟨ih x hx.1, hx.2⟩

/-! ## The prefix -/

/-- A formula is its prefix of universals over its body. -/
theorem peelPrefix_spec (ψ : TraceFormula Sig) :
    closeAll (peelPrefix ψ).1 (peelPrefix ψ).2 = ψ := by
  induction ψ with
  | allM s x b ih => cases s <;> simp [peelPrefix, closeAll, ih]
  | allT i b ih => simp [peelPrefix, closeAll, ih]
  | _ => simp [peelPrefix, closeAll]

/-- The term valuation after the prefix `bs`, its `j`-th message variable at the normal form of
`vm j`. -/
@[expose] def tvAfter (T : GTheory Sig) : List Binder → (Nat → Sig.GTerm) → Sig.TermValuation →
    Sig.TermValuation
  | [], _, tv => tv
  | .msg x :: bs, vm, tv => tvAfter T bs (fun j => vm (j + 1)) (tv.set x (T.normTerm (vm 0)))
  | .time _ :: bs, vm, tv => tvAfter T bs vm tv

/-- The time valuation after the prefix `bs`, its `p`-th time point at `vt p`. -/
@[expose] def ivAfter : List Binder → (Nat → Nat) → TimeValuation → TimeValuation
  | [], _, iv => iv
  | .msg _ :: bs, vt, iv => ivAfter bs vt iv
  | .time i :: bs, vt, iv => ivAfter bs (fun j => vt (j + 1)) (iv.set i (vt 0))

/-- **A formula with a prefix of universals holds where its body holds at every value of the
prefix's variables.** -/
theorem closeAll_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (body : TraceFormula Sig) :
    ∀ (bs : List Binder) (tv : Sig.TermValuation) (iv : TimeValuation),
      (closeAll bs body).evalT T dt tv iv ↔
        ∀ vm vt, body.evalT T dt (tvAfter T bs vm tv) (ivAfter bs vt iv)
  | [], tv, iv =>
      ⟨fun h _ _ => h, fun h => h (fun _ => .const "") (fun _ => 0)⟩
  | .msg x :: bs, tv, iv => by
      simp only [closeAll, TraceFormula.evalT, VarSort.ok, true_implies, tvAfter, ivAfter]
      constructor
      · intro h vm vt
        exact (closeAll_evalT T dt body bs _ iv).mp (h (vm 0)) _ vt
      · intro h t
        refine (closeAll_evalT T dt body bs _ iv).mpr fun vm vt => ?_
        have := h (fun j => match j with | 0 => t | j + 1 => vm j) vt
        exact this
  | .time i :: bs, tv, iv => by
      simp only [closeAll, TraceFormula.evalT, tvAfter, ivAfter]
      constructor
      · intro h vm vt
        exact (closeAll_evalT T dt body bs tv _).mp (h (vt 0)) vm _
      · intro h k
        refine (closeAll_evalT T dt body bs tv _).mpr fun vm vt => ?_
        have := h vm (fun j => match j with | 0 => k | j + 1 => vt j)
        exact this

theorem lastPos_lt {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → lastPos xs x < xs.length
  | y :: ys, h => by
      unfold lastPos
      by_cases hx : x ∈ ys
      · simp only [hx, ite_true, List.length_cons]; exact Nat.succ_lt_succ (lastPos_lt hx)
      · simp only [hx, ite_false]
        have : x = y := by simpa [hx] using h
        simp [this]

theorem lastPos_cons_of_mem {α : Type} [DecidableEq α] {x y : α} {ys : List α} (h : x ∈ ys) :
    lastPos (y :: ys) x = lastPos ys x + 1 := by
  simp [lastPos, h]

theorem lastPos_cons_self {α : Type} [DecidableEq α] {x : α} {ys : List α} (h : x ∉ ys) :
    lastPos (x :: ys) x = 0 := by
  simp [lastPos, h]

theorem tvAfter_not_mem (T : GTheory Sig) (x : TermMetaId) :
    ∀ (bs : List Binder) (vm : Nat → Sig.GTerm) (tv : Sig.TermValuation),
      x ∉ msgBinders bs → tvAfter T bs vm tv x = tv x
  | [], _, _, _ => rfl
  | .msg y :: bs, vm, tv, h => by
      simp only [msgBinders, List.mem_cons, not_or] at h
      rw [tvAfter, tvAfter_not_mem T x bs _ _ h.2]
      simp [TermValuation.set, h.1]
  | .time _ :: bs, vm, tv, h => tvAfter_not_mem T x bs vm tv h

/-- The value of a message variable of the prefix after it: the normal form of the value of its
position. -/
theorem tvAfter_mem (T : GTheory Sig) (x : TermMetaId) :
    ∀ (bs : List Binder) (vm : Nat → Sig.GTerm) (tv : Sig.TermValuation),
      x ∈ msgBinders bs → tvAfter T bs vm tv x = T.normTerm (vm (lastPos (msgBinders bs) x))
  | .msg y :: bs, vm, tv, h => by
      rw [tvAfter, msgBinders]
      by_cases hx : x ∈ msgBinders bs
      · rw [tvAfter_mem T x bs _ _ hx, lastPos_cons_of_mem hx]
      · have hxy : x = y := by simpa [msgBinders, hx] using h
        subst hxy
        rw [tvAfter_not_mem T x bs _ _ hx, lastPos_cons_self hx]
        simp [TermValuation.set]
  | .time _ :: bs, vm, tv, h => tvAfter_mem T x bs vm tv h

theorem ivAfter_not_mem (i : TimeMetaId) :
    ∀ (bs : List Binder) (vt : Nat → Nat) (iv : TimeValuation),
      i ∉ timeBinders bs → ivAfter bs vt iv i = iv i
  | [], _, _, _ => rfl
  | .msg _ :: bs, vt, iv, h => ivAfter_not_mem i bs vt iv h
  | .time j :: bs, vt, iv, h => by
      simp only [timeBinders, List.mem_cons, not_or] at h
      rw [ivAfter, ivAfter_not_mem i bs _ _ h.2]
      simp [TimeValuation.set, h.1]

/-- The value of a time point of the prefix after it: the value of its position. -/
theorem ivAfter_mem (i : TimeMetaId) :
    ∀ (bs : List Binder) (vt : Nat → Nat) (iv : TimeValuation),
      i ∈ timeBinders bs → ivAfter bs vt iv i = vt (lastPos (timeBinders bs) i)
  | .msg _ :: bs, vt, iv, h => ivAfter_mem i bs vt iv h
  | .time j :: bs, vt, iv, h => by
      rw [ivAfter, timeBinders]
      by_cases hi : i ∈ timeBinders bs
      · rw [ivAfter_mem i bs _ _ hi, lastPos_cons_of_mem hi]
      · have hij : i = j := by simpa [timeBinders, hi] using h
        subst hij
        rw [ivAfter_not_mem i bs _ _ hi, lastPos_cons_self hi]
        simp [TimeValuation.set]

theorem freeMetas_closeAll (body : TraceFormula Sig) (x : TermMetaId) :
    ∀ bs : List Binder, x ∈ freeMetas (closeAll bs body) ↔ x ∈ freeMetas body ∧
      x ∉ msgBinders bs
  | [] => by simp [closeAll, msgBinders]
  | .msg y :: bs => by
      simp only [closeAll, freeMetas, List.mem_filter, decide_eq_true_eq, freeMetas_closeAll body x bs,
        msgBinders, List.mem_cons, not_or]
      tauto
  | .time _ :: bs => freeMetas_closeAll body x bs

theorem freeTimes_closeAll (body : TraceFormula Sig) (i : TimeMetaId) :
    ∀ bs : List Binder, i ∈ freeTimes (closeAll bs body) ↔ i ∈ freeTimes body ∧
      i ∉ timeBinders bs
  | [] => by simp [closeAll, timeBinders]
  | .msg _ :: bs => freeTimes_closeAll body i bs
  | .time j :: bs => by
      simp only [closeAll, freeTimes, List.mem_filter, decide_eq_true_eq, freeTimes_closeAll body i bs,
        timeBinders, List.mem_cons, not_or]
      tauto

/-! ## The antecedent -/

/-- An antecedent holds where each of its conjuncts holds. -/
theorem conjuncts_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (hyp : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    hyp.evalT T dt tv iv ↔ ∀ c ∈ conjuncts hyp, c.evalT T dt tv iv := by
  induction hyp with
  | and a b iha ihb =>
      simp only [TraceFormula.evalT, conjuncts, List.mem_append, iha, ihb]
      exact ⟨fun h c hc => hc.elim (h.1 c) (h.2 c),
        fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩⟩
  | _ => simp [conjuncts]

theorem freeMetas_of_mem_conjuncts {hyp c : TraceFormula Sig} (hc : c ∈ conjuncts hyp)
    {x : TermMetaId} (hx : x ∈ freeMetas c) : x ∈ freeMetas hyp := by
  induction hyp with
  | and a b iha ihb =>
      simp only [conjuncts, List.mem_append] at hc
      simp only [freeMetas, List.mem_append]
      exact hc.elim (fun h => .inl (iha h)) (fun h => .inr (ihb h))
  | _ => simp only [conjuncts, List.mem_singleton] at hc; subst hc; exact hx

theorem freeTimes_of_mem_conjuncts {hyp c : TraceFormula Sig} (hc : c ∈ conjuncts hyp)
    {i : TimeMetaId} (hi : i ∈ freeTimes c) : i ∈ freeTimes hyp := by
  induction hyp with
  | and a b iha ihb =>
      simp only [conjuncts, List.mem_append] at hc
      simp only [freeTimes, List.mem_append]
      exact hc.elim (fun h => .inl (iha h)) (fun h => .inr (ihb h))
  | _ => simp only [conjuncts, List.mem_singleton] at hc; subst hc; exact hi

/-- **The body of a lemma is its antecedent's implication of its consequent**, and their free
variables are the body's. -/
theorem antecedent?_spec {body hyp conseq : TraceFormula Sig}
    (h : antecedent? body = some (hyp, conseq)) :
    (∀ (T : GTheory Sig) (dt : GDetailedTrace Sig) tv iv, body.evalT T dt tv iv ↔
      (hyp.evalT T dt tv iv → conseq.evalT T dt tv iv)) ∧
    (∀ x, x ∈ freeMetas hyp ∨ x ∈ freeMetas conseq → x ∈ freeMetas body) ∧
    (∀ i, i ∈ freeTimes hyp ∨ i ∈ freeTimes conseq → i ∈ freeTimes body) := by
  cases body with
  | imp a b =>
      simp only [antecedent?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ _ _ _ => Iff.rfl, fun x hx => by simpa [freeMetas] using hx,
        fun i hi => by simpa [freeTimes] using hi⟩
  | neg a =>
      simp only [antecedent?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ _ _ _ => by simp [TraceFormula.evalT], fun x hx => by simpa [freeMetas] using hx,
        fun i hi => by simpa [freeTimes] using hi⟩
  | _ => simp [antecedent?] at h

/-! ## The time equations, solved by substitution -/

theorem applySubst_append (al al' : List (Nat × Nat)) (p : Nat) :
    applySubst (al ++ al') p = applySubst al' (applySubst al p) := by
  simp [applySubst, List.foldl_append]

theorem applySubst_single (u v p : Nat) :
    applySubst [(u, v)] p = if p = u then v else p := rfl

/-- **A substitution the solving builds**: idempotent, and within the prefix's positions. -/
@[expose] def GoodSubst (n : Nat) (al : List (Nat × Nat)) : Prop :=
  (∀ p, applySubst al (applySubst al p) = applySubst al p) ∧
    ∀ p < n, applySubst al p < n

theorem goodSubst_nil (n : Nat) : GoodSubst n [] := ⟨fun _ => rfl, fun _ h => h⟩

/-- Adding the substitution of `u` by `v`, a position it keeps, keeps a substitution good. -/
theorem goodSubst_snoc {n : Nat} {al : List (Nat × Nat)} (g : GoodSubst n al) {u v : Nat}
    (hv : applySubst al v = v) (huv : u ≠ v) (hvn : v < n) :
    GoodSubst n (al ++ [(u, v)]) := by
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · simp only [applySubst_append, applySubst_single]
    by_cases h : applySubst al p = u
    · simp only [h, ite_true, hv, Ne.symm huv, ite_false]
    · simp only [h, ite_false, g.1 p]
  · simp only [applySubst_append, applySubst_single]
    split
    · exact hvn
    · exact g.2 p hp

/-- The positions of the two sides of a time equation between two time points of the prefix. -/
@[expose] def EqSides (ts : List TimeMetaId) (c : TraceFormula Sig) (a b : Nat) : Prop :=
  ∃ i j, c = .tEq i j ∧ lastPos ts i < ts.length ∧ lastPos ts j < ts.length ∧
    a = lastPos ts i ∧ b = lastPos ts j

/-- **What the solving keeps and does**, from the state `acc`: the substitution stays good; each
conjunct is kept among the others, or is a time equation between two time points of the prefix
whose positions the substitution makes one; the others are those of `acc` and conjuncts; and a
valuation of the positions that meets every such time equation keeps its values along the
substitution. -/
theorem solveTimeEqs_fold (ts : List TimeMetaId) (obs : List Nat) :
    ∀ (cs : List (TraceFormula Sig)) (acc : List (Nat × Nat) × List (TraceFormula Sig)),
      GoodSubst ts.length acc.1 →
      let r := cs.foldl (solveStep ts obs) acc
      GoodSubst ts.length r.1 ∧
      (∃ al', r.1 = acc.1 ++ al') ∧
      (∀ c ∈ cs, c ∈ r.2 ∨ ∃ a b, EqSides ts c a b ∧ applySubst r.1 a = applySubst r.1 b) ∧
      (∀ c ∈ acc.2, c ∈ r.2) ∧
      (∀ c ∈ r.2, c ∈ acc.2 ∨ c ∈ cs) ∧
      (∀ vt : Nat → Nat, (∀ c ∈ cs, ∀ a b, EqSides ts c a b → vt a = vt b) →
        (∀ p < ts.length, vt (applySubst acc.1 p) = vt p) →
        ∀ p < ts.length, vt (applySubst r.1 p) = vt p)
  | [], acc, g => ⟨g, ⟨[], by simp⟩, by simp, fun _ h => h, fun c h => .inl h,
      fun _ _ h => h⟩
  | c :: cs, acc, g => by
      -- the step on `c`, then the rest
      have step : GoodSubst ts.length (solveStep ts obs acc c).1 ∧
          (∃ al', (solveStep ts obs acc c).1 = acc.1 ++ al') ∧
          (c ∈ (solveStep ts obs acc c).2 ∨ ∃ a b, EqSides ts c a b ∧
            applySubst (solveStep ts obs acc c).1 a = applySubst (solveStep ts obs acc c).1 b) ∧
          (∀ d ∈ acc.2, d ∈ (solveStep ts obs acc c).2) ∧
          (∀ d ∈ (solveStep ts obs acc c).2, d ∈ acc.2 ∨ d = c) ∧
          (∀ vt : Nat → Nat, (∀ a b, EqSides ts c a b → vt a = vt b) →
            (∀ p < ts.length, vt (applySubst acc.1 p) = vt p) →
            ∀ p < ts.length, vt (applySubst (solveStep ts obs acc c).1 p) = vt p) := by
        unfold solveStep
        split
        · rename_i i j
          by_cases hn : lastPos ts i < ts.length ∧ lastPos ts j < ts.length
          · have hsides : EqSides ts (.tEq i j : TraceFormula Sig) (lastPos ts i) (lastPos ts j) :=
              ⟨i, j, rfl, hn.1, hn.2, rfl, rfl⟩
            simp only [hn, and_self, ite_true]
            by_cases hab : applySubst acc.1 (lastPos ts i) = applySubst acc.1 (lastPos ts j)
            · simp only [hab, ite_true]
              exact ⟨g, ⟨[], by simp⟩, .inr ⟨_, _, hsides, hab⟩, fun _ h => h, fun _ h => .inl h,
                fun _ _ h => h⟩
            · simp only [hab, ite_false]
              have hi := g.1 (lastPos ts i)
              have hj := g.1 (lastPos ts j)
              have hin := g.2 _ hn.1
              have hjn := g.2 _ hn.2
              split
              · refine ⟨goodSubst_snoc g hj hab hjn, ⟨_, rfl⟩, .inr ⟨_, _, hsides, ?_⟩,
                  fun _ h => h, fun _ h => .inl h, fun vt hvt hacc p hp => ?_⟩
                · simp [applySubst_append, applySubst_single]
                · simp only [applySubst_append, applySubst_single]
                  split
                  · rename_i hp'
                    calc vt (applySubst acc.1 (lastPos ts j)) = vt (lastPos ts j) := hacc _ hn.2
                      _ = vt (lastPos ts i) := (hvt _ _ hsides).symm
                      _ = vt (applySubst acc.1 (lastPos ts i)) := (hacc _ hn.1).symm
                      _ = vt (applySubst acc.1 p) := by rw [hp']
                      _ = vt p := hacc p hp
                  · exact hacc p hp
              · refine ⟨goodSubst_snoc g hi (Ne.symm hab) hin, ⟨_, rfl⟩,
                  .inr ⟨_, _, hsides, ?_⟩, fun _ h => h, fun _ h => .inl h,
                  fun vt hvt hacc p hp => ?_⟩
                · simp [applySubst_append, applySubst_single, hab]
                · simp only [applySubst_append, applySubst_single]
                  split
                  · rename_i hp'
                    calc vt (applySubst acc.1 (lastPos ts i)) = vt (lastPos ts i) := hacc _ hn.1
                      _ = vt (lastPos ts j) := hvt _ _ hsides
                      _ = vt (applySubst acc.1 (lastPos ts j)) := (hacc _ hn.2).symm
                      _ = vt (applySubst acc.1 p) := by rw [hp']
                      _ = vt p := hacc p hp
                  · exact hacc p hp
          · simp only [hn, ite_false]
            exact ⟨g, ⟨[], by simp⟩, .inl (by simp), fun _ h => by simp [h],
              fun d h => by simpa using h, fun _ _ h => h⟩
        · exact ⟨g, ⟨[], by simp⟩, .inl (by simp), fun _ h => by simp [h],
            fun d h => by simpa using h, fun _ _ h => h⟩
      obtain ⟨sg, ⟨al₁, hal₁⟩, sc, sacc, sout, sval⟩ := step
      obtain ⟨rg, ⟨al₂, hal₂⟩, rc, racc, rout, rval⟩ :=
        solveTimeEqs_fold ts obs cs (solveStep ts obs acc c) sg
      simp only [List.foldl_cons]
      refine ⟨rg, ⟨al₁ ++ al₂, by rw [hal₂, hal₁, List.append_assoc]⟩, fun d hd => ?_,
        fun d hd => racc d (sacc d hd), fun d hd => ?_, fun vt hvt hacc => ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · rcases sc with h | ⟨a, b, hs, he⟩
          · exact .inl (racc _ h)
          · refine .inr ⟨a, b, hs, ?_⟩
            rw [hal₂, applySubst_append, applySubst_append, he]
        · exact rc d hd
      · rcases rout d hd with h | h
        · rcases sout d h with h' | rfl
          · exact .inl h'
          · exact .inr List.mem_cons_self
        · exact .inr (List.mem_cons_of_mem _ h)
      · exact rval vt (fun d hd => hvt d (List.mem_cons_of_mem _ hd))
          (sval vt (hvt c List.mem_cons_self) hacc)

/-! ## The slots -/

theorem mem_foldl_pushNew (x : Nat) :
    ∀ (l acc : List Nat), x ∈ l.foldl pushNew acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | y :: l, acc => by
      rw [List.foldl_cons, mem_foldl_pushNew x l, List.mem_cons]
      unfold pushNew
      split
      · rename_i h
        constructor
        · rintro (h1 | h1)
          · exact .inl h1
          · exact .inr (.inr h1)
        · rintro (h1 | h1 | h1)
          · exact .inl h1
          · exact .inl (h1 ▸ h)
          · exact .inr h1
      · simp only [List.mem_append, List.mem_singleton]; tauto

/-- **The slots have the observations' time points**, after the substitution. -/
theorem obs_mem_slotPositions {n : Nat} {al : List (Nat × Nat)} {obs : List Nat}
    {others : List Bool} {conseq : List Nat} {o : Nat} (ho : o ∈ obs) :
    applySubst al o ∈ slotPositions n al obs others conseq := by
  unfold slotPositions
  simp only []
  refine (mem_foldl_pushNew _ _ _).mpr (.inl ?_)
  split
  · exact (mem_foldl_pushNew _ _ _).mpr (.inl ((mem_foldl_pushNew _ _ _).mpr
      (.inr (List.mem_map_of_mem ho))))
  · exact (mem_foldl_pushNew _ _ _).mpr (.inr (List.mem_map_of_mem ho))

/-- **The slots have every time point of the prefix**, after a good substitution, where another
conjunct mentions a time point. -/
theorem kept_mem_slotPositions {n : Nat} {al : List (Nat × Nat)} (g : GoodSubst n al)
    {obs : List Nat} {others : List Bool} {conseq : List Nat} (hm : others.any id = true)
    {p : Nat} (hp : p < n) :
    applySubst al p ∈ slotPositions n al obs others conseq := by
  unfold slotPositions
  simp only [hm, ite_true]
  refine (mem_foldl_pushNew _ _ _).mpr (.inl ((mem_foldl_pushNew _ _ _).mpr (.inr ?_)))
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (g.2 p hp), by simp [g.1 p]⟩

/-- **The slots have every time point of the prefix the consequent mentions**, after a good
substitution. -/
theorem conseq_mem_slotPositions {n : Nat} {al : List (Nat × Nat)} (g : GoodSubst n al)
    {obs : List Nat} {others : List Bool} {conseq : List Nat} {p : Nat} (hc : p ∈ conseq)
    (hp : p < n) :
    applySubst al p ∈ slotPositions n al obs others conseq := by
  unfold slotPositions
  simp only []
  refine (mem_foldl_pushNew _ _ _).mpr (.inr (List.mem_filter.mpr ⟨List.mem_map_of_mem hc, ?_⟩))
  simp only [List.contains_iff_mem, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨g.2 p hp, g.1 p⟩

/-- A slot of a position the slots have is below their number, and stands for the position. -/
theorem slotAt_spec {al : List (Nat × Nat)} {slots : List Nat} {p : Nat}
    (h : applySubst al p ∈ slots) :
    (slotAt al slots p).val < slots.length ∧
      slots.getD (slotAt al slots p).val 0 = applySubst al p := by
  have hlt : slots.idxOf (applySubst al p) < slots.length := List.idxOf_lt_length_of_mem h
  refine ⟨hlt, ?_⟩
  simp only [slotAt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_idxOf hlt]

/-- A formula with a free time point mentions a time point. -/
theorem mentionsTime_of_mem_freeTimes {c : TraceFormula Sig} {i : TimeMetaId}
    (h : i ∈ freeTimes c) : mentionsTime c = true := by
  induction c with
  | action _ _ | tLt _ _ | tEq _ _ => rfl
  | tt | ff | mEq _ _ => simp [freeTimes] at h
  | neg a ih | allM _ _ a ih | exM _ _ a ih => exact ih h
  | allT j a ih | exT j a ih =>
      simp only [freeTimes, List.mem_filter] at h; exact ih h.1
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      simp only [freeTimes, List.mem_append] at h
      simp only [mentionsTime, Bool.or_eq_true]
      exact h.elim (fun h => .inl (iha h)) (fun h => .inr (ihb h))

/-! ## The seed -/

theorem toNNF_true_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (φ : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (φ.toNNF true).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  simpa using TraceFormula.toNNF_evalT T φ true dt tv iv

theorem toNNF_false_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (φ : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (φ.toNNF false).evalT T dt tv iv ↔ ¬ φ.evalT T dt tv iv := by
  simpa using TraceFormula.toNNF_evalT T φ false dt tv iv

theorem lookup_map_mem {α β : Type} [DecidableEq α] (f : α → β) {x : α} :
    ∀ {xs : List α}, x ∈ xs → (xs.map fun y => (y, f y)).lookup x = some (f x)
  | y :: ys, h => by
      by_cases hxy : x = y
      · subst hxy; exact lookup_cons_self _ _ _
      · rw [List.map_cons, lookup_cons_ne _ _ hxy]
        exact lookup_map_mem f (by simpa [hxy] using h)

/-- **The seed of a body under its prefix means the body's negation**: some valuation realizes
the seed exactly where some values of the prefix's variables make the antecedent true and the
consequent false, on every trace of the model, where the prefix binds every free variable of the
antecedent and the consequent. -/
theorem seedOfParts_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (bs : List Binder) (hyp conseq : TraceFormula Sig)
    (hM : ∀ x, x ∈ freeMetas hyp ∨ x ∈ freeMetas conseq → x ∈ msgBinders bs)
    (hT : ∀ i, i ∈ freeTimes hyp ∨ i ∈ freeTimes conseq → i ∈ timeBinders bs) :
    (∃ vm vt, hyp.evalT registry.theory dt (tvAfter registry.theory bs vm (TraceFormula.dummyTV Sig))
        (ivAfter bs vt TraceFormula.dummyIV) ∧
      ¬ conseq.evalT registry.theory dt (tvAfter registry.theory bs vm (TraceFormula.dummyTV Sig))
        (ivAfter bs vt TraceFormula.dummyIV)) ↔
      CtxRealized registry dt (seedOfParts bs hyp conseq) := by
  -- the parts of the seed
  set T := registry.theory
  set xs := msgBinders bs
  set ts := timeBinders bs
  set obs := (conjuncts hyp).filterMap observation?
  set obsPos := obs.map fun o => lastPos ts o.2
  set rest := (conjuncts hyp).filter fun c => (observation? c).isNone
  set al := (solveTimeEqs ts obsPos rest).1
  set others := (solveTimeEqs ts obsPos rest).2
  set slots := slotPositions ts.length al obsPos (others.map mentionsTime)
    ((freeTimes conseq).map (lastPos ts))
  set σ := msgEnv xs
  set ρ := timeEnv ts al slots
  have hseed : seedOfParts bs hyp conseq =
      obs.map (fun o => Constraint.observed (renameAction σ o.1)
          (slotAt al slots (lastPos ts o.2))) ++
        others.map (fun c => .formula (canonTEqAll ((Seed.reflectFormula σ ρ xs.length slots.length
          c).toNNF true))) ++
        [.formula ((Seed.reflectFormula σ ρ xs.length slots.length conseq).toNNF false)] := rfl
  obtain ⟨g, -, hcs, -, hout, hval⟩ :=
    solveTimeEqs_fold (Sig := Sig) ts obsPos rest ([], []) (goodSubst_nil _)
  -- a conjunct's free variables are the prefix's
  have hMc : ∀ c ∈ conjuncts hyp, ∀ x ∈ freeMetas c, x ∈ xs := fun c hc x hx =>
    hM x (.inl (freeMetas_of_mem_conjuncts hc hx))
  have hTc : ∀ c ∈ conjuncts hyp, ∀ i ∈ freeTimes c, i ∈ ts := fun c hc i hi =>
    hT i (.inl (freeTimes_of_mem_conjuncts hc hi))
  -- the renaming, for valuations that agree with the prefix's values
  have rename : ∀ (tv : Sig.TermValuation) (iv : TimeValuation) (vm : Nat → Sig.GTerm)
      (vt : Nat → Nat),
      (∀ j, T.normTerm (tv ⟨j⟩) = T.normTerm (vm j)) →
      (∀ p < ts.length, applySubst al p ∈ slots → iv (slotAt al slots p) = vt p) →
      ∀ c : TraceFormula Sig, (∀ x ∈ freeMetas c, x ∈ xs) → (∀ i ∈ freeTimes c, i ∈ ts) →
        (∀ i ∈ freeTimes c, applySubst al (lastPos ts i) ∈ slots) →
        ((Seed.reflectFormula σ ρ xs.length slots.length c).evalT T dt tv iv ↔
          c.evalT T dt (tvAfter T bs vm (TraceFormula.dummyTV Sig))
            (ivAfter bs vt TraceFormula.dummyIV)) := by
    intro tv iv vm vt hm ht c hcm hct hcs'
    refine reflectFormula_evalT T dt c σ ρ _ _ tv _ iv _ (fun x hx => ?_) (fun i hi => ?_)
    · have hxs := hcm x hx
      refine ⟨.metaVar ⟨lastPos xs x⟩, lookup_map_mem _ hxs, fun z hz => ?_, ?_⟩
      · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz
        subst hz; exact lastPos_lt hxs
      · rw [GTermPattern.eval_metaVar, hm, tvAfter_mem T x bs _ _ hxs, T.normTerm_idempotent]
    · have hits := hct i hi
      have hmem := hcs' i hi
      refine ⟨slotAt al slots (lastPos ts i), lookup_map_mem (fun i => slotAt al slots
        (lastPos ts i)) hits, (slotAt_spec hmem).1, ?_⟩
      rw [ht _ (lastPos_lt hits) hmem, ivAfter_mem i bs _ _ hits]
  -- the slots have every time point a conjunct among the others or the consequent mentions
  have hslotsOthers : ∀ c ∈ others, ∀ i ∈ freeTimes c, applySubst al (lastPos ts i) ∈ slots := by
    intro c hc i hi
    have hcr : c ∈ rest := (hout c hc).resolve_left (by simp)
    have hcc : c ∈ conjuncts hyp := (List.mem_filter.mp hcr).1
    refine kept_mem_slotPositions g ?_ (lastPos_lt (hTc c hcc i hi))
    exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hc, mentionsTime_of_mem_freeTimes hi⟩
  have hslotsConseq : ∀ i ∈ freeTimes conseq, applySubst al (lastPos ts i) ∈ slots := fun i hi =>
    conseq_mem_slotPositions g (List.mem_map_of_mem hi) (lastPos_lt (hT i (.inr hi)))
  have hconsM : ∀ x ∈ freeMetas conseq, x ∈ xs := fun x hx => hM x (.inr hx)
  have hconsT : ∀ i ∈ freeTimes conseq, i ∈ ts := fun i hi => hT i (.inr hi)
  -- an observation of the antecedent, and its constraint
  have hobs : ∀ o ∈ obs, (TraceFormula.action o.1 o.2 : TraceFormula Sig) ∈ conjuncts hyp := by
    intro o ho
    obtain ⟨c, hc, hco⟩ := List.mem_filterMap.mp ho
    cases c with
    | action A i =>
        simp only [observation?, Option.some.injEq] at hco
        subst hco; exact hc
    | _ => simp [observation?] at hco
  have hobsC : ∀ o ∈ obs, Constraint.observed (renameAction σ o.1)
      (slotAt al slots (lastPos ts o.2)) = .formula ((Seed.reflectFormula σ ρ xs.length slots.length
        (.action o.1 o.2)).toNNF true) := by
    intro o ho
    have hi : o.2 ∈ ts := hTc _ (hobs o ho) o.2 (by simp [freeTimes])
    have hl : ρ.lookup o.2 = some (slotAt al slots (lastPos ts o.2)) :=
      lookup_map_mem (fun i => slotAt al slots (lastPos ts i)) hi
    simp only [Seed.reflectFormula, slotOf, hl, Option.getD_some, TraceFormula.toNNF,
      Constraint.observed]
  have hobsSlot : ∀ o ∈ obs, ∀ i ∈ freeTimes (TraceFormula.action o.1 o.2 : TraceFormula Sig),
      applySubst al (lastPos ts i) ∈ slots := by
    intro o ho i hi
    simp only [freeTimes, List.mem_singleton] at hi
    subst hi
    exact obs_mem_slotPositions (List.mem_map_of_mem ho)
  -- a conjunct is an observation, or another conjunct, or a time equation the substitution solves
  have hconj : ∀ c ∈ conjuncts hyp, (∃ o ∈ obs, c = .action o.1 o.2) ∨ c ∈ others ∨
      ∃ a b, EqSides ts c a b ∧ applySubst al a = applySubst al b := by
    intro c hc
    cases hco : observation? c with
    | some o =>
        refine .inl ⟨o, List.mem_filterMap.mpr ⟨c, hc, hco⟩, ?_⟩
        cases c with
        | action A i =>
            simp only [observation?, Option.some.injEq] at hco
            subst hco; rfl
        | _ => simp [observation?] at hco
    | none =>
        rcases hcs c (List.mem_filter.mpr ⟨hc, by simp [hco]⟩) with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
  have hothersConj : ∀ c ∈ others, c ∈ conjuncts hyp := fun c hc =>
    (List.mem_filter.mp ((hout c hc).resolve_left (by simp))).1
  rw [hseed]
  constructor
  · -- the antecedent true and the consequent false give a realization
    rintro ⟨vm, vt, hh, hcn⟩
    have hconjs := (conjuncts_evalT T dt hyp _ _).mp hh
    -- the values of the time points stay along the substitution
    have hv : ∀ p < ts.length, vt (applySubst al p) = vt p := by
      refine hval vt (fun c hc a b hs => ?_) (fun p _ => rfl)
      obtain ⟨i, j, rfl, -, -, rfl, rfl⟩ := hs
      have hcc : (TraceFormula.tEq i j : TraceFormula Sig) ∈ conjuncts hyp :=
        (List.mem_filter.mp hc).1
      have := hconjs _ hcc
      simp only [TraceFormula.evalT] at this
      rwa [ivAfter_mem i bs _ _ (hTc _ hcc i (by simp [freeTimes])),
        ivAfter_mem j bs _ _ (hTc _ hcc j (by simp [freeTimes]))] at this
    let tv : Sig.TermValuation := fun m => vm m.val
    let iv : TimeValuation := fun s => vt (slots.getD s.val 0)
    have ht : ∀ p < ts.length, applySubst al p ∈ slots → iv (slotAt al slots p) = vt p :=
      fun p hp hmem => by simp only [iv, (slotAt_spec hmem).2, hv p hp]
    refine CtxRealized.of_trace htr tv iv fun π c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    rcases List.mem_append.mp hc with hc | hc
    rotate_left 2
    · obtain rfl := List.mem_singleton.mp hc
      simp only [Constraint.holds]
      rw [toNNF_false_evalT,
        rename tv iv vm vt (fun _ => rfl) ht _ hconsM hconsT hslotsConseq]
      exact hcn
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
      rw [hobsC o ho]
      simp only [Constraint.holds]
      rw [toNNF_true_evalT,
        rename tv iv vm vt (fun _ => rfl) ht _ (hMc _ (hobs o ho)) (hTc _ (hobs o ho))
          (hobsSlot o ho)]
      exact hconjs _ (hobs o ho)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.holds]
      rw [canonTEqAll_evalT, toNNF_true_evalT,
        rename tv iv vm vt (fun _ => rfl) ht _ (hMc _ (hothersConj d hd))
          (hTc _ (hothersConj d hd)) (hslotsOthers d hd)]
      exact hconjs _ (hothersConj d hd)
  · -- a realization gives the antecedent true and the consequent false
    rintro ⟨tv, iv, π, -, hall⟩
    let vm : Nat → Sig.GTerm := fun j => tv ⟨j⟩
    let vt : Nat → Nat := fun p => iv (slotAt al slots p)
    have ht : ∀ p < ts.length, applySubst al p ∈ slots → iv (slotAt al slots p) = vt p :=
      fun _ _ _ => rfl
    refine ⟨vm, vt, (conjuncts_evalT T dt hyp _ _).mpr fun c hc => ?_, ?_⟩
    · rcases hconj c hc with ⟨o, ho, rfl⟩ | hd | ⟨a, b, ⟨i, j, rfl, -, -, rfl, rfl⟩, he⟩
      · have := hall _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun o => Constraint.observed (renameAction σ o.1)
            (slotAt al slots (lastPos ts o.2))) ho)))
        rw [hobsC o ho] at this
        simp only [Constraint.holds] at this
        rwa [toNNF_true_evalT,
          rename tv iv vm vt (fun _ => rfl) ht _ (hMc _ hc) (hTc _ hc) (hobsSlot o ho)] at this
      · have := hall _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun c => Constraint.formula (canonTEqAll
            ((Seed.reflectFormula σ ρ xs.length slots.length c).toNNF true))) hd)))
        simp only [Constraint.holds] at this
        rwa [canonTEqAll_evalT, toNNF_true_evalT,
          rename tv iv vm vt (fun _ => rfl) ht _ (hMc _ hc) (hTc _ hc)
            (hslotsOthers c hd)] at this
      · simp only [TraceFormula.evalT]
        rw [ivAfter_mem i bs _ _ (hTc _ hc i (by simp [freeTimes])),
          ivAfter_mem j bs _ _ (hTc _ hc j (by simp [freeTimes]))]
        show iv (slotAt al slots (lastPos ts i)) = iv (slotAt al slots (lastPos ts j))
        rw [slotAt, slotAt, he]
    · have := hall _ (List.mem_append_right _ (List.mem_singleton_self _))
      simp only [Constraint.holds] at this
      rwa [toNNF_false_evalT,
        rename tv iv vm vt (fun _ => rfl) ht _ hconsM hconsT hslotsConseq] at this

/-- **A trace violates a closed lemma exactly where some valuation realizes the lemma's seed**, on
every trace of the model: the seed `seedOf φ` means `φ`'s negation. -/
theorem seedOf_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry] {φ : TraceFormula Sig}
    (hc : (φ.toNNF true).closed = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    ¬ φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV ↔
      CtxRealized registry dt (seedOf φ) := by
  obtain ⟨hφM, hφT⟩ := free_nil_of_closed hc
  have hψM : freeMetas (simpGoal φ) = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    simpa [hφM] using freeMetas_simpGoal φ x hx
  have hψT : freeTimes (simpGoal φ) = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
    simpa [hφT] using freeTimes_simpGoal φ i hi
  rw [← simpGoal_evalT registry.theory dt φ]
  unfold seedOf
  split
  · rename_i hyp conseq h
    obtain ⟨hbody, hfm, hft⟩ := antecedent?_spec h
    have hψ := peelPrefix_spec (simpGoal φ)
    have hclose := closeAll_evalT registry.theory dt (peelPrefix (simpGoal φ)).2
      (peelPrefix (simpGoal φ)).1 (TraceFormula.dummyTV Sig) TraceFormula.dummyIV
    rw [hψ] at hclose
    rw [← seedOfParts_spec htr _ hyp conseq
      (fun x hx => by
        have := hfm x hx
        by_contra hn
        have : x ∈ freeMetas (simpGoal φ) := hψ ▸ (freeMetas_closeAll _ x _).mpr ⟨this, hn⟩
        simp [hψM] at this)
      (fun i hi => by
        have := hft i hi
        by_contra hn
        have : i ∈ freeTimes (simpGoal φ) := hψ ▸ (freeTimes_closeAll _ i _).mpr ⟨this, hn⟩
        simp [hψT] at this), hclose]
    simp only [hbody, not_forall, exists_prop]
  · constructor
    · intro hn
      obtain ⟨π, hπ⟩ := providers_exist htr
      refine ⟨TraceFormula.dummyTV Sig, TraceFormula.dummyIV, π, hπ, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      simp only [Constraint.holds]
      rw [toNNF_false_evalT, reflectFormula_evalT registry.theory dt (simpGoal φ) [] [] 0 0 _ _ _ _
        (fun x hx => by simp [hψM] at hx) (fun i hi => by simp [hψT] at hi)]
      exact hn
    · rintro ⟨tv, iv, π, -, hall⟩
      have := hall _ (List.mem_singleton_self _)
      simp only [Constraint.holds] at this
      rwa [toNNF_false_evalT, reflectFormula_evalT registry.theory dt (simpGoal φ) [] [] 0 0 _ _
        _ _ (fun x hx => by simp [hψM] at hx) (fun i hi => by simp [hψT] at hi)] at this

/-- **A trace that realizes the seed of a closed lemma violates the lemma.** -/
theorem violates_of_seedOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    (hc : (φ.toNNF true).closed = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : CtxRealized registry dt (seedOf φ)) :
    ¬ φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV :=
  (seedOf_spec hc htr).mpr h

/-- **A refutation of the seed proves a closed lemma over the traces the criteria `R` keep**: how
`certify` enters a goal over non-redundant traces (`enterSeed`). -/
theorem holdsNonRedundant_of_seedOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} {φ : TraceFormula Sig}
    (hc : (φ.toNNF true).closed = true)
    (h : ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → R.NonRedundant dt →
      CtxRealized registry dt (seedOf φ) → False) :
    φ.HoldsNonRedundant registry R :=
  TraceFormula.HoldsNonRedundant.intro fun dt htr hfu hn =>
    Classical.byContradiction fun hne => h dt htr hfu hn ((seedOf_spec hc htr).mp hne)

/-- **A refutation of the seed proves a closed lemma over every trace**: how `certify_all_traces`
enters a goal (`enterSeed`). -/
theorem holds_of_seedOf {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    (hc : (φ.toNNF true).closed = true)
    (h : ∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
      CtxRealized registry dt (seedOf φ) → False) :
    φ.Holds registry := fun dt htr hfu =>
  Classical.byContradiction fun hne => h dt htr hfu ((seedOf_spec hc htr).mp hne)

/-! ## The lemmas seeded in front of the seed -/

/-- A free slot of a formula with its variables renamed is the renaming of a free slot of the
formula. -/
theorem mem_freeTimeMetas_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ (φ : NNFFormula Sig) (s : TimeMetaId), s ∈ (φ.mapVars f g).freeTimeMetas →
      ∃ t ∈ φ.freeTimeMetas, s = g t
  | .tt, _, h | .ff, _, h => by simp [NNFFormula.mapVars, NNFFormula.freeTimeMetas] at h
  | .atom _ a, s, h => by
      cases a <;>
        simp only [NNFFormula.mapVars, FormulaAtom.mapVars, NNFFormula.freeTimeMetas,
          FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil,
          or_false] at h ⊢ <;>
        aesop
  | .and a b, s, h | .or a b, s, h => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTimeMetas, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨t, ht, rfl⟩ := mem_freeTimeMetas_mapVars f g a s h
        exact ⟨t, .inl ht, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := mem_freeTimeMetas_mapVars f g b s h
        exact ⟨t, .inr ht, rfl⟩
  | .allM _ _ b, s, h | .exM _ _ b, s, h => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTimeMetas] at h ⊢
      exact mem_freeTimeMetas_mapVars f g b s h
  | .allT i b, s, h | .exT i b, s, h => by
      simp only [NNFFormula.mapVars, NNFFormula.freeTimeMetas, List.mem_filter,
        decide_eq_true_eq] at h ⊢
      obtain ⟨t, ht, rfl⟩ := mem_freeTimeMetas_mapVars f g b _ h.1
      exact ⟨t, ⟨ht, fun hti => h.2 (hti ▸ rfl)⟩, rfl⟩

/-- **The lemmas seeded into a context are formulas in front of it**, each a reused lemma with its
variables moved up. -/
theorem seedLemmas_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry] :
    ∀ (lemmas : List (ReusableLemma registry)) (ctx : Ctx Sig), ∃ X,
      seedLemmas lemmas ctx = X ++ ctx ∧
        ∀ c ∈ X, ∃ L ∈ lemmas, ∃ a b, c = .formula (L.seeded a b)
  | [], ctx => ⟨[], rfl, by simp⟩
  | L :: lemmas, ctx => by
      unfold seedLemmas
      rw [List.foldl_cons]
      split
      · obtain ⟨X, hX, hXm⟩ := seedLemmas_eq lemmas ctx
        exact ⟨X, hX, fun c hc => let ⟨L', hL', h⟩ := hXm c hc;
          ⟨L', List.mem_cons_of_mem _ hL', h⟩⟩
      · obtain ⟨X, hX, hXm⟩ := seedLemmas_eq lemmas
          (.formula (L.seeded (ctxTermCeil ctx) (ctxSlotCeil ctx)) :: ctx)
        refine ⟨X ++ [.formula (L.seeded (ctxTermCeil ctx) (ctxSlotCeil ctx))], ?_, fun c hc => ?_⟩
        · exact hX.trans (by simp)
        · rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨L', hL', h⟩ := hXm c hc
            exact ⟨L', List.mem_cons_of_mem _ hL', h⟩
          · exact ⟨L, List.mem_cons_self, _, _, List.mem_singleton.mp hc⟩

end Tamalean.Metatheory.Refutation.Seed
