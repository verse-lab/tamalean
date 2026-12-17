module

public import Tamalean.Engine.Search.Guarded
public import Tamalean.Metatheory.Search.SeedSound
public import Tamalean.Metatheory.Search.CoveredSlots
import Tamalean.Metatheory.Search.GuardsMatch

/-!
# The seed of a guarded lemma covers its slots

The solved check's negated action `¬A@#s` at a slot that nothing anchors has a move, or does not
occur, at every leaf the search reaches from a seed that covers the free slots of its formulas with
an action (`SlotsCovered`, `SearchReachable.slotsCovered`).  This module shows that the seed of a
lemma with the reused lemmas seeded into it covers them, before `certify` writes it in normal form,
for a closed lemma that is guarded as Tamarin asks (`TraceFormula.guardedB`):
`SlotsCovered.of_certifySeed`.

The seed's free slots are the slots of the time points of the lemma's universal prefix
(`Seed.seedOf`), and a guarded lemma guards each of them: an action of the antecedent at it, or a
chain of time equations of the antecedent to such a time point.  The seed has the action as an
observation, and solves the equations by substitution (`solveTimeEqs`), so that each time point of
the prefix has the slot of an observation: its class has an observed action, which anchors it.
The proof follows the seed's construction:

* **`simpGoal`** keeps a formula guarded (`guardedB_simpGoal`): it drops trivial equations, which
  guard nothing, and `True`, which is no guard; a conjunct it turns into an action or an equation
  is one guard more.
* **`peelPrefix`**: the prefix of a guarded formula with an antecedent is a block of universals
  that the antecedent's guards guard (`blockGuardedB_peelPrefix`).
* **`solveTimeEqs`**: a time equation of the antecedent between two time points of the prefix
  makes their positions one (`solveTimeEqs_solves`), and so every time point the guards guard has
  the position of an observation's (`rooted_of_blockGuardedB`).
* **`reflectFormula`, `toNNF`, `canonTEqAll`**: a free slot of a formula of the seed is the slot of
  a free time point of the conjunct it comes from (`mem_freeTimes_reflectFormula`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Seed
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Seed

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Tamarin's pass over the equations -/

theorem ruStep_subset {α : Type} [DecidableEq α] (ug : List α) (st : List α × List α) :
    ruStep ug st ⊆ ug := by
  simp only [ruStep]
  split
  · exact List.filter_sublist.subset
  · split
    · exact List.filter_sublist.subset
    · exact List.Subset.refl _

/-- **The pass keeps fewer variables from fewer**: a step from a part of the variables leaves a
part of what it leaves from all of them. -/
theorem ruStep_mono {α : Type} [DecidableEq α] {ug' ug : List α} (h : ug' ⊆ ug)
    (st : List α × List α) : ruStep ug' st ⊆ ruStep ug st := by
  have cov : ∀ vs : List α, (!vs.any ug.contains) = true → (!vs.any ug'.contains) = true := by
    intro vs hv
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
      List.contains_iff_mem] at hv ⊢
    exact fun y hy hy' => hv y hy (h hy')
  intro x hx
  unfold ruStep at hx ⊢
  by_cases h1 : (!st.1.any ug.contains) = true
  · simp only [h1, cov _ h1, ite_true, List.mem_filter] at hx ⊢
    exact ⟨h hx.1, hx.2⟩
  · simp only [h1, ite_false, Bool.false_eq_true] at hx ⊢
    by_cases h2 : (!st.2.any ug.contains) = true
    · simp only [h2, ite_true, List.mem_filter]
      by_cases h1' : (!st.1.any ug'.contains) = true
      · simp only [h1', ite_true, List.mem_filter] at hx
        refine ⟨h hx.1, ?_⟩
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
          List.contains_iff_mem] at h1'
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem,
          Bool.eq_false_iff, ne_eq]
        exact fun hxs => h1' x hxs hx.1
      · simp only [h1', cov _ h2, ite_false, Bool.false_eq_true, ite_true, List.mem_filter] at hx
        exact ⟨h hx.1, hx.2⟩
    · simp only [h2, ite_false, Bool.false_eq_true]
      exact h (ruStep_subset ug' st (by unfold ruStep; exact hx))

theorem remainingUnguarded_mono {α : Type} [DecidableEq α] :
    ∀ (ps : List (List α × List α)) {ug' ug : List α}, ug' ⊆ ug →
      remainingUnguarded ug' ps ⊆ remainingUnguarded ug ps
  | [], _, _, h => h
  | st :: ps, _, _, h => by
      rw [remainingUnguarded_cons, remainingUnguarded_cons]
      exact remainingUnguarded_mono ps (ruStep_mono h st)

/-- **More equations leave fewer variables unguarded.** -/
theorem remainingUnguarded_sublist {α : Type} [DecidableEq α]
    {ps ps' : List (List α × List α)} (h : ps.Sublist ps') :
    ∀ ug : List α, remainingUnguarded ug ps' ⊆ remainingUnguarded ug ps := by
  induction h with
  | slnil => intro ug; exact List.Subset.refl _
  | cons st _ ih =>
      intro ug x hx
      rw [remainingUnguarded_cons] at hx
      exact ih ug (remainingUnguarded_mono _ (ruStep_subset ug st) hx)
  | cons_cons st _ ih =>
      intro ug
      rw [remainingUnguarded_cons, remainingUnguarded_cons]
      exact ih _

/-- An equation with one side twice guards nothing. -/
theorem ruStep_self {α : Type} [DecidableEq α] (ug vs : List α) : ruStep ug (vs, vs) = ug := by
  simp only [ruStep]
  split
  · exact filter_contains_of_disjoint ‹_›
  · rfl

/-- **The equations with one side twice change nothing.** -/
theorem remainingUnguarded_filter_ne {α : Type} [DecidableEq α] :
    ∀ (ug : List α) (ps : List (List α × List α)),
      remainingUnguarded ug (ps.filter fun p => p.1 != p.2) = remainingUnguarded ug ps
  | _, [] => rfl
  | ug, (a, b) :: ps => by
      rw [List.filter_cons]
      split
      · rw [remainingUnguarded_cons, remainingUnguarded_cons, remainingUnguarded_filter_ne]
      · rename_i h
        have hab : a = b := by simpa using h
        subst hab
        rw [remainingUnguarded_cons, ruStep_self, remainingUnguarded_filter_ne]

/-! ## `simpGoal` keeps a formula guarded -/

theorem renamePat_nil (p : Sig.GTermPattern) : renamePat [] p = p := by
  induction p using GTermPattern.inductionOn with
  | metaVar x => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      rw [renamePat, renamePats_eq, List.map_congr_left ih]
      simp

theorem flatMap_conjuncts_andGoal {β : Type} (f : TraceFormula Sig → List β) (hf : f .tt = [])
    (a b : TraceFormula Sig) :
    (conjuncts (andGoal a b)).flatMap f = (conjuncts a).flatMap f ++ (conjuncts b).flatMap f := by
  unfold andGoal
  split <;> simp [conjuncts, hf]

theorem filterMap_conjuncts_andGoal {β : Type} (f : TraceFormula Sig → Option β)
    (hf : f .tt = none) (a b : TraceFormula Sig) :
    (conjuncts (andGoal a b)).filterMap f =
      (conjuncts a).filterMap f ++ (conjuncts b).filterMap f := by
  unfold andGoal
  split <;> simp [conjuncts, hf]

/-- **`simpGoal` keeps every action guard of the conjuncts.** -/
theorem actionVars_simpGoal : ∀ (φ : TraceFormula Sig) (v : Binder),
    v ∈ (conjuncts φ).flatMap actionVars → v ∈ (conjuncts (simpGoal φ)).flatMap actionVars
  | .and a b, v, hv => by
      rw [simpGoal, flatMap_conjuncts_andGoal _ rfl]
      simp only [conjuncts, List.flatMap_append, List.mem_append] at hv ⊢
      exact hv.imp (actionVars_simpGoal a v) (actionVars_simpGoal b v)
  | .action A i, v, hv => by simpa [simpGoal] using hv
  | .tt, _, hv | .ff, _, hv | .tLt _ _, _, hv | .tEq _ _, _, hv | .mEq _ _, _, hv
  | .neg _, _, hv | .or _ _, _, hv | .imp _ _, _, hv | .allM _ _ _, _, hv | .exM _ _ _, _, hv
  | .allT _ _, _, hv | .exT _ _, _, hv => by simp [conjuncts, actionVars] at hv

/-- **`simpGoal` keeps every equation guard of the conjuncts with two sides apart**, in order: it
drops an equation whose two sides are one, and turns no other conjunct into one. -/
theorem eqSides_simpGoal : ∀ φ : TraceFormula Sig,
    (((conjuncts φ).filterMap eqSides?).filter fun p => p.1 != p.2).Sublist
      ((conjuncts (simpGoal φ)).filterMap eqSides?)
  | .and a b => by
      rw [simpGoal, filterMap_conjuncts_andGoal _ rfl]
      simp only [conjuncts, List.filterMap_append, List.filter_append]
      exact (eqSides_simpGoal a).append (eqSides_simpGoal b)
  | .tEq i j => by
      by_cases hij : i = j
      · subst hij
        simp [conjuncts, eqSides?]
      · simp only [simpGoal, hij, ite_false]
        exact List.filter_sublist
  | .mEq a b => by
      by_cases hab : renamePat [] a = renamePat [] b
      · rw [renamePat_nil, renamePat_nil] at hab
        subst hab
        simp [conjuncts, eqSides?]
      · simp only [simpGoal, hab, ite_false]
        exact List.filter_sublist
  | .tt | .ff | .action _ _ | .tLt _ _ | .neg _ | .or _ _ | .imp _ _ | .allM _ _ _ | .exM _ _ _
  | .allT _ _ | .exT _ _ => List.nil_sublist _

/-- **`simpGoal` keeps a block guarded**: the conjuncts it leaves have every action guard and
every equation guard with two sides apart, and an equation with one side twice guards nothing. -/
theorem blockGuardedB_simpGoal {vs : List Binder} {φ : TraceFormula Sig}
    (h : blockGuardedB vs φ = true) : blockGuardedB vs (simpGoal φ) = true := by
  simp only [blockGuardedB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h ⊢
  refine ⟨h.1, List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_⟩
  have hsub : (vs.filter fun v => !((conjuncts (simpGoal φ)).flatMap actionVars).contains v) ⊆
      vs.filter fun v => !((conjuncts φ).flatMap actionVars).contains v := by
    intro y hy
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem,
      Bool.eq_false_iff, ne_eq] at hy ⊢
    exact ⟨hy.1, fun h' => hy.2 (actionVars_simpGoal φ y h')⟩
  have := remainingUnguarded_sublist (eqSides_simpGoal φ) _ (remainingUnguarded_mono _ hsub hx)
  rw [remainingUnguarded_filter_ne, h.2] at this
  exact List.not_mem_nil this

/-- **A formula without a guard among its conjuncts guards no variable.** -/
theorem blockGuardedB_noGuards {vs : List Binder} {ψ : TraceFormula Sig}
    (hc : conjuncts ψ = [ψ]) (ha : actionVars ψ = []) (he : eqSides? ψ = none)
    (h : blockGuardedB vs ψ = true) : vs = [] := by
  simp only [blockGuardedB, hc, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.flatMap_cons, ha, List.flatMap_nil, List.append_nil, List.filterMap_cons, he,
    List.filterMap_nil] at h
  simpa [remainingUnguarded] using h.2

theorem restGuardedB_of_guardedB : ∀ ψ : TraceFormula Sig, ψ.guardedB = true →
    restGuardedB ψ = true
  | .and a b, h => by
      simp only [TraceFormula.guardedB, Bool.and_eq_true] at h
      simp only [restGuardedB, Bool.and_eq_true]
      exact ⟨restGuardedB_of_guardedB a h.1, restGuardedB_of_guardedB b h.2⟩
  | .tt, _ | .ff, _ | .action _ _, _ | .tLt _ _, _ | .tEq _ _, _ | .mEq _ _, _ => by
      simp [restGuardedB]
  | .neg _, h | .or _ _, h | .imp _ _, h | .allM _ _ _, h | .exM _ _ _, h | .allT _ _, h
  | .exT _ _, h => by simpa [restGuardedB, TraceFormula.guardedB] using h

theorem guardedB_andGoal {a b : TraceFormula Sig} (ha : a.guardedB = true)
    (hb : b.guardedB = true) : (andGoal a b).guardedB = true := by
  unfold andGoal
  split <;> simp_all [TraceFormula.guardedB]

theorem guardedB_impGoal {a b : TraceFormula Sig} (ha : a.guardedB = true)
    (hb : b.guardedB = true) : (impGoal a b).guardedB = true := by
  unfold impGoal
  split <;> simp_all [TraceFormula.guardedB]

theorem restGuardedB_andGoal {a b : TraceFormula Sig} (ha : restGuardedB a = true)
    (hb : restGuardedB b = true) : restGuardedB (andGoal a b) = true := by
  unfold andGoal
  split <;> simp_all [restGuardedB]

/-- A block of existentials ends at a formula that is no existential: its guards guard the block,
and its other conjuncts are guarded. -/
theorem exBlockB_of_not_ex {vs : List Binder} : ∀ {ψ : TraceFormula Sig},
    (∀ s x b, ψ ≠ .exM s x b) → (∀ i b, ψ ≠ .exT i b) →
      exBlockB vs ψ = (blockGuardedB vs ψ && restGuardedB ψ)
  | .exM s x b, h, _ => absurd rfl (h s x b)
  | .exT i b, _, h => absurd rfl (h i b)
  | .and a b, _, _ => by simp [exBlockB, restGuardedB, Bool.and_assoc]
  | .tt, _, _ | .ff, _, _ | .action _ _, _, _ | .tLt _ _, _, _ | .tEq _ _, _, _
  | .mEq _ _, _, _ => by simp [exBlockB, restGuardedB]
  | .neg _, _, _ | .or _ _, _, _ | .imp _ _, _, _ | .allM _ _ _, _, _ | .allT _ _, _, _ => by
      simp [exBlockB, restGuardedB, Bool.and_assoc]

/-- **The block of existentials of a formula that is no existential, under `simpGoal`**: what
`simpGoal` leaves is an existential only where no conjunct of the formula guards anything. -/
theorem exBlockB_simpGoal_of_not_ex {φ : TraceFormula Sig} (hm : ∀ s x b, φ ≠ .exM s x b)
    (ht : ∀ i b, φ ≠ .exT i b) (hR : restGuardedB φ = true → restGuardedB (simpGoal φ) = true)
    {vs : List Binder} (hvs : vs ≠ []) (h : exBlockB vs φ = true) :
    exBlockB vs (simpGoal φ) = true := by
  rw [exBlockB_of_not_ex hm ht, Bool.and_eq_true] at h
  have hb := blockGuardedB_simpGoal h.1
  cases hψ : simpGoal φ with
  | exM s x b => rw [hψ] at hb; exact absurd (blockGuardedB_noGuards rfl rfl rfl hb) hvs
  | exT i b => rw [hψ] at hb; exact absurd (blockGuardedB_noGuards rfl rfl rfl hb) hvs
  | _ =>
      rw [exBlockB_of_not_ex (by simp) (by simp), ← hψ, hb, hR h.2]
      rfl

/-- **`simpGoal` keeps a formula guarded**, with its blocks of universals and of existentials and
the conjuncts of an antecedent that are no guards. -/
theorem guardedB_simpGoal_all : ∀ φ : TraceFormula Sig,
    (φ.guardedB = true → (simpGoal φ).guardedB = true) ∧
    (∀ vs, vs ≠ [] → allBlockB vs φ = true → allBlockB vs (simpGoal φ) = true) ∧
    (∀ vs, vs ≠ [] → exBlockB vs φ = true → exBlockB vs (simpGoal φ) = true) ∧
    (restGuardedB φ = true → restGuardedB (simpGoal φ) = true) := by
  intro φ
  induction φ with
  | tt | ff | action _ _ | tLt _ _ =>
      exact ⟨fun h => h, fun _ _ h => h, fun _ _ h => h, fun h => h⟩
  | tEq i j =>
      have hR : restGuardedB (.tEq i j : TraceFormula Sig) = true →
          restGuardedB (simpGoal (.tEq i j : TraceFormula Sig)) = true := fun _ => by
        simp only [simpGoal]; split <;> rfl
      refine ⟨fun _ => by simp only [simpGoal]; split <;> rfl, fun _ _ h => by simp [allBlockB] at h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | mEq a b =>
      have hR : restGuardedB (.mEq a b : TraceFormula Sig) = true →
          restGuardedB (simpGoal (.mEq a b : TraceFormula Sig)) = true := fun _ => by
        simp only [simpGoal]; split <;> rfl
      refine ⟨fun _ => by simp only [simpGoal]; split <;> rfl, fun _ _ h => by simp [allBlockB] at h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | neg a iha =>
      have hG : (TraceFormula.neg a).guardedB = true → (simpGoal (.neg a)).guardedB = true :=
        fun h => by simpa [simpGoal, TraceFormula.guardedB] using iha.1 (by simpa [TraceFormula.guardedB] using h)
      have hR : restGuardedB (.neg a) = true → restGuardedB (simpGoal (.neg a)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      exact ⟨hG, fun _ _ h => by simp [allBlockB] at h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | and a b iha ihb =>
      have hG : (TraceFormula.and a b).guardedB = true → (simpGoal (.and a b)).guardedB = true :=
        fun h => by
          simp only [TraceFormula.guardedB, Bool.and_eq_true] at h
          exact guardedB_andGoal (iha.1 h.1) (ihb.1 h.2)
      have hR : restGuardedB (.and a b) = true → restGuardedB (simpGoal (.and a b)) = true :=
        fun h => by
          simp only [restGuardedB, Bool.and_eq_true] at h
          exact restGuardedB_andGoal (iha.2.2.2 h.1) (ihb.2.2.2 h.2)
      exact ⟨hG, fun _ _ h => by simp [allBlockB] at h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | or a b iha ihb =>
      have hG : (TraceFormula.or a b).guardedB = true → (simpGoal (.or a b)).guardedB = true :=
        fun h => by
          simp only [TraceFormula.guardedB, Bool.and_eq_true] at h
          simp only [simpGoal, TraceFormula.guardedB, Bool.and_eq_true]
          exact ⟨iha.1 h.1, ihb.1 h.2⟩
      have hR : restGuardedB (.or a b) = true → restGuardedB (simpGoal (.or a b)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      exact ⟨hG, fun _ _ h => by simp [allBlockB] at h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | imp a b iha ihb =>
      have hG : (TraceFormula.imp a b).guardedB = true → (simpGoal (.imp a b)).guardedB = true :=
        fun h => by
          simp only [TraceFormula.guardedB, Bool.and_eq_true] at h
          exact guardedB_impGoal (iha.1 h.1) (ihb.1 h.2)
      have hR : restGuardedB (.imp a b) = true → restGuardedB (simpGoal (.imp a b)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      refine ⟨hG, fun vs hvs h => ?_,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
      -- the block ends at the implication: its antecedent is no `True`, since it guards the block
      simp only [allBlockB, Bool.and_eq_true] at h
      obtain ⟨⟨hb, hr⟩, hg⟩ := h
      have hb' := blockGuardedB_simpGoal hb
      simp only [simpGoal]
      unfold impGoal
      split
      · rename_i heq
        rw [heq] at hb'
        exact absurd (blockGuardedB_noGuards rfl rfl rfl hb') hvs
      · simp only [allBlockB, hb', iha.2.2.2 hr, ihb.1 hg, Bool.and_self]
  | allM s x b ih =>
      have hG : (TraceFormula.allM s x b).guardedB = true →
          (simpGoal (.allM s x b)).guardedB = true := fun h =>
        ih.2.1 [.msg x] (List.cons_ne_nil _ _) h
      have hR : restGuardedB (.allM s x b) = true → restGuardedB (simpGoal (.allM s x b)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      exact ⟨hG, fun vs _ h => ih.2.1 (vs ++ [.msg x]) (by simp) h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | allT i b ih =>
      have hG : (TraceFormula.allT i b).guardedB = true →
          (simpGoal (.allT i b)).guardedB = true := fun h =>
        ih.2.1 [.time i] (List.cons_ne_nil _ _) h
      have hR : restGuardedB (.allT i b) = true → restGuardedB (simpGoal (.allT i b)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      exact ⟨hG, fun vs _ h => ih.2.1 (vs ++ [.time i]) (by simp) h,
        fun _ hvs h => exBlockB_simpGoal_of_not_ex (by simp) (by simp) hR hvs h, hR⟩
  | exM s x b ih =>
      have hG : (TraceFormula.exM s x b).guardedB = true →
          (simpGoal (.exM s x b)).guardedB = true := fun h =>
        ih.2.2.1 [.msg x] (List.cons_ne_nil _ _) h
      have hR : restGuardedB (.exM s x b) = true → restGuardedB (simpGoal (.exM s x b)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      exact ⟨hG, fun _ _ h => by simp [allBlockB] at h, fun vs _ h => ih.2.2.1 (vs ++ [.msg x]) (by simp) h, hR⟩
  | exT i b ih =>
      have hG : (TraceFormula.exT i b).guardedB = true →
          (simpGoal (.exT i b)).guardedB = true := fun h =>
        ih.2.2.1 [.time i] (List.cons_ne_nil _ _) h
      have hR : restGuardedB (.exT i b) = true → restGuardedB (simpGoal (.exT i b)) = true :=
        fun h => restGuardedB_of_guardedB _ (hG (by simpa [restGuardedB, TraceFormula.guardedB] using h))
      exact ⟨hG, fun _ _ h => by simp [allBlockB] at h, fun vs _ h => ih.2.2.1 (vs ++ [.time i]) (by simp) h, hR⟩

/-- **`simpGoal` keeps a formula guarded.** -/
theorem guardedB_simpGoal {φ : TraceFormula Sig} (h : φ.guardedB = true) :
    (simpGoal φ).guardedB = true :=
  (guardedB_simpGoal_all φ).1 h

/-! ## The prefix: a block its antecedent guards -/

theorem blockGuardedB_peelPrefix_aux : ∀ (ψ : TraceFormula Sig) (vs : List Binder)
    {hyp conseq : TraceFormula Sig}, allBlockB vs ψ = true →
      antecedent? (peelPrefix ψ).2 = some (hyp, conseq) →
      blockGuardedB (vs ++ (peelPrefix ψ).1) hyp = true
  | .allM .msg x b, vs, _, _, h, ha => by
      simp only [allBlockB] at h
      simp only [peelPrefix] at ha ⊢
      have := blockGuardedB_peelPrefix_aux b (vs ++ [.msg x]) h ha
      rwa [List.append_assoc, List.singleton_append] at this
  | .allM .fresh _ _, _, _, _, _, ha | .allM .pub _ _, _, _, _, _, ha => by
      simp [peelPrefix, antecedent?] at ha
  | .allT i b, vs, _, _, h, ha => by
      simp only [allBlockB] at h
      simp only [peelPrefix] at ha ⊢
      have := blockGuardedB_peelPrefix_aux b (vs ++ [.time i]) h ha
      rwa [List.append_assoc, List.singleton_append] at this
  | .imp a b, vs, _, _, h, ha => by
      simp only [peelPrefix, antecedent?, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      simp only [allBlockB, Bool.and_eq_true] at h
      show blockGuardedB (vs ++ []) _ = true
      rw [List.append_nil]
      exact h.1.1
  | .neg _, _, _, _, h, _ => by simp [allBlockB] at h
  | .tt, _, _, _, _, ha | .ff, _, _, _, _, ha | .action _ _, _, _, _, _, ha
  | .tLt _ _, _, _, _, _, ha | .tEq _ _, _, _, _, _, ha | .mEq _ _, _, _, _, _, ha
  | .and _ _, _, _, _, _, ha | .or _ _, _, _, _, _, ha | .exM _ _ _, _, _, _, _, ha
  | .exT _ _, _, _, _, _, ha => by simp [peelPrefix, antecedent?] at ha

/-- **The prefix of a guarded formula with an antecedent is empty, or a block of universals that
the antecedent's guards guard**: a guarded block of universals ends at an implication, and its
antecedent is the one `antecedent?` reads. -/
theorem blockGuardedB_peelPrefix {ψ : TraceFormula Sig} (hg : ψ.guardedB = true)
    {hyp conseq : TraceFormula Sig} (ha : antecedent? (peelPrefix ψ).2 = some (hyp, conseq)) :
    (peelPrefix ψ).1 = [] ∨ blockGuardedB (peelPrefix ψ).1 hyp = true := by
  cases ψ with
  | allM s x b =>
      cases s with
      | msg =>
          right
          simp only [TraceFormula.guardedB] at hg
          simp only [peelPrefix] at ha ⊢
          simpa using blockGuardedB_peelPrefix_aux b [.msg x] hg ha
      | fresh | pub => left; rfl
  | allT i b =>
      right
      simp only [TraceFormula.guardedB] at hg
      simp only [peelPrefix] at ha ⊢
      simpa using blockGuardedB_peelPrefix_aux b [.time i] hg ha
  | _ => left; rfl

/-! ## The time equations of the antecedent -/

/-- **A time equation `solveStep` solves**: between two time points of the prefix. -/
def Solvable (ts : List TimeMetaId) : TraceFormula Sig → Prop
  | .tEq i j => lastPos ts i < ts.length ∧ lastPos ts j < ts.length
  | _ => False

/-- A conjunct the step keeps is one it kept, or the one it reads, which it does not solve. -/
theorem solveStep_kept (ts : List TimeMetaId) (obs : List Nat)
    (acc : List (Nat × Nat) × List (TraceFormula Sig)) (c : TraceFormula Sig) :
    ∀ d ∈ (solveStep ts obs acc c).2, d ∈ acc.2 ∨ (d = c ∧ ¬Solvable ts c) := by
  intro d hd
  unfold solveStep at hd
  split at hd
  · rename_i i j
    by_cases hn : lastPos ts i < ts.length ∧ lastPos ts j < ts.length
    · simp only [hn, and_self, ite_true] at hd
      split at hd
      · exact .inl hd
      · split at hd <;> exact .inl hd
    · simp only [hn, ite_false, List.mem_append, List.mem_singleton] at hd
      exact hd.imp_right fun h => ⟨h, hn⟩
  · rename_i hc
    simp only [List.mem_append, List.mem_singleton] at hd
    refine hd.imp_right fun h => ⟨h, ?_⟩
    cases c with
    | tEq i j => exact absurd rfl (hc i j)
    | _ => exact id

theorem solveTimeEqs_kept (ts : List TimeMetaId) (obs : List Nat) :
    ∀ (cs : List (TraceFormula Sig)) (acc : List (Nat × Nat) × List (TraceFormula Sig)),
      ∀ d ∈ (cs.foldl (solveStep ts obs) acc).2, d ∈ acc.2 ∨ (d ∈ cs ∧ ¬Solvable ts d)
  | [], _, _, hd => .inl hd
  | c :: cs, acc, d, hd => by
      rw [List.foldl_cons] at hd
      rcases solveTimeEqs_kept ts obs cs _ d hd with h | ⟨h, hn⟩
      · rcases solveStep_kept ts obs acc c d h with h | ⟨rfl, hn⟩
        · exact .inl h
        · exact .inr ⟨List.mem_cons_self, hn⟩
      · exact .inr ⟨List.mem_cons_of_mem _ h, hn⟩

/-- **A time equation of the antecedent between two time points of the prefix makes their
positions one** after the substitution: `solveTimeEqs` keeps no such equation among the other
conjuncts. -/
theorem solveTimeEqs_solves {ts : List TimeMetaId} {obs : List Nat}
    {cs : List (TraceFormula Sig)} {i j : TimeMetaId} (hc : .tEq i j ∈ cs) (hi : i ∈ ts)
    (hj : j ∈ ts) :
    applySubst (solveTimeEqs ts obs cs).1 (lastPos ts i) =
      applySubst (solveTimeEqs ts obs cs).1 (lastPos ts j) := by
  obtain ⟨-, -, hcs, -, -, -⟩ := solveTimeEqs_fold ts obs cs ([], []) (goodSubst_nil _)
  rcases hcs _ hc with h | ⟨a, b, ⟨i', j', heq, -, -, rfl, rfl⟩, he⟩
  · rcases solveTimeEqs_kept ts obs cs ([], []) _ h with h | ⟨-, hn⟩
    · cases h
    · exact absurd ⟨lastPos_lt hi, lastPos_lt hj⟩ hn
  · obtain ⟨rfl, rfl⟩ := TraceFormula.tEq.inj heq
    exact he

/-! ## Every guarded time point has an observation's position -/

/-- **The position `p` is an observation's after the substitution `al`.** -/
def Rooted (al : List (Nat × Nat)) (obsPos : List Nat) (p : Nat) : Prop :=
  ∃ q ∈ obsPos, applySubst al p = applySubst al q

theorem mem_timeBinders_iff {i : TimeMetaId} :
    ∀ {bs : List Binder}, i ∈ timeBinders bs ↔ Binder.time i ∈ bs
  | [] => by simp [timeBinders]
  | .msg _ :: bs => by simp [timeBinders, mem_timeBinders_iff]
  | .time j :: bs => by simp [timeBinders, mem_timeBinders_iff]

/-- **Every time point of a block that the antecedent's guards guard has an observation's
position**, after the antecedent's time equations are solved (`solveTimeEqs`): an action of the
antecedent at it is an observation, and a time equation that guards it ends with one position
for its two sides (`solveTimeEqs_solves`), the other already one of an observation's
(`remainingUnguarded_closed`). -/
theorem rooted_of_blockGuardedB {bs : List Binder} {hyp : TraceFormula Sig}
    (hg : blockGuardedB bs hyp = true)
    (hT : ∀ c ∈ conjuncts hyp, ∀ i ∈ freeTimes c, i ∈ timeBinders bs) :
    ∀ i ∈ timeBinders bs, Rooted
      (solveTimeEqs (timeBinders bs)
        (((conjuncts hyp).filterMap observation?).map fun o => lastPos (timeBinders bs) o.2)
        ((conjuncts hyp).filter fun c => (observation? c).isNone)).1
      (((conjuncts hyp).filterMap observation?).map fun o => lastPos (timeBinders bs) o.2)
      (lastPos (timeBinders bs) i) := by
  set ts := timeBinders bs
  set obsPos := ((conjuncts hyp).filterMap observation?).map fun o => lastPos ts o.2
  set rest := (conjuncts hyp).filter fun c => (observation? c).isNone
  set al := (solveTimeEqs ts obsPos rest).1
  simp only [blockGuardedB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hg
  let P : Binder → Prop := fun y => ∀ i, y = .time i → Rooted al obsPos (lastPos ts i)
  have hug : ∀ y ∈ bs,
      y ∉ bs.filter (fun v => !((conjuncts hyp).flatMap actionVars).contains v) → P y := by
    intro y hy hn
    -- an action guards the variable: its time point is an observation's
    rintro i rfl
    have hc : ((conjuncts hyp).flatMap actionVars).contains (Binder.time i) = true := by
      by_contra hc
      exact hn (List.mem_filter.mpr ⟨hy, by simpa using hc⟩)
    obtain ⟨c, hc, hci⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hc)
    cases c with
    | action A j =>
        simp only [actionVars, actionFrees, List.mem_append, List.mem_map, List.mem_singleton,
          Binder.time.injEq] at hci
        rcases hci with ⟨_, -, h⟩ | rfl
        · cases h
        · exact ⟨_, List.mem_map_of_mem
            (f := fun o : GActionPattern Sig.toGActionSignature × TimeMetaId => lastPos ts o.2)
            (List.mem_filterMap.mpr ⟨_, hc, rfl⟩), rfl⟩
    | _ => simp [actionVars] at hci
  have hps : ∀ p ∈ (conjuncts hyp).filterMap eqSides?,
      (∀ y ∈ p.1 ++ p.2, y ∈ bs → P y) ∨
        ((∃ y ∈ p.1, y ∈ bs ∧ ¬ P y) ∧ ∃ y ∈ p.2, y ∈ bs ∧ ¬ P y) := by
    -- an equation: a time equation has its two sides at one position, a message equation no
    -- time point
    intro p hp
    obtain ⟨c, hc, hcp⟩ := List.mem_filterMap.mp hp
    cases c with
    | tEq i j =>
        simp only [eqSides?, Option.some.injEq] at hcp
        subst hcp
        have hi : i ∈ ts := hT _ hc i (by simp [freeTimes])
        have hj : j ∈ ts := hT _ hc j (by simp [freeTimes])
        have he : applySubst al (lastPos ts i) = applySubst al (lastPos ts j) :=
          solveTimeEqs_solves (List.mem_filter.mpr ⟨hc, rfl⟩) hi hj
        by_cases hr : Rooted al obsPos (lastPos ts i)
        · left
          intro y hy _ k hk
          subst hk
          simp only [List.cons_append, List.nil_append, List.mem_cons, Binder.time.injEq,
            List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hr
          · obtain ⟨q, hq, hrq⟩ := hr
            exact ⟨q, hq, he ▸ hrq⟩
        · right
          refine ⟨⟨.time i, by simp, mem_timeBinders_iff.mp hi, fun h => hr (h i rfl)⟩,
            .time j, by simp, mem_timeBinders_iff.mp hj, fun h => hr ?_⟩
          obtain ⟨q, hq, hrq⟩ := h j rfl
          exact ⟨q, hq, he.trans hrq⟩
    | mEq a b =>
        simp only [eqSides?, Option.some.injEq] at hcp
        subst hcp
        left
        intro y hy _ k hk
        subst hk
        simp at hy
    | _ => simp [eqSides?] at hcp
  have hcl := SolvedForm.remainingUnguarded_closed _ _ hug hps
  intro i hi
  exact hcl _ (mem_timeBinders_iff.mp hi) (by rw [hg.2]; exact List.not_mem_nil) i rfl

/-! ## The free slots of a reflected formula -/

/-- **A free slot of a reflected formula is the slot of a free time point of the formula**: a
quantifier inside it binds a slot of its own. -/
theorem mem_freeTimes_reflectFormula : ∀ (c : TraceFormula Sig)
    (σ : List (TermMetaId × Sig.GTermPattern)) (ρ : List (TimeMetaId × TimeMetaId)) (m n : Nat)
    (s : TimeMetaId), s ∈ freeTimes (Seed.reflectFormula σ ρ m n c) → ∃ i ∈ freeTimes c, s = slotOf ρ i
  | .tt, _, _, _, _, _, h | .ff, _, _, _, _, _, h | .mEq _ _, _, _, _, _, _, h => by
      simp [Seed.reflectFormula, freeTimes] at h
  | .action _ i, _, _, _, _, s, h => by
      simp only [Seed.reflectFormula, freeTimes, List.mem_singleton] at h
      exact ⟨i, by simp [freeTimes], h⟩
  | .tLt i j, _, _, _, _, s, h | .tEq i j, _, _, _, _, s, h => by
      simp only [Seed.reflectFormula, freeTimes, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨i, by simp [freeTimes], rfl⟩
      · exact ⟨j, by simp [freeTimes], rfl⟩
  | .neg a, σ, ρ, m, n, s, h => by
      obtain ⟨i, hi, rfl⟩ := mem_freeTimes_reflectFormula a σ ρ m n s h
      exact ⟨i, hi, rfl⟩
  | .and a b, σ, ρ, m, n, s, h | .or a b, σ, ρ, m, n, s, h | .imp a b, σ, ρ, m, n, s, h => by
      simp only [Seed.reflectFormula, freeTimes, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := mem_freeTimes_reflectFormula a σ ρ m n s h
        exact ⟨i, .inl hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_freeTimes_reflectFormula b σ ρ m n s h
        exact ⟨i, .inr hi, rfl⟩
  | .allM _ x b, σ, ρ, m, n, s, h | .exM _ x b, σ, ρ, m, n, s, h => by
      simp only [Seed.reflectFormula, freeTimes] at h ⊢
      exact mem_freeTimes_reflectFormula b _ ρ (m + 1) n s h
  | .allT i b, σ, ρ, m, n, s, h | .exT i b, σ, ρ, m, n, s, h => by
      simp only [Seed.reflectFormula, freeTimes, List.mem_filter, decide_eq_true_eq] at h ⊢
      obtain ⟨i', hi', rfl⟩ := mem_freeTimes_reflectFormula b σ _ m (n + 1) s h.1
      by_cases hii : i' = i
      · subst hii
        simp [slotOf] at h
      · refine ⟨i', ⟨hi', hii⟩, ?_⟩
        simp only [slotOf, lookup_cons_ne _ _ hii]

/-! ## The seed covers its slots -/

/-- **The seed of a body whose prefix's time points all have an observation's position covers its
slots**: each free slot of a formula of the seed is the slot of a time point of the prefix, and so
an observation's slot, which its observed action anchors. -/
theorem seedOfParts_slotsCovered (bs : List Binder) (hyp conseq : TraceFormula Sig)
    (hT : ∀ i, i ∈ freeTimes hyp ∨ i ∈ freeTimes conseq → i ∈ timeBinders bs)
    (hr : ∀ i ∈ timeBinders bs, Rooted
      (solveTimeEqs (timeBinders bs)
        (((conjuncts hyp).filterMap observation?).map fun o => lastPos (timeBinders bs) o.2)
        ((conjuncts hyp).filter fun c => (observation? c).isNone)).1
      (((conjuncts hyp).filterMap observation?).map fun o => lastPos (timeBinders bs) o.2)
      (lastPos (timeBinders bs) i)) :
    SlotsCovered (seedOfParts bs hyp conseq) := by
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
  obtain ⟨-, -, -, -, hout, -⟩ :=
    solveTimeEqs_fold (Sig := Sig) ts obsPos rest ([], []) (goodSubst_nil _)
  -- the slot of a time point of the prefix is an observation's, which anchors it
  have hanch : ∀ i ∈ ts, Covered (seedOfParts bs hyp conseq) (slotOf ρ i) := by
    intro i hi
    obtain ⟨q, hq, he⟩ := hr i hi
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    have hl : ρ.lookup i = some (slotAt al slots (lastPos ts i)) :=
      lookup_map_mem (fun i => slotAt al slots (lastPos ts i)) hi
    have hslot : slotOf ρ i = slotAt al slots (lastPos ts o.2) := by
      simp only [slotOf, hl, Option.getD_some, slotAt, he]
    rw [hslot, hseed]
    exact (Anchored.observed (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun o => Constraint.observed (renameAction σ o.1)
        (slotAt al slots (lastPos ts o.2))) ho)))).covered
  -- a free slot of a reflected conjunct or of the consequent is such a slot
  have hrefl : ∀ c : TraceFormula Sig, (∀ i ∈ freeTimes c, i ∈ ts) → ∀ b : Bool, ∀ s ∈
      ((Seed.reflectFormula σ ρ xs.length slots.length c).toNNF b).freeTimeMetas,
      Covered (seedOfParts bs hyp conseq) s := by
    intro c hc b s hs
    rw [freeTimeMetas_toNNF] at hs
    obtain ⟨i, hi, rfl⟩ := mem_freeTimes_reflectFormula c σ ρ _ _ s hs
    exact hanch i (hc i hi)
  intro ψ hψ _ s hs
  rw [hseed] at hψ
  rcases List.mem_append.mp hψ with hψ | hψ
  rcases List.mem_append.mp hψ with hψ | hψ
  · -- an observation: it anchors its own slot
    obtain ⟨o, ho, heq⟩ := List.mem_map.mp hψ
    simp only [Constraint.observed, Constraint.formula.injEq] at heq
    subst heq
    simp only [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas,
      List.mem_singleton] at hs
    subst hs
    rw [hseed]
    exact (Anchored.observed (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun o => Constraint.observed (renameAction σ o.1)
        (slotAt al slots (lastPos ts o.2))) ho)))).covered
  · -- another conjunct
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp hψ
    simp only [Constraint.formula.injEq] at heq
    subst heq
    have hcc : c ∈ conjuncts hyp := (List.mem_filter.mp ((hout c hc).resolve_left (by simp))).1
    exact hrefl c (fun i hi => hT i (.inl (freeTimes_of_mem_conjuncts hcc hi))) true s
      (mem_freeTimeMetas_canonTEqAll hs)
  · -- the negated consequent
    obtain rfl := Constraint.formula.inj (List.mem_singleton.mp hψ)
    exact hrefl conseq (fun i hi => hT i (.inr hi)) false s hs

/-- **The seed of a closed guarded lemma covers its slots** (`SlotsCovered`): every free slot of a
formula of the seed with an action is in the class of an observed action of the seed. -/
theorem seedOf_slotsCovered {φ : TraceFormula Sig} (hc : (φ.toNNF true).closed = true)
    (hg : φ.guardedB = true) : SlotsCovered (seedOf φ) := by
  obtain ⟨-, hφT⟩ := free_nil_of_closed hc
  have hψT : freeTimes (simpGoal φ) = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
    simpa [hφT] using freeTimes_simpGoal φ i hi
  unfold seedOf
  split
  · rename_i hyp conseq h
    obtain ⟨-, -, hft⟩ := antecedent?_spec h
    have hψ := peelPrefix_spec (simpGoal φ)
    have hT : ∀ i, i ∈ freeTimes hyp ∨ i ∈ freeTimes conseq →
        i ∈ timeBinders (peelPrefix (simpGoal φ)).1 := fun i hi => by
      have := hft i hi
      by_contra hn
      have : i ∈ freeTimes (simpGoal φ) := hψ ▸ (freeTimes_closeAll _ i _).mpr ⟨this, hn⟩
      simp [hψT] at this
    refine seedOfParts_slotsCovered _ hyp conseq hT ?_
    rcases blockGuardedB_peelPrefix (guardedB_simpGoal hg) h with hb | hb
    · intro i hi
      simp [hb, timeBinders] at hi
    · exact rooted_of_blockGuardedB hb fun c hc i hi =>
        hT i (.inl (freeTimes_of_mem_conjuncts hc hi))
  · intro ψ hψ _ s hs
    obtain rfl := Constraint.formula.inj (List.mem_singleton.mp hψ)
    rw [freeTimeMetas_toNNF] at hs
    obtain ⟨i, hi, -⟩ := mem_freeTimes_reflectFormula _ [] [] 0 0 s hs
    simp [hψT] at hi

/-! ## The lemmas seeded with it -/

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

/-- **The seed of a lemma with the reused lemmas seeded into it covers its slots**, for a closed
guarded lemma, before `certify` writes it in normal form: the seed of the lemma does
(`seedOf_slotsCovered`), and the lemmas seeded into it are closed, so they have no free slot, and
put constraints only in front, which keep every class. -/
theorem _root_.Tamalean.Metatheory.Refutation.Search.SlotsCovered.of_certifySeed
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    (hc : (φ.toNNF true).closed = true) (hg : φ.guardedB = true) :
    SlotsCovered (certifySeed φ lemmas) := by
  obtain ⟨X, hX, hXm⟩ := seedLemmas_eq lemmas (seedOf φ)
  have hseed := seedOf_slotsCovered hc hg
  unfold certifySeed
  rw [hX]
  intro ψ hψ ha s hs
  rcases List.mem_append.mp hψ with hψ | hψ
  · obtain ⟨L, -, a, b, heq⟩ := hXm _ hψ
    obtain rfl := Constraint.formula.inj heq
    obtain ⟨t, ht, -⟩ := mem_freeTimeMetas_mapVars _ _ _ s hs
    have hcl := L.closed
    simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hcl
    simp [hcl.2] at ht
  · exact (hseed ψ hψ ha s hs).append

end Tamalean.Metatheory.Refutation.Seed
