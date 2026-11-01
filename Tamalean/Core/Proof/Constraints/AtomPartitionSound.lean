module

public import Tamalean.Engine.Proof.Constraints.AtomPartition
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
public import Mathlib.Data.Finset.Basic

/-!
# Splitting an equation over nonces: the proofs

That the enumeration of the ways to identify nonces is sound and complete.  The code they are about
is in `AtomPartition.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Assignments -/

section Assignments

variable {α β : Type} [DecidableEq α]

theorem mem_repsOf {A : List (α × α)} {r : α} : r ∈ repsOf A ↔ (r, r) ∈ A := by
  simp only [repsOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, hp, hr⟩
    split_ifs at hr with hxy
    cases hr
    simp only at hxy
    subst hxy
    exact hp
  · intro h
    exact ⟨(r, r), h, by simp⟩

/-- A valuation-consistent assignment: every element is assigned a representative of the same
value, and distinct representatives have distinct values. -/
def Canonical (v : α → β) (A : List (α × α)) : Prop :=
  (∀ p ∈ A, (p.2, p.2) ∈ A ∧ v p.1 = v p.2) ∧
    ∀ r, (r, r) ∈ A → ∀ r', (r', r') ∈ A → v r = v r' → r = r'

omit [DecidableEq α] in
/-- Adding `m ↦ r` keeps an assignment consistent when `r` has `m`'s value and is either an
existing representative or `m` itself, opening a class no existing representative has. -/
theorem canonical_snoc {v : α → β} {A : List (α × α)} {m r : α} (hA : Canonical v A)
    (hvr : v m = v r) (hr : (r, r) ∈ A ∨ (r = m ∧ ∀ a, (a, a) ∈ A → v a ≠ v m)) :
    Canonical v (A ++ [(m, r)]) := by
  obtain ⟨hA1, hA2⟩ := hA
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h1, h2⟩ := hA1 p hp
      exact ⟨List.mem_append_left _ h1, h2⟩
    · rw [List.mem_singleton] at hp
      subst hp
      refine ⟨?_, hvr⟩
      rcases hr with h | ⟨h, -⟩
      · exact List.mem_append_left _ h
      · simp only; rw [h]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · -- a representative among the new pairs is `m` itself
    have hnew : ∀ b, (b, b) ∈ A ++ [(m, r)] →
        (b, b) ∈ A ∨ (b = m ∧ ∀ a, (a, a) ∈ A → v a ≠ v m) := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact .inl hb
      · simp only [List.mem_singleton, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rcases hr with h | h
        · exact .inl h
        · exact .inr ⟨rfl, h.2⟩
    intro a ha b hb hab
    rcases hnew a ha with ha' | ⟨rfl, hfa⟩ <;> rcases hnew b hb with hb' | ⟨rfl, hfb⟩
    · exact hA2 a ha' b hb' hab
    · exact absurd hab (hfb a ha')
    · exact absurd hab.symm (hfa b hb')
    · rfl

theorem assignAux_complete (v : α → β) :
    ∀ (rest : List α) (A : List (α × α)), Canonical v A →
      ∃ B ∈ assignAux A rest, Canonical v B ∧ (∀ p ∈ A, p ∈ B) ∧ ∀ m ∈ rest, ∃ r, (m, r) ∈ B
  | [], A, hA => ⟨A, by simp [assignAux], hA, fun _ h => h, by simp⟩
  | m :: rest, A, hA => by
      -- `m`'s representative: an existing one of the same value, or `m` itself
      have key : ∃ r, r ∈ m :: repsOf A ∧ v m = v r ∧
          ((r, r) ∈ A ∨ (r = m ∧ ∀ a, (a, a) ∈ A → v a ≠ v m)) := by
        by_cases hex : ∃ r, (r, r) ∈ A ∧ v r = v m
        · obtain ⟨r, hrA, hrv⟩ := hex
          exact ⟨r, List.mem_cons_of_mem _ (mem_repsOf.mpr hrA), hrv.symm, .inl hrA⟩
        · exact ⟨m, List.mem_cons_self .., rfl, .inr ⟨rfl, fun a ha hv => hex ⟨a, ha, hv⟩⟩⟩
      obtain ⟨r, hrmem, hvr, hr⟩ := key
      obtain ⟨B, hB, hBc, hAB, hcov⟩ :=
        assignAux_complete v rest (A ++ [(m, r)]) (canonical_snoc hA hvr hr)
      refine ⟨B, ?_, hBc, fun p hp => hAB p (List.mem_append_left _ hp), ?_⟩
      · simp only [assignAux, List.mem_flatMap]
        exact ⟨r, hrmem, hB⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨r, hAB _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
        · exact hcov x hx

/-- **Completeness.**  For every value function, a consistent assignment covering the list is
among the enumerated ones. -/
theorem assignments_complete (v : α → β) (ms : List α) :
    ∃ A ∈ assignments ms, Canonical v A ∧ ∀ m ∈ ms, ∃ r, (m, r) ∈ A := by
  obtain ⟨B, hB, hBc, -, hcov⟩ := assignAux_complete v ms [] ⟨by simp, by simp⟩
  exact ⟨B, hB, hBc, hcov⟩

end Assignments

/-! ## Substitution lemmas -/

namespace GTermPatternRename

/-- Substituting metavariables by metavariables adds no fresh name. -/
theorem freshCeil_subst_zero (σ : TermMetaId → Sig.GTermPattern)
    (hσ : ∀ id, (σ id).freshCeil = 0) :
    ∀ p : Sig.GTermPattern, p.freshCeil = 0 → (p.subst σ).freshCeil = 0 := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; exact hσ id
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func]
      show GTermPattern.freshCeilList (args.map (GTermPattern.subst σ)) = 0
      have hall : ∀ a ∈ args, (a.subst σ).freshCeil = 0 := fun a ha =>
        ih a ha (Nat.le_zero.mp (h ▸ GTermPattern.freshCeil_le_of_mem ha))
      clear ih h
      induction args with
      | nil => rfl
      | cons a as iha =>
          simp only [List.map_cons, GTermPattern.freshCeilList]
          rw [hall a (List.mem_cons_self ..), iha (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
          rfl

/-- A metavariable of a substituted pattern comes from the substitute of one of its own. -/
theorem mem_metas_subst (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ (p.subst σ).metas → ∃ m ∈ p.metas, x ∈ (σ m).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro h; exact ⟨id, by simp, h⟩
  | fresh _ | const _ => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap,
        List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := h
      obtain ⟨m, hm, hxm⟩ := ih a ha hx
      exact ⟨m, by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩, hxm⟩

end GTermPatternRename

/-! ## Representatives -/

theorem repOf_mem {A : List (TermMetaId × TermMetaId)} {m r : TermMetaId} (h : (m, r) ∈ A) :
    (m, repOf A m) ∈ A := by
  unfold repOf
  split
  · rename_i p hfind
    have hp := List.mem_of_find?_eq_some hfind
    have h1 : p.1 = m := by simpa using List.find?_some hfind
    rw [← h1]
    exact hp
  · rename_i hnone
    exact absurd (List.find?_eq_none.mp hnone _ h) (by simp)

theorem mem_insertByVal {m x : TermMetaId} :
    ∀ {l : List TermMetaId}, x ∈ insertByVal m l ↔ x = m ∨ x ∈ l
  | [] => by simp [insertByVal]
  | y :: ys => by
      unfold insertByVal
      split
      · simp
      · simp only [List.mem_cons, mem_insertByVal]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem mem_sortByVal {x : TermMetaId} : ∀ {l : List TermMetaId}, x ∈ sortByVal l ↔ x ∈ l
  | [] => by simp [sortByVal]
  | y :: ys => by simp [sortByVal, mem_insertByVal, mem_sortByVal]

/-! ## The identifications an equation admits -/

/-- **Soundness of the enumeration.**  Under a valuation satisfying `l = r` that sends its
metavariables to fresh names, some fitting assignment identifies exactly the metavariables of
equal value: its pairs denote equal terms and its distinct representatives distinct ones. -/
theorem fittingAssignments_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs, T.normTerm (uv.1.eval tv) ≠ T.normTerm (uv.2.eval tv))
    {fresh : List TermMetaId} (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    {l r : Sig.GTermPattern} (heq : T.normTerm (l.eval tv) = T.normTerm (r.eval tv))
    {As : List (List (TermMetaId × TermMetaId))}
    (h : fittingAssignments T defs n neqs fresh l r = some As) :
    ∃ A ∈ As, (∀ p ∈ A, T.normTerm (tv p.1) = T.normTerm (tv p.2)) ∧
      ∀ a, (a, a) ∈ A → ∀ b, (b, b) ∈ A → a ≠ b → T.normTerm (tv a) ≠ T.normTerm (tv b) := by
  simp only [fittingAssignments, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  split at h
  · rename_i hc
    obtain ⟨⟨hl0, hr0⟩, hms⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    let v : TermMetaId → Sig.GTerm := fun m => T.normTerm (tv m)
    obtain ⟨A, hA, ⟨hA1, hA2⟩, hcov⟩ := assignments_complete v (eqMetas l r)
    have hmsOf : ∀ m, m ∈ l.metas ++ r.metas → m ∈ eqMetas l r := fun m hm =>
      mem_sortByVal.mpr (List.mem_eraseDups.mpr hm)
    -- every covered metavariable has its representative's value, and that is a representative
    have hrep : ∀ m ∈ eqMetas l r, (repOf A m, repOf A m) ∈ A ∧ v m = v (repOf A m) := by
      intro m hm
      obtain ⟨r0, hr0⟩ := hcov m hm
      exact hA1 _ (repOf_mem hr0)
    refine ⟨A, List.mem_filter.mpr ⟨hA, ?_⟩, fun p hp => (hA1 p hp).2, ?_⟩
    · simp only [assignmentFits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨fun a ha b hb => ?_, ?_⟩
      · by_cases hk : knownDistinct defs n neqs a b = true
        · refine .inr fun hab => knownDistinct_sound T tv hdefs n hneqs hk ?_
          exact (hrep a ha).2.trans (hab ▸ (hrep b hb).2.symm)
        · exact .inl (by simpa using hk)
      · -- the substituted sides are over representatives only
        have hsub : ∀ x ∈ (l.subst (assignSubst A)).metas ++ (r.subst (assignSubst A)).metas,
            ∃ m ∈ eqMetas l r, x = repOf A m := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨m, hm, hxm⟩ := GTermPatternRename.mem_metas_subst _ l hx
            simp only [assignSubst, GTermPattern.metas_metaVar, List.mem_singleton] at hxm
            exact ⟨m, hmsOf m (List.mem_append_left _ hm), hxm⟩
          · obtain ⟨m, hm, hxm⟩ := GTermPatternRename.mem_metas_subst _ r hx
            simp only [assignSubst, GTermPattern.metas_metaVar, List.mem_singleton] at hxm
            exact ⟨m, hmsOf m (List.mem_append_right _ hm), hxm⟩
        have hval : ∀ p : Sig.GTermPattern, (∀ m ∈ p.metas, m ∈ eqMetas l r) →
            T.normTerm ((p.subst (assignSubst A)).eval tv) = T.normTerm (p.eval tv) := by
          intro p hp
          rw [GTermPattern.eval_subst]
          apply normEval_congr
          intro id hid
          simp only [assignSubst, GTermPattern.eval_metaVar]
          exact ((hrep id (hp id hid)).2).symm
        have hz : ∀ id, (assignSubst (Sig := Sig) A id).freshCeil = 0 := fun _ => rfl
        apply openEq_of_freshInjective T
          (GTermPatternRename.freshCeil_subst_zero _ hz l hl0)
          (GTermPatternRename.freshCeil_subst_zero _ hz r hr0) tv
        · intro x hx
          obtain ⟨m, hm, rfl⟩ := hsub x hx
          obtain ⟨k, hk⟩ := hfresh m (hms m hm)
          exact ⟨k, (hrep m hm).2.symm.trans hk⟩
        · intro a ha b hb hab
          obtain ⟨ma, hma, rfl⟩ := hsub a ha
          obtain ⟨mb, hmb, rfl⟩ := hsub b hb
          exact hA2 _ (hrep ma hma).1 _ (hrep mb hmb).1 hab
        · rw [hval l (fun m hm => hmsOf m (List.mem_append_left _ hm)),
            hval r (fun m hm => hmsOf m (List.mem_append_right _ hm))]
          exact heq
    · intro a ha b hb hne hab
      exact hne (hA2 a ha b hb hab)
  · simp at h

end Tamalean.Core.Refutation.Checker
