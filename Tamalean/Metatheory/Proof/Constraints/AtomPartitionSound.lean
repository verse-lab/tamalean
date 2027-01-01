module

public import Tamalean.Engine.Proof.Constraints.AtomPartition
import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
public import Tamalean.Metatheory.Theory.NameFreeGeneric
import Tamalean.Metatheory.Theory.FreshSubstSound
import Tamalean.Metatheory.Theory.ACNormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# Splitting an equation over nonces: the proofs

That the enumeration of the ways to identify nonces is sound and complete, and that the
distributions of a union's elements cover every valuation (`unionSplit_complete`).  The code they
are about is in `AtomPartition.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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
      show GTerm.freshCeilList (args.map (GTerm.subst σ)) = 0
      have hall : ∀ a ∈ args, (a.subst σ).freshCeil = 0 := fun a ha =>
        ih a ha (Nat.le_zero.mp (h ▸ GTermPattern.freshCeil_le_of_mem ha))
      clear ih h
      induction args with
      | nil => rfl
      | cons a as iha =>
          simp only [List.map_cons, GTerm.freshCeilList]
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

/-! ## The equation in parts -/

/-- **`openEq` read through valuations**: two patterns are one open term exactly when they have one
normal form under every valuation. -/
theorem openEq_iff_eval (T : GTheory Sig) {p q : Sig.GTermPattern} :
    openEq T p q = true ↔ ∀ tv, T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  refine ⟨fun h tv => openEq_sound T h tv, fun h => ?_⟩
  simp only [openEq, decide_eq_true_eq]
  rw [GTermPattern.encodeMetas_eq_eval, GTermPattern.encodeMetas_eq_eval]
  exact h _

/-- Two lists of one length are mapped to one list exactly when their elements are, position by
position. -/
private theorem map_eq_iff_zip {α β : Type _} (f g : α → β) : ∀ {as bs : List α},
    as.length = bs.length → (as.map f = bs.map g ↔ ∀ ab ∈ as.zip bs, f ab.1 = g ab.2)
  | [], [], _ => by simp
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | a :: as, b :: bs, hl => by
      simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, List.mem_cons,
        forall_eq_or_imp]
      rw [map_eq_iff_zip f g (by simpa using hl)]

/-- **At an argument-wise head**, two applications of one symbol to argument lists of one length are
one open term exactly when their arguments are, position by position. -/
theorem openEq_func_argwise (T : GTheory Sig) {f : Sig.FunSym} (hf : T.argwise f = true)
    {as bs : List Sig.GTermPattern} (hlen : as.length = bs.length) :
    openEq T (.func f as) (.func f bs) = (as.zip bs).all fun ab => openEq T ab.1 ab.2 := by
  apply Bool.eq_iff_iff.mpr
  rw [openEq_iff_eval, List.all_eq_true]
  simp only [GTermPattern.eval_func, T.argwise_sound f hf, GTerm.func.injEq, true_and,
    List.map_map]
  constructor
  · intro h ab hab
    rw [openEq_iff_eval]
    intro tv
    exact (map_eq_iff_zip _ _ hlen).mp (h tv) ab hab
  · intro h tv
    exact (map_eq_iff_zip _ _ hlen).mpr fun ab hab => (openEq_iff_eval T).mp (h ab hab) tv

/-- **Two different argument-wise heads**, or one at two arities, are never one open term. -/
theorem openEq_func_argwise_ne (T : GTheory Sig) {f g : Sig.FunSym} (hf : T.argwise f = true)
    (hg : T.argwise g = true) {as bs : List Sig.GTermPattern}
    (hne : ¬(f = g ∧ as.length = bs.length)) :
    openEq T (.func f as) (.func g bs) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have h' := (openEq_iff_eval T).mp h (fun _ => .const "")
  simp only [GTermPattern.eval_func, T.argwise_sound f hf, T.argwise_sound g hg,
    GTerm.func.injEq] at h'
  exact hne ⟨h'.1, by simpa using congrArg List.length h'.2⟩

/-- **An identification's two sides are one open term exactly when the pairs the equation splits
into are** (`argwisePairs`), and never where it splits into two different argument-wise heads: under
every substitution `σ`, which keeps the heads of applications. -/
theorem argwisePairs_openEq (T : GTheory Sig) (σ : TermMetaId → Sig.GTermPattern) :
    ∀ l r : Sig.GTermPattern, openEq T (l.subst σ) (r.subst σ) =
      match argwisePairs T.argwise l r with
      | some ps => ps.all fun pq => openEq T (pq.1.subst σ) (pq.2.subst σ)
      | none => false := by
  -- a pair left whole, or none where it is one pattern
  have hwhole : ∀ p q : Sig.GTermPattern,
      openEq T (p.subst σ) (q.subst σ) =
        match (if p = q then some [] else some [(p, q)] :
          Option (List (Sig.GTermPattern × Sig.GTermPattern))) with
        | some ps => ps.all fun pq => openEq T (pq.1.subst σ) (pq.2.subst σ)
        | none => false := by
    intro p q
    split_ifs with h
    · subst h; simp [openEq]
    · simp
  intro l
  induction l using GTermPattern.inductionOn with
  | metaVar m => intro r; cases r <;> simpa only [argwisePairs] using hwhole _ _
  | fresh k => intro r; cases r <;> simpa only [argwisePairs] using hwhole _ _
  | const c => intro r; cases r <;> simpa only [argwisePairs] using hwhole _ _
  | func f as ih =>
      intro r
      cases r with
      | metaVar m => simpa only [argwisePairs] using hwhole _ _
      | fresh k => simpa only [argwisePairs] using hwhole _ _
      | const c => simpa only [argwisePairs] using hwhole _ _
      | func g bs =>
          simp only [argwisePairs]
          by_cases haw : T.argwise f = true ∧ T.argwise g = true
          · rw [ite_eq_left (by simp [haw.1, haw.2])]
            by_cases hfg : f = g ∧ as.length = bs.length
            · rw [ite_eq_left hfg]
              obtain ⟨rfl, hlen⟩ := hfg
              rw [GTermPattern.subst_func, GTermPattern.subst_func,
                openEq_func_argwise T haw.1 (by simpa using hlen)]
              -- the arguments, position by position
              clear haw
              induction as generalizing bs with
              | nil => cases bs with
                | nil => simp [argwisePairsList]
                | cons b bs => simp at hlen
              | cons a as iha =>
                  cases bs with
                  | nil => simp at hlen
                  | cons b bs =>
                      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, argwisePairsList]
                      rw [ih a (by simp), iha (fun q hq => ih q (by simp [hq])) bs
                        (by simpa using hlen)]
                      cases argwisePairs T.argwise a b <;>
                        cases argwisePairsList T.argwise as bs <;> simp [List.all_append]
            · rw [ite_eq_right hfg, GTermPattern.subst_func, GTermPattern.subst_func,
                openEq_func_argwise_ne T haw.1 haw.2 (by simpa using hfg)]
          · rw [ite_eq_right (by simpa using haw)]
            exact hwhole _ _

/-! ## A pair, once for each grouping of its own metavariables -/

/-- **The value of an identification**: under `tv`, a pattern with the representatives of `A` for
its metavariables has the value of the pattern under `tv` read at the representatives. -/
theorem eval_subst_assignSubst (A : List (TermMetaId × TermMetaId)) (p : Sig.GTermPattern)
    (tv : Sig.TermValuation) :
    (p.subst (assignSubst A)).eval tv = p.eval fun m => tv (repOf A m) := by
  rw [GTermPattern.eval_subst]
  rfl

/-- **Transfer**: where every two metavariables of `mq` that `B` identifies `A` identifies too, two
patterns over `mq` that are one open term under `B`'s identification are one under `A`'s. -/
theorem openEq_transfer (T : GTheory Sig) {p q : Sig.GTermPattern} {mq : List TermMetaId}
    (hmq : ∀ m ∈ p.metas ++ q.metas, m ∈ mq) {A B : List (TermMetaId × TermMetaId)}
    (hAB : ∀ a ∈ mq, ∀ b ∈ mq, repOf B a = repOf B b → repOf A a = repOf A b)
    (h : openEq T (p.subst (assignSubst B)) (q.subst (assignSubst B)) = true) :
    openEq T (p.subst (assignSubst A)) (q.subst (assignSubst A)) = true := by
  rw [openEq_iff_eval] at h ⊢
  intro tv
  -- the valuation that reads `B`'s representative of a metavariable of `mq` as `A`'s
  let tv' : Sig.TermValuation := fun x =>
    match mq.find? (fun m => decide (repOf B m = x)) with
    | some m => tv (repOf A m)
    | none => tv x
  have key : ∀ m ∈ mq, tv' (repOf B m) = tv (repOf A m) := by
    intro m hm
    show (match mq.find? (fun m' => decide (repOf B m' = repOf B m)) with
      | some m' => tv (repOf A m')
      | none => tv (repOf B m)) = tv (repOf A m)
    cases hf : mq.find? (fun m' => decide (repOf B m' = repOf B m)) with
    | none => exact absurd (List.find?_eq_none.mp hf m hm) (by simp)
    | some m' =>
        have hm' := List.mem_of_find?_eq_some hf
        have heq : repOf B m' = repOf B m := by simpa using List.find?_some hf
        simp only
        rw [hAB m' hm' m hm heq]
  have hv := h tv'
  rw [eval_subst_assignSubst, eval_subst_assignSubst] at hv ⊢
  rwa [GTermPattern.eval_congr (tv₁ := fun m => tv' (repOf B m)) (tv₂ := fun m => tv (repOf A m))
      p (fun m hm => key m (hmq m (List.mem_append_left _ hm))),
    GTermPattern.eval_congr (tv₁ := fun m => tv' (repOf B m)) (tv₂ := fun m => tv (repOf A m))
      q (fun m hm => key m (hmq m (List.mem_append_right _ hm)))] at hv

/-- `samePartition`, read as a proposition. -/
theorem samePartition_iff {A B : List (TermMetaId × TermMetaId)} {ms : List TermMetaId} :
    samePartition A B ms = true ↔
      ∀ a ∈ ms, ∀ b ∈ ms, (repOf B a = repOf B b ↔ repOf A a = repOf A b) := by
  simp only [samePartition, List.all_eq_true, beq_iff_eq, decide_eq_decide]

/-- **A pair is one open term under an identification exactly when the identification groups the
pair's metavariables as one of the pair's fitting identifications does** (`pairFits`). -/
theorem pairFits_spec (T : GTheory Sig) (pq : Sig.GTermPattern × Sig.GTermPattern)
    (A : List (TermMetaId × TermMetaId)) :
    ((pairFits T pq).2.any fun B => samePartition A B (pairFits T pq).1) =
      openEq T (pq.1.subst (assignSubst A)) (pq.2.subst (assignSubst A)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairFits, List.any_eq_true, List.mem_filter]
  have hmq : ∀ m ∈ pq.1.metas ++ pq.2.metas, m ∈ eqMetas pq.1 pq.2 := fun m hm =>
    mem_sortByVal.mpr (List.mem_eraseDups.mpr hm)
  constructor
  · rintro ⟨B, ⟨-, hB⟩, hsame⟩
    exact openEq_transfer T hmq
      (fun a ha b hb hab => (samePartition_iff.mp hsame a ha b hb).mp hab) hB
  · intro h
    obtain ⟨B, hB, ⟨hB1, hB2⟩, hcov⟩ :=
      assignments_complete (fun m => repOf A m) (eqMetas pq.1 pq.2)
    have hrep : ∀ m ∈ eqMetas pq.1 pq.2,
        (repOf B m, repOf B m) ∈ B ∧ repOf A m = repOf A (repOf B m) := by
      intro m hm
      obtain ⟨r0, hr0⟩ := hcov m hm
      exact hB1 _ (repOf_mem hr0)
    have hiff : ∀ a ∈ eqMetas pq.1 pq.2, ∀ b ∈ eqMetas pq.1 pq.2,
        (repOf B a = repOf B b ↔ repOf A a = repOf A b) := by
      intro a ha b hb
      constructor
      · intro hab
        rw [(hrep a ha).2, (hrep b hb).2, hab]
      · intro hab
        exact hB2 _ (hrep a ha).1 _ (hrep b hb).1
          (by show repOf A (repOf B a) = repOf A (repOf B b)
              rw [← (hrep a ha).2, ← (hrep b hb).2, hab])
    exact ⟨B, ⟨hB, openEq_transfer T hmq (fun a ha b hb hab => (hiff a ha b hb).mpr hab) h⟩,
      samePartition_iff.mpr hiff⟩

/-- **The distinctness test over the pairs the context knows distinct** is the test over every two
metavariables. -/
theorem knownDistinctPairs_all (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (ms : List TermMetaId)
    (A : List (TermMetaId × TermMetaId)) :
    ((knownDistinctPairs defs n neqs ms).all fun ab => decide (repOf A ab.1 ≠ repOf A ab.2)) =
      (ms.all fun a => ms.all fun b =>
        !knownDistinct defs n neqs a b || decide (repOf A a ≠ repOf A b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [knownDistinctPairs, List.all_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h a ha b hb
    by_cases hk : knownDistinct defs n neqs a b = true
    · exact .inr (h (a, b) ⟨a, ha, b, ⟨hb, hk⟩, rfl⟩)
    · exact .inl (by simpa using hk)
  · rintro h _ ⟨a, ha, b, ⟨hb, hk⟩, rfl⟩
    rcases h a ha b hb with h | h
    · simp [hk] at h
    · exact h

/-- **The checker's test of an identification is `assignmentFits`**, on the pairs `l = r` splits
into. -/
theorem assignmentFitsPairs_eq (T : GTheory Sig) {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {neqs : List (Sig.GTermPattern × Sig.GTermPattern)} {ms : List TermMetaId}
    {l r : Sig.GTermPattern} {ps : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : argwisePairs T.argwise l r = some ps) (A : List (TermMetaId × TermMetaId)) :
    assignmentFitsPairs (knownDistinctPairs defs n neqs ms) (ps.map (pairFits T)) A =
      assignmentFits T defs n neqs ms l r A := by
  simp only [assignmentFitsPairs, assignmentFits, knownDistinctPairs_all,
    argwisePairs_openEq T (assignSubst A) l r, h, List.all_map, Function.comp_def, pairFits_spec]

/-- **No identification fits an equation that splits into two different argument-wise heads.** -/
theorem assignmentFits_of_argwisePairs_none (T : GTheory Sig)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)} {ms : List TermMetaId}
    {l r : Sig.GTermPattern} (h : argwisePairs T.argwise l r = none)
    (A : List (TermMetaId × TermMetaId)) :
    assignmentFits T defs n neqs ms l r A = false := by
  simp only [assignmentFits, argwisePairs_openEq T (assignSubst A) l r, h, Bool.and_false]

/-! ## Names as atoms -/

theorem patNamesList_eq (ps : List Sig.GTermPattern) : patNamesList ps = ps.flatMap patNames := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [patNamesList, ih]

theorem patNames_func (f : Sig.FunSym) (args : List Sig.GTermPattern) :
    patNames (.func f args) = args.flatMap patNames := by
  rw [← patNamesList_eq]; rfl

theorem replaceNamesList_eq (tbl : List (TermMetaId × Sig.GTermPattern))
    (ps : List Sig.GTermPattern) : replaceNamesList tbl ps = ps.map (replaceNames tbl) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [replaceNamesList, ih]

theorem replaceNames_func (tbl : List (TermMetaId × Sig.GTermPattern)) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) :
    replaceNames tbl (.func f args) = .func f (args.map (replaceNames tbl)) := by
  rw [← replaceNamesList_eq]; rfl

/-- A name of a pattern is a fresh or a public name. -/
theorem name_of_mem_patNames {x : Sig.GTermPattern} :
    ∀ {p : Sig.GTermPattern}, x ∈ patNames p → (∃ n, x = .fresh n) ∨ ∃ c, x = .const c := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => simp [patNames]
  | fresh n => intro h; simp only [patNames, List.mem_singleton] at h; exact .inl ⟨n, h⟩
  | const c => intro h; simp only [patNames, List.mem_singleton] at h; exact .inr ⟨c, h⟩
  | func f args ih =>
      intro h
      rw [patNames_func, List.mem_flatMap] at h
      obtain ⟨a, ha, hx⟩ := h
      exact ih a ha hx

section Table

/-- The table's entries: names of the list, at metavariables from `k` on. -/
theorem mem_nameTableAux : ∀ {k : Nat} {ps : List Sig.GTermPattern} {e : TermMetaId × Sig.GTermPattern},
    e ∈ nameTableAux k ps → e.2 ∈ ps ∧ k ≤ e.1.val
  | _, [], _, h => by simp [nameTableAux] at h
  | k, p :: ps, e, h => by
      unfold nameTableAux at h
      split at h
      · have := mem_nameTableAux h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨List.mem_cons_self .., le_refl _⟩
        · have := mem_nameTableAux h
          exact ⟨List.mem_cons_of_mem _ this.1, by omega⟩

/-- Every name of the list has an entry. -/
theorem nameTableAux_complete : ∀ {k : Nat} {ps : List Sig.GTermPattern} {x : Sig.GTermPattern},
    x ∈ ps → ∃ e ∈ nameTableAux k ps, e.2 = x
  | _, [], _, h => by simp at h
  | k, p :: ps, x, h => by
      unfold nameTableAux
      split
      · rename_i hp
        rcases List.mem_cons.mp h with rfl | h
        · exact nameTableAux_complete hp
        · exact nameTableAux_complete h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · obtain ⟨e, he, hx⟩ := nameTableAux_complete (k := k + 1) h
          exact ⟨e, List.mem_cons_of_mem _ he, hx⟩

/-- Two entries with one metavariable or one name are one. -/
theorem nameTableAux_inj : ∀ {k : Nat} {ps : List Sig.GTermPattern}
    {e e' : TermMetaId × Sig.GTermPattern}, e ∈ nameTableAux k ps → e' ∈ nameTableAux k ps →
    (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'
  | _, [], _, _, h, _, _ => by simp [nameTableAux] at h
  | k, p :: ps, e, e', h, h', hee => by
      unfold nameTableAux at h h'
      by_cases hp : p ∈ ps
      · simp only [hp, ↓reduceIte] at h h'
        exact nameTableAux_inj h h' hee
      · simp only [hp, ↓reduceIte] at h h'
        rcases List.mem_cons.mp h with rfl | h <;> rcases List.mem_cons.mp h' with rfl | h'
        · rfl
        · have := mem_nameTableAux h'
          exfalso
          rcases hee with hee | hee
          · have := congrArg TermMetaId.val hee; simp at this; omega
          · simp only at hee; exact hp (by rw [hee]; exact this.1)
        · have := mem_nameTableAux h
          exfalso
          rcases hee with hee | hee
          · have := congrArg TermMetaId.val hee; simp at this; omega
          · simp only at hee; exact hp (by rw [← hee]; exact this.1)
        · exact nameTableAux_inj h h' hee

theorem namesBase_gt : ∀ {ms : List TermMetaId} {m : TermMetaId}, m ∈ ms → m.val < namesBase ms
  | [], _, h => by simp at h
  | x :: xs, m, h => by
      simp only [namesBase]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := namesBase_gt h; omega

variable {sp : Bool} {l r : Sig.GTermPattern}

theorem nameTable_inj {e e' : TermMetaId × Sig.GTermPattern} (he : e ∈ nameTable sp l r)
    (he' : e' ∈ nameTable sp l r) (hee : e.1 = e'.1 ∨ e.2 = e'.2) : e = e' :=
  nameTableAux_inj he he' hee

theorem nameTable_mem {e : TermMetaId × Sig.GTermPattern} (he : e ∈ nameTable sp l r) :
    e.2 ∈ patNames l ++ patNames r ∧ joinable sp e.2 = true ∧
      ∀ m ∈ l.metas ++ r.metas, m ≠ e.1 := by
  have h := mem_nameTableAux he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h.1
  refine ⟨h1, h2, fun m hm hme => ?_⟩
  have := namesBase_gt hm
  rw [hme] at this
  omega

end Table

section Lookup

variable {tbl : List (TermMetaId × Sig.GTermPattern)}

theorem find?_eq_of_inj {P : TermMetaId × Sig.GTermPattern → Bool}
    (hinj : ∀ e ∈ tbl, ∀ e' ∈ tbl, P e = true → P e' = true → e = e')
    {e : TermMetaId × Sig.GTermPattern} (he : e ∈ tbl) (hP : P e = true) :
    tbl.find? P = some e := by
  cases h : tbl.find? P with
  | none => exact absurd hP (by simpa using List.find?_eq_none.mp h e he)
  | some x => rw [hinj x (List.mem_of_find?_eq_some h) e he (List.find?_some h) hP]

/-- The name the metavariable of an entry stands for is the entry's. -/
theorem nameOf_of_mem (hinj : ∀ e ∈ tbl, ∀ e' ∈ tbl, e.1 = e'.1 → e = e')
    {e : TermMetaId × Sig.GTermPattern} (he : e ∈ tbl) : nameOf tbl e.1 = e.2 := by
  unfold nameOf
  rw [find?_eq_of_inj (fun x hx y hy h1 h2 => hinj x hx y hy (by simp_all)) he (by simp)]

theorem nameOf_of_not_mem {m : TermMetaId} (h : ∀ e ∈ tbl, e.1 ≠ m) :
    nameOf tbl m = .metaVar m := by
  unfold nameOf
  rw [List.find?_eq_none.mpr (fun e he => by simpa using h e he)]

theorem nameOf_of_any_false {m : TermMetaId} (h : (tbl.any fun e => decide (e.1 = m)) = false) :
    nameOf tbl m = .metaVar m :=
  nameOf_of_not_mem fun e he hm => by
    simp only [List.any_eq_false, decide_eq_true_eq] at h
    exact h e he hm

theorem nameVar_some {x : Sig.GTermPattern} {m : TermMetaId} (h : nameVar tbl x = some m) :
    ∃ e ∈ tbl, e.1 = m ∧ e.2 = x := by
  unfold nameVar at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, rfl, by simpa using List.find?_some he⟩

theorem nameVar_none {x : Sig.GTermPattern} (h : nameVar tbl x = none) : ∀ e ∈ tbl, e.2 ≠ x := by
  unfold nameVar at h
  intro e he hx
  have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) e he
  simp [hx] at this

/-- **Replacing the names keeps the value**, read with the names the metavariables stand for. -/
theorem eval_replaceNames (hinj : ∀ e ∈ tbl, ∀ e' ∈ tbl, e.1 = e'.1 → e = e')
    (tv : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, (∀ e ∈ tbl, ∀ m ∈ p.metas, m ≠ e.1) →
      (replaceNames tbl p).eval (fun m => (nameOf tbl m).eval tv) = p.eval tv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      simp only [replaceNames, GTermPattern.eval_metaVar]
      rw [nameOf_of_not_mem fun e he hm => h e he m (by simp) hm.symm]
      rfl
  | fresh n =>
      intro _
      simp only [replaceNames]
      cases hv : nameVar tbl (.fresh n) with
      | none => rfl
      | some m =>
          obtain ⟨e, he, rfl, hx⟩ := nameVar_some hv
          simp only [Option.map_some, Option.getD_some, GTermPattern.eval_metaVar]
          rw [nameOf_of_mem hinj he, hx]
  | const c =>
      intro _
      simp only [replaceNames]
      cases hv : nameVar tbl (.const c) with
      | none => rfl
      | some m =>
          obtain ⟨e, he, rfl, hx⟩ := nameVar_some hv
          simp only [Option.map_some, Option.getD_some, GTermPattern.eval_metaVar]
          rw [nameOf_of_mem hinj he, hx]
  | func f args ih =>
      intro h
      rw [replaceNames_func, GTermPattern.eval_func, GTermPattern.eval_func, List.map_map]
      congr 1
      refine List.map_congr_left fun a ha => ih a ha fun e he m hm => h e he m ?_
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨a, ha, hm⟩

/-- A metavariable of the replaced pattern is one of the pattern's or stands for a name. -/
theorem mem_metas_replaceNames {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ (replaceNames tbl p).metas → x ∈ p.metas ∨ ∃ e ∈ tbl, e.1 = x := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; exact .inl (by simpa [replaceNames] using h)
  | fresh n =>
      intro h
      simp only [replaceNames] at h
      cases hv : nameVar tbl (.fresh n) with
      | none => simp [hv] at h
      | some m =>
          simp only [hv, Option.map_some, Option.getD_some, GTermPattern.metas_metaVar,
            List.mem_singleton] at h
          obtain ⟨e, he, rfl, -⟩ := nameVar_some hv
          exact .inr ⟨e, he, h.symm⟩
  | const c =>
      intro h
      simp only [replaceNames] at h
      cases hv : nameVar tbl (.const c) with
      | none => simp [hv] at h
      | some m =>
          simp only [hv, Option.map_some, Option.getD_some, GTermPattern.metas_metaVar,
            List.mem_singleton] at h
          obtain ⟨e, he, rfl, -⟩ := nameVar_some hv
          exact .inr ⟨e, he, h.symm⟩
  | func f args ih =>
      intro h
      rw [replaceNames_func, GTermPattern.metas_func, List.mem_flatMap] at h
      obtain ⟨b, hb, hx⟩ := h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rcases ih a ha hx with h | h
      · exact .inl (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, h⟩)
      · exact .inr h

end Lookup

section Replaced

variable {tbl : List (TermMetaId × Sig.GTermPattern)}

/-- A name of the replaced pattern is one of the pattern's that the table does not replace. -/
theorem mem_patNames_replaceNames {x : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, x ∈ patNames (replaceNames tbl p) →
      x ∈ patNames p ∧ nameVar tbl x = none := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => simp [replaceNames, patNames]
  | fresh n =>
      intro h
      simp only [replaceNames] at h
      cases hv : nameVar tbl (.fresh n) with
      | none =>
          simp only [hv, Option.map_none, Option.getD_none, patNames, List.mem_singleton] at h
          subst h; exact ⟨by simp [patNames], hv⟩
      | some m => simp [hv, patNames] at h
  | const c =>
      intro h
      simp only [replaceNames] at h
      cases hv : nameVar tbl (.const c) with
      | none =>
          simp only [hv, Option.map_none, Option.getD_none, patNames, List.mem_singleton] at h
          subst h; exact ⟨by simp [patNames], hv⟩
      | some m => simp [hv, patNames] at h
  | func f args ih =>
      intro h
      rw [replaceNames_func, patNames_func, List.flatMap_map, List.mem_flatMap] at h
      obtain ⟨a, ha, hx⟩ := h
      obtain ⟨h1, h2⟩ := ih a ha hx
      exact ⟨by rw [patNames_func, List.mem_flatMap]; exact ⟨a, ha, h1⟩, h2⟩

theorem constructorOnly_replaceNames :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true →
      (replaceNames tbl p).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n =>
      intro _; simp only [replaceNames]
      cases nameVar tbl (.fresh n) <;> rfl
  | const c =>
      intro _; simp only [replaceNames]
      cases nameVar tbl (.const c) <;> rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [replaceNames_func, GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

end Replaced

/-- A pattern without fresh names among its names has none. -/
theorem freshCeil_zero_of_patNames :
    ∀ p : Sig.GTermPattern, (∀ x ∈ patNames p, ∀ k, x ≠ .fresh k) → p.freshCeil = 0 := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n => intro h; exact absurd rfl (h _ (by simp [patNames]) n)
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      show GTerm.freshCeilList args = 0
      have hall : ∀ a ∈ args, a.freshCeil = 0 := fun a ha => ih a ha fun x hx => h x (by
        rw [patNames_func, List.mem_flatMap]; exact ⟨a, ha, hx⟩)
      clear ih h
      induction args with
      | nil => rfl
      | cons a as iha =>
          simp only [GTerm.freshCeilList]
          rw [hall a (List.mem_cons_self ..), iha (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
          rfl

/-- A pattern without names mentions none. -/
theorem nameFree_of_patNames_nil :
    ∀ p : Sig.GTermPattern, patNames p = [] → p.nameFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n => intro h; simp [patNames] at h
  | const c => intro h; simp [patNames] at h
  | func f args ih =>
      intro h
      rw [patNames_func, List.flatMap_eq_nil_iff] at h
      show GTermPattern.nameFreeList args = true
      rw [Normalization.nameFreeList_eq, List.all_eq_true]
      exact fun a ha => ih a ha (h a ha)

/-- A pattern that mentions no name has no fresh one. -/
theorem freshCeil_zero_of_nameFree :
    ∀ p : Sig.GTermPattern, p.nameFree = true → p.freshCeil = 0 := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n => intro h; simp [GTermPattern.nameFree] at h
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      have h' : args.all GTermPattern.nameFree = true := by
        rw [← Normalization.nameFreeList_eq]; exact h
      rw [List.all_eq_true] at h'
      show GTerm.freshCeilList args = 0
      have hall : ∀ a ∈ args, a.freshCeil = 0 := fun a ha => ih a ha (h' a ha)
      clear ih h h'
      induction args with
      | nil => rfl
      | cons a as iha =>
          simp only [GTerm.freshCeilList]
          rw [hall a (List.mem_cons_self ..), iha (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
          rfl

section Renaming

variable {σ : TermMetaId → Sig.GTermPattern} (hσ : ∀ m, ∃ m', σ m = .metaVar m')
include hσ

/-- Renaming metavariables keeps a pattern free of names. -/
theorem nameFree_subst : ∀ p : Sig.GTermPattern, p.nameFree = true → (p.subst σ).nameFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; obtain ⟨m', hm⟩ := hσ m; simp [hm, GTermPattern.nameFree]
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      have h' : args.all GTermPattern.nameFree = true := by
        rw [← Normalization.nameFreeList_eq]; exact h
      rw [List.all_eq_true] at h'
      rw [GTermPattern.subst_func]
      show GTermPattern.nameFreeList _ = true
      rw [Normalization.nameFreeList_eq, List.all_eq_true]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h' a₀ ha₀)

/-- Renaming metavariables keeps a pattern without destructors. -/
theorem constructorOnly_subst :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → (p.subst σ).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; obtain ⟨m', hm⟩ := hσ m; simp [hm]
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.subst_func, GTermPattern.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

end Renaming

/-- The encoding of a pattern that mentions no name has no public name. -/
theorem termConsts_encodeMetas (off : Nat) :
    ∀ p : Sig.GTermPattern, p.nameFree = true →
      Refutation.SolvedForm.termConsts (p.encodeMetas off) = [] := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; simp [GTermPattern.encodeMetas, Refutation.SolvedForm.termConsts]
  | fresh n => intro h; simp [GTermPattern.nameFree] at h
  | const c => intro h; simp [GTermPattern.nameFree] at h
  | func f args ih =>
      intro h
      have h' : args.all GTermPattern.nameFree = true := by
        rw [← Normalization.nameFreeList_eq]; exact h
      rw [List.all_eq_true] at h'
      rw [GTermPattern.encodeMetas_func, Refutation.SolvedForm.termConsts_func,
        List.flatMap_eq_nil_iff]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h' a₀ ha₀)

/-- **Exactness over names, for a generic carrier.**  If every metavariable of `p` and `q`
denotes a fresh or a public name, distinct ones distinct names, neither side mentions a name nor
applies a destructor, and the carrier is generic, then `p` and `q` denote equal terms modulo the
theory only if the open comparison identifies them: the valuation is an injective renaming of the
encoding's atoms into names the encodings do not mention. -/
theorem openEq_of_generic (T : GTheory Sig) (hg : Normalization.Generic T.normTerm)
    {p q : Sig.GTermPattern} (hp : p.nameFree = true) (hq : q.nameFree = true)
    (hpc : p.constructorOnly = true) (hqc : q.constructorOnly = true) (tv : Sig.TermValuation)
    (hatom : ∀ m ∈ p.metas ++ q.metas,
      (∃ n, T.normTerm (tv m) = .fresh n) ∨ ∃ c, T.normTerm (tv m) = .const c)
    (hinj : ∀ a ∈ p.metas ++ q.metas, ∀ b ∈ p.metas ++ q.metas,
      T.normTerm (tv a) = T.normTerm (tv b) → a = b)
    (heq : T.normTerm (p.eval tv) = T.normTerm (q.eval tv)) : openEq T p q = true := by
  classical
  let ms := p.metas ++ q.metas
  let fidx : Sig.GTerm → Nat := fun
    | .fresh n => n
    | _ => 0
  have hsum : ∀ {L : List TermMetaId} {m : TermMetaId}, m ∈ L →
      fidx (T.normTerm (tv m)) ≤ (L.map fun m => fidx (T.normTerm (tv m))).sum := by
    intro L
    induction L with
    | nil => intro m h; simp at h
    | cons x xs ih =>
        intro m h
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := ih h; omega
  obtain ⟨B, hBdef⟩ : ∃ B, B = (ms.map fun m => fidx (T.normTerm (tv m))).sum + 1 := ⟨_, rfl⟩
  have hB : ∀ m ∈ ms, ∀ n, T.normTerm (tv m) = .fresh n → n < B := by
    intro m hm n hn
    have := hsum hm
    have h2 : fidx (GTerm.fresh n) = n := rfl
    rw [hn, h2] at this
    omega
  let tv2 : Sig.TermValuation := fun m => if m ∈ ms then T.normTerm (tv m) else .fresh (m.val + B)
  let σ : Nat → Sig.GTerm := fun n => if 0 ≤ n then tv2 ⟨n - 0⟩ else .fresh n
  have hσ : ∀ k, σ k = tv2 ⟨k⟩ := fun k => by simp [σ]
  have hp0 := freshCeil_zero_of_nameFree p hp
  have hq0 := freshCeil_zero_of_nameFree q hq
  have hs : ∀ r : Sig.GTermPattern, r.freshCeil = 0 →
      (r.encodeMetas 0).substFresh σ = r.eval tv2 := fun r hr =>
    GTermPattern.encodeMetas_substFresh 0 tv2 r
      (GTermPattern.freshBelow_of_freshCeil_le r (by omega))
  have hv : ∀ r : Sig.GTermPattern, (∀ m ∈ r.metas, m ∈ ms) →
      T.normTerm (r.eval tv2) = T.normTerm (r.eval tv) := fun r hr =>
    normEval_congr T r fun id hid => by
      simp only [tv2, hr id hid, ↓reduceIte]
      exact T.normTerm_idempotent _
  have hinjσ : ∀ k k', σ k = σ k' → k = k' := by
    intro k k' h
    rw [hσ, hσ] at h
    simp only [tv2] at h
    by_cases h1 : (⟨k⟩ : TermMetaId) ∈ ms <;> by_cases h2 : (⟨k'⟩ : TermMetaId) ∈ ms <;>
      simp only [h1, h2, ↓reduceIte] at h
    · have := hinj _ h1 _ h2 h
      simpa using this
    · obtain ⟨-⟩ | _ := hatom _ h1
      · have := hB _ h1 _ h; omega
      · rename_i hc; obtain ⟨c, hc⟩ := hc; rw [hc] at h; cases h
    · obtain ⟨-⟩ | _ := hatom _ h2
      · have := hB _ h2 _ h.symm; omega
      · rename_i hc; obtain ⟨c, hc⟩ := hc; rw [hc] at h; cases h
    · simp only [GTerm.fresh.injEq] at h; omega
  have hatomσ : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c := by
    intro k
    rw [hσ]
    simp only [tv2]
    split
    · exact hatom _ (by assumption)
    · exact .inl ⟨_, rfl⟩
  have hgen := hg σ hinjσ hatomσ (p.encodeMetas 0) (q.encodeMetas 0)
    (GTermPattern.constructorOnly_encodeMetas 0 p hpc)
    (GTermPattern.constructorOnly_encodeMetas 0 q hqc)
    (fun k c _ => by simp [termConsts_encodeMetas 0 p hp, termConsts_encodeMetas 0 q hq])
    (by rw [hs p hp0, hs q hq0, hv p (fun m hm => List.mem_append_left _ hm),
        hv q (fun m hm => List.mem_append_right _ hm)]; exact heq)
  simp only [openEq, decide_eq_true_eq, hp0, hq0, Nat.max_self]
  exact hgen

/-- A name's value is itself, which normalization fixes: two names with one value are one. -/
theorem name_eval_inj (T : GTheory Sig) (tv : Sig.TermValuation) {x y : Sig.GTermPattern}
    (hx : (∃ n, x = .fresh n) ∨ ∃ c, x = .const c) (hy : (∃ n, y = .fresh n) ∨ ∃ c, y = .const c)
    (h : T.normTerm (x.eval tv) = T.normTerm (y.eval tv)) : x = y := by
  rcases hx with ⟨n, rfl⟩ | ⟨c, rfl⟩ <;> rcases hy with ⟨n', rfl⟩ | ⟨c', rfl⟩ <;>
    simp only [GTermPattern.eval_fresh, GTermPattern.eval_const, T.atomsFixed.1,
      T.atomsFixed.2] at h <;> first | cases h; rfl | cases h

/-- A metavariable of a pattern is one of the replaced pattern. -/
theorem mem_metas_replaceNames_of_mem {tbl : List (TermMetaId × Sig.GTermPattern)} {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ p.metas → x ∈ (replaceNames tbl p).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; simpa [replaceNames] using h
  | fresh _ | const _ => intro h; simp at h
  | func f args ih =>
      intro h
      rw [GTermPattern.metas_func, List.mem_flatMap] at h
      obtain ⟨a, ha, hx⟩ := h
      rw [replaceNames_func, GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨_, List.mem_map_of_mem ha, ih a ha hx⟩

/-- Every name of `l = r` that may be denoted has an entry. -/
theorem nameTable_complete {sp : Bool} {l r x : Sig.GTermPattern}
    (hx : x ∈ patNames l ++ patNames r) (hj : joinable sp x = true) :
    ∃ e ∈ nameTable sp l r, e.2 = x :=
  nameTableAux_complete (List.mem_filter.mpr ⟨hx, hj⟩)

/-! ## The identifications an equation admits -/

/-- **Soundness of the enumeration.**  Under a valuation satisfying `l = r` that sends its
metavariables to fresh or public names, as the lists `fresh` and `pub` say, some fitting assignment
identifies exactly the atoms of equal value, each read as the name it stands for (`nameOf`): its
pairs denote equal terms and its distinct representatives distinct ones. -/
theorem fittingAssignments_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs, T.normTerm (uv.1.eval tv) ≠ T.normTerm (uv.2.eval tv))
    {fresh pub : List TermMetaId} (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    (hpub : ∀ m ∈ pub, ∃ c, T.normTerm (tv m) = .const c)
    {l r : Sig.GTermPattern} (heq : T.normTerm (l.eval tv) = T.normTerm (r.eval tv))
    {tbl : List (TermMetaId × Sig.GTermPattern)} {As : List (List (TermMetaId × TermMetaId))}
    (h : fittingAssignments T defs n neqs fresh pub l r = some (tbl, As)) :
    ∃ A ∈ As, (∀ p ∈ A, T.normTerm ((nameOf tbl p.1).eval tv) =
        T.normTerm ((nameOf tbl p.2).eval tv)) ∧
      ∀ a, (a, a) ∈ A → ∀ b, (b, b) ∈ A → a ≠ b →
        T.normTerm ((nameOf tbl a).eval tv) ≠ T.normTerm ((nameOf tbl b).eval tv) := by
  unfold fittingAssignments at h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hgate
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at hgate
  obtain ⟨hms, hsp⟩ := hgate
  set sp := splitsPublic fresh l r with hspdef
  set tbl := nameTable sp l r with htbl
  set l' := replaceNames tbl l
  set r' := replaceNames tbl r
  have hid : ∀ e ∈ tbl, ∀ e' ∈ tbl, e.1 = e'.1 → e = e' := fun e he e' he' h =>
    nameTable_inj he he' (.inl h)
  let tv'' : Sig.TermValuation := fun m => (nameOf tbl m).eval tv
  let v : TermMetaId → Sig.GTerm := fun m => T.normTerm (tv'' m)
  have hmsOf : ∀ m, m ∈ l.metas ++ r.metas → m ∈ eqMetas l r := fun m hm =>
    mem_sortByVal.mpr (List.mem_eraseDups.mpr hm)
  have hfar : ∀ e ∈ tbl, ∀ m ∈ l.metas ++ r.metas, m ≠ e.1 := fun e he =>
    (nameTable_mem he).2.2
  have hl' : l'.eval tv'' = l.eval tv :=
    eval_replaceNames hid tv l fun e he m hm => hfar e he m (List.mem_append_left _ hm)
  have hr' : r'.eval tv'' = r.eval tv :=
    eval_replaceNames hid tv r fun e he m hm => hfar e he m (List.mem_append_right _ hm)
  -- a metavariable of the equation is no name's
  have hreal : ∀ m ∈ eqMetas l r, tv'' m = tv m := by
    intro m hm
    have hm' := List.mem_eraseDups.mp (mem_sortByVal.mp hm)
    show (nameOf tbl m).eval tv = tv m
    rw [nameOf_of_not_mem fun e he h => hfar e he m hm' h.symm]
    rfl
  -- the atoms: the equation's metavariables, and those standing for names
  have hatoms : ∀ a ∈ eqMetas l' r', a ∈ eqMetas l r ∨ ∃ e ∈ tbl, e.1 = a := by
    intro a ha
    rcases List.mem_append.mp (List.mem_eraseDups.mp (mem_sortByVal.mp ha)) with ha | ha
    · rcases mem_metas_replaceNames l ha with ha | ha
      · exact .inl (hmsOf a (List.mem_append_left _ ha))
      · exact .inr ha
    · rcases mem_metas_replaceNames r ha with ha | ha
      · exact .inl (hmsOf a (List.mem_append_right _ ha))
      · exact .inr ha
  have hname : ∀ e ∈ tbl, (∃ k, e.2 = .fresh k) ∨ ∃ c, e.2 = .const c := fun e he => by
    rcases List.mem_append.mp (nameTable_mem he).1 with h | h
    · exact name_of_mem_patNames h
    · exact name_of_mem_patNames h
  -- the sort of an atom is the sort of its value
  have hsort : ∀ a ∈ eqMetas l' r', (atomFresh tbl fresh a = true → ∃ k, v a = .fresh k) ∧
      (atomFresh tbl fresh a = false → ∃ c, v a = .const c) := by
    intro a ha
    rcases hatoms a ha with ha | ⟨e, he, rfl⟩
    · have hnone : tbl.find? (fun e => decide (e.1 = a)) = none :=
        List.find?_eq_none.mpr fun e he h => hfar e he a
          (List.mem_eraseDups.mp (mem_sortByVal.mp ha)) (of_decide_eq_true h).symm
      have hv : v a = T.normTerm (tv a) := by simp only [v, hreal a ha]
      simp only [atomFresh, hnone, hv, List.contains_iff_mem]
      refine ⟨fun h => hfresh a h, fun h => ?_⟩
      rcases hms a ha with h' | h'
      · exact absurd h' (by simpa using h)
      · exact hpub a h'
    · have hfind : tbl.find? (fun x => decide (x.1 = e.1)) = some e :=
        find?_eq_of_inj (fun x hx y hy h1 h2 => hid x hx y hy (by simp_all)) he (by simp)
      have hv : v e.1 = T.normTerm (e.2.eval tv) := by
        simp only [v, tv'', nameOf_of_mem hid he]
      rcases hname e he with ⟨k, hk⟩ | ⟨c, hc⟩
      · simp only [atomFresh, hfind, hk, hv, GTermPattern.eval_fresh, T.atomsFixed.1]
        exact ⟨fun _ => ⟨k, rfl⟩, fun h => by simp at h⟩
      · simp only [atomFresh, hfind, hc, hv, GTermPattern.eval_const, T.atomsFixed.2]
        exact ⟨fun h => by simp at h, fun _ => ⟨c, rfl⟩⟩
  have hsame : ∀ a ∈ eqMetas l' r', ∀ b ∈ eqMetas l' r', v a = v b →
      atomFresh tbl fresh a = atomFresh tbl fresh b := by
    intro a ha b hb hab
    cases hfa : atomFresh tbl fresh a <;> cases hfb : atomFresh tbl fresh b
    · rfl
    · obtain ⟨c, hc⟩ := (hsort a ha).2 hfa; obtain ⟨k, hk⟩ := (hsort b hb).1 hfb
      rw [hc, hk] at hab; cases hab
    · obtain ⟨k, hk⟩ := (hsort a ha).1 hfa; obtain ⟨c, hc⟩ := (hsort b hb).2 hfb
      rw [hc, hk] at hab; cases hab
    · rfl
  obtain ⟨A, hA, ⟨hA1, hA2⟩, hcov⟩ := assignments_complete v (eqMetas l' r')
  have hrep : ∀ m ∈ eqMetas l' r', (repOf A m, repOf A m) ∈ A ∧ v m = v (repOf A m) := by
    intro m hm
    obtain ⟨r0, hr0⟩ := hcov m hm
    exact hA1 _ (repOf_mem hr0)
  -- the identification is admissible
  have hadm : admissible tbl fresh (eqMetas l' r') A = true := by
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
    by_cases hab : repOf A a = repOf A b
    · have hv : v a = v b := (hrep a ha).2.trans (hab ▸ (hrep b hb).2.symm)
      have hab' : (decide (a = b) || !((tbl.any fun e => decide (e.1 = a)) &&
          tbl.any fun e => decide (e.1 = b))) = true := by
        by_cases hpa : (tbl.any fun e => decide (e.1 = a)) = true
        · by_cases hpb : (tbl.any fun e => decide (e.1 = b)) = true
          · obtain ⟨ea, hea, ha1⟩ := List.any_eq_true.mp hpa
            obtain ⟨eb, heb, hb1⟩ := List.any_eq_true.mp hpb
            have ha1 := of_decide_eq_true ha1
            have hb1 := of_decide_eq_true hb1
            have hva : v a = T.normTerm (ea.2.eval tv) := by
              simp only [v, tv'', ← ha1, nameOf_of_mem hid hea]
            have hvb : v b = T.normTerm (eb.2.eval tv) := by
              simp only [v, tv'', ← hb1, nameOf_of_mem hid heb]
            have hn := name_eval_inj T tv (hname ea hea) (hname eb heb) (hva.symm.trans
              (hv.trans hvb))
            have := nameTable_inj hea heb (.inr hn)
            simp [← ha1, ← hb1, this]
          · simp [hpb]
        · simp [hpa]
      simpa [hab, hsame a ha b hb hv] using hab'
    · simp [hab]
  -- the sides over representatives
  have hz : ∀ id, ∃ m', assignSubst (Sig := Sig) A id = .metaVar m' := fun _ => ⟨_, rfl⟩
  have hmsOf' : ∀ m, m ∈ l'.metas ++ r'.metas → m ∈ eqMetas l' r' := fun m hm =>
    mem_sortByVal.mpr (List.mem_eraseDups.mpr hm)
  have hsub : ∀ x ∈ (l'.subst (assignSubst A)).metas ++ (r'.subst (assignSubst A)).metas,
      ∃ m ∈ eqMetas l' r', x = repOf A m := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨m, hm, hxm⟩ := GTermPatternRename.mem_metas_subst _ l' hx
      simp only [assignSubst, GTermPattern.metas_metaVar, List.mem_singleton] at hxm
      exact ⟨m, hmsOf' m (List.mem_append_left _ hm), hxm⟩
    · obtain ⟨m, hm, hxm⟩ := GTermPatternRename.mem_metas_subst _ r' hx
      simp only [assignSubst, GTermPattern.metas_metaVar, List.mem_singleton] at hxm
      exact ⟨m, hmsOf' m (List.mem_append_right _ hm), hxm⟩
  have hval : ∀ p : Sig.GTermPattern, (∀ m ∈ p.metas, m ∈ eqMetas l' r') →
      T.normTerm ((p.subst (assignSubst A)).eval tv'') = T.normTerm (p.eval tv'') := by
    intro p hp
    rw [GTermPattern.eval_subst]
    apply normEval_congr
    intro id hid
    simp only [assignSubst, GTermPattern.eval_metaVar]
    exact ((hrep id (hp id hid)).2).symm
  have heq'' : T.normTerm ((l'.subst (assignSubst A)).eval tv'') =
      T.normTerm ((r'.subst (assignSubst A)).eval tv'') := by
    rw [hval l' (fun m hm => hmsOf' m (List.mem_append_left _ hm)),
      hval r' (fun m hm => hmsOf' m (List.mem_append_right _ hm)), hl', hr']
    exact heq
  have hinjv : ∀ a ∈ (l'.subst (assignSubst A)).metas ++ (r'.subst (assignSubst A)).metas,
      ∀ b ∈ (l'.subst (assignSubst A)).metas ++ (r'.subst (assignSubst A)).metas,
      T.normTerm (tv'' a) = T.normTerm (tv'' b) → a = b := by
    intro a ha b hb hab
    obtain ⟨ma, hma, rfl⟩ := hsub a ha
    obtain ⟨mb, hmb, rfl⟩ := hsub b hb
    exact hA2 _ (hrep ma hma).1 _ (hrep mb hmb).1 hab
  have hopen : openEq T (l'.subst (assignSubst A)) (r'.subst (assignSubst A)) = true := by
    rcases Bool.eq_false_or_eq_true sp with hspv | hspv
    · -- some metavariable denotes a public name: the carrier is generic
      obtain ⟨⟨hlc, hrc⟩, hgen⟩ := hsp.resolve_left (by simp [hspv])
      have hnil : ∀ p : Sig.GTermPattern, (∀ x ∈ patNames p, x ∈ patNames l ++ patNames r) →
          patNames (replaceNames tbl p) = [] := by
        intro p hp
        refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := mem_patNames_replaceNames p hx
        have hj : joinable sp x = true := by
          rcases name_of_mem_patNames hx1 with ⟨k, rfl⟩ | ⟨c, rfl⟩ <;> simp [joinable, hspv]
        obtain ⟨e, he, hex⟩ := nameTable_complete (hp x hx1) hj
        exact nameVar_none hx2 e he hex
      have hlN := nameFree_subst hz _ (nameFree_of_patNames_nil _
        (hnil l fun x hx => List.mem_append_left _ hx))
      have hrN := nameFree_subst hz _ (nameFree_of_patNames_nil _
        (hnil r fun x hx => List.mem_append_right _ hx))
      refine openEq_of_generic T (T.generic_sound hgen) hlN hrN
        (constructorOnly_subst hz _ (constructorOnly_replaceNames l hlc))
        (constructorOnly_subst hz _ (constructorOnly_replaceNames r hrc)) tv'' ?_ hinjv heq''
      intro x hx
      obtain ⟨m, hm, rfl⟩ := hsub x hx
      have hvm : T.normTerm (tv'' (repOf A m)) = v m := (hrep m hm).2.symm
      cases hfm : atomFresh tbl fresh m
      · obtain ⟨c, hc⟩ := (hsort m hm).2 hfm
        exact .inr ⟨c, hvm.trans hc⟩
      · obtain ⟨k, hk⟩ := (hsort m hm).1 hfm
        exact .inl ⟨k, hvm.trans hk⟩
    · -- every metavariable denotes a fresh name
      have hallms : ∀ m ∈ eqMetas l r, m ∈ fresh := by
        have : splitsPublic fresh l r = false := hspdef ▸ hspv
        simp only [splitsPublic, Bool.not_eq_false', List.all_eq_true,
          List.contains_iff_mem] at this
        exact this
      have hallfresh : ∀ a ∈ eqMetas l' r', atomFresh tbl fresh a = true := by
        intro a ha
        rcases hatoms a ha with ha' | ⟨e, he, rfl⟩
        · have hnone : tbl.find? (fun e => decide (e.1 = a)) = none :=
            List.find?_eq_none.mpr fun e he h => hfar e he a
              (List.mem_eraseDups.mp (mem_sortByVal.mp ha')) (of_decide_eq_true h).symm
          simp only [atomFresh, hnone, List.contains_iff_mem]
          exact hallms a ha'
        · have hfind : tbl.find? (fun x => decide (x.1 = e.1)) = some e :=
            find?_eq_of_inj (fun x hx y hy h1 h2 => hid x hx y hy (by simp_all)) he (by simp)
          have hj := (nameTable_mem he).2.1
          rw [hspv] at hj
          rcases hname e he with ⟨k, hk⟩ | ⟨c, hc⟩
          · simp [atomFresh, hfind, hk]
          · rw [hc] at hj; simp [joinable] at hj
      have hzero : ∀ p : Sig.GTermPattern, (∀ x ∈ patNames p, x ∈ patNames l ++ patNames r) →
          (replaceNames tbl p).freshCeil = 0 := by
        intro p hp
        refine freshCeil_zero_of_patNames _ fun x hx k hxk => ?_
        obtain ⟨hx1, hx2⟩ := mem_patNames_replaceNames p hx
        obtain ⟨e, he, hex⟩ := nameTable_complete (sp := sp) (hp x hx1) (by rw [hxk]; rfl)
        exact nameVar_none hx2 e he hex
      have hz' : ∀ id, (assignSubst (Sig := Sig) A id).freshCeil = 0 := fun _ => rfl
      refine openEq_of_freshInjective T
        (GTermPatternRename.freshCeil_subst_zero _ hz' l'
          (hzero l fun x hx => List.mem_append_left _ hx))
        (GTermPatternRename.freshCeil_subst_zero _ hz' r'
          (hzero r fun x hx => List.mem_append_right _ hx)) tv'' ?_ hinjv heq''
      intro x hx
      obtain ⟨m, hm, rfl⟩ := hsub x hx
      obtain ⟨k, hk⟩ := (hsort m hm).1 (hallfresh m hm)
      exact ⟨k, (hrep m hm).2.symm.trans hk⟩
  -- the context's distinctness
  have hkd : (eqMetas l r).all (fun a => (eqMetas l r).all fun b =>
      !knownDistinct defs n neqs a b || decide (repOf A a ≠ repOf A b)) = true := by
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
    by_cases hk : knownDistinct defs n neqs a b = true
    · simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      intro hab
      have hin : ∀ m ∈ eqMetas l r, m ∈ eqMetas l' r' := fun m hm => by
        rcases List.mem_append.mp (List.mem_eraseDups.mp (mem_sortByVal.mp hm)) with h | h
        · exact hmsOf' m (List.mem_append_left _ (mem_metas_replaceNames_of_mem l h))
        · exact hmsOf' m (List.mem_append_right _ (mem_metas_replaceNames_of_mem r h))
      refine knownDistinct_sound T tv hdefs n hneqs hk ?_
      have := (hrep a (hin a ha)).2.trans (hab ▸ (hrep b (hin b hb)).2.symm)
      simpa only [v, hreal a ha, hreal b hb] using this
    · simp [hk]
  have hfits : assignmentFits T defs n neqs (eqMetas l r) l' r' A = true := by
    simp only [assignmentFits, hkd, hopen, Bool.and_self]
  refine ⟨A, ?_, fun p hp => (hA1 p hp).2, fun a ha b hb hne hab => hne (hA2 a ha b hb hab)⟩
  split
  · rename_i ps hps
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hA, hadm⟩, ?_⟩
    rw [assignmentFitsPairs_eq T hps A]
    exact hfits
  · rename_i hps
    rw [assignmentFits_of_argwisePairs_none T hps A] at hfits
    cases hfits

/-- The names of the table of an equation's identifications are names of its sides. -/
theorem fittingAssignments_tbl {T : GTheory Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {neqs : List (Sig.GTermPattern × Sig.GTermPattern)} {fresh pub : List TermMetaId}
    {l r : Sig.GTermPattern} {tbl : List (TermMetaId × Sig.GTermPattern)}
    {As : List (List (TermMetaId × TermMetaId))}
    (h : fittingAssignments T defs n neqs fresh pub l r = some (tbl, As)) :
    ∀ e ∈ tbl, e.2 ∈ patNames l ++ patNames r := by
  unfold fittingAssignments at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fun e he => (nameTable_mem he).1
  · cases h

/-- The name a metavariable stands for is an entry's, or it is the metavariable. -/
theorem nameOf_cases {tbl : List (TermMetaId × Sig.GTermPattern)} {m : TermMetaId} :
    nameOf tbl m = .metaVar m ∨ ∃ e ∈ tbl, nameOf tbl m = e.2 := by
  unfold nameOf
  cases h : tbl.find? (fun e => decide (e.1 = m)) with
  | none => exact .inl rfl
  | some e => exact .inr ⟨e, List.mem_of_find?_eq_some h, rfl⟩

/-! ## Distributing a union -/

section Distributions

variable {α β : Type}

theorem mem_sublistSplits_of_perm [DecidableEq β] (v : α → β) :
    ∀ {l : List α} {P Q : List β}, (P ++ Q).Perm (l.map v) →
      ∃ sr ∈ sublistSplits l, P.Perm (sr.1.map v) ∧ Q.Perm (sr.2.map v)
  | [], P, Q, h => by
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (List.perm_nil.mp h)
      exact ⟨([], []), by simp [sublistSplits], .refl _, .refl _⟩
  | a :: l, P, Q, h => by
      have hmem : v a ∈ P ++ Q := h.symm.subset (by simp)
      rcases List.mem_append.mp hmem with hP | hQ
      · have hP' := List.perm_cons_erase hP
        have h' : (P.erase (v a) ++ Q).Perm (l.map v) :=
          (((hP'.append_right Q).symm.trans h)).cons_inv
        obtain ⟨sr, hsr, h₁, h₂⟩ := mem_sublistSplits_of_perm v h'
        exact ⟨(a :: sr.1, sr.2), List.mem_flatMap.mpr ⟨sr, hsr, by simp⟩,
          hP'.trans (h₁.cons _), h₂⟩
      · have hQ' := List.perm_cons_erase hQ
        have h' : (P ++ Q.erase (v a)).Perm (l.map v) :=
          ((List.perm_middle.symm.trans (hQ'.append_left P).symm).trans h).cons_inv
        obtain ⟨sr, hsr, h₁, h₂⟩ := mem_sublistSplits_of_perm v h'
        exact ⟨(sr.1, a :: sr.2), List.mem_flatMap.mpr ⟨sr, hsr, by simp⟩,
          h₁, hQ'.trans (h₂.cons _)⟩

theorem mem_of_mem_sublistSplits : ∀ {l : List α} {sr : List α × List α},
    sr ∈ sublistSplits l → (∀ x ∈ sr.1, x ∈ l) ∧ ∀ x ∈ sr.2, x ∈ l
  | [], sr, h => by simp [sublistSplits] at h; subst h; simp
  | a :: l, sr, h => by
      obtain ⟨sr', hsr', h⟩ := List.mem_flatMap.mp h
      have ih := mem_of_mem_sublistSplits hsr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨by simpa using fun x hx => .inr (ih.1 x hx),
          fun x hx => .tail _ (ih.2 x hx)⟩
      · exact ⟨fun x hx => .tail _ (ih.1 x hx),
          by simpa using fun x hx => .inr (ih.2 x hx)⟩

/-- **The distribution a valuation induces is enumerated**: lists of elements, none empty, that
together are the values of `l` are the values of the parts of one distribution of `l`. -/
theorem mem_distributions_of_perm [DecidableEq β] (v : α → β) :
    ∀ {L : List (List β)} {l : List α}, (∀ B ∈ L, B ≠ []) → L.flatten.Perm (l.map v) →
      ∃ d ∈ distributions L.length l, List.Forall₂ (fun B s => B.Perm (s.map v)) L d
  | [], l, _, h => by
      have : l = [] := List.map_eq_nil_iff.mp (List.perm_nil.mp h.symm)
      subst this
      exact ⟨[], by simp [distributions], .nil⟩
  | B :: L, l, hne, h => by
      obtain ⟨sr, hsr, h₁, h₂⟩ := mem_sublistSplits_of_perm v (P := B) (Q := L.flatten)
        (by simpa using h)
      obtain ⟨d, hd, hF⟩ := mem_distributions_of_perm v
        (fun B' h' => hne B' (List.mem_cons_of_mem _ h')) h₂
      have hs : sr.1 ≠ [] := by
        rintro hs
        rw [hs] at h₁
        exact hne B List.mem_cons_self (List.perm_nil.mp h₁)
      refine ⟨sr.1 :: d, List.mem_flatMap.mpr ⟨sr, hsr, ?_⟩, .cons h₁ hF⟩
      simp [hs, List.isEmpty_iff, hd]

theorem mem_of_mem_distributions : ∀ {n : Nat} {l : List α} {d : List (List α)},
    d ∈ distributions n l → ∀ s ∈ d, ∀ x ∈ s, x ∈ l
  | 0, l, d, h => by
      simp only [distributions] at h
      split at h
      · simp at h; subst h; simp
      · simp at h
  | n + 1, l, d, h => by
      obtain ⟨sr, hsr, h⟩ := List.mem_flatMap.mp h
      split at h
      · simp at h
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp h
        have hl := mem_of_mem_sublistSplits hsr
        intro s hs x hx
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hl.1 x hx
        · exact hl.2 x (mem_of_mem_distributions hd' s hs x hx)

theorem ne_nil_of_mem_distributions : ∀ {n : Nat} {l : List α} {d : List (List α)},
    d ∈ distributions n l → ∀ s ∈ d, s ≠ []
  | 0, l, d, h => by
      simp only [distributions] at h
      split at h
      · simp at h; subst h; simp
      · simp at h
  | n + 1, l, d, h => by
      obtain ⟨sr, -, h⟩ := List.mem_flatMap.mp h
      split at h
      · simp at h
      · rename_i hs
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp h
        intro s hs'
        rcases List.mem_cons.mp hs' with rfl | hs'
        · simpa [List.isEmpty_iff] using hs
        · exact ne_nil_of_mem_distributions hd' s hs'

theorem Forall₂.mem_zip {γ : Type} {R : α → γ → Prop} :
    ∀ {as : List α} {cs : List γ}, List.Forall₂ R as cs → ∀ p ∈ as.zip cs, R p.1 p.2
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact Forall₂.mem_zip hs p hp

end Distributions

section Unions

variable (T : GTheory Sig) {u : Sig.FunSym} (tv : Sig.TermValuation)

theorem bag_ne_nil (t : Sig.GTerm) : AC.bag u t ≠ [] := by simp [AC.bag]

/-- **The elements of a pattern's value are those of its parts' values.** -/
theorem bag_unionParts (hu : AC.UnionLaw T.normTerm u) : ∀ p : Sig.GTermPattern,
    (AC.bag u (T.normTerm (p.eval tv))).Perm
      ((unionParts u p).flatMap fun q => AC.bag u (T.normTerm (q.eval tv)))
  | .func f [a, b] => by
      by_cases hf : f = u
      · simp only [unionParts, hf, ↓reduceIte, List.flatMap_append, GTermPattern.eval_func,
          List.map_cons, List.map_nil]
        exact (hu.bag_perm _ _).trans ((bag_unionParts hu a).append (bag_unionParts hu b))
      · simp [unionParts, hf]
  | .metaVar _ | .fresh _ | .const _ | .func _ [] | .func _ [_] | .func _ (_ :: _ :: _ :: _) => by
      simp [unionParts]

/-- **The elements of a union of patterns' value are those of the patterns' values.** -/
theorem bag_unionOf (hu : AC.UnionLaw T.normTerm u) :
    ∀ {s : List Sig.GTermPattern}, s ≠ [] →
      (AC.bag u (T.normTerm ((unionOf u s).eval tv))).Perm
        (s.flatMap fun q => AC.bag u (T.normTerm (q.eval tv)))
  | [], h => absurd rfl h
  | [p], _ => by simp [unionOf]
  | p :: q :: ps, _ => by
      rw [show unionOf u (p :: q :: ps) = .func u [p, unionOf u (q :: ps)] from rfl,
        GTermPattern.eval_func, List.flatMap_cons]
      exact (hu.bag_perm _ _).trans ((List.Perm.refl _).append (bag_unionOf hu (by simp)))

variable {T tv}

/-- **A part that is one element is its value's one element.** -/
theorem bag_of_unionAtom {fresh pub : List TermMetaId}
    (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    (hpub : ∀ m ∈ pub, ∃ c, T.normTerm (tv m) = .const c) {p : Sig.GTermPattern}
    (h : unionAtom T fresh pub u p = true) :
    AC.bag u (T.normTerm (p.eval tv)) = [T.normTerm (p.eval tv)] := by
  apply AC.bag_of_not_app
  rintro ⟨a, b, hab⟩
  cases p with
  | metaVar m =>
      simp only [unionAtom, Bool.or_eq_true, List.contains_iff_mem] at h
      rcases h with h | h
      · obtain ⟨k, hk⟩ := hfresh m h
        simp [hk] at hab
      · obtain ⟨c, hc⟩ := hpub m h
        simp [hc] at hab
  | fresh n => simp [T.atomsFixed.1 n] at hab
  | const c => simp [T.atomsFixed.2 c] at hab
  | func f args =>
      simp only [unionAtom, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [GTermPattern.eval_func, T.argwise_sound f h.2] at hab
      injection hab with hf
      exact h.1 hf

theorem flatMap_bag_of_unionAtom {fresh pub : List TermMetaId}
    (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    (hpub : ∀ m ∈ pub, ∃ c, T.normTerm (tv m) = .const c) :
    ∀ {s : List Sig.GTermPattern}, (∀ q ∈ s, unionAtom T fresh pub u q = true) →
      (s.flatMap fun q => AC.bag u (T.normTerm (q.eval tv))) = s.map fun q => T.normTerm (q.eval tv)
  | [], _ => rfl
  | q :: s, h => by
      rw [List.flatMap_cons, List.map_cons, bag_of_unionAtom hfresh hpub (h q List.mem_cons_self),
        flatMap_bag_of_unionAtom hfresh hpub (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
      rfl

/-- **The distributions cover every valuation**: where `l = r` holds at a union `u`, the parts of
`r` one element each, the equations of one case of `unionCases` hold. -/
theorem unionCases_complete (hu : AC.UnionLaw T.normTerm u) {fresh pub : List TermMetaId}
    (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    (hpub : ∀ m ∈ pub, ∃ c, T.normTerm (tv m) = .const c) {l r : Sig.GTermPattern}
    (hr : (unionParts u r).all (unionAtom T fresh pub u) = true)
    (heq : T.normTerm (l.eval tv) = T.normTerm (r.eval tv)) :
    ∃ E ∈ unionCases T fresh pub u l r, ∀ e ∈ E, T.normTerm (e.1.eval tv) = T.normTerm (e.2.eval tv) := by
  set nv : Sig.GTermPattern → Sig.GTerm := fun q => T.normTerm (q.eval tv) with hnv
  set ls := unionParts u l
  set rs := unionParts u r
  have hatoms : ∀ q ∈ rs, unionAtom T fresh pub u q = true := List.all_eq_true.mp hr
  have hperm : ((ls.map fun q => AC.bag u (nv q)).flatten).Perm (rs.map nv) := by
    have hl := bag_unionParts T tv hu l
    have hr' := bag_unionParts T tv hu r
    rw [flatMap_bag_of_unionAtom hfresh hpub hatoms] at hr'
    rw [← List.flatMap_def]
    exact hl.symm.trans (heq ▸ hr')
  obtain ⟨d, hd, hF⟩ := mem_distributions_of_perm nv
    (by simpa using fun q _ => bag_ne_nil (u := u) (nv q)) hperm
  rw [List.length_map] at hd
  have hF' : List.Forall₂ (fun o s => (AC.bag u (nv o)).Perm (s.map nv)) ls d :=
    List.forall₂_map_left_iff.mp hF
  have hzip := Forall₂.mem_zip hF'
  have hsub : ∀ pd ∈ ls.zip d, ∀ q ∈ pd.2, unionAtom T fresh pub u q = true :=
    fun pd hpd q hq => hatoms q (mem_of_mem_distributions hd pd.2 (List.of_mem_zip hpd).2 q hq)
  refine ⟨(ls.zip d).map fun pd => (pd.1, unionOf u pd.2), ?_, ?_⟩
  · refine List.mem_eraseDups.mpr (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩)
    refine List.all_eq_true.mpr fun pd hpd => ?_
    by_cases ha : unionAtom T fresh pub u pd.1 = true
    · have := (hzip pd hpd).length_eq
      rw [bag_of_unionAtom hfresh hpub ha, List.length_map] at this
      simp [ha, ← this]
    · simp [ha]
  · intro e he
    obtain ⟨pd, hpd, rfl⟩ := List.mem_map.mp he
    have hne : pd.2 ≠ [] := by
      rintro h
      have := (hzip pd hpd).length_eq
      rw [h] at this
      exact bag_ne_nil (u := u) (nv pd.1) (List.length_eq_zero_iff.mp this)
    have hs := bag_unionOf T tv hu hne
    rw [flatMap_bag_of_unionAtom hfresh hpub (hsub pd hpd)] at hs
    exact hu.eq_of_perm _ _ (T.normTerm_idempotent _) (T.normTerm_idempotent _)
      ((hzip pd hpd).trans hs.symm)

theorem unionSideAt?_spec {fresh pub : List TermMetaId} {l r l₀ r₀ : Sig.GTermPattern}
    (h : unionSideAt? T fresh pub l r = some (u, l₀, r₀)) :
    u ∈ T.unions ∧ (unionParts u r₀).all (unionAtom T fresh pub u) = true ∧
      Sig.isDestructor u = false ∧ Sig.funArity u = 2 ∧ l₀ = l ∧ r₀ = r := by
  unfold unionSideAt? at h
  split at h
  · split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', beq_iff_eq] at hc
    exact ⟨hc.1.1.1, hc.2, hc.1.1.2, hc.1.2, rfl, rfl⟩
  · cases h

/-- **What the split at a union reads**: `u` is a union of the carrier, no destructor and binary,
the side distributed has parts that are one element each, and the two sides are those of the
equation, in either order. -/
theorem unionSide?_spec {fresh pub : List TermMetaId} {l r l₀ r₀ : Sig.GTermPattern}
    (h : unionSide? T fresh pub l r = some (u, l₀, r₀)) :
    u ∈ T.unions ∧ (unionParts u r₀).all (unionAtom T fresh pub u) = true ∧
      Sig.isDestructor u = false ∧ Sig.funArity u = 2 ∧
      (l₀ = l ∧ r₀ = r ∨ l₀ = r ∧ r₀ = l) := by
  unfold unionSide? at h
  cases ha : unionSideAt? T fresh pub l r with
  | some x =>
      rw [ha] at h
      cases h
      obtain ⟨hu, hat, hd, hn, rfl, rfl⟩ := unionSideAt?_spec ha
      exact ⟨hu, hat, hd, hn, .inl ⟨rfl, rfl⟩⟩
  | none =>
      rw [ha] at h
      obtain ⟨hu, hat, hd, hn, rfl, rfl⟩ := unionSideAt?_spec h
      exact ⟨hu, hat, hd, hn, .inr ⟨rfl, rfl⟩⟩

/-- **The split at a union covers every valuation** (`unionSplit`): where `l = r` holds, the
equations of one of its cases hold. -/
theorem unionSplit_complete {fresh pub : List TermMetaId}
    (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    (hpub : ∀ m ∈ pub, ∃ c, T.normTerm (tv m) = .const c) {l r : Sig.GTermPattern}
    (heq : T.normTerm (l.eval tv) = T.normTerm (r.eval tv))
    {Es : List (List (Sig.GTermPattern × Sig.GTermPattern))}
    (h : unionSplit T fresh pub l r = some Es) :
    ∃ E ∈ Es, ∀ e ∈ E, T.normTerm (e.1.eval tv) = T.normTerm (e.2.eval tv) := by
  obtain ⟨⟨u, l₀, r₀⟩, hside, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hu, hat, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := unionSide?_spec hside
  · exact unionCases_complete (T.unions_sound u hu) hfresh hpub hat heq
  · exact unionCases_complete (T.unions_sound u hu) hfresh hpub hat heq.symm

end Unions

end Tamalean.Metatheory.Refutation.Checker
