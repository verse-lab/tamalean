import Tamalean.Engine.Proof.Constraints.SortedClash
import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# Terms that cannot have the required shape: the proofs

The soundness of the closer for a term that cannot have the shape the context requires.  The code
they are about is in `SortedClash.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Heads of normal forms -/

@[simp] theorem hasHeadSubList_eq (g : Sig.FunSym) (ts : List Sig.GTerm) :
    hasHeadSubList g ts = ts.any (hasHeadSub g) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [hasHeadSubList, ih]

theorem hasHeadSub_func (g f : Sig.FunSym) (args : List Sig.GTerm) :
    hasHeadSub g (.func f args) = (decide (f = g) || args.any (hasHeadSub g)) := by
  rw [show hasHeadSub g (.func f args) = (decide (f = g) || hasHeadSubList g args) from rfl,
    hasHeadSubList_eq]

/-- No `g`-headed subterm, as computed. -/
theorem hasHeadSub_sound (g : Sig.FunSym) :
    ∀ t : Sig.GTerm, hasHeadSub g t = false → ∀ bs, ¬ (GTerm.func g bs).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _ bs h; exact GTerm.IsSubterm.not_fresh h
  | const c => intro _ bs h; exact GTerm.IsSubterm.not_const h
  | func f args ih =>
      intro hf bs h
      rw [hasHeadSub_func, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
      obtain ⟨hfg, hargs⟩ := hf
      cases h with
      | refl => exact hfg rfl
      | func ha hsub =>
          exact ih _ ha (by
            rw [List.any_eq_false] at hargs
            simpa using hargs _ ha) bs hsub

/-! ## What a pattern's normal form may look like -/

/-- A term whose normal form is an atom. -/
def IsAtomNorm (T : GTheory Sig) (t : Sig.GTerm) : Prop :=
  (T.normTerm t).IsFresh ∨ (T.normTerm t).IsConst

theorem IsAtomNorm.not_func {T : GTheory Sig} {t : Sig.GTerm} (h : IsAtomNorm T t)
    {g : Sig.FunSym} {bs : List Sig.GTerm} : T.normTerm t ≠ .func g bs := by
  intro heq
  rcases h with h | h <;> rw [heq] at h <;> exact h

theorem IsAtomNorm.no_sub {T : GTheory Sig} {t : Sig.GTerm} (h : IsAtomNorm T t)
    {g : Sig.FunSym} {bs : List Sig.GTerm} : ¬ (GTerm.func g bs).IsSubterm (T.normTerm t) := by
  intro hsub
  cases hN : T.normTerm t with
  | fresh n => rw [hN] at hsub; exact GTerm.IsSubterm.not_fresh hsub
  | const c => rw [hN] at hsub; exact GTerm.IsSubterm.not_const hsub
  | func f args => exact h.not_func hN

@[simp] theorem mayContainList_eq (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym)
    (ps : List Sig.GTermPattern) : mayContainList T atoms g ps = ps.any (mayContain T atoms g) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [mayContainList, ih]

theorem mayContain_func (T : GTheory Sig) (atoms : List TermMetaId) (g f : Sig.FunSym)
    (args : List Sig.GTermPattern) :
    mayContain T atoms g (.func f args) =
      (if T.argwise f then decide (f = g) || args.any (mayContain T atoms g) else true) := by
  rw [show mayContain T atoms g (.func f args) =
      (if T.argwise f then decide (f = g) || mayContainList T atoms g args else true) from rfl,
    mayContainList_eq]

section Sound

variable (T : GTheory Sig) {atoms : List TermMetaId} {tv : Sig.TermValuation}
  (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m))

include hat

theorem mayContain_sound (g : Sig.FunSym) :
    ∀ p : Sig.GTermPattern, mayContain T atoms g p = false →
      ∀ bs, ¬ (GTerm.func g bs).IsSubterm (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h bs
      simp only [mayContain, Bool.not_eq_eq_eq_not, Bool.not_false,
        List.contains_iff_mem] at h
      exact (hat m h).no_sub
  | concrete t =>
      intro h bs
      exact hasHeadSub_sound g _ h bs
  | func f args ih =>
      intro h bs hsub
      rw [mayContain_func] at h
      split_ifs at h with hf
      · rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at h
        obtain ⟨hfg, hargs⟩ := h
        rw [GTermPattern.eval_func, T.argwise_sound f hf] at hsub
        cases hsub with
        | refl => exact hfg rfl
        | func ha hs =>
            obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp ha
            obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hb
            subst hbeq
            exact ih a ha' (by simpa using hargs a ha') bs hs

theorem mayBeHeaded_sound (g : Sig.FunSym) :
    ∀ p : Sig.GTermPattern, mayBeHeaded T atoms g p = false →
      ∀ bs, T.normTerm (p.eval tv) ≠ .func g bs := by
  intro p h bs heq
  cases p with
  | metaVar m =>
      simp only [mayBeHeaded, Bool.not_eq_eq_eq_not, Bool.not_false,
        List.contains_iff_mem] at h
      exact (hat m h).not_func heq
  | concrete t =>
      simp only [mayBeHeaded, GTermPattern.eval_concrete] at h heq
      rw [heq] at h
      simp [headOf] at h
  | func f args =>
      simp only [mayBeHeaded] at h
      split_ifs at h with hf hal
      · rw [decide_eq_false_iff_not] at h
        rw [GTermPattern.eval_func, T.argwise_sound f hf] at heq
        injection heq with hfg
        exact h hfg
      · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hal
        rw [GTermPattern.eval_func] at heq
        obtain ⟨a, ha, hsub⟩ := T.alienOpaque_sound f _ (by simp [hal.1]) g bs heq
          (by simp [hal.2])
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        rw [List.any_eq_false] at h
        exact mayContain_sound T hat g a' (by simpa using h a' ha') bs hsub

end Sound

/-! ## The closer -/

theorem atomMetas_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ m ∈ atomMetas ctx, IsAtomNorm registry.theory (tv m) := by
  intro m hm
  simp only [atomMetas, List.mem_filterMap] at hm
  obtain ⟨c, hc, hcm⟩ := hm
  split at hcm
  · cases hcm
    have := henv _ hc
    simp only [Constraint.holds, GTermCondition.evalT, GTermPattern.eval_metaVar] at this
    exact .inl this
  · cases hcm
    have := henv _ hc
    simp only [Constraint.holds, GTermCondition.evalT, GTermPattern.eval_metaVar] at this
    exact .inr this
  · simp at hcm

theorem neverAtom_sound (T : GTheory Sig) (tv : Sig.TermValuation) {p : Sig.GTermPattern}
    (h : neverAtom T p = true) : ¬ IsAtomNorm T (p.eval tv) := by
  cases p with
  | metaVar _ => simp [neverAtom] at h
  | concrete t =>
      simp only [neverAtom, GTermPattern.eval_concrete] at h ⊢
      intro hat
      cases hN : T.normTerm t with
      | func g bs => exact hat.not_func hN
      | fresh _ => simp [hN, headOf] at h
      | const _ => simp [hN, headOf] at h
  | func f args =>
      simp only [neverAtom] at h
      intro hat
      exact hat.not_func (by rw [GTermPattern.eval_func, T.argwise_sound f h])

theorem rigidHead_sound (T : GTheory Sig) (tv : Sig.TermValuation) {p : Sig.GTermPattern}
    {g : Sig.FunSym} (h : rigidHead T p = some g) :
    ∃ bs, T.normTerm (p.eval tv) = .func g bs := by
  cases p with
  | metaVar _ => simp [rigidHead] at h
  | concrete _ => simp [rigidHead] at h
  | func f args =>
      simp only [rigidHead] at h
      split_ifs at h with hf
      injection h with h
      subst h
      exact ⟨_, by rw [GTermPattern.eval_func, T.argwise_sound _ hf]⟩

theorem headClash_sound (T : GTheory Sig) {atoms : List TermMetaId} {tv : Sig.TermValuation}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) {a b : Sig.GTermPattern}
    (h : headClash T atoms a b = true) : T.normTerm (a.eval tv) ≠ T.normTerm (b.eval tv) := by
  unfold headClash at h
  split at h
  · rename_i g hg
    obtain ⟨bs, hbs⟩ := rigidHead_sound T tv hg
    rw [hbs]
    exact fun heq => mayBeHeaded_sound T hat g b (by simpa using h) bs heq.symm
  · simp at h

/-- **Soundness.**  A context the sorted-clash closer accepts has no realization. -/
theorem sortedClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : sortedClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  have hdefs := ctxDefs_sound registry henv
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  simp only [sortedClash, sortedClashWith, Bool.or_eq_true, List.any_eq_true] at hchk
  rcases hchk with ⟨c, hc, hnever⟩ | ⟨ab, hab, hclash⟩
  · -- a sort condition on a pattern that can never be an atom
    simp only [sortConds, List.mem_filterMap] at hc
    obtain ⟨d, hd, hdc⟩ := hc
    split at hdc
    · rename_i cond
      cases hdc
      have hcond := henv _ hd
      apply neverAtom_sound registry.theory tv hnever
      have hres := resolveN_sound registry.theory tv hdefs
        ((ctxDefs registry.theory ctx).length + 1) (condPattern c)
      have hatom : IsAtomNorm registry.theory ((condPattern c).eval tv) := by
        cases c with
        | isFresh p =>
            simp only [Constraint.holds, GTermCondition.evalT] at hcond
            exact .inl hcond
        | isConst p =>
            simp only [Constraint.holds, GTermCondition.evalT] at hcond
            exact .inr hcond
      unfold IsAtomNorm at hatom ⊢
      rw [hres]
      exact hatom
    · simp at hdc
  · -- an equation whose sides cannot have the same head
    have heq := ctxEqPairs_sound registry henv ab hab
    have ha := resolveN_sound registry.theory tv hdefs
      ((ctxDefs registry.theory ctx).length + 1) ab.1
    have hb := resolveN_sound registry.theory tv hdefs
      ((ctxDefs registry.theory ctx).length + 1) ab.2
    rcases hclash with h | h
    · exact headClash_sound registry.theory hat h (by rw [ha, hb]; exact heq)
    · exact headClash_sound registry.theory hat h (by rw [ha, hb]; exact heq.symm)

/-! ## Two sorts on one term -/

/-- A sort condition of a realized context holds. -/
theorem sortConds_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ c ∈ sortConds ctx, c.evalT registry.theory tv := by
  intro c hc
  simp only [sortConds, List.mem_filterMap] at hc
  obtain ⟨d, hd, hdc⟩ := hc
  split at hdc
  · cases hdc
    exact henv _ hd
  · simp at hdc

/-- A sort condition does not hold of a pattern that is a concrete term whose normal form is not
a name of the sort, when the pattern has the value of the condition's own. -/
theorem sortMissed_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {c : GTermCondition Sig.toGTermSignature} {r : Sig.GTermPattern}
    (hr : T.normTerm (r.eval tv) = T.normTerm ((condPattern c).eval tv))
    (h : sortMissed T c r = true) : ¬ c.evalT T tv := by
  intro hc
  cases c with
  | isFresh p =>
      cases r with
      | concrete t =>
          simp only [condPattern, GTermPattern.eval_concrete] at hr
          simp only [GTermCondition.evalT] at hc
          simp only [sortMissed, Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h (by rw [hr]; exact hc)
      | metaVar _ => simp [sortMissed] at h
      | func _ _ => simp [sortMissed] at h
  | isConst p =>
      cases r with
      | concrete t =>
          simp only [condPattern, GTermPattern.eval_concrete] at hr
          simp only [GTermCondition.evalT] at hc
          simp only [sortMissed, Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h (by rw [hr]; exact hc)
      | metaVar _ => simp [sortMissed] at h
      | func _ _ => simp [sortMissed] at h

/-- **Soundness.**  A context the sort-conflict closer accepts has no realization: one term is
not a fresh name and a public one, and a name is of one sort. -/
theorem sortConflict_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : sortConflict registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  have hconds := sortConds_sound registry henv
  simp only [sortConflict, sortConflictWith, Bool.and_eq_true, List.any_eq_true,
    Bool.or_eq_true] at hchk
  obtain ⟨-, c, hc, hmiss | hboth⟩ := hchk
  · -- a concrete term that is no name of the sort
    exact sortMissed_sound registry.theory tv (hres _) hmiss (hconds c hc)
  · -- one pattern sorted fresh and public
    cases c with
    | isConst _ => simp at hboth
    | isFresh p =>
        simp only [condPattern, List.contains_iff_mem, List.mem_filterMap] at hboth
        obtain ⟨d, hd, hdq⟩ := hboth
        cases d with
        | isFresh _ => simp at hdq
        | isConst q =>
            simp only [Option.some.injEq] at hdq
            have hp := hconds _ hc
            have hq := hconds _ hd
            simp only [GTermCondition.evalT] at hp hq
            rw [← hres p, ← hdq, hres q] at hp
            exact hp.not_const hq

end Tamalean.Core.Refutation.Checker
