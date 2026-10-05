import TamaleanCore.Proof.Constraints.OpenEquality

/-!
# Closing a branch on a term that cannot have the required shape

Tamarin never lets a fresh-sorted `~sk`, or a DH term `'g'^~x`, unify with `sign(…)`: sorts
and the shape of the equational theory rule it out.  Tamalean's producer case splits keep
such branches, with the offending equation retained, and the syntactic closer cannot close
them under a theory with collapse rules (where a function application *can* normalize to an
atom, so "fresh ≠ function" is switched off carrier-wide).

`sortedClash` closes them with two per-symbol facts the carrier certifies:

* **argument-wise heads keep their head**: at a symbol with `GTheory.argwise f`, the normal
  form of `f(…)` is `f` applied to the normalized arguments — never an atom, and never
  another head;
* **the alien-head law** (`GTheory.alienOpaque_sound`): at a symbol of the theory, a
  foreign-headed normal form is a subterm of some normalized argument.  So a theory term
  whose arguments are atoms can never normalize to `sign(…)`.

Atoms are read off the context: a metavariable with an `isFresh`/`isConst` condition.  The
context's equations are substituted first (`OpenEquality`), so `isFresh(?k)` with
`?k = sign(…)` closes too.

Two shapes close a branch:

* a sort condition `isFresh p` / `isConst p` whose (resolved) `p` can never be an atom;
* a positive equation, after splitting along argument-wise heads, one of whose (resolved)
  sides has an argument-wise head that the other side can never have.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Heads of normal forms -/

/-- The head symbol of a term, if it is an application. -/
def headOf : Sig.GTerm → Option Sig.FunSym
  | .func f _ => some f
  | _ => none

mutual

/-- Some subterm is an application of `g`. -/
def hasHeadSub (g : Sig.FunSym) : Sig.GTerm → Bool
  | .fresh _ => false
  | .const _ => false
  | .func f args => decide (f = g) || hasHeadSubList g args

def hasHeadSubList (g : Sig.FunSym) : List Sig.GTerm → Bool
  | [] => false
  | t :: ts => hasHeadSub g t || hasHeadSubList g ts

end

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

mutual

/-- Whether the normal form of `p` may contain a `g`-headed subterm, given that the
metavariables in `atoms` denote atoms.  Only argument-wise heads are looked through. -/
def mayContain (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .concrete t => hasHeadSub g (T.normTerm t)
  | .func f args => if T.argwise f then decide (f = g) || mayContainList T atoms g args else true

def mayContainList (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    List Sig.GTermPattern → Bool
  | [] => false
  | p :: ps => mayContain T atoms g p || mayContainList T atoms g ps

end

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

/-- Whether the normal form of `p` may be `g`-headed, given that the metavariables in `atoms`
denote atoms.  At a symbol of the theory, the alien-head law reduces the question to the
arguments. -/
def mayBeHeaded (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .concrete t => headOf (T.normTerm t) == some g
  | .func f args =>
      if T.argwise f then decide (f = g)
      else if !T.alienOpaque f && T.alienOpaque g then args.any (mayContain T atoms g)
      else true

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

/-- Metavariables the context pins to an atom. -/
def atomMetas (ctx : Ctx Sig) : List TermMetaId :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isFresh (.metaVar m)) => some m
    | .termCondition (.isConst (.metaVar m)) => some m
    | _ => none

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

/-- Sort conditions of the context. -/
def sortConds (ctx : Ctx Sig) : List (GTermCondition Sig.toGTermSignature) :=
  ctx.filterMap fun c => match c with
    | .termCondition cond => some cond
    | _ => none

/-- The pattern a sort condition constrains. -/
def condPattern : GTermCondition Sig.toGTermSignature → Sig.GTermPattern
  | .isFresh p | .isConst p => p

/-- A pattern whose normal form can never be an atom: an application at an argument-wise
head, or a concrete term whose normal form is an application. -/
def neverAtom (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func f _ => T.argwise f
  | .concrete t => (headOf (T.normTerm t)).isSome
  | .metaVar _ => false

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

/-- The argument-wise head of a pattern, if it has one. -/
def rigidHead (T : GTheory Sig) : Sig.GTermPattern → Option Sig.FunSym
  | .func f _ => if T.argwise f then some f else none
  | _ => none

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

/-- One side has an argument-wise head the other side can never have. -/
def headClash (T : GTheory Sig) (atoms : List TermMetaId) (a b : Sig.GTermPattern) : Bool :=
  match rigidHead T a with
  | some g => !mayBeHeaded T atoms g b
  | none => false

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

/-- The two shapes, after substituting the definitions `defs` (`n` rounds). -/
def sortedClashWith (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (atoms : List TermMetaId) (conds : List (GTermCondition Sig.toGTermSignature))
    (pairs : List (Sig.GTermPattern × Sig.GTermPattern)) : Bool :=
  (conds.any fun c => neverAtom T (resolveN defs n (condPattern c)))
  || (pairs.any fun ab =>
      let a := resolveN defs n ab.1
      let b := resolveN defs n ab.2
      headClash T atoms a b || headClash T atoms b a)

/-- **The sorted-clash leaf closer.** -/
def sortedClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let defs := ctxDefs registry.theory ctx
  sortedClashWith registry.theory defs (defs.length + 1)
    (closeUnderDefs defs (defs.length + 1) (atomMetas ctx)) (sortConds ctx)
    (ctxEqPairs registry.theory ctx)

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

end TamaleanCore.Refutation.Checker
