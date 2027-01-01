module

public import Tamalean.Engine.Proof.Constraints.SortedClash
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound

/-!
# Terms that cannot have the required shape: the proofs

The soundness of the closer for a term that cannot have the shape the context requires, and of
the test for a sort condition no term meets (`sortConflict_sound`).  The code they are about is in
`SortedClash.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Heads of normal forms -/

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
  | metaVar e => exact e.elim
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

/-- The table `variantsOf` gives is one of the carrier's, for the symbol at the number. -/
theorem variantsOf_mem {T : GTheory Sig} {f : Sig.FunSym} {n : Nat}
    {V : SymbolVariants Sig.toGTermSignature} (hV : variantsOf T f n = some V) :
    V ∈ T.variants ∧ V.sym = f ∧ V.arity = n := by
  have hf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
  exact ⟨List.mem_of_find?_eq_some hV, hf⟩

/-- So is the table `sortTableOf` gives. -/
theorem sortTableOf_mem {T : GTheory Sig} {f : Sig.FunSym} {n : Nat}
    {V : SymbolVariants Sig.toGTermSignature} (hV : sortTableOf T f n = some V) :
    V ∈ T.variants ∧ V.sym = f ∧ V.arity = n := by
  unfold sortTableOf at hV
  split at hV
  · next W hW =>
      cases hV
      have hf := List.find?_some hW
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      exact ⟨List.mem_of_find?_eq_some hW, hf.1.2, hf.2⟩
  · exact variantsOf_mem hV

/-- A symbol with a table has one for sort conditions. -/
theorem sortTableOf_isSome {T : GTheory Sig} {f : Sig.FunSym} {n : Nat}
    (h : (variantsOf T f n).isSome = true) : (sortTableOf T f n).isSome = true := by
  unfold sortTableOf
  split
  · rfl
  · exact h

/-- A head `variantArgHead` reads off a variant's argument pattern is the head of its normal
form, under values that satisfy the variant's normal-form conditions. -/
theorem variantArgHead_sound (T : GTheory Sig) {c : Variant Sig.toGTermSignature}
    {σ : Sig.TermValuation} (hn : ∀ p ∈ c.normal, T.normTerm (p.eval σ) = p.eval σ)
    {g : Sig.FunSym} :
    ∀ {p : Sig.GTermPattern}, variantArgHead T c p = some g →
      ∃ bs, T.normTerm (p.eval σ) = .func g bs
  | .metaVar _, h | .fresh _, h | .const _, h => by simp [variantArgHead] at h
  | .func f as, h => by
      simp only [variantArgHead] at h
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h
        subst h
        rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
        · rw [GTermPattern.eval_func, T.argwise_sound f h1]
          exact ⟨_, rfl⟩
        · rw [hn _ (List.contains_iff_mem.mp h1), GTermPattern.eval_func]
          exact ⟨_, rfl⟩
      · have hc : (GTermPattern.func f as).eval σ =
            (GTermPattern.func f as).eval (fun _ => .const "") :=
          GTermPattern.eval_congr _ fun x hx => by
            rw [List.isEmpty_iff] at h2
            rw [h2] at hx
            cases hx
        rw [hc]
        revert h
        cases T.normTerm ((GTermPattern.func f as).eval fun _ => .const "") with
        | func f' bs =>
            intro h; simp only [headOf, Option.some.injEq] at h; exact ⟨bs, by rw [h]⟩
        | _ => intro h; simp [headOf] at h

/-- Equal images of two lists under `g` and `h` give equal images of the pairs of their zip. -/
theorem eq_of_mem_zip_of_map_eq₂ {α β γ : Type _} (g : α → γ) (h : β → γ) :
    ∀ {as : List α} {bs : List β}, as.map g = bs.map h → ∀ {x y}, (x, y) ∈ as.zip bs →
      g x = h y
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | a :: as, b :: bs, hgh, x, y, hm => by
      simp only [List.map_cons, List.cons.injEq] at hgh
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact hgh.1
      · exact eq_of_mem_zip_of_map_eq₂ g h hgh.2 hm

section Sound

variable (T : GTheory Sig) {atoms : List TermMetaId} {tv : Sig.TermValuation}
  (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m))

include hat

/-- **What the shape says of the root is so** (`shapeHead?`): where it says `k` of `p`, and the
normal form of an instance is an application of `g`, `k` is `some g`. -/
theorem shapeHead?_sound {p : Sig.GTermPattern} {k : Option Sig.FunSym}
    (h : shapeHead? T atoms p = some k) {g : Sig.FunSym} {bs : List Sig.GTerm}
    (heq : T.normTerm (p.eval tv) = .func g bs) : k = some g := by
  cases p with
  | fresh n => rw [GTermPattern.eval_fresh, T.atomsFixed.1] at heq; cases heq
  | const c => rw [GTermPattern.eval_const, T.atomsFixed.2] at heq; cases heq
  | metaVar m =>
      rw [GTermPattern.eval_metaVar] at heq
      by_cases hm : atoms.contains m = true
      · exact absurd heq (hat m (List.contains_iff_mem.mp hm)).not_func
      · simp only [shapeHead?, hm, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | func f args =>
      by_cases hf : T.argwise f = true
      · simp only [shapeHead?, hf, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [GTermPattern.eval_func, T.argwise_sound f hf] at heq
        injection heq with hfg
        rw [hfg]
      · simp [shapeHead?, hf] at h

variable {σ : Sig.TermValuation} {args : List Sig.GTermPattern} {c : Variant Sig.toGTermSignature}

/-- **The case the table's law gives is not excluded** (`caseExcluded`): its argument patterns
normalize to the arguments' normal forms, so the head of each is what the shape of the
argument says. -/
theorem caseExcluded_false (hn : ∀ p ∈ c.normal, T.normTerm (p.eval σ) = p.eval σ)
    (hmatch : c.args.map (fun p => T.normTerm (p.eval σ)) =
      args.map (fun a => T.normTerm (a.eval tv))) :
    caseExcluded T atoms args c = false := by
  unfold caseExcluded
  rw [List.any_eq_false]
  rintro ⟨a, p⟩ hap
  dsimp only
  have heq : T.normTerm (a.eval tv) = T.normTerm (p.eval σ) :=
    eq_of_mem_zip_of_map_eq₂ _ _ hmatch.symm hap
  cases hp : variantArgHead T c p with
  | none => simp
  | some h =>
      cases hs : shapeHead? T atoms a with
      | none => simp
      | some k =>
          obtain ⟨bs, hbs⟩ := variantArgHead_sound T hn hp
          simp [shapeHead?_sound T hat hs (heq.trans hbs)]

/-- **What `rootKept` says is so**: the normal form of an instance of `f(as)` is `f` over the
arguments' normal forms, where `f` keeps its arguments, or by the table's law, whose covering case
is not excluded (`caseExcluded_false`) and so keeps the application. -/
theorem rootKept_sound {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (h : rootKept T atoms f as = true) :
    T.normTerm ((GTermPattern.func f as).eval tv) =
      .func f (as.map fun a => T.normTerm (a.eval tv)) := by
  have hcongr : T.normTerm ((GTermPattern.func f as).eval tv) =
      T.normTerm (.func f (as.map fun a => T.normTerm (a.eval tv))) := by
    rw [GTermPattern.eval_func]
    apply T.normFunc_congr
    simp only [List.map_map]
    exact List.map_congr_left fun b _ => (T.normTerm_idempotent _).symm
  unfold rootKept at h
  rcases Bool.or_eq_true_iff.mp h with hs | h
  · rw [hcongr, GTheory.splitsArgs_sound T (by simpa using hs)]
    simp [List.map_map, Function.comp_def, T.normTerm_idempotent]
  · split at h
    · rename_i V hV
      have hVf := List.find?_some hV
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
      obtain ⟨hsym, hlen⟩ := hVf
      obtain ⟨c, hc, σ, -, hmatch, -, hn, hresult⟩ :=
        (T.variants_sound V (List.mem_of_find?_eq_some hV)).1
          (as.map fun a => T.normTerm (a.eval tv)) (by rw [List.length_map, hlen]) (fun t ht => by
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
            exact T.normTerm_idempotent _)
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h c hc) with hk | hx
      · simp only [Variant.keepsApplication, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem] at hk
        obtain ⟨hres, hnr⟩ := hk
        have hnormres := hn _ hnr
        rw [hres, GTermPattern.eval_func] at hnormres
        have hargs : c.args.map (·.eval σ) = as.map fun a => T.normTerm (a.eval tv) := by
          rw [← hmatch]
          refine List.map_congr_left fun q hq => ?_
          exact (T.subtermNormal _ _ hnormres (.func (List.mem_map_of_mem hq) (.refl _))).symm
        rw [hcongr, ← hsym, hresult, hres, GTermPattern.eval_func, hnormres, hargs, hsym]
      · rw [caseExcluded_false T hat hn hmatch] at hx
        cases hx
    · cases h

/-- **What `boundArg` finds is so**: where the case's pattern `p` and the argument `a` have one
normal form, the metavariable `x` and the argument found have one too.  Below an application, both
sides normalize to the symbol over their arguments' normal forms: the case's pattern by its
normal-form condition or because the symbol keeps its arguments, the argument by `rootKept`. -/
theorem boundArg_sound (hn : ∀ p ∈ c.normal, T.normTerm (p.eval σ) = p.eval σ) {x : TermMetaId} :
    ∀ (n : Nat) (p a b : Sig.GTermPattern), boundArg T atoms c x n p a = some b →
      T.normTerm (p.eval σ) = T.normTerm (a.eval tv) → T.normTerm (σ x) = T.normTerm (b.eval tv)
  | _, .metaVar y, a, b, hb, heq => by
      simp only [boundArg] at hb
      split_ifs at hb with hy
      · cases hb
        subst hy
        simpa [GTermPattern.eval_metaVar] using heq
  | n + 1, .func g ps, .func g' as, b, hb, heq => by
      simp only [boundArg] at hb
      split_ifs at hb with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
        List.contains_iff_mem] at hc
      obtain ⟨⟨⟨rfl, -⟩, hnorm⟩, hkept⟩ := hc
      have hcase : T.normTerm ((GTermPattern.func g ps).eval σ) =
          .func g (ps.map fun p => T.normTerm (p.eval σ)) := by
        rcases hnorm with hnp | hs
        · have hnf := hn _ hnp
          rw [GTermPattern.eval_func] at hnf ⊢
          rw [hnf]
          congr 1
          refine List.map_congr_left fun q hq => ?_
          exact (T.subtermNormal _ _ hnf (.func (List.mem_map_of_mem hq) (.refl _))).symm
        · rw [GTermPattern.eval_func, GTheory.splitsArgs_sound T (by simpa using hs)]
          simp [List.map_map, Function.comp_def]
      rw [hcase, rootKept_sound T hat hkept] at heq
      injection heq with _ hl
      obtain ⟨pa, hpa, hb'⟩ := List.exists_of_findSome?_eq_some hb
      exact boundArg_sound hn n pa.1 pa.2 b hb' (eq_of_mem_zip_of_map_eq₂ _ _ hl hpa)
  | _, .fresh _, _, _, hb, _ | _, .const _, _, _, hb, _ => by simp [boundArg] at hb
  | 0, .func _ _, _, _, hb, _ => by simp [boundArg] at hb
  | _ + 1, .func _ _, .metaVar _, _, hb, _ | _ + 1, .func _ _, .fresh _, _, hb, _
  | _ + 1, .func _ _, .const _, _, hb, _ => by simp [boundArg] at hb

/-- **The result of the case the table's law gives has no root the case does not allow**
(`caseMayHead`): where the result is one of the case's argument patterns, or a metavariable nested
in one (`boundArg_sound`), its normal form is the argument's; and a head `variantArgHead` reads off
the result is its normal form's. -/
theorem caseMayHead_sound (hn : ∀ p ∈ c.normal, T.normTerm (p.eval σ) = p.eval σ)
    (hmatch : c.args.map (fun p => T.normTerm (p.eval σ)) =
      args.map (fun a => T.normTerm (a.eval tv)))
    {g : Sig.FunSym} (h : caseMayHead T atoms g args c = false) (bs : List Sig.GTerm) :
    T.normTerm (c.result.eval σ) ≠ .func g bs := by
  intro heq
  unfold caseMayHead at h
  rcases Bool.and_eq_false_iff.mp h with h | h
  · split at h
    · rename_i pa hpa
      have hpa1 := List.find?_some hpa
      simp only [decide_eq_true_eq] at hpa1
      have hval := eq_of_mem_zip_of_map_eq₂ _ _ hmatch (List.mem_of_find?_eq_some hpa)
      rw [hpa1, heq] at hval
      split at h
      · rename_i k hk
        simp [shapeHead?_sound T hat hk hval.symm] at h
      · cases h
    · split at h
      · rename_i x hx
        split at h
        · rename_i a ha
          obtain ⟨pa, hpa, hb⟩ := List.exists_of_findSome?_eq_some ha
          have hval := boundArg_sound T hat hn boundDepth pa.1 pa.2 a hb
            (eq_of_mem_zip_of_map_eq₂ _ _ hmatch hpa)
          rw [hx, GTermPattern.eval_metaVar] at heq
          rw [heq] at hval
          split at h
          · rename_i k hk
            simp [shapeHead?_sound T hat hk hval.symm] at h
          · cases h
        · cases h
      · cases h
  · split at h
    · rename_i h' hh
      obtain ⟨bs', hbs'⟩ := variantArgHead_sound T hn hh
      rw [hbs'] at heq
      injection heq with hg
      simp [hg] at h
    · cases h

/-- **Where the table of `f` does not allow the root `g` for `f(args)`, no instance of `f(args)`
normalizes to an application of `g`** (`tableMayHead`): the table's law gives a case, which the
arguments do not exclude (`caseExcluded_false`), whose result normalizes as the application does,
and the root of that normal form is one the case allows (`caseMayHead_sound`). -/
theorem tableMayHead_sound {f g : Sig.FunSym} (h : tableMayHead T atoms f g args = false)
    (bs : List Sig.GTerm) : T.normTerm (.func f (args.map (·.eval tv))) ≠ .func g bs := by
  intro heq
  unfold tableMayHead at h
  split at h
  case h_2 => cases h
  rename_i V hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  obtain ⟨hsym, hlen⟩ := hVf
  -- the law at the arguments' normal forms
  obtain ⟨v, hv, σ, -, hmatch, -, hn, hresult⟩ :=
    (T.variants_sound V (List.mem_of_find?_eq_some hV)).1
      (args.map fun a => T.normTerm (a.eval tv)) (by rw [List.length_map, hlen]) (fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        exact T.normTerm_idempotent _)
  have hv' := List.any_eq_false.mp h v hv
  rw [Bool.not_eq_true, Bool.and_eq_false_iff] at hv'
  rcases hv' with hx | hm
  · rw [caseExcluded_false T hat hn hmatch] at hx
    cases hx
  · apply caseMayHead_sound T hat hn hmatch hm bs
    rw [← hresult, hsym, ← T.normFunc_congr f (args.map (·.eval tv)) _
      (by simp [Function.comp_def, T.normTerm_idempotent])]
    exact heq

omit hat in
/-- **What the shape says of a fresh name is so** (`shapeMayFresh`): where it says that the normal
form of an instance of `p` is no fresh name, it is none. -/
theorem shapeMayFresh_sound {p : Sig.GTermPattern} (h : shapeMayFresh T p = false) (n : Nat) :
    T.normTerm (p.eval tv) ≠ .fresh n := by
  cases p with
  | const c => rw [GTermPattern.eval_const, T.atomsFixed.2]; exact fun h => by cases h
  | func f as =>
      simp only [shapeMayFresh, Bool.not_eq_false'] at h
      rw [GTermPattern.eval_func, T.argwise_sound f h]
      exact fun h => by cases h
  | fresh _ | metaVar _ => simp [shapeMayFresh] at h

omit hat in
/-- **The result of the case the table's law gives is no fresh name where the case does not allow
one** (`caseMayFresh`): where the result is one of the case's argument patterns, its normal form
is the argument's, which the argument's shape says is no fresh name; and a head
`variantArgHead` reads off the result is its normal form's. -/
theorem caseMayFresh_sound (hn : ∀ p ∈ c.normal, T.normTerm (p.eval σ) = p.eval σ)
    (hmatch : c.args.map (fun p => T.normTerm (p.eval σ)) =
      args.map (fun a => T.normTerm (a.eval tv)))
    (h : caseMayFresh T args c = false) (n : Nat) :
    T.normTerm (c.result.eval σ) ≠ .fresh n := by
  intro heq
  unfold caseMayFresh at h
  rcases Bool.and_eq_false_iff.mp h with h | h
  · split at h
    · rename_i pa hpa
      have hpa1 := List.find?_some hpa
      simp only [decide_eq_true_eq] at hpa1
      have hval := eq_of_mem_zip_of_map_eq₂ _ _ hmatch (List.mem_of_find?_eq_some hpa)
      rw [hpa1, heq] at hval
      exact shapeMayFresh_sound T h n hval.symm
    · cases h
  · cases hh : variantArgHead T c c.result with
    | none => rw [hh] at h; cases h
    | some g =>
        obtain ⟨bs, hbs⟩ := variantArgHead_sound T hn hh
        rw [hbs] at heq
        cases heq

/-- **Where the table of `f` allows no fresh name for `f(args)`, no instance of `f(args)`
normalizes to a fresh name** (`tableMayFresh`): the table's law gives a case, which the arguments
do not exclude (`caseExcluded_false`), whose result normalizes as the application does, and that
normal form is no fresh name (`caseMayFresh_sound`). -/
theorem tableMayFresh_sound {f : Sig.FunSym} (h : tableMayFresh T atoms f args = false)
    (n : Nat) : T.normTerm (.func f (args.map (·.eval tv))) ≠ .fresh n := by
  intro heq
  unfold tableMayFresh at h
  split at h
  case h_2 => cases h
  rename_i V hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  obtain ⟨hsym, hlen⟩ := hVf
  -- the law at the arguments' normal forms
  obtain ⟨v, hv, σ, -, hmatch, -, hn, hresult⟩ :=
    (T.variants_sound V (List.mem_of_find?_eq_some hV)).1
      (args.map fun a => T.normTerm (a.eval tv)) (by rw [List.length_map, hlen]) (fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        exact T.normTerm_idempotent _)
  have hv' := List.any_eq_false.mp h v hv
  rw [Bool.not_eq_true, Bool.and_eq_false_iff] at hv'
  rcases hv' with hx | hm
  · rw [caseExcluded_false T hat hn hmatch] at hx
    cases hx
  · apply caseMayFresh_sound T hn hmatch hm n
    rw [← hresult, hsym, ← T.normFunc_congr f (args.map (·.eval tv)) _
      (by simp [Function.comp_def, T.normTerm_idempotent])]
    exact heq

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
  | fresh n =>
      intro _ bs h
      rw [GTermPattern.eval_fresh, T.atomsFixed.1] at h
      exact GTerm.IsSubterm.not_fresh h
  | const c =>
      intro _ bs h
      rw [GTermPattern.eval_const, T.atomsFixed.2] at h
      exact GTerm.IsSubterm.not_const h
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
  | fresh n => rw [GTermPattern.eval_fresh, T.atomsFixed.1] at heq; cases heq
  | const c => rw [GTermPattern.eval_const, T.atomsFixed.2] at heq; cases heq
  | func f args =>
      rw [GTermPattern.eval_func] at heq
      by_cases hf : (T.argwise f || (T.keepsHead f && args.length == Sig.funArity f)) = true
      · simp only [mayBeHeaded, hf, ↓reduceIte, decide_eq_false_iff_not] at h
        rcases Bool.or_eq_true_iff.mp hf with ha | hk
        · rw [T.argwise_sound f ha] at heq
          injection heq with hfg
          exact h hfg
        · simp only [Bool.and_eq_true, beq_iff_eq] at hk
          obtain ⟨bs', hbs'⟩ := T.keepsHead_sound f hk.1 (args.map (·.eval tv)) (by simp [hk.2])
          rw [hbs'] at heq
          injection heq with hfg
          exact h hfg
      · simp only [mayBeHeaded, hf, Bool.false_eq_true, ↓reduceIte] at h
        rcases Bool.and_eq_false_iff.mp h with h | ht
        · split at h
          · rename_i hal
            simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hal
            obtain ⟨a, ha, hsub⟩ := T.alienOpaque_sound f _ (by simp [hal.1]) g bs heq
              (by simp [hal.2])
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
            rw [List.any_eq_false] at h
            exact mayContain_sound T hat g a' (by simpa using h a' ha') bs hsub
          · cases h
        · exact tableMayHead_sound T hat ht bs heq

end Sound

/-! ## The closer -/

theorem atomMetas_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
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

/-- An application whose head the carrier keeps normalizes to an application of that head. -/
theorem headKept_sound (T : GTheory Sig) (tv : Sig.TermValuation) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (h : headKept T f args = true) :
    ∃ bs, T.normTerm ((GTermPattern.func f args).eval tv) = .func f bs := by
  rw [GTermPattern.eval_func]
  simp only [headKept, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨hk, hl⟩
  · exact ⟨_, T.argwise_sound f h _⟩
  · exact T.keepsHead_sound f hk _ (by simpa using hl)

/-- A head the carrier does not keep is not argument-wise. -/
theorem argwise_of_headKept {T : GTheory Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : headKept T f args = false) : T.argwise f = false := by
  simp only [headKept, Bool.or_eq_false_iff] at h
  exact h.1

theorem neverAtom_sound (T : GTheory Sig) (tv : Sig.TermValuation) {p : Sig.GTermPattern}
    (h : neverAtom T p = true) : ¬ IsAtomNorm T (p.eval tv) := by
  cases p with
  | metaVar _ | fresh _ | const _ => simp [neverAtom] at h
  | func f args =>
      intro hat
      obtain ⟨_, hbs⟩ := headKept_sound T tv h
      exact hat.not_func hbs

theorem rigidHead_sound (T : GTheory Sig) (tv : Sig.TermValuation) {p : Sig.GTermPattern}
    {g : Sig.FunSym} (h : rigidHead T p = some g) :
    ∃ bs, T.normTerm (p.eval tv) = .func g bs := by
  cases p with
  | metaVar _ | fresh _ | const _ => simp [rigidHead] at h
  | func f args =>
      simp only [rigidHead] at h
      split_ifs at h with hf
      injection h with h
      subst h
      exact headKept_sound T tv hf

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
theorem sortedClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : sortedClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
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


/-! ## A sort condition no term meets -/

/-- **Soundness of `sortConflict`.**  No term is both a fresh and a public name, and a closed
term has one value, whose normal form is the name it is. -/
theorem sortConflict_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : sortConflict registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  simp only [sortConflict, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hchk
  rcases hchk with ⟨-, c, hc, hcc⟩ | ⟨c, hc, hcc⟩
  · -- one term sorted fresh and public
    split at hcc
    · rename_i p
      simp only [List.contains_iff_mem, List.mem_filterMap] at hcc
      obtain ⟨c', hc', hc'p⟩ := hcc
      split at hc'p
      · rename_i p'
        have hf : (registry.theory.normTerm (p'.eval tv)).IsFresh := henv _ hc'
        have hk : (registry.theory.normTerm (p.eval tv)).IsConst := henv _ hc
        rw [← hres p', Option.some.inj hc'p, hres p] at hf
        exact hf.not_const hk
      · simp at hc'p
    · simp at hcc
  · -- a closed term sorted as the other kind of name than its normal form
    split at hcc
    · rename_i cond
      obtain ⟨hclosed, hm⟩ := Bool.and_eq_true _ _ ▸ hcc
      have hcond : cond.evalT registry.theory tv := henv _ hc
      have hq : (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (condPattern cond)).eval tv
          = (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
            (condPattern cond)).eval fun _ => .const "" :=
        GTermPattern.eval_congr _ fun id hid => by
          simp only [List.isEmpty_iff] at hclosed
          simp [hclosed] at hid
      split at hm
      · rename_i p s heq
        simp only [GTermCondition.evalT] at hcond
        simp only [condPattern] at hq heq
        rw [← hres p, hq, heq] at hcond
        exact hcond
      · rename_i p n heq
        simp only [GTermCondition.evalT] at hcond
        simp only [condPattern] at hq heq
        rw [← hres p, hq, heq] at hcond
        exact hcond
      · simp at hm
    · simp at hcc

end Tamalean.Metatheory.Refutation.Checker
