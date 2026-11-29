module

public import Tamalean.Engine.Proof.Constraints.Irreducible
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Proof.Constraints.ConstraintSound
public import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Theory.VariantsSound
public import Tamalean.Core.Proof.Constraints.SortedClashSound
import Tamalean.Core.Proof.Constraints.GroupDegreeSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Proof.Matching.UnifySound
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Irreducible applications, and the variants of a symbol: the proofs

The soundness of the two reductions that read the normal-form condition
(`Constraint.irreducible`), in the form that extends the valuation: decomposition under
irreducibility (`irreducibleEq_extends`), and the split on the variants of an application
(`variants_extends`); that a realized context has a realized case follows
(`checkIrreducibleEqReduction_sound`, `checkVariantsReduction_sound`); and the soundness of the
reflected closer by heads (`irreducibleHead_sound`).  The split is a covering
argument: every solution of the equation, which is a valuation realizing the context, extends to
the new metavariables of one of the cases.  The case, and the values of its metavariables, come
from the carrier's law (`SymbolVariants.Cover`); the case is not pruned, since its argument
equations hold (`variantPruned_false`); nothing is claimed about the cases a solution does not
reach.  The code they are about is in `Irreducible.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The normal-form condition -/

/-- The valuation of the normal forms of `tv`'s values. -/
abbrev normVal (T : GTheory Sig) (tv : Sig.TermValuation) : Sig.TermValuation :=
  fun x => T.normTerm (tv x)

/-- Normalized evaluation reads a valuation only through the normal forms of its values. -/
theorem normTerm_eval_normVal (T : GTheory Sig) (tv : Sig.TermValuation) (p : Sig.GTermPattern) :
    T.normTerm (p.eval (normVal T tv)) = T.normTerm (p.eval tv) :=
  normEval_congr T p fun id _ => T.normTerm_idempotent (tv id)

/-- **An irreducible pattern's normal form is its instance under the normal forms.** -/
theorem Irreducible.normTerm_eval {T : GTheory Sig} {p : Sig.GTermPattern}
    {tv : Sig.TermValuation} (h : Irreducible T p tv) :
    T.normTerm (p.eval tv) = p.eval (normVal T tv) := by
  rw [← normTerm_eval_normVal T tv p]
  exact h

/-- **The normal form of a pattern irreducible up to the arrangement of AC factors is the
canonical arrangement of its instance under the normal forms.** -/
theorem IrreducibleAC.normTerm_eval {T : GTheory Sig} {p : Sig.GTermPattern}
    {tv : Sig.TermValuation} (h : IrreducibleAC T p tv) :
    T.normTerm (p.eval tv) = T.acCanon (p.eval (normVal T tv)) := by
  rw [← normTerm_eval_normVal T tv p]
  exact h

/-- **An application irreducible up to the arrangement of AC factors has a normal form headed by
its symbol**: its canonical arrangement, which keeps the head (`ACCanonical.head`). -/
theorem IrreducibleAC.head {T : GTheory Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    {tv : Sig.TermValuation} (h : IrreducibleAC T (.func f args) tv) :
    ∃ bs, T.normTerm ((GTermPattern.func f args).eval tv) = .func f bs := by
  rw [h.normTerm_eval, GTermPattern.eval_func]
  exact T.acCanon_law.head _ _

/-! ## Patterns that denote one term -/

theorem sameValue_sound (T : GTheory Sig) {p q : Sig.GTermPattern}
    (h : sameValue T p q = true) (tv : Sig.TermValuation) :
    T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  simp only [sameValue, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨-, h⟩
  · rfl
  · exact openEq_sound T h tv

/-! ## Decomposition -/

/-- Equal images of two lists under `g` give equal images of the pairs of their zip. -/
theorem eq_of_mem_zip_of_map_eq {α β : Type _} (g : α → β) : ∀ {as bs : List α},
    as.map g = bs.map g → ∀ {x y}, (x, y) ∈ as.zip bs → g x = g y
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, h, x, y, hm => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1
      · exact eq_of_mem_zip_of_map_eq g h.2 hm

theorem eqTerm_holds_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).holds registry dt tv iv π ↔
      registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv) := by
  simp [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq]

/-! ## The reflected closer by heads -/

section Heads

variable (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
  {tv : Sig.TermValuation} {iv : TimeValuation}

/-- **An irreducible application, after the definitions, has a normal form headed by its
symbol**: the pattern is its own normal form under normal values, an application of the
symbol, or, irreducible up to the arrangement of AC factors, has the canonical arrangement of
that instance for its normal form, which keeps the head; and substituting definitions that hold
keeps the normal form. -/
theorem irreducibleHeads_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {f : Sig.FunSym} {q : Sig.GTermPattern} (h : (f, q) ∈ irreducibleHeads res ctx) :
    ∃ bs, registry.theory.normTerm (q.eval tv) = .func f bs := by
  obtain ⟨p, hp, hpq⟩ := List.mem_filterMap.mp h
  split at hpq
  · rename_i g args
    simp only [Option.some.injEq, Prod.mk.injEq] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    obtain ⟨c, hc, hcp⟩ := List.mem_filterMap.mp hp
    rw [hres]
    cases c <;> simp at hcp
    · subst hcp
      have hirr : Irreducible registry.theory (.func g args) tv := henv _ hc
      rw [Irreducible.normTerm_eval hirr, GTermPattern.eval_func]
      exact ⟨_, rfl⟩
    · subst hcp
      exact IrreducibleAC.head (henv _ hc)
  · cases hpq

/-- **What the closer knows of a head is so**: where `knownHead` says the normal forms are atoms,
the normal form is no application; where it names a symbol, the normal form is an application of
it. -/
theorem knownHead_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {q : Sig.GTermPattern} {o : Option Sig.FunSym}
    (h : knownHead registry.theory (irreducibleHeads res ctx)
      ((sortConds ctx).map fun c => res (condPattern c)) q = some o) :
    match o with
    | some g => ∃ bs, registry.theory.normTerm (q.eval tv) = .func g bs
    | none => ∀ g bs, registry.theory.normTerm (q.eval tv) ≠ .func g bs := by
  unfold knownHead at h
  by_cases hs : ((sortConds ctx).map fun c => res (condPattern c)).contains q = true
  · -- a sort condition is on the pattern
    simp only [hs, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨c, hc, hcq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hs)
    obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
    split at hdc
    · rename_i cond
      cases hdc
      have hcond := henv _ hd
      have hatom : IsAtomNorm registry.theory ((condPattern c).eval tv) := by
        cases c with
        | isFresh p =>
            simp only [Constraint.holds, GTermCondition.evalT] at hcond
            exact .inl hcond
        | isConst p =>
            simp only [Constraint.holds, GTermCondition.evalT] at hcond
            exact .inr hcond
      intro g bs
      rw [← hcq, hres]
      exact hatom.not_func
    · cases hdc
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  cases hfind : (irreducibleHeads res ctx).find? (fun fp => decide (fp.2 = q)) with
  | some fp =>
      -- another irreducible application
      rw [hfind] at h
      simp only [Option.some.injEq] at h
      subst h
      have hmem := List.mem_of_find?_eq_some hfind
      have hq : fp.2 = q := by simpa using List.find?_some hfind
      obtain ⟨f, p⟩ := fp
      simp only at hq
      subst hq
      exact irreducibleHeads_sound registry henv hres hmem
  | none =>
      rw [hfind] at h
      cases q with
      | func g args =>
          by_cases hg : registry.theory.argwise g = true
          · simp only [hg, ↓reduceIte, Option.some.injEq] at h
            subst h
            rw [GTermPattern.eval_func, registry.theory.argwise_sound g hg]
            exact ⟨_, rfl⟩
          · -- a constant: the head of its normal form
            cases args with
            | cons _ _ => simp [hg] at h
            | nil =>
                simp only [hg, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
                  Option.some.injEq] at h
                simp only [GTermPattern.eval_func, List.map_nil]
                cases hN : registry.theory.normTerm (.func g []) with
                | func g' bs => simp only [hN, headOf] at h; subst h; exact ⟨bs, rfl⟩
                | fresh _ | const _ =>
                    simp only [hN, headOf] at h; subst h; intro _ _ h; cases h
      | fresh n =>
          simp only [Option.some.injEq] at h
          subst h
          intro g bs
          show registry.theory.normTerm (.fresh n) ≠ _
          rw [registry.theory.atomsFixed.1 n]
          exact fun h => by cases h
      | const c =>
          simp only [Option.some.injEq] at h
          subst h
          intro g bs
          show registry.theory.normTerm (.const c) ≠ _
          rw [registry.theory.atomsFixed.2 c]
          exact fun h => by cases h
      | metaVar m => cases h

/-- **What `headedOtherThan` accepts is so**: the normal form of the pattern is no application
of the symbol. -/
theorem headedOtherThan_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {f : Sig.FunSym} {p : Sig.GTermPattern}
    (hp : headedOtherThan registry.theory (irreducibleHeads res ctx)
      ((sortConds ctx).map fun c => res (condPattern c)) f p = true) :
    ∀ cs, registry.theory.normTerm (p.eval tv) ≠ .func f cs := by
  intro cs
  unfold headedOtherThan at hp
  split at hp
  · rename_i g hk
    obtain ⟨ds, hds⟩ := knownHead_sound registry henv hres hk
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rw [hds]
    intro heq
    cases heq
    exact hp rfl
  · rename_i hk
    exact knownHead_sound registry henv hres hk f cs
  · cases hp

/-- **The reflected closer by heads is sound**: no valuation realizes a context it refutes.  The
irreducible application's normal form is an application of its symbol
(`irreducibleHeads_sound`); a sort condition says the same term is an atom, or an equation of the
context makes it the normal form of a pattern whose head is another or none
(`headedOtherThan_sound`). -/
theorem irreducibleHead_sound (ctx : Ctx Sig) (h : irreducibleHead registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold irreducibleHead at h
  split at h
  · cases h
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨f, q⟩, hfq, hor⟩ := h
  obtain ⟨bs, hq⟩ := irreducibleHeads_sound registry henv hres hfq
  rcases hor with hs | ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · -- a sort condition is on the irreducible application
    refine headedOtherThan_sound registry henv hres (f := f) (p := q) ?_ bs hq
    unfold headedOtherThan knownHead
    simp only [hs, ↓reduceIte]
  · have heq := ctxEqPairs_sound registry henv e he
    apply headedOtherThan_sound registry henv hres h2 bs
    rw [hres, ← heq, ← hres e.1, h1, hq]
  · have heq := ctxEqPairs_sound registry henv e he
    apply headedOtherThan_sound registry henv hres h2 bs
    rw [hres, heq, ← hres e.2, h1, hq]

end Heads

/-! ## The variants of an application -/

@[simp] theorem evalNormalList_eq (T : GTheory Sig) (ps : List Sig.GTermPattern) :
    evalNormalList T ps = ps.all (evalNormal T) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalNormalList, ih]

theorem evalNormal_func (T : GTheory Sig) (f : Sig.FunSym) (args : List Sig.GTermPattern) :
    evalNormal T (.func f args) = (T.argwise f && args.all (evalNormal T)) := by
  rw [show evalNormal T (.func f args) = (T.argwise f && evalNormalList T args) from rfl,
    evalNormalList_eq]

/-- **`evalNormal` is sound**: under a valuation of normal forms, the instance is a normal
form. -/
theorem evalNormal_sound (T : GTheory Sig) {nv : Sig.TermValuation}
    (hnv : ∀ x, T.normTerm (nv x) = nv x) :
    ∀ p : Sig.GTermPattern, evalNormal T p = true → T.normTerm (p.eval nv) = p.eval nv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hnv m
  | fresh n => intro _; exact T.atomsFixed.1 n
  | const c => intro _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro h
      rw [evalNormal_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.eval_func, T.argwise_sound f h.1, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

/-- A pattern whose instance under normal forms is a normal form by its shape (`evalNormal`)
satisfies the normal-form condition under every valuation. -/
theorem Irreducible.of_evalNormal (T : GTheory Sig) {p : Sig.GTermPattern}
    (h : evalNormal T p = true) (tv : Sig.TermValuation) : Irreducible T p tv :=
  evalNormal_sound T (fun x => T.normTerm_idempotent (tv x)) p h

/-- The value of a metavariable of a pattern is a subterm of the pattern's instance. -/
theorem GTermPattern.isSubterm_eval_of_mem_metas (v : Sig.TermValuation) :
    ∀ (q : Sig.GTermPattern) {m : TermMetaId}, m ∈ q.metas → (v m).IsSubterm (q.eval v) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar x =>
      intro m hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      exact .refl _
  | fresh _ | const _ => intro m hm; simp at hm
  | func f args ih =>
      intro m hm
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      rw [GTermPattern.eval_func]
      exact .func (List.mem_map_of_mem ha) (ih a ha hma)

/-- **The subterm law at a normal-form condition**: where the instance of `q` with `θ`'s patterns
substituted is a normal form, so is the instance of the pattern `θ` gives a metavariable of `q`,
a subterm of it (`GTheory.subtermNormal`). -/
theorem Irreducible.of_subst_meta (T : GTheory Sig) {q : Sig.GTermPattern}
    {θ : TermMetaId → Sig.GTermPattern} {tv : Sig.TermValuation} {m : TermMetaId}
    (h : Irreducible T (q.subst θ) tv) (hm : m ∈ q.metas) : Irreducible T (θ m) tv := by
  unfold Irreducible at h ⊢
  rw [GTermPattern.eval_subst] at h
  exact T.subtermNormal _ _ h
    (GTermPattern.isSubterm_eval_of_mem_metas (fun x => (θ x).eval _) q hm)

/-- `tv`, with `σ`'s value at `m` at the metavariable `k + m`. -/
def extendVal (tv σ : Sig.TermValuation) (k : Nat) : Sig.TermValuation :=
  fun m => if k ≤ m.val then σ ⟨m.val - k⟩ else tv m

theorem extendVal_lt {tv σ : Sig.TermValuation} {k : Nat} {m : TermMetaId} (h : m.val < k) :
    extendVal tv σ k m = tv m := by
  simp [extendVal, Nat.not_le.mpr h]

theorem extendVal_add (tv σ : Sig.TermValuation) (k : Nat) (m : TermMetaId) :
    extendVal tv σ k ⟨k + m.val⟩ = σ m := by
  show (if k ≤ k + m.val then σ ⟨k + m.val - k⟩ else tv _) = σ m
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]

/-- **The instantiation of a variant agrees with the law's values**: under the normal forms of
the extended valuation, every metavariable of the variant denotes its value in `σ`.  A new
metavariable `k + m` holds `σ m`; an argument that stands for `m` has `σ m` as its normal form,
since the variant's argument patterns normalize to the arguments' normal forms, and is its own
normal form, since `evalNormal` says so. -/
theorem variantSubst_eval (T : GTheory Sig) {k : Nat} {c : Variant Sig.toGTermSignature}
    {args : List Sig.GTermPattern} {tv σ : Sig.TermValuation}
    (hk : ∀ a ∈ args, ∀ m ∈ a.metas, m.val < k)
    (hσ : ∀ m ∈ c.metas, T.normTerm (σ m) = σ m)
    (hmatch : c.args.map (fun p => T.normTerm (p.eval σ)) =
      args.map (fun a => T.normTerm (a.eval tv))) :
    ∀ m ∈ c.metas,
      (variantSubst T k c.args args m).eval (normVal T (extendVal tv σ k)) = σ m := by
  intro m hm
  unfold variantSubst
  split
  · rename_i pa hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    obtain ⟨p, a⟩ := pa
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨rfl, hev⟩ := hp
    have hnv : ∀ x, T.normTerm (normVal T (extendVal tv σ k) x) =
        normVal T (extendVal tv σ k) x := fun x => T.normTerm_idempotent _
    have ha : a.eval (extendVal tv σ k) = a.eval tv :=
      GTermPattern.eval_congr a fun x hx => extendVal_lt (hk a (List.of_mem_zip hmem).2 x hx)
    rw [← evalNormal_sound T hnv a hev, normTerm_eval_normVal, ha,
      ← eq_of_mem_zip_of_map_eq₂ _ _ hmatch hmem, GTermPattern.eval_metaVar]
    exact hσ m hm
  · simp only [GTermPattern.eval_metaVar, normVal, extendVal_add]
    exact hσ m hm

/-- **The variant the law gives is not pruned**: its argument patterns normalize to the
arguments' normal forms, so no clash test refutes the equation of an argument with its pattern,
and the pattern's head is the argument's. -/
theorem variantPruned_false (T : GTheory Sig) {atoms : List TermMetaId}
    {tv σ : Sig.TermValuation} (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m))
    {args : List Sig.GTermPattern} {c : Variant Sig.toGTermSignature}
    (hn : ∀ p ∈ c.normal, T.normTerm (p.eval σ) = p.eval σ)
    (hmatch : c.args.map (fun p => T.normTerm (p.eval σ)) =
      args.map (fun a => T.normTerm (a.eval tv))) :
    variantPruned T atoms args c = false := by
  unfold variantPruned
  rw [List.any_eq_false]
  rintro ⟨a, p⟩ hap
  have heq : T.normTerm (a.eval tv) = T.normTerm (p.eval σ) :=
    eq_of_mem_zip_of_map_eq₂ _ _ hmatch.symm hap
  rw [Bool.or_eq_true, not_or]
  refine ⟨?_, fun hu => unitApart_sound T hat hu σ heq⟩
  rw [Bool.or_eq_true, not_or]
  refine ⟨fun hcl => T.clashTerm_sound hcl tv σ heq, ?_⟩
  split
  · rename_i g hg
    intro hm
    obtain ⟨bs, hbs⟩ := variantArgHead_sound T hn hg
    rw [Bool.not_eq_true'] at hm
    exact mayBeHeaded_sound T hat g a hm bs (heq.trans hbs)
  · simp

/-- **An application the table leaves one case, its own, is a normal form over normal forms**
(`oneCase`): where the metavariables `atoms` denote atoms, `f` over the normal forms of the
arguments' values is its own normal form.  The table's law gives a case and values for the
arguments' normal forms (`SymbolVariants.Cover`); the case is not pruned (`variantPruned_false`),
so it keeps the application: its result, `f` over its argument patterns, is a normal form under
those values, so are its arguments (`GTheory.subtermNormal`), which are therefore the arguments'
normal forms. -/
theorem oneCase_sound (T : GTheory Sig) {atoms : List TermMetaId} {tv : Sig.TermValuation}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : oneCase T atoms f args = true) :
    T.normTerm (.func f (args.map fun a => T.normTerm (a.eval tv))) =
      .func f (args.map fun a => T.normTerm (a.eval tv)) := by
  unfold oneCase at h
  split at h
  · cases h
  rename_i V hV
  have hVmem := List.mem_of_find?_eq_some hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  obtain ⟨rfl, hlen⟩ := hVf
  obtain ⟨c, hc, σ, -, hmatch, -, hn, hresult⟩ :=
    (T.variants_sound V hVmem).1 (args.map fun a => T.normTerm (a.eval tv))
      (by rw [List.length_map, hlen]) (fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        exact T.normTerm_idempotent _)
  have hmatch' : c.args.map (fun p => T.normTerm (p.eval σ)) =
      args.map (fun a => T.normTerm (a.eval tv)) := hmatch
  have hkeep : c.keepsApplication V.sym = true := by
    have := List.all_eq_true.mp h c hc
    rwa [variantPruned_false T hat hn hmatch', Bool.false_or] at this
  simp only [Variant.keepsApplication, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hkeep
  obtain ⟨hres, hmem⟩ := hkeep
  have hnr := hn _ hmem
  rw [hres, GTermPattern.eval_func] at hnr
  -- the case's arguments are subterms of a normal form, so normal forms themselves
  have hargs : c.args.map (·.eval σ) = args.map (fun a => T.normTerm (a.eval tv)) := by
    rw [← hmatch']
    refine List.map_congr_left fun p hp => (T.subtermNormal _ _ hnr ?_).symm
    exact .func (List.mem_map_of_mem hp) (.refl _)
  rw [hresult, hres, GTermPattern.eval_func, hnr, hargs]

/-- **An application irreducible by the context has its symbol over its arguments' normal forms
for its normal form** (`normalAt`): where the context says so, its instance under the normal forms
is a normal form, whose arguments are normal forms too (`GTheory.subtermNormal`); where the table
leaves it one case, `f` over the normal forms of its arguments' values is one (`oneCase_sound`),
which is its normal form, the normalizer being a congruence. -/
theorem normalAt_normTerm (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {f : Sig.FunSym}
    {as : List Sig.GTermPattern} {side : Sig.GTermPattern}
    (h : normalAt registry.theory ctx (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1)) (closeUnderDefs (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx)) side (.func f as) = true) :
    registry.theory.normTerm ((GTermPattern.func f as).eval tv) =
      .func f (as.map fun a => registry.theory.normTerm (a.eval tv)) := by
  have hcong : registry.theory.normTerm ((GTermPattern.func f as).eval tv) =
      registry.theory.normTerm (.func f (as.map fun a => registry.theory.normTerm (a.eval tv))) := by
    rw [GTermPattern.eval_func]
    exact registry.theory.normFunc_congr f _ _ (by
      simp only [List.map_map]
      exact List.map_congr_left fun a _ => (registry.theory.normTerm_idempotent _).symm)
  unfold normalAt at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have hp : Irreducible registry.theory (.func f as) tv := henv _ (List.contains_iff_mem.mp h)
    have hp' : registry.theory.normTerm
        ((GTermPattern.func f as).eval (normVal registry.theory tv)) =
          (GTermPattern.func f as).eval (normVal registry.theory tv) := hp
    rw [hp.normTerm_eval, GTermPattern.eval_func]
    rw [GTermPattern.eval_func] at hp'
    congr 1
    refine List.map_congr_left fun a ha => ?_
    have hsub : registry.theory.normTerm (a.eval (normVal registry.theory tv)) =
        a.eval (normVal registry.theory tv) :=
      registry.theory.subtermNormal _ _ hp' (.func (List.mem_map_of_mem ha) (.refl _))
    rw [← hsub, normTerm_eval_normVal]
  · have hat := closeUnderDefs_sound registry.theory tv (ctxDefs_sound registry henv)
      ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
      (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
    rw [Bool.and_eq_true] at h
    rw [hcong, oneCase_sound registry.theory hat h.2]

/-- **`irreducibleEq`, extending the valuation**: the normal forms of the equation's sides are the
two applications' symbol over their arguments' normal forms (`normalAt_normTerm`), so their
arguments have one normal form each, under the context's valuations. -/
theorem irreducibleEq_extends (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} {l r p q : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkIrreducibleEqReduction registry next ctx l r p q = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkIrreducibleEqReduction at hred
  dsimp only at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨_, he, rfl⟩, hpn⟩, hqn⟩ := hg
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  have hlr := ctxEqPairs_sound registry henv _ he
  match p, q, hred, hpn, hqn with
  | .func f as, .func g bs, hred, hpn, hqn =>
    simp only at hred
    split_ifs at hred with hc
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, -⟩, hlp⟩, hrq⟩ := hc
    have hpq : GTerm.func f (as.map fun a => registry.theory.normTerm (a.eval tv)) =
        .func f (bs.map fun b => registry.theory.normTerm (b.eval tv)) := by
      rw [← normalAt_normTerm registry henv hpn, ← normalAt_normTerm registry henv hqn,
        ← hres (.func f as), ← hres (.func f bs),
        ← sameValue_sound registry.theory hlp tv, ← sameValue_sound registry.theory hrq tv,
        hres, hres]
      exact hlr
    simp only [GTerm.func.injEq, true_and] at hpq
    refine ⟨_, List.mem_singleton_self _, .append hnext henv fun c hc => ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hc
    rw [eqTerm_holds_iff]
    exact eq_of_mem_zip_of_map_eq (fun a => registry.theory.normTerm (a.eval tv)) hpq hab

/-- **`irreducibleEq` soundness**: a realized context has a realized case
(`irreducibleEq_extends`). -/
theorem checkIrreducibleEqReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig) (l r p q : Sig.GTermPattern)
    (cases : List (Supply × Ctx Sig)) (hnext : next.Bounds ctx)
    (hred : checkIrreducibleEqReduction registry next ctx l r p q = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (irreducibleEq_extends registry hnext hred henv)

/-- **A variant of `f(args)` that a valuation reaches**: where the definitions `defs` hold under
`tv`, `l` resolves by them to an application `f(args)` of a symbol with a table `V`, `l` and `r`
have one normal form under `tv`, and `tv` takes the metavariables `atoms` to atoms, the table's law
gives a case, which is not pruned (`variantPruned_false`), and values of its metavariables.  The
valuation extended by them from `k` up, above the metavariables of the arguments and of `r`,
satisfies the case's equations of the arguments, its side equations and its normal-form
conditions, and gives its result the normal form of `r`.  The splits that read a table read it
(`variants_extends`, and `defVariants_extends` with the definitions of the context it keeps). -/
theorem variant_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {tv : Sig.TermValuation} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    {n : Nat} {l r : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (hl : resolveN defs n l = .func f args)
    (hlr : registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv))
    {V : SymbolVariants Sig.toGTermSignature}
    (hV : variantsOf registry.theory f args.length = some V)
    {atoms : List TermMetaId} (hat : ∀ m ∈ atoms, IsAtomNorm registry.theory (tv m))
    {k : Nat} (hmk : ∀ m ∈ args.flatMap (·.metas) ++ r.metas, m.val < k) :
    ∃ c ∈ V.cases, variantPruned registry.theory atoms args c = false ∧
      ∃ σ : Sig.TermValuation,
        (∀ cst ∈ ((args.zip (c.args.map (·.subst (variantSubst registry.theory k c.args args)))).filter
              fun ap => !decide (ap.1 = ap.2)).map (fun ap => Constraint.eqTerm ap.1 ap.2)
            ++ c.eqs.map (fun e => Constraint.eqTerm
              (e.1.subst (variantSubst registry.theory k c.args args))
              (e.2.subst (variantSubst registry.theory k c.args args)))
            ++ c.normal.map (fun p => Constraint.irreducible
              (p.subst (variantSubst registry.theory k c.args args))),
          cst.holds registry dt (extendVal tv σ k) iv π) ∧
        registry.theory.normTerm
            ((c.result.subst (variantSubst registry.theory k c.args args)).eval
              (extendVal tv σ k)) =
          registry.theory.normTerm (r.eval tv) := by
  have hres := resolveN_sound registry.theory tv hdefs n l
  have hVmem := List.mem_of_find?_eq_some hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  obtain ⟨rfl, hlen⟩ := hVf
  -- the arguments' normal forms, and the variant the law gives for them
  obtain ⟨c, hc, σ, hσ, hmatch, heqs, hn, hresult⟩ :=
    (registry.theory.variants_sound V hVmem).1
      (args.map fun a => registry.theory.normTerm (a.eval tv))
      (by rw [List.length_map, hlen]) (fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        exact registry.theory.normTerm_idempotent _)
  have hak : ∀ a ∈ args, ∀ m ∈ a.metas, m.val < k := fun a ha m hm =>
    hmk m (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩))
  have hrk : r.eval (extendVal tv σ k) = r.eval tv := GTermPattern.eval_congr r fun m hm =>
    extendVal_lt (hmk m (List.mem_append_right _ hm))
  have hkey := variantSubst_eval registry.theory hak hσ hmatch
  -- every pattern of the variant, instantiated, denotes its value in `σ`
  have hpat : ∀ p ∈ c.patterns, (p.subst (variantSubst registry.theory k c.args args)).eval
      (normVal registry.theory (extendVal tv σ k)) = p.eval σ := fun p hp => by
    rw [GTermPattern.eval_subst]
    exact GTermPattern.eval_congr p fun m hm => hkey m (Variant.metas_of_mem_patterns hp m hm)
  have hpatN : ∀ p ∈ c.patterns, registry.theory.normTerm
      ((p.subst (variantSubst registry.theory k c.args args)).eval (extendVal tv σ k)) =
        registry.theory.normTerm (p.eval σ) := fun p hp => by
    rw [← normTerm_eval_normVal, hpat p hp]
  refine ⟨c, hc, variantPruned_false registry.theory hat hn hmatch, σ, fun cst hcst => ?_, ?_⟩
  · simp only [List.mem_append] at hcst
    rcases hcst with (hcst | hcst) | hcst
    · -- an argument's equation with its pattern
      obtain ⟨⟨a, q⟩, hq, rfl⟩ := List.mem_map.mp hcst
      rw [List.mem_filter, List.zip_map_right] at hq
      obtain ⟨⟨a', p⟩, hap, he⟩ := List.mem_map.mp hq.1
      simp only [Prod.map, id, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ha : a'.eval (extendVal tv σ k) = a'.eval tv :=
        GTermPattern.eval_congr a' fun x hx => extendVal_lt (hak a' (List.of_mem_zip hap).1 x hx)
      rw [eqTerm_holds_iff, ha, hpatN p (Variant.mem_patterns_of_args (List.of_mem_zip hap).2)]
      exact eq_of_mem_zip_of_map_eq₂ _ _ hmatch.symm hap
    · -- a side equation
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcst
      rw [eqTerm_holds_iff, hpatN _ (Variant.mem_patterns_of_eqs he).1,
        hpatN _ (Variant.mem_patterns_of_eqs he).2]
      exact heqs e he
    · -- a normal-form condition
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcst
      show registry.theory.normTerm (_ : Sig.GTerm) = _
      rw [hpat p (Variant.mem_patterns_of_normal hp)]
      exact hn p hp
  · -- the result has the normal form of `r`
    rw [hpatN _ c.result_mem_patterns, ← hresult, ← hlr, ← hres, hl, GTermPattern.eval_func]
    exact registry.theory.normFunc_congr _ _ _ (by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => registry.theory.normTerm_idempotent _)

/-- **`variants`, extending the valuation**: the context's equation between `l` and `r` holds
under the context's valuation (or `r` is `l`), and `l` resolves to `f(args)`.  The table's law
gives a variant and values of its metavariables for the arguments' normal forms; the valuation
extended by them at the new metavariables, from the context's supply up, realizes that variant's
case, which is not pruned (`variant_extends`). -/
theorem variants_extends (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} {l r : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkVariantsReduction registry next ctx l r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkVariantsReduction at hred
  split_ifs at hred with hmem
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmem
  have hdefs := ctxDefs_sound registry henv
  -- the two sides are equal: by an equation of the context, or as one pattern
  have hlr : registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) := by
    rcases hmem with rfl | ⟨_, hmem, rfl | rfl⟩
    · rfl
    · exact ctxEqPairs_sound registry henv _ hmem
    · exact (ctxEqPairs_sound registry henv _ hmem).symm
  dsimp only at hred
  split at hred
  case h_2 => simp at hred
  rename_i f args hl
  split at hred
  case h_2 => simp at hred
  rename_i V hV
  simp only [Option.some.injEq] at hred
  subst hred
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  generalize hk : max (next.term) (metaCeil (args.flatMap (·.metas) ++ r.metas)) = k
  have hck : next.term ≤ k := hk ▸ Nat.le_max_left _ _
  have hmk : ∀ m ∈ args.flatMap (·.metas) ++ r.metas, m.val < k := fun m hm =>
    hk ▸ Nat.lt_of_lt_of_le (metaCeil_gt hm) (Nat.le_max_right _ _)
  obtain ⟨c, hc, hpr, σ, hholds, hresult⟩ :=
    variant_extends (π := π) (dt := dt) (iv := iv) registry hdefs hl hlr hV hat hmk
  refine ⟨_, List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by rw [hpr]; rfl⟩, rfl⟩,
    .append_agree (tv' := extendVal tv σ k) hnext henv
      (fun m hm => extendVal_lt (Nat.lt_of_lt_of_le hm hck)) (fun _ _ => rfl) ?_⟩
  intro cst hcst
  simp only [List.mem_append] at hcst
  rcases hcst with ((hcst | hcst) | hcst) | hcst
  · exact hholds cst (List.mem_append_left _ (List.mem_append_left _ hcst))
  · exact hholds cst (List.mem_append_left _ (List.mem_append_right _ hcst))
  · exact hholds cst (List.mem_append_right _ hcst)
  · -- the result's equation with `r`
    split at hcst
    · simp at hcst
    · rw [List.mem_singleton] at hcst
      subst hcst
      have hrk : r.eval (extendVal tv σ k) = r.eval tv := GTermPattern.eval_congr r fun m hm =>
        extendVal_lt (hmk m (List.mem_append_right _ hm))
      rw [eqTerm_holds_iff, hrk]
      exact hresult

/-- **`variants` soundness**: a realized context has a realized case (`variants_extends`). -/
theorem checkVariantsReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig) (l r : Sig.GTermPattern)
    (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkVariantsReduction registry next ctx l r = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (variants_extends registry hnext hred henv)

/-! ## The reflected closer on a sorted application with a table -/

/-- **The closer on a sorted application with a table is sound**: the condition's term resolves
to `f(args)`, whose normal form is that of `f` applied to the arguments' normal forms; the table's
law gives a case whose result normalizes to it.  Where every case's result has a head, that normal
form is an application (`variantArgHead_sound`), which no name is; where the condition sorts the
term fresh and the table allows no fresh name for `f(args)`, it is no fresh name
(`tableMayFresh_sound`). -/
theorem variantSortClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : variantSortClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  have hdefs := ctxDefs_sound registry henv
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  simp only [variantSortClash, List.any_eq_true] at h
  obtain ⟨c, hc, h⟩ := h
  -- the condition holds
  simp only [sortConds, List.mem_filterMap] at hc
  obtain ⟨d, hd, hdc⟩ := hc
  split at hdc
  case h_2 => cases hdc
  cases hdc
  have hcond := henv _ hd
  -- the normal form of its term is an atom
  have hatom : IsAtomNorm registry.theory ((condPattern c).eval tv) := by
    cases c with
    | isFresh p => exact .inl hcond
    | isConst p => exact .inr hcond
  have hres := resolveN_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (condPattern c)
  split at h
  case h_2 => cases h
  rename_i f args hf
  split at h
  case h_2 => cases h
  rename_i V hV
  -- the normal form of the term is the application's
  have happ : registry.theory.normTerm ((condPattern c).eval tv) =
      registry.theory.normTerm (.func f (args.map (·.eval tv))) := by
    rw [← hres, hf, GTermPattern.eval_func]
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have hVf := List.find?_some hV
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
    obtain ⟨hsym, hlen⟩ := hVf
    -- the law at the arguments' normal forms
    obtain ⟨v, hv, σ, -, -, -, hn, hresult⟩ :=
      (registry.theory.variants_sound V (List.mem_of_find?_eq_some hV)).1
        (args.map fun a => registry.theory.normTerm (a.eval tv)) (by rw [List.length_map, hlen])
        (fun t ht => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
          exact registry.theory.normTerm_idempotent _)
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h v hv)
    obtain ⟨bs, hbs⟩ := variantArgHead_sound registry.theory hn hg
    apply hatom.not_func (g := g) (bs := bs)
    rw [happ, registry.theory.normFunc_congr f _
      (args.map fun a => registry.theory.normTerm (a.eval tv))
      (by simp [Function.comp_def, registry.theory.normTerm_idempotent]), ← hsym, hresult, hbs]
  · rw [Bool.and_eq_true] at h
    obtain ⟨hfresh, hmay⟩ := h
    cases c with
    | isConst p => simp at hfresh
    | isFresh p =>
        have hmay : tableMayFresh registry.theory
            (closeUnderDefs (ctxDefs registry.theory ctx)
              ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx)) f args = false := by
          simpa using hmay
        simp only [Constraint.holds, GTermCondition.evalT] at hcond
        simp only [condPattern] at happ
        revert hcond
        cases hN : registry.theory.normTerm (p.eval tv) with
        | fresh n =>
            intro _
            exact tableMayFresh_sound registry.theory hat hmay n (happ ▸ hN)
        | const _ | func _ _ => intro hcond; exact hcond

/-! ## The test beyond heads -/

/-- Substituting the definitions once keeps a pattern's normal form. -/
theorem defsSubst_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (q : Sig.GTermPattern) :
    T.normTerm ((q.subst (defsSubst defs)).eval tv) = T.normTerm (q.eval tv) := by
  have h1 : resolveN defs 1 q = q.subst (defsSubst defs) := by
    simp only [resolveN]
    split
    · rename_i h; exact h.symm
    · rfl
  rw [← h1]
  exact resolveN_sound T tv hdefs 1 q

/-- **Resolving the definitions keeps an application's symbol**, with arguments of the same
normal forms. -/
theorem resolveN_func_normTerm (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) :
    ∀ n (f : Sig.FunSym) (qs : List Sig.GTermPattern), ∃ args,
      resolveN defs n (.func f qs) = .func f args ∧
      args.map (fun a => T.normTerm (a.eval tv)) = qs.map (fun q => T.normTerm (q.eval tv)) := by
  intro n
  induction n with
  | zero => intro f qs; exact ⟨qs, rfl, rfl⟩
  | succ n ih =>
      intro f qs
      simp only [resolveN]
      split
      · exact ⟨qs, rfl, rfl⟩
      · rw [GTermPattern.subst_func]
        obtain ⟨args, h, hargs⟩ := ih f (qs.map (·.subst (defsSubst defs)))
        refine ⟨args, h, ?_⟩
        rw [hargs, List.map_map]
        exact List.map_congr_left fun q _ => defsSubst_sound T tv hdefs q

/-- **An irreducible application, after the context's definitions** (`irreducibleApps`,
resolved): an application of the condition's symbol whose normal form is that symbol over the
normal forms of its arguments.  The condition says the instance under normal values is a normal
form; its arguments are subterms of it, so normal forms, those of the resolved arguments. -/
theorem irreducibleApps_res (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {n : Nat} {p : Sig.GTermPattern}
    (hp : p ∈ (irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx) n)) :
    ∃ f args, p = .func f args ∧ registry.theory.normTerm (p.eval tv) =
      .func f (args.map fun a => registry.theory.normTerm (a.eval tv)) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq
  cases c with
  | irreducible q' =>
      cases q' with
      | func f qs =>
          simp only [Option.some.injEq] at hcq
          subst hcq
          have hirr : Irreducible registry.theory (.func f qs) tv := henv _ hc
          have hdefs := ctxDefs_sound registry henv
          obtain ⟨args, hres, hargs⟩ := resolveN_func_normTerm registry.theory tv hdefs n f qs
          refine ⟨f, args, hres, ?_⟩
          rw [resolveN_sound registry.theory tv hdefs n, hirr.normTerm_eval, hargs,
            GTermPattern.eval_func]
          congr 1
          refine List.map_congr_left fun q hq => ?_
          have hsub : Irreducible registry.theory q tv := by
            unfold Irreducible at hirr ⊢
            exact registry.theory.subtermNormal _ _ hirr
              (by rw [GTermPattern.eval_func]; exact .func (List.mem_map_of_mem hq) (.refl _))
          rw [← hsub.normTerm_eval]
      | _ => simp at hcq
  | _ => simp at hcq

/-- `l` paired with its own image under `g` holds each element with its image. -/
theorem mem_zip_map_self {α β : Type _} (g : α → β) :
    ∀ {l : List α} {a : α}, a ∈ l → (a, g a) ∈ l.zip (l.map g)
  | x :: l, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_zip_map_self g h)

/-- A term a sort condition of a realized context is on normalizes to a name. -/
theorem sortConds_atom (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ c ∈ sortConds ctx, IsAtomNorm registry.theory ((condPattern c).eval tv) := by
  intro c hc
  obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
  cases d with
  | termCondition cond =>
      simp only [Option.some.injEq] at hdc
      subst hdc
      have hcond := henv _ hd
      cases cond with
      | isFresh p =>
          simp only [Constraint.holds, GTermCondition.evalT] at hcond
          exact .inl hcond
      | isConst p =>
          simp only [Constraint.holds, GTermCondition.evalT] at hcond
          exact .inr hcond
  | _ => simp at hdc

/-- **The irreducibility test is sound** (`irreducibleClash`): no valuation realizes a context it
refutes.  Where the context says an application is irreducible up to the arrangement of AC
factors, by the closer by heads (`irreducibleHead_sound`).  Otherwise an irreducible application
of `f`, after the definitions, normalizes to `f` over its arguments' normal forms
(`irreducibleApps_res`): no name, which a sort condition would make it; no term whose normal form
is not an application of `f`, which an equation would equate it with; and no instance of the
arguments of a case of `f`'s table that rewrites the application, by the table's rewriting law
(`SymbolVariants.Rewrites`), since an argument under a normal-form condition of the case is one
of the irreducible applications, normal at its root. -/
theorem irreducibleClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : irreducibleClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  unfold irreducibleClash at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact irreducibleHead_sound registry ctx (Bool.and_eq_true_iff.mp h).2 hreal
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨-, p, hp, hcase⟩ := h
  obtain ⟨f, args, rfl, hnorm⟩ := irreducibleApps_res registry henv hp
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcase
  rcases hcase with (⟨c, hc, hcp⟩ | ⟨e, he, hb⟩) | hrw
  · -- a sort condition is on the irreducible application
    have hatom := sortConds_atom registry henv c hc
    rw [IsAtomNorm, ← hres, hcp, hnorm] at hatom
    rcases hatom with hatom | hatom <;> exact hatom
  · -- an equation with a term whose normal form is never an application of `f`
    have heq := ctxEqPairs_sound registry henv e he
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals
      rcases h2 with (h2 | ⟨x, hx, hxm⟩) | ⟨hclosed, hhead⟩
      · -- its shape rules an application of `f` out
        refine mayBeHeaded_sound registry.theory hat f _ (by simpa using h2)
          (args.map fun a => registry.theory.normTerm (a.eval tv)) ?_
        first
          | (rw [hres, ← heq, ← hres, h1, hnorm])
          | (rw [hres, heq, ← hres, h1, hnorm])
      · -- an irreducible application of another symbol
        obtain ⟨g, bs, rfl, hq'⟩ := irreducibleApps_res registry henv hx
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hxm
        obtain ⟨hgf, hxe⟩ := hxm
        have hfx : registry.theory.normTerm ((GTermPattern.func g bs).eval tv) =
            .func f (args.map fun a => registry.theory.normTerm (a.eval tv)) := by
          rw [← hxe]
          first
            | (rw [hres, ← heq, ← hres, h1, hnorm])
            | (rw [hres, heq, ← hres, h1, hnorm])
        exact hgf (GTerm.func.inj (hq'.symm.trans hfx)).1
      · -- a closed term whose normal form is none
        rw [List.isEmpty_iff] at hclosed
        rw [GTermPattern.eval_congr _ (tv₂ := tv) fun id hid => by simp [hclosed] at hid] at hhead
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hhead
        refine hhead ?_
        first
          | (rw [hres, ← heq, ← hres, h1, hnorm]; rfl)
          | (rw [hres, heq, ← hres, h1, hnorm]; rfl)
  · -- the arguments are those of a case of `f`'s table that rewrites the application
    unfold rewritingVariant at hrw
    split at hrw
    · cases hrw
    rename_i V hV
    obtain ⟨c, hc, hcase⟩ := List.any_eq_true.mp hrw
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hcase
    obtain ⟨⟨hk, hmatch⟩, hall⟩ := hcase
    obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.mp hmatch
    have hargs : c.args.map (·.subst θ.toSubst) = args :=
      GTermPattern.matchTermPatList_subst hθ θ (Bindings.Sub.refl _)
    have hVmem := List.mem_of_find?_eq_some hV
    have hVf := List.find?_some hV
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
    obtain ⟨hsym, -⟩ := hVf
    let σ : Sig.TermValuation := fun m => (θ.toSubst m).eval tv
    have hσ : ∀ q : Sig.GTermPattern, (q.subst θ.toSubst).eval tv = q.eval σ :=
      fun q => GTermPattern.eval_subst _ _ _
    have hlaw := (registry.theory.variants_sound V hVmem).2 c hc (hsym ▸ hk) σ (by
      intro q hq hn
      have hmem : (q, q.subst θ.toSubst) ∈ c.args.zip args := by
        rw [← hargs]
        exact mem_zip_map_self _ hq
      have hirr := List.all_eq_true.mp hall _ hmem
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hirr
      rcases hirr with hirr | hirr
      · rw [List.contains_iff_mem.mpr hn] at hirr
        cases hirr
      rw [List.contains_iff_mem] at hirr
      cases q with
      | func g ps =>
          obtain ⟨g', bs, hgq, hnq⟩ := irreducibleApps_res registry henv hirr
          rw [GTermPattern.subst_func] at hgq
          obtain ⟨rfl, rfl⟩ := GTermPattern.func.inj hgq
          show registry.theory.normTerm ((GTermPattern.func g ps).eval σ) = _
          rw [← hσ, hnq, List.map_map]
          congr 1
          exact List.map_congr_left fun q _ => by simp [Function.comp, hσ]
      | metaVar _ | fresh _ | const _ => trivial)
    apply hlaw
    have hmap : (c.args.map fun q => registry.theory.normTerm (q.eval σ)) =
        args.map fun a => registry.theory.normTerm (a.eval tv) := by
      rw [← hargs, List.map_map]
      exact List.map_congr_left fun q _ => by simp [Function.comp, hσ]
    rw [hsym, hmap, ← hnorm, registry.theory.normTerm_idempotent]

end Tamalean.Core.Refutation.Checker
