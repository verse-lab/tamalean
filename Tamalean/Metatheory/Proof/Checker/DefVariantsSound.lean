module

public import Tamalean.Engine.Proof.Checker.DefVariants
import Tamalean.Metatheory.Proof.Checker.SolveForSound
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Matching.UnifySound

/-!
# The variants of a term whose normal form a constraint asks for: the proofs

The soundness of `Reduction.defVariants` and of `Reduction.sortVariants`, in the form that
extends the valuation (`defVariants_extends`, `sortVariants_extends`); that a realized context has
a realized case follows (`checkDefVariantsReduction_sound`, `checkSortVariantsReduction_sound`).

Each is the soundness of `Reduction.variants` on an equation (`variants_extends`): the reductions
take the same variants and the same new metavariables, and a case of either has what the case of
`variants` for that variant adds, and the context without the constraint it replaces.

* For `defVariants x t` the equation is the definition.  The case's equation of the variant's
  result with `?x` is the one `variants` adds, or, where the result is the application itself
  (there `variants` adds none), the definition, read after the context's definitions.
* For `sortVariants c` the equation is that of the term of `c` with itself, which every valuation
  satisfies and which adds no definition to the context (`ctxDefs_cons_refl`).  The variant's
  result then has the normal form of the term, and with it its sort.

So the valuation that extends the context's to the case of `variants` extends it to the case of
either.  The code they are about is in `DefVariants.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- An equation the context records is one of its equations split along argument-wise heads. -/
theorem mem_ctxEqPairs_of_mem (T : GTheory Sig) {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    (h : Constraint.eqTerm a b ∈ ctx) : (a, b) ∈ ctxEqPairs T ctx := by
  unfold ctxEqPairs
  exact List.mem_flatMap.mpr ⟨_, h, List.mem_cons_self ..⟩

/-- **`defVariants`, extending the valuation**: the definitions of the context it keeps hold
under the context's valuation, and resolve `t` to `f(args)`, which has the normal form of `?x`,
by the equation it drops.  The table's law gives a variant, not pruned, and values of its
metavariables (`variant_extends`); the valuation extended by them realizes the variant's case,
whose result has the normal form of `?x`, with the context it keeps. -/
theorem defVariants_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkDefVariantsReduction registry next ctx x t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkDefVariantsReduction at hred
  dsimp only at hred
  split_ifs at hred with hmem
  obtain ⟨c₀, hc₀, he₀⟩ := List.any_eq_true.mp hmem
  split at hred
  case h_2 => simp at hred
  rename_i f args hl
  split at hred
  case h_2 => simp at hred
  rename_i V hV
  simp only [Option.some.injEq] at hred
  subst hred
  -- the context it keeps holds, and so do its definitions
  have hrest : ∀ y ∈ ctx.filter (fun c => !isEquationOf t (.metaVar x) c),
      y.holds registry dt tv iv π := fun y hy => henv y (List.mem_filter.mp hy).1
  have hdefs := ctxDefs_sound registry hrest
  -- `t` and `?x` have one normal form, by the equation it drops
  have htx : registry.theory.normTerm (t.eval tv) =
      registry.theory.normTerm ((GTermPattern.metaVar x : Sig.GTermPattern).eval tv) :=
    (isEquationOf_holds registry dt iv he₀).mp (henv c₀ hc₀)
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory (ctx.filter fun c => !isEquationOf t (.metaVar x) c)).length + 1)
    (IsAtomNorm registry.theory) (fun a b h ha => by simpa [IsAtomNorm, h] using ha)
    (atomMetas_sound registry henv)
  generalize hk : max next.term (metaCeil (args.flatMap (·.metas) ++
    (GTermPattern.metaVar x : Sig.GTermPattern).metas)) = k
  have hck : next.term ≤ k := hk ▸ Nat.le_max_left _ _
  have hmk : ∀ m ∈ args.flatMap (·.metas) ++ (GTermPattern.metaVar x : Sig.GTermPattern).metas,
      m.val < k := fun m hm =>
    hk ▸ Nat.lt_of_lt_of_le (metaCeil_gt hm) (Nat.le_max_right _ _)
  obtain ⟨c, hc, hpr, σ, hholds, hresult⟩ :=
    variant_extends (π := π) (dt := dt) (iv := iv) registry hdefs hl htx hV hat hmk
  refine ⟨_, List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by rw [hpr]; rfl⟩, rfl⟩,
    .append_agree (tv' := extendVal tv σ k)
      (hnext.of_subset fun _ h => (List.mem_filter.mp h).1) hrest
      (fun m hm => extendVal_lt (Nat.lt_of_lt_of_le hm hck)) (fun _ _ => rfl) ?_⟩
  intro y hy
  simp only [defVariantAdded, List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy) | hy) | rfl
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _ hy))
  · exact hholds y (List.mem_append_left _ (List.mem_append_right _ hy))
  · exact hholds y (List.mem_append_right _ hy)
  · -- the equation of the result with `?x`
    have hxk : (GTermPattern.metaVar x : Sig.GTermPattern).eval (extendVal tv σ k) =
        (GTermPattern.metaVar x : Sig.GTermPattern).eval tv :=
      GTermPattern.eval_congr _ fun m hm => extendVal_lt (hmk m (List.mem_append_right _ hm))
    rw [eqTerm_holds_iff, hxk]
    exact hresult

/-- **`defVariants` soundness**: a realized context has a realized case
(`defVariants_extends`). -/
theorem checkDefVariantsReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkDefVariantsReduction registry next ctx x t = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (defVariants_extends registry hnext hred henv)

/-! ## A sort condition -/

/-- A pair of a list zipped with itself has equal components. -/
theorem eq_of_mem_zip_self {α : Type _} : ∀ {l : List α} {a b : α}, (a, b) ∈ l.zip l → a = b
  | [], _, _, h => by simp at h
  | x :: xs, a, b, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · rfl
      · exact eq_of_mem_zip_self h

/-- The equation of a pattern with itself splits into equations of patterns with themselves. -/
theorem alignArgwise_refl (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (t : Sig.GTermPattern), ∀ p ∈ alignArgwise argwise n t t, p.1 = p.2 := by
  intro n
  induction n with
  | zero =>
      intro t p hp
      simp only [alignArgwise, List.mem_singleton] at hp
      subst hp
      rfl
  | succ n ih =>
      intro t p hp
      cases t with
      | func f as =>
          simp only [alignArgwise, List.mem_cons] at hp
          rcases hp with rfl | hp
          · rfl
          · split_ifs at hp
            · obtain ⟨⟨a, b⟩, hab, hp⟩ := List.mem_flatMap.mp hp
              obtain rfl := eq_of_mem_zip_self hab
              exact ih a p hp
            · simp at hp
      | metaVar m =>
          simp only [alignArgwise, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          rfl
      | fresh _ | const _ =>
          simp only [alignArgwise, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          rfl

variable {sorted : List TermMetaId}

/-- An equation of a pattern with itself defines nothing. -/
theorem addDef_refl (defs : List (TermMetaId × Sig.GTermPattern)) (a : Sig.GTermPattern) :
    addDef sorted defs (a, a) = defs := by
  cases a <;> simp [addDef, orientWith]

/-- **The equation of a term with itself adds no definition to a context.** -/
theorem ctxDefs_cons_refl (T : GTheory Sig) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    ctxDefs T (Constraint.eqTerm t t :: ctx) = ctxDefs T ctx := by
  have hfold : ∀ (l : List (Sig.GTermPattern × Sig.GTermPattern)),
      (∀ p ∈ l, p.1 = p.2) → ∀ defs, l.foldl (addDef (sortedMetas ctx)) defs = defs := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p l ih =>
        intro h defs
        obtain ⟨a, b⟩ := p
        obtain rfl : a = b := h (a, b) List.mem_cons_self
        rw [List.foldl_cons, addDef_refl]
        exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) defs
  have hs : sortedMetas (Constraint.eqTerm t t :: ctx) = sortedMetas ctx := by
    simp [sortedMetas, Constraint.eqTerm]
  rw [ctxDefs_eq_foldl, ctxDefs_eq_foldl, hs]
  unfold ctxEqPairs
  simp only [List.flatMap_cons, Constraint.eqTerm, List.reverse_append, List.foldl_append]
  exact hfold _ (fun p hp => alignArgwise_refl T.argwise alignDepth t p (List.mem_reverse.mp hp)) _

/-- The condition `c` on a pattern with the normal form of `c`'s own holds as `c` does. -/
theorem sortOn_evalT (T : GTheory Sig) {tv : Sig.TermValuation}
    (c : GTermCondition Sig.toGTermSignature) {q : Sig.GTermPattern}
    (h : T.normTerm (q.eval tv) = T.normTerm ((condPattern c).eval tv)) :
    (sortOn c q).evalT T tv ↔ c.evalT T tv := by
  cases c <;> simp only [sortOn, GTermCondition.evalT, condPattern] at h ⊢ <;> rw [h]

/-- **`sortVariants`, extending the valuation**: with the equation of the term of `c` with
itself in front, which holds and defines nothing, `variants` has a case in the extending form
(`variants_extends`), for a variant that is not pruned; the valuation that realizes it realizes
the case of `sortVariants` for that variant.  The variant's result has the normal form of the
term: by the equation `variants` adds, or, where the result is the application itself, by the
context's definitions.  So it has the sort the context gives the term. -/
theorem sortVariants_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkSortVariantsReduction registry next ctx c = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    ∃ d ∈ cases, CaseExtends registry dt π next tv iv d := by
  unfold checkSortVariantsReduction at hred
  dsimp only at hred
  split_ifs at hred with hmem
  have hc : Constraint.termCondition c ∈ ctx := List.contains_iff_mem.mp hmem
  split at hred
  case h_2 => simp at hred
  rename_i f args hl
  split at hred
  case h_2 => simp at hred
  rename_i V hV
  simp only [Option.some.injEq] at hred
  subst hred
  -- the context with the equation of the term with itself: bounded, realized, the same definitions
  have hmetas : ∀ m ∈ (condPattern c).metas, m.val < next.term := fun m hm =>
    hnext.term_lt hc (by cases c <;> simpa [Constraint.termMetas, GTermCondition.metas,
      condPattern] using hm)
  have hnext' : next.Bounds (Constraint.eqTerm (condPattern c) (condPattern c) :: ctx) :=
    .of_lt
      (fun d hd m hm => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hmetas m (by
            simpa [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas,
              NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hm)
        · exact hnext.term_lt hd hm)
      (fun d hd s hs => by
        rcases List.mem_cons.mp hd with rfl | hd
        · simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas,
            NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas] at hs
        · exact hnext.slot_lt hd hs)
  have henv' : ∀ d ∈ Constraint.eqTerm (condPattern c) (condPattern c) :: ctx,
      d.holds registry dt tv iv π := fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (eqTerm_holds_iff registry dt tv iv _ _).mpr rfl
    · exact henv d hd
  have hpair : (ctxEqPairs registry.theory
      (Constraint.eqTerm (condPattern c) (condPattern c) :: ctx)).any
      (fun e => decide (e = (condPattern c, condPattern c))
        || decide (e = (condPattern c, condPattern c))) = true :=
    List.any_eq_true.mpr ⟨_, mem_ctxEqPairs_of_mem registry.theory List.mem_cons_self, by simp⟩
  have hold : checkVariantsReduction registry next
      (Constraint.eqTerm (condPattern c) (condPattern c) :: ctx) (condPattern c) (condPattern c) =
      some ((V.cases.filter fun v => !variantPruned registry.theory
          (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
            (atomMetas ctx)) args v).map
        fun v => variantBranch registry.theory
          (max next.term (metaCeil (args.flatMap (·.metas) ++ (condPattern c).metas)))
          args (.func f args) (condPattern c) v next
          (Constraint.eqTerm (condPattern c) (condPattern c) :: ctx)) := by
    unfold checkVariantsReduction
    rw [ite_eq_left (by rw [hpair, Bool.or_true])]
    simp only [ctxDefs_cons_refl, hl, hV]
    rfl
  obtain ⟨d', hd', -, -, -, tv', iv', htv, hiv, hholds⟩ :=
    variants_extends registry hnext' hold henv'
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd'
  have hnew := Supply.case_holds_new hholds
  have hctx : ∀ y ∈ ctx, y.holds registry dt tv' iv' π := fun y hy =>
    Supply.case_holds_ctx hholds y (List.mem_cons_of_mem _ hy)
  refine ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  refine CaseExtends.append_agree (hnext.of_subset fun _ h => (List.mem_filter.mp h).1)
    (fun y hy => henv y (List.mem_filter.mp hy).1) htv hiv fun y hy => ?_
  simp only [sortVariantAdded, List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy) | hy) | rfl
  · exact hnew y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy)))
  · exact hnew y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy)))
  · exact hnew y (List.mem_append_left _ (List.mem_append_right _ hy))
  · -- the condition on the result, which has the normal form of the term
    refine (sortOn_evalT registry.theory c ?_).mpr (hctx _ hc)
    by_cases hside : (v.result.subst (variantSubst registry.theory
        (max next.term (metaCeil (args.flatMap (·.metas) ++ (condPattern c).metas)))
        v.args args)) = .func f args
    · rw [hside, ← hl]
      exact resolveN_sound registry.theory tv' (ctxDefs_sound registry hctx)
        ((ctxDefs registry.theory ctx).length + 1) (condPattern c)
    · exact (eqTerm_holds_iff registry dt tv' iv' _ _).mp
        (hnew _ (List.mem_append_right _ (by
          rw [ite_eq_right hside]
          exact List.mem_singleton_self _)))

/-- **`sortVariants` soundness**: a realized context has a realized case
(`sortVariants_extends`). -/
theorem checkSortVariantsReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkSortVariantsReduction registry next ctx c = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    ∃ d ∈ cases, CtxRealized registry dt d.2 :=
  realized_of_caseExtends hπ (sortVariants_extends registry hnext hred henv)

end Tamalean.Metatheory.Refutation.Checker
