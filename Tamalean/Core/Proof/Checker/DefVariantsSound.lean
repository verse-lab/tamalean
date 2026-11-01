module

public import Tamalean.Engine.Proof.Checker.DefVariants
import Tamalean.Core.Proof.Checker.SolveForSound
public import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound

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

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- An equation the context records is one of its equations split along argument-wise heads. -/
theorem mem_ctxEqPairs_of_mem (T : GTheory Sig) {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    (h : Constraint.eqTerm a b ∈ ctx) : (a, b) ∈ ctxEqPairs T ctx := by
  unfold ctxEqPairs
  exact List.mem_flatMap.mpr ⟨_, h, List.mem_cons_self ..⟩

/-- **`defVariants`, extending the valuation**: `variants t ?x` has a case in the extending form
(`variants_extends`), for a variant that is not pruned; the valuation that realizes it realizes
the case of `defVariants` for that variant.  The equation of the variant's result with `?x` is
the one `variants` adds, or, where the result is the application itself, the definition: it holds
under the extended valuation, which realizes the context. -/
theorem defVariants_extends (registry : GRuleRegistry Sig)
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
  -- the split that keeps the definition applies, with the same variants and metavariables
  have hpair : (ctxEqPairs registry.theory ctx).any
      (fun e => decide (e = (t, .metaVar x)) || decide (e = (.metaVar x, t))) = true := by
    rw [List.any_eq_true]
    have he := he₀
    simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at he
    rcases he with rfl | rfl
    · exact ⟨_, mem_ctxEqPairs_of_mem registry.theory hc₀, by simp⟩
    · exact ⟨_, mem_ctxEqPairs_of_mem registry.theory hc₀, by simp⟩
  have hold : checkVariantsReduction registry next ctx t (.metaVar x) = some
      ((V.cases.filter fun c => !variantPruned registry.theory
          (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
            (atomMetas ctx)) args c).map
        fun c => variantBranch registry.theory
          (max next.term (metaCeil (args.flatMap (·.metas) ++
            (GTermPattern.metaVar x : Sig.GTermPattern).metas)))
          args (.func f args) (.metaVar x) c next ctx) := by
    unfold checkVariantsReduction
    rw [ite_eq_left (by rw [hpair, Bool.or_true])]
    simp only [hl, hV]
  obtain ⟨c', hc', -, -, -, tv', iv', htv, hiv, hholds⟩ :=
    variants_extends registry hnext hold henv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have hctx : ∀ y ∈ ctx, y.holds registry dt tv' iv' π := fun y hy =>
    hholds y (List.mem_append_right _ hy)
  refine ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  refine CaseExtends.append_agree (hnext.of_subset fun _ h => (List.mem_filter.mp h).1)
    (fun y hy => henv y (List.mem_filter.mp hy).1) htv hiv fun y hy => ?_
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy) | hy) | rfl
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hy))))
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hy))))
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy)))
  · -- the equation of the result with `?x`
    by_cases hside : (c.result.subst (variantSubst registry.theory
        (max next.term (metaCeil (args.flatMap (·.metas) ++
          (GTermPattern.metaVar x : Sig.GTermPattern).metas))) c.args args)) = .func f args
    · -- the application itself: the definition, read after the context's definitions
      have hres := resolveN_sound registry.theory tv' (ctxDefs_sound registry hctx)
        ((ctxDefs registry.theory ctx).length + 1) t
      rw [eqTerm_holds_iff, hside, ← hl, hres]
      exact (isEquationOf_holds registry dt iv' he₀).mp (hctx c₀ hc₀)
    · exact hholds _ (List.mem_append_left _ (List.mem_append_right _ (by
        rw [ite_eq_right hside]
        exact List.mem_singleton_self _)))

/-- **`defVariants` soundness**: a realized context has a realized case
(`defVariants_extends`). -/
theorem checkDefVariantsReduction_sound (registry : GRuleRegistry Sig)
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

/-- An equation of a pattern with itself defines nothing. -/
theorem addDef_refl (defs : List (TermMetaId × Sig.GTermPattern)) (a : Sig.GTermPattern) :
    addDef defs (a, a) = defs := by
  cases a <;> simp [addDef, orientWith]

/-- **The equation of a term with itself adds no definition to a context.** -/
theorem ctxDefs_cons_refl (T : GTheory Sig) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    ctxDefs T (Constraint.eqTerm t t :: ctx) = ctxDefs T ctx := by
  have hfold : ∀ (l : List (Sig.GTermPattern × Sig.GTermPattern)),
      (∀ p ∈ l, p.1 = p.2) → ∀ defs, l.foldl addDef defs = defs := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p l ih =>
        intro h defs
        obtain ⟨a, b⟩ := p
        obtain rfl : a = b := h (a, b) List.mem_cons_self
        rw [List.foldl_cons, addDef_refl]
        exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) defs
  unfold ctxDefs ctxEqPairs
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
theorem sortVariants_extends (registry : GRuleRegistry Sig)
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
  have hctx : ∀ y ∈ ctx, y.holds registry dt tv' iv' π := fun y hy =>
    hholds y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  refine ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  refine CaseExtends.append_agree (hnext.of_subset fun _ h => (List.mem_filter.mp h).1)
    (fun y hy => henv y (List.mem_filter.mp hy).1) htv hiv fun y hy => ?_
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy) | hy) | rfl
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hy))))
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hy))))
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy)))
  · -- the condition on the result, which has the normal form of the term
    refine (sortOn_evalT registry.theory c ?_).mpr (hctx _ hc)
    by_cases hside : (v.result.subst (variantSubst registry.theory
        (max next.term (metaCeil (args.flatMap (·.metas) ++ (condPattern c).metas)))
        v.args args)) = .func f args
    · rw [hside, ← hl]
      exact resolveN_sound registry.theory tv' (ctxDefs_sound registry hctx)
        ((ctxDefs registry.theory ctx).length + 1) (condPattern c)
    · exact (eqTerm_holds_iff registry dt tv' iv' _ _).mp
        (hholds _ (List.mem_append_left _ (List.mem_append_right _ (by
          rw [ite_eq_right hside]
          exact List.mem_singleton_self _))))

/-- **`sortVariants` soundness**: a realized context has a realized case
(`sortVariants_extends`). -/
theorem checkSortVariantsReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkSortVariantsReduction registry next ctx c = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    ∃ d ∈ cases, CtxRealized registry dt d.2 :=
  realized_of_caseExtends hπ (sortVariants_extends registry hnext hred henv)

end Tamalean.Core.Refutation.Checker
